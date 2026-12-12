"""Persistent Lean 4 kernel worker client (NDJSON over stdio) and offline CLI verifier."""

from __future__ import annotations

import functools
import json
import os
import subprocess
import tempfile
from pathlib import Path
from typing import Any, Sequence

from engine.ast_types import validate_decl, validate_expr

DEFAULT_REPO_ROOT = Path(__file__).resolve().parent.parent
DEFAULT_LEAN_BACKEND_DIR = DEFAULT_REPO_ROOT / "lean_backend"


class KernelError(RuntimeError):
    """Raised on subprocess transport or protocol errors with the Lean kernel worker."""


def _default_kernel_bin(lean_backend_dir: Path) -> Path:
    exe_name = "mathgenesis-kernel.exe" if os.name == "nt" else "mathgenesis-kernel"
    return lean_backend_dir / ".lake" / "build" / "bin" / exe_name


def _default_lean_lib_dir(lean_backend_dir: Path) -> Path:
    return lean_backend_dir / ".lake" / "build" / "lib" / "lean"


@functools.lru_cache(maxsize=8)
def _resolve_lean_bin_dir(lean_backend_dir: str) -> str | None:
    """Resolve ``<lean-prefix>/bin`` via ``lean --print-prefix`` for DLL discovery on Windows."""
    cwd = lean_backend_dir if Path(lean_backend_dir).exists() else None
    try:
        proc = subprocess.run(
            ["lean", "--print-prefix"],
            cwd=cwd,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=15.0,
            check=False,
        )
    except OSError:
        return None
    if proc.returncode != 0:
        return None
    prefix = proc.stdout.strip()
    if not prefix:
        return None
    bin_dir = Path(prefix) / "bin"
    return str(bin_dir) if bin_dir.exists() else None


class KernelClient:
    """Manages a persistent ``mathgenesis-kernel`` subprocess speaking NDJSON over stdio."""

    def __init__(
        self,
        kernel_bin: str | Path | None = None,
        lean_lib_dir: str | Path | None = None,
        lean_backend_dir: str | Path | None = None,
        *,
        validate_client_side: bool = False,
    ) -> None:
        backend_dir = Path(lean_backend_dir) if lean_backend_dir is not None else DEFAULT_LEAN_BACKEND_DIR
        self.lean_backend_dir = backend_dir
        self.kernel_bin = Path(kernel_bin) if kernel_bin is not None else _default_kernel_bin(backend_dir)
        self.lean_lib_dir = Path(lean_lib_dir) if lean_lib_dir is not None else _default_lean_lib_dir(backend_dir)
        self.validate_client_side = validate_client_side
        self._proc: subprocess.Popen[str] | None = None

    def start(self) -> None:
        """Spawn the persistent Lean kernel worker process if not already running."""
        if self._proc is not None and self._proc.poll() is None:
            return
        if not self.kernel_bin.exists():
            raise KernelError(f"Lean kernel binary not found: {self.kernel_bin}")
        cmd = [str(self.kernel_bin), str(self.lean_lib_dir)]
        env = os.environ.copy()
        lean_bin_dir = _resolve_lean_bin_dir(str(self.lean_backend_dir))
        if lean_bin_dir:
            existing_path = env.get("PATH", "")
            env["PATH"] = f"{lean_bin_dir}{os.pathsep}{existing_path}" if existing_path else lean_bin_dir
        self._proc = subprocess.Popen(
            cmd,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="utf-8",
            bufsize=1,
            cwd=str(self.lean_backend_dir) if self.lean_backend_dir.exists() else None,
            env=env,
        )

    def close(self) -> None:
        """Gracefully send ``quit`` and terminate the kernel subprocess."""
        proc = self._proc
        self._proc = None
        if proc is None:
            return
        try:
            if proc.poll() is None and proc.stdin is not None:
                try:
                    proc.stdin.write('{"cmd":"quit"}\n')
                    proc.stdin.flush()
                    if proc.stdout is not None:
                        proc.stdout.readline()
                except OSError:
                    pass
                try:
                    proc.wait(timeout=2.0)
                except subprocess.TimeoutExpired:
                    proc.terminate()
                    try:
                        proc.wait(timeout=2.0)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait(timeout=2.0)
        finally:
            for stream in (proc.stdin, proc.stdout, proc.stderr):
                if stream is not None:
                    try:
                        stream.close()
                    except OSError:
                        pass

    def __enter__(self) -> KernelClient:
        self.start()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def _request(self, payload: dict[str, Any]) -> dict[str, Any]:
        if self._proc is None or self._proc.poll() is not None:
            self.start()
        proc = self._proc
        assert proc is not None and proc.stdin is not None and proc.stdout is not None

        line = json.dumps(payload, separators=(",", ":"), ensure_ascii=False)
        try:
            proc.stdin.write(line + "\n")
            proc.stdin.flush()
        except OSError as exc:
            stderr_out = proc.stderr.read() if proc.stderr is not None else ""
            raise KernelError(f"Failed writing to kernel stdin: {exc}\n{stderr_out}") from exc

        resp_line = proc.stdout.readline()
        if not resp_line:
            rc = proc.poll()
            stderr_out = proc.stderr.read() if proc.stderr is not None else ""
            raise KernelError(
                f"Kernel process closed stdout unexpectedly (returncode={rc}). stderr:\n{stderr_out}"
            )
        try:
            resp = json.loads(resp_line)
        except json.JSONDecodeError as exc:
            raise KernelError(f"Invalid JSON from kernel: {resp_line!r}") from exc
        if not isinstance(resp, dict):
            raise KernelError(f"Expected JSON object from kernel, got: {type(resp).__name__}")
        return resp

    # ------------------------------------------------------------------
    # RPC commands matching Main.lean
    # ------------------------------------------------------------------

    def ping(self) -> dict[str, Any]:
        return self._request({"cmd": "ping"})

    def init(
        self,
        foundation: str,
        classical_axioms: Sequence[str] | None = None,
    ) -> dict[str, Any]:
        req: dict[str, Any] = {
            "cmd": "init",
            "foundation": foundation,
            "classical_axioms": list(classical_axioms) if classical_axioms else [],
        }
        return self._request(req)

    def check_decl(self, decl: dict[str, Any], commit: bool = False) -> dict[str, Any]:
        if self.validate_client_side:
            validate_decl(decl)
        return self._request({"cmd": "check_decl", "decl": decl, "commit": bool(commit)})

    def check_batch(self, decls: Sequence[dict[str, Any]]) -> dict[str, Any]:
        decl_list = list(decls)
        if self.validate_client_side:
            for d in decl_list:
                validate_decl(d)
        return self._request({"cmd": "check_batch", "decls": decl_list})

    def check_conjecture(
        self,
        prop_expr: dict[str, Any],
        level_params: Sequence[str] | None = None,
    ) -> dict[str, Any]:
        if self.validate_client_side:
            validate_expr(prop_expr)
        return self._request(
            {
                "cmd": "check_conjecture",
                "type": prop_expr,
                "levelParams": list(level_params) if level_params else [],
            }
        )

    def is_def_eq(self, lhs: dict[str, Any], rhs: dict[str, Any]) -> dict[str, Any]:
        if self.validate_client_side:
            validate_expr(lhs)
            validate_expr(rhs)
        return self._request({"cmd": "is_def_eq", "lhs": lhs, "rhs": rhs})

    def snapshot(self, snap_id: str) -> dict[str, Any]:
        return self._request({"cmd": "snapshot", "id": snap_id})

    def restore(self, snap_id: str) -> dict[str, Any]:
        return self._request({"cmd": "restore", "id": snap_id})

    def list_constants(self) -> dict[str, Any]:
        return self._request({"cmd": "list_constants"})

    def export_lean(self) -> dict[str, Any]:
        return self._request({"cmd": "export_lean"})


def verify_lean_file_cli(
    source: str,
    lean_backend_dir: Path | str | None = None,
    *,
    timeout: float = 60.0,
) -> tuple[bool, str]:
    """Independently verify exported prelude Lean 4 code using the ``lean`` CLI.

    Sets ``LEAN_PATH`` to ``<lean_backend_dir>/.lake/build/lib/lean`` and runs
    ``lean`` on a temporary ``.lean`` file with ``cwd=lean_backend_dir`` so that
    ``lean-toolchain`` is respected.
    """
    backend = Path(lean_backend_dir) if lean_backend_dir is not None else DEFAULT_LEAN_BACKEND_DIR
    lib_dir = _default_lean_lib_dir(backend)

    env = os.environ.copy()
    existing_lean_path = env.get("LEAN_PATH", "")
    env["LEAN_PATH"] = (
        f"{lib_dir}{os.pathsep}{existing_lean_path}" if existing_lean_path else str(lib_dir)
    )

    with tempfile.TemporaryDirectory(prefix="mathgenesis_verify_") as tmpdir:
        tmp_path = Path(tmpdir) / "ExportVerify.lean"
        tmp_path.write_text(source, encoding="utf-8")
        proc = subprocess.run(
            ["lean", str(tmp_path)],
            cwd=str(backend) if backend.exists() else None,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=timeout,
        )
        output = (proc.stdout or "") + (proc.stderr or "")
        return proc.returncode == 0, output.strip()
