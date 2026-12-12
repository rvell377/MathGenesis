"""Isolated offline evaluation layer for Project MathGenesis.

STRICT ISOLATION RULE:
- This package is strictly read-only with respect to experiment runs
  (``runs/*/knowledge.db`` and ``summary.json``).
- ``engine/`` MUST NEVER import ``evaluator/``.
"""

from __future__ import annotations

from evaluator.human_math import HUMAN_CONCEPTS, HumanConcept, evaluate_run_db

__all__ = [
    "HUMAN_CONCEPTS",
    "HumanConcept",
    "evaluate_run_db",
]
