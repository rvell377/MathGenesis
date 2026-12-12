"""Generate bounded Horn candidates and prove them by generic Pi rules."""
from itertools import product

from engine.ast_types import apps, arrow, bvar, forall_, lam, shift_bvars
from engine.structural_search import PiProver, SearchBudget, key


class StructuralLogicEngine:
    def discover_theorems(self, theory, *, max_results=6, candidate_budget=180):
        k, m = len(theory.field_kinds), len(theory.law_asts)
        result, seen = [], set()
        attempted = 0
        # rel2 describes a field TYPE, never a semantic property of that field.
        relation_slots = [i for i, kind in enumerate(theory.field_kinds) if kind == "rel2"]
        if not relation_slots:
            return result
        for nv in range(1, 4):
            A = bvar(m + k + nv)
            variables = [bvar(i) for i in range(nv)]
            field = lambda i: bvar(m + k - 1 - i + nv)
            atoms = [apps(field(i), x, y) for i in relation_slots for x, y in product(variables, repeat=2)]
            context = [(x, A) for x in variables]
            context += [(bvar(m - 1 - i + nv), shift_bvars(law, m + nv))
                        for i, law in enumerate(theory.law_asts)]
            prover = PiProver(SearchBudget(rounds=9, max_facts=250, max_applications=2500))
            for premises_count in range(3):
                for premises in product(atoms, repeat=premises_count):
                    for target in atoms:
                        if target in premises:
                            continue
                        goal = target
                        for premise in reversed(premises):
                            goal = arrow(premise, goal)
                        prop = goal
                        for r in range(nv - 1, -1, -1):
                            prop = forall_(bvar(m + k + r), prop)
                        sig = key(prop)
                        if sig in seen or any(sig == key(shift_bvars(law, m)) for law in theory.law_asts):
                            continue
                        seen.add(sig)
                        attempted += 1
                        if attempted > candidate_budget:
                            return result
                        pf = prover.prove(goal, context)
                        if pf is None:
                            continue
                        for r in range(nv - 1, -1, -1):
                            pf = lam(bvar(m + k + r), pf)
                        result.append(("pi_application", prop, pf))
                        if len(result) >= max_results:
                            return result
        return result
