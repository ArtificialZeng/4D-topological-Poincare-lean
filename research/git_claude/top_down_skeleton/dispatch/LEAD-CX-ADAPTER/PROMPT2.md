# LEAD-CX-ADAPTER, phase 2 (follow-up from the lead, 2026-11-11): prove the frozen adapter targets

The independent review is done: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_adapter/REVIEW.md`
(read it first). Verdicts: `oneStepAdapterTarget` PASS, `treePathDesignTarget` PASS, `treeTubeAdapterTarget`
PASS_WITH_SCOPE, `decompositionAdapterTarget` PASS_WITH_SCOPE; no blocker, no major finding. Your phase 1 scope is
committed as `agent/codex 01f6de2f1`. Dispositions of the lead:
- Finding 1 (the 3D root comparison does not transfer the 4D α result; a heightwise branch comparison is a separate
  leaf): ACCEPTED as scope. It is NOT part of this task; do not start it.
- Finding 2 (export the composed actual → ideal root comparison): ACCEPTED, as item 4 below.
- Finding 3 (the corollary needs the canonical-set rewrites, the depth-1 support inclusions and the relative
  argument): ACCEPTED as proof obligations of item 3.

Phase 2, same scope, same boundaries (no sandbox, binding; write only inside
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter`; no Git state changes; no environment edits;
no `sorry`/`admit`/axioms; three strikes per module: three failed official builds or fifteen failed probes). The
frozen target files must stay byte-identical (`TARGET_FREEZE.sha256`).

1. `oneStepAdapter_holds : oneStepAdapterTarget`.
2. `treePathDesign_holds : treePathDesignTarget` and `treeTubeAdapter_holds : treeTubeAdapterTarget`.
3. `decompositionAdapter_holds : decompositionAdapterTarget` (one application of `decompositionHomeomorph_holds`
   plus the obligations of finding 3).
4. A NEW statement module `ActualIdealRootComparisonTarget.lean` (freeze it: official compile, hash appended to
   `TARGET_FREEZE.sha256`) and its proof: the composed comparison between the original actual root relation of
   `rootDecomposition_holds` and the ideal end relation, with the composite exterior map and the same-path laws,
   as described in finding 2 and in (e) 1 of the review. It is a composition of two proved homeomorphisms; do not
   relabel standard tubes as actual tubes.
5. One audit module that THROWS unless: each of the four proofs has exactly its frozen type; the targets come from
   the frozen modules; every constant of your modules is safe and on the three standard axioms; item 3 consumes
   `decompositionHomeomorph_holds` and item 4 consumes `rootDecomposition_holds` (follow your own auxiliary
   declarations). Then `REPORT.md` and `HANDOFF.md` (status, receipts with exit codes, failures, hashes).

Work in the order 1–5, one module officially compiled before the next, `HANDOFF.md` updated after each. Do not end
the run before the audit passes, unless a three-strikes rule applies or you can state a concrete mathematical
obstruction to a frozen statement (then record it precisely and finish every item that does not depend on it).
Final message: status, official exit codes, `HANDOFF.md` path.
