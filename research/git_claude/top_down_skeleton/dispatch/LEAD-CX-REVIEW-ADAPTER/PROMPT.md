# LEAD-CX-REVIEW-ADAPTER (2026-11-11): independent pre-proof review of three frozen targets

You are Codex, working as an INDEPENDENT REVIEWER under the lead (Claude). You did not write these targets; another
session did. Non-interactive run, NO sandbox; the boundaries are binding.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_adapter` (scratch Lean under
  `dev/probe/`, your report `REVIEW.md`). Everything else is read-only, in particular the reviewed scope
  `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter`. No Git state changes, no installs, no
  sub-agents. Lean: `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (environment prepared; `dev/probe/Imp.lean`
  imports the three targets and the generic S3 module). Scratch is not project evidence. No `sorry` in anything you
  report as compiled.
- Do NOT edit or "fix" the reviewed files. Do NOT write the proofs of the targets (small sanity lemmas are fine).

## What to review
`source/IdealOneStepAdapterTarget.lean` (`oneStepAdapterTarget`, `IsOneStepAdapter`), `source/IdealTreeAdapterTarget.lean`
(`treePathDesignTarget`, `treeTubeAdapterTarget`), `source/IdealDecompositionAdapterTarget.lean`
(`decompositionAdapterTarget`) in the reviewed scope, with its `SPEC.md`. Hashes: `TARGET_FREEZE.sha256` there; check
them first and again at the end. Read `PROOF_DAG.md` only AFTER you have formed your own view of the statements.
Background, read-only: `/Users/zeng/Lean4D-worktrees/integration/coord/lead/LEAD_PLAN-20261110.md` §3 (leaf I2) and, under
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/`: `actual_design_decomposition/source/` (S3: `IsTubeData`,
`decompositionHomeomorph_holds`, `rootDecomposition_holds`), `actual_design_open_charts/source/DesignOpenCharts.lean`
(`stepChart`), `ideal_clean_trace/source/IdealCleanTraceTarget.lean` (`idealStep`), `ideal_disk_heights/source/`
(`Step`, `stepMap`, `pathMap`, `IsPathDesign`).

## Questions (answer each; say for every claim whether it is COMPILED in your scratch or only ARGUED)
(a) Are the three statements well-formed and do they say what `SPEC.md` says, clause by clause?
(b) Truth: is each target true as stated? Try to prove small necessary conditions and to find counterexamples
    (wrong direction of the shear, wrong support, off-by-one in depths, the root tube, conjugation/sign bits,
    `childPhase` depending on more than the cross-section point). If the one-step identity
    `stepChart = idealStep ≫ shear` is claimed, test it by computation on the actual definitions.
(c) Adequacy: does (b) have EXACTLY the shape `decompositionHomeomorph_holds` consumes, so that (c) follows by one
    application? Does (c) give the consumers what the α side needs: a homeomorphism between the decomposition space
    of the standard tubes and that of the ideal tubes, the identity where it must be? Is the ideal path design it
    produces one to which the lead's theorems apply (`IsPathDesign`, no empty paths)?
(d) Vacuity and strength: are the hypotheses satisfiable (a non-vacuity witness)? Is any conclusion trivially true
    or any hypothesis the conclusion in disguise?
(e) What is missing for the use after I2 (name the next statement the project will need and whether these targets
    supply its inputs).
Report format in `REVIEW.md`: verdict per target (PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER), findings ordered by
severity with file and line, each with a concrete fix; the list of scratch files with sha256 and exit codes.
Final message: the verdict table and the path of `REVIEW.md`.
