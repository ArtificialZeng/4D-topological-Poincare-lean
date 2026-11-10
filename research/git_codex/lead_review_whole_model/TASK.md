# LEAD-CX-REVIEW-H10 (2026-11-11): independent pre-proof review of three frozen statements of the α side

You are Codex, working as an INDEPENDENT REVIEWER under the lead (Claude). Another session wrote these targets.
Non-interactive run, NO sandbox; the boundaries are binding.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_whole_model` (scratch Lean under
  `dev/probe/`, your report `REVIEW.md`). Everything else is read-only, in particular the reviewed scope
  `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model`. No Git state changes, no installs, no
  sub-agents. Lean: `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (the reviewed objects are on the path).
  Scratch is not evidence. Do NOT edit the reviewed files and do NOT write the proofs of the targets (small sanity
  lemmas and necessary conditions are welcome).

## What to review
`SPEC.md`, `source/IdealCompactAssemblyTarget.lean` (a), `source/IdealAmbientRelationTarget.lean` (c1),
`source/IdealAmbientLocalizationTarget.lean` (c2) of the reviewed scope (check `TARGET_FREEZE.sha256` first and at the
end; read `PROOF_DAG.md` only after forming your own view). Background, read-only, under
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/`: `ideal_step_three/REPORT.md`,
`ideal_step_three/source/IdealAssemblyTarget.lean`, `IdealStepThreeTarget.lean`, `IdealHolesTarget.lean`,
`ideal_step_two/REPORT.md`, `ideal_step_one/source/IdealStepOneTarget.lean`; Freedman 1982 §§6, 8:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.

## Questions (say for every claim whether it is COMPILED in your scratch or only ARGUED)
(a) Is `idealCompactAssemblyTarget` exactly `idealStepThreeTarget →` the conclusion of `idealAssemblyTarget` with the
    local hypothesis `hstar` discharged, nothing added, nothing dropped? Compile the implication
    `idealAssemblyTarget → idealCompactAssemblyTarget` (it should be a few lines).
(b) (c1): is the generator relation right (Wh classes, disks, closed holes; hairs; the amalgamation at gap
    endpoints)? Is its equivalence closure exactly the fibre relation of the composite `α₃ ∘ α₂ ∘ α₁` on the core, with
    no extra identifications and none missing? Test on small necessary conditions. Is anything assumed that
    should be concluded?
(c) (c2): is the statement true? Check in particular: metrizability and existence of the quotient of the
    NON-COMPACT `Ambient`; "fixed off `coreU`"; properness as a conclusion; the majorant form of approximation; whether
    the compact-core theorem plus a localization argument can give it, or whether an element of the decomposition
    leaves the core (heights outside `[-1, 2]`, norms beyond `3`).
(d) The fallback: the author left the whole standard-handle statement DESIGN-OPEN (type III cell, attaching collar,
    marked 4D identification). Is that judgement right? What exactly, in Freedman's §6 and §8, are the type III
    element and the collar, and which definitions are missing in Lean to state Theorem 8.1 for the ideal design?
(e) Vacuity and strength of all three; what the consumers (the adapter, the threading contract of §10) need that
    these statements do not give.
Report `REVIEW.md`: verdict per target (PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER), findings by severity with file and
line and a concrete fix, scratch files with sha256 and exit codes. Final message: verdict table and the path.
