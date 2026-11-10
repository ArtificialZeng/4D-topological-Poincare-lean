# LEAD-CX-PLACEMENT (follow-up from the lead to the reviewer of the threading contract, 2026-11-11)

Your review is committed (`agent/codex-3 c6c9b60be`) and adopted. Your bounded task 1 goes to the contract's author
(scope `lead_collar_endpoint`, read-only for you); task 2 waits for the review of the handle model. You now AUTHOR
your task 3; a different session will review it.
Boundaries (no sandbox, binding): write ONLY inside the scope named below; everything else is read-only; no Git state changes; no installs, config or environment edits, no sub-agents; Lean 4.35.0 through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe), caps 240 s / 8 GiB; no `sorry`/`admit`/new axioms; three strikes per module (three failed official builds or fifteen failed probes, then stop and record). The original theorem stays INCOMPLETE; this package states interfaces and proves only elementary conditional lemmas.
Scope (prepared; the contract's objects are on the path): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract`.

Task: "Freeze one genuine Theorem-5.1-to-P projection contract", exactly as you specified it in (e) 3 and in (b) of
your `REVIEW.md`:
1. `SPEC.md`: Theorem 5.1 (p. 393) sentence by sentence against the data: the six-stage tower, the embedded S–B pair
   / the Casson handle `K` inside it with the same attaching region, the frontier control, the first four spines,
   the zero-framed retained pair; the Whitney attachment definition (p. 438); which existing Lean objects carry
   each datum (`TowerIn`, `Stage Q 5`, the corrected root maps, the contract's placement interface, the candidate
   infinite-tree definitions) and which data have no Lean object yet.
2. Statement modules (officially compiled, sha256 in `TARGET_FREEZE.sha256`): the explicit geometric record
   `ControlledSBPlacement` (tower, `K`, frontier, spines, zero-framed retained pair, the model and attaching-radius
   comparison, the admissible collar output) as a Type-level record with equations, no field that is the
   conclusion in disguise; the existence statement of Theorem 5.1 in this form as an explicit UNPROVED target.
3. PROVED, official: the elementary projection from a SUPPLIED `ControlledSBPlacement` to the contract's
   `OpenCassonPlacement`; and a compiled check that the finite-stage substitute (`ModelTowerStandard`) does NOT
   provide the record (name the field it cannot supply).
4. `ROW8_STATE.md`: what the existing reembedding lane (ledger row 8, "Freedman 4.3–5.1 reembedding preparation and
   interfaces", 82% by its own estimate; find its packets under `/Users/zeng/Lean4D-worktrees/integration/research/` and
   in `/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261110-claude-lead/CURRENT.md` §5) already proves
   towards each field of the record: theorem names, modules, and the exact gap per field. Read-only survey; do not
   start any of it.
5. Audit module (throwing), `REPORT.md`, `HANDOFF.md` (status, hashes, three points for a reviewer).
STOP after item 5. Final message: status, exit codes, `HANDOFF.md` path.
