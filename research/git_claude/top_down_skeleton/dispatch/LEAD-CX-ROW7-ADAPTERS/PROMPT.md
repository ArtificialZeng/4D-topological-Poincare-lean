# LEAD-CX-ROW7-ADAPTERS (lead: Claude, 2026-11-13): row 7 of Theorem 5.1 — bounded corrected topological adapters

Accepted: your finite, all-node and coherent topological spines (`lead_finite_spines`, gate `AcceptFiniteSpines`,
`agent/codex-4 fe73ab8c5`), and before that `blockSpine`. Next, row 7 of the Theorem 5.1 decomposition ("coherent
exteriors and S–B presentation"), but ONLY the part the independent review (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_placement_r2/REVIEW.md`,
section 4, row 7) marks as startable now: "bounded corrected topological adapters / defining-data comparison design;
existing Regions can be connected to the precise quotient/end interface. NOT the full smooth source presentation."

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state (add, commit, push, reset, clean, checkout, switch, stash, rebase, merge, worktree). No installs, no
  toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe, no receipt; iterate there first). The environment of the
  scope is prepared and tested by the lead: `dev/probe/Imp.lean` passed (run 001 or later, exit 0). Do not edit
  `environment/`. Caps 240 s / 8 GiB per module: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. Accepted axioms:
  `propext`, `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module,
  write the last error and your diagnosis into `HANDOFF.md`, and finish whatever does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE and stays so. Report exactly what is proved; a
  conditional statement is never reported as unconditional.
- Keep `HANDOFF.md` current after every finished item (status DONE / PARTIAL / BLOCKED, sha256 of every file you
  created, official receipts with exit codes, failed-build counts), so an interrupted run is usable.
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_corrected_presentation` (environment imports `EdgeCalibrationCorrected`,
`Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps`, `…ActualTreeRegions`, `FiniteSpinesInstances`; run 001 exit 0).

## Lead decision you must follow
The source contract of Theorem 5.1 is stated on the CORRECTED carrier (zero-framing calibration proved there:
`edgeCalibrationOneOneCorrected_holds`). Revision 3 of the contract is being written now in
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3` (read-only; if its frozen files exist when you finish item 1, align with
them; otherwise state your results on revision-2 types and record in `PLAN.md` which revision-3 fields they will fill).

## Inputs to consume (confirm with `#check`)
`ArbitraryTree.actualRegions`, `region_nested`, `region_layer_cover`, `rootOuter_not_mem_limit`, `quotient_rootOuter_injective`;
`ArbitraryTree.InfiniteCorrected.homeomorph`, `homeomorph_block`, `homeomorph_root_outer`; `CassonDecompositionEnds.Regions.quotient_branch_fiber`,
`branchFiber_eq_connectedComponentIn`, `endHomeomorph`, `quotient_region_basis` (find the promoted module names, as for
`ActualTreeRegions`, under the environment's object directories); `blockSpine` and your spines.

## Deliverables (in order)
1. `PLAN.md`: the exact defining-data fields of row 7 that are TOPOLOGICAL and supplied by the inputs above (the region
   sequence, nesting as set inclusion, layer cover, the quotient/end comparison on the corrected carrier, the root outer
   mark), versus the fields that need strict interior nesting, standard slices or smooth finite-exterior charts (NOT this
   task: list them as open).
2. `CorrectedPresentationTarget.lean` (official compile, sha256 in `TARGET_FREEZE.sha256`) before any proof: the topological
   adapter statement(s) of item 1, on the corrected carrier, in the form the contract's defining data consume.
3. Proofs, one module officially compiled before the next; same witnesses as the existing regions and homeomorphisms.
4. Throwing audit, `REPORT.md`, `HANDOFF.md`. Do not end before the audit passes unless a strike rule applies or you state a
   concrete obstruction (a field false for the actual regions, with the reason).
Final message: status, official exit codes, `HANDOFF.md` path.
