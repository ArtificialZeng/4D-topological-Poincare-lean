# LEAD-CL-THM51-R34 (lead: Claude Opus 5.5, 2026-11-13): design of rows 3 and 4 of Freedman's Theorem 5.1

You are Claude (Fable 5.2), working as a design author under the lead of the Lean 4.35.0 formalization of Freedman's
proof of the 4-dimensional topological Poincaré conjecture (Freedman 1982, J. Differential Geom. 17). Non-interactive run:
nobody answers questions; when blocked, write `HANDOFF.md` and stop. You were given this task because it is the hardest open
design of the project.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34`. Everything else on this machine is read-only. No Git commands that change state, no installs, no
  network, no environment or configuration edits, no sub-agents, no other sessions.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official; receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Caps 240 s / 8 GiB per module: split modules.
  The environment is prepared and tested: `dev/probe/Imp.lean` imports `PlacementSuppliersR3`, `CorrectedPresentationTarget`,
  `FiniteSpinesInstances`, `GeometricDualMeridian`, `ConnectedWhitneyMove`, `ZeroKinkCoreComplement` (run 001 exit 0).
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Every audit you write must walk the constant closure of every delivered root and throw on any
  unknown constant (Lean 4.35's `collectAxioms` silently skips unknown constants; the project found a real case).
- Three strikes: three failed official builds or fifteen failed probes per module, then stop that module and record why.
- The original theorem is INCOMPLETE. This is a DESIGN task: definitions, frozen statements, honest instances, a proof plan.
  Do not claim or attempt the deep existence theorems.

## Where Theorem 5.1 stands
Contract: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3` (`SPEC.md`, `DECOMPOSITION_R3.md`; statements on the CORRECTED
carrier, a finite union of the actual `nodeBlock` images). Independent review: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_placement_r3/REVIEW.md`
(package PASS_WITH_SCOPE; read its section 5 "Rows that can start"). Proved and accepted: the corrected calibration for all signs and
child counts (`PlacementSuppliersR3`), the block mapping cylinder `blockSpine`, the topological finite/all-node spines
(`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_finite_spines`), the corrected topological presentation adapters
(`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_corrected_presentation`). Being done now by other workers: the revision-3 spine wrapper (row 2) and the
corrected finite-prefix comparison (row 1). Rows 3–6 are DESIGN-OPEN; the chain is rows 1–2 → 3 → 4 → 5 → 6 → 7 → 8.

## Your task: rows 3 and 4
- Row 3, complement and distinguished dual (Freedman pp. 387–388, Lemmas 4.1–4.2): the complement `T₃ \ C₁₋₂` of the corrected
  low spine in the actual multistage tower, the small linking circle, its nullhomotopy, the distinguished torus compression / dual.
  Existing: `Reembedding44.ZeroKinkCoreComplement` (`complementCoordinates`, `polarCoordinates`, `winding_meridian`,
  `meridian_homotopic_iff`); `CoreReembedding.GeometricDualMeridian` (`loop_nullhomotopic`, `normalMeridian_nullhomotopic`); and the
  π₁ of a low-spine complement was proved on an earlier carrier: `lowSpineComplementPi1Target_holds` in
  `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_low_spine_complement_pi1` (read its REPORT; it may not be importable here —
  say whether its carrier is the corrected one and what a transfer would need).
- Row 4, internal relative moves 6→7 (pp. 385–392, §4.3–4.4): annuli, clean configurations, duals, relative support, complement and
  negligibility data on the SAME old tower. Existing local supplier: `CoreReembedding.ConnectedWhitneyMove`
  (`exists_actual_whitney_move`, `exists_whole_connected_whitney_move`, `contDiffOn_chart`). It is a supplier, not the internal reembedding.
Source text: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` (OCR; quote page and line).

## Deliverables (in order; stop after 5)
1. `SPEC.md`: rows 3 and 4 sentence by sentence against the source; each datum mapped to an existing Lean object or marked missing;
   the precise interface row 3 must give row 4 and row 4 must give row 5 (mitosis).
2. Frozen definition/statement modules (official compile; sha256 in `TARGET_FREEZE.sha256`): the actual corrected complement and the
   distinguished maps (row 3), the clean-configuration / internal-move data (row 4), and their existence statements as explicit UNPROVED
   targets. No field may be a conclusion in disguise.
3. Honest instances (compiled): the simplest actual tower (zero or one kink) as a term of each new record, or the exact field that blocks
   it. A record without an honest instance will not be accepted by the lead.
4. `PROOF_DAG.md`: lemmas, existing suppliers (names, modules), size classes (S ≤ 300, M ≤ 1500, L), which steps a weaker prover could
   do from a written plan.
5. Throwing audit, `REPORT.md`, `HANDOFF.md` (status, sha256 of every file, three points for an independent reviewer).
Final message: status, official exit codes, `HANDOFF.md` path.
