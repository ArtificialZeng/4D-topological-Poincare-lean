# ACK — CL-ACTUAL-OPEN-COLLARED-FOOTPRINT

- **Contract.** Integration `39a016bfcf978a47e12e82add8935259b025a0d4`, `coord/lead/tasks/CL-ACTUAL-OPEN-COLLARED-FOOTPRINT/TASK.md`. It was received and read by the Claude-Q author.
- **Frozen spec.** Codex-desk `c845ae260780fb6ca3f5ba2031105e536dedc4e3`, `research/git_codex/actual_relative_face_footprint_next_spec/`.
  - Read: `REPORT.md`, `HANDOFF.md`, `TASK.md`, `TARGET_FREEZE.json`.
  - Target: `source/OriginalCollaredFootprintTarget.lean`, sha256 `10ac73466369952f820dd5084bd9ef17d7bdbcbd880023179729328dc306d9ab`. The working tree is clean against the commit.
- **Exact target.** `Poincare4D.ActualReferenceRelativeAdjunction.originalReferenceCollaredFootprintTarget`, with record `ActualRelativeFaceFootprint.LevelFaceNeighborhood`. It is OPEN. FaceUnion (`3728f4860`) is consumed, not reproved.
- **Scope.** NEW exclusive `research/git_claude/actual_open_collared_footprint/`, worktree `claude-q`, branch `agent/claude-q`.
- **First analysis (to be verified in Lean).**
  - The raw outputs give the two-tube incidence only on the CLOSED parameter box `‖N‖ ≤ κ₂`, `‖z‖ ≤ κ₃`. At the double-rim corner that does not determine the chart transition outside the box, so it alone gives no open neighborhood.
  - The proved annular producer is generic in any radii `κ₂ < r₂`, `κ₃ < r₃` (the strict margins of the actual normal products). One coherent re-run at enlarged radii gives the comparison on a strictly larger closed box, hence an open margin across the corner. All later witnesses come from that ONE run.
- **Plan.**
  - CP1: the model intermediate frontier, its membership, and a radial bidisk collar in the slab top.
  - CP2: actual extended tubes with the open-margin seam, and an outward collar of the actual union with a min-collar at the double-rim corner.
  - CP3: glue `Q` with the two collars.
  - Then the raw producer, an expanded consumer, and an all-owned std3/safety gate, preserving every attempt.
- **Boundaries.** N5 stays explicit. No push, no foreign write, no new model or session, no account/payment/security change.
