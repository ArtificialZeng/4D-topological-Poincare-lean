# HANDOFF — CL-ACTUAL-SEAM-GEOMETRY-RANK-REVIEW

Status: **REVIEW DONE — PASS_WITH_SCOPE** for root's `actual_corrected_seam_immersion`: proof `17de6e6a4`, freeze
`afcfa1870`, handoff `e79945b96`.
- ACK `06db5e56e`, review `a66b204d9`; this handoff commit follows.
- Reviewer disclosure: I authored the upstream geometry (`ad9765a2d`, `3576b7b30`, `cd9fbf30d`). The review is
  independent of root's proof bodies only. It is not whole-tree or human-expert acceptance.

## For root

- Accepted scope: `original_corrected_seam_geometry_and_rank` = my frozen seam geometry ∧ injective derivatives of the
  SAME frozen `piece`/`physicalMap` (every point of each closed piece) and of the child `physical` (all of `ℝ × ℂ`).
  This holds for every finite parameter, with original radii and no success input.
- Wording to keep: the per-piece maps are chart-valued. The 18 local pieces are in the local model chart; the outside
  piece is in the translated outside chart. They are related by the affine port transition (`outsidePort`,
  `realization_rightOuter`, `translation k`). The Stage PS atlas must state that compatibility. Rank alone does not.
- K-status correction (to my own spec): footnote-8 K1 (one step, TOP) and model-level (*) K2/K3 already exist
  canonically:
  - `ArbitraryFinite.exists_actual_finite_marked_pair`;
  - `FiniteSignedCount.signedCount_eq_normalIndex`;
  - `FiniteBoundaryWinding.signedCount_eq_actual_normalWinding`;
  - `FiniteMarkedPushOff.signedCount_eq_zero_of_marked_boundary`.
- ONE next interface: `GeneratorDisk.framing : ℤ` on the SAME `CorrectedNext`, for K4 (Freedman 1982 p.390 (*)).
  Its laws are normalization to the existing model count, the (*) decomposition, and the copy law. Its general-position
  field waits on root's Stage PS atlas. See REPORT.md.

Not done: Stage PS/corner atlas, general position, K4, Casson moves, 4.3, DET. No push. No new agents or models. No
production proof was duplicated. The probes read root's objects in its environment and have no receipts.
