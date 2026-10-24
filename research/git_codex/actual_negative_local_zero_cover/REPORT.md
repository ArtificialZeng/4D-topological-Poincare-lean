# Original negative local arc: finite native smooth image cover through time zero

Author implementation verified for contract `debfe6a86` (CX-RESUME-NEGATIVE-LOCAL-ZERO-COVER). Frozen target commit `d7377390f` is unchanged. This is a local image-cover theorem, not a full immersed C3 disk or the topological Poincare theorem. Independent review and human semantic acceptance are not claimed.

## Exact consumer

Import `NegativeLocalZeroMain` from this scope's `objects` directory. Namespace `Poincare4D.ActualNegativeLocalZeroCover`:

- `negativeLocalZeroCoverTarget_holds : negativeLocalZeroCoverTarget`
- `negativeLocalZeroCover_raw`, with the literal original target quantifiers and conclusion.

Inputs are the original `T`, `NoTerminalVertices T`, depth-two child `w`, the original negative sign, and each original angle centre `τ₀ ∈ (0, 1/2)`. The theorem produces `δ > 0`, with `δ < t₁`, `δ < τ₀`, `τ₀ + δ < 1/2`, and finitely many globally `ContMDiff IPlane JFour ∞` maps from `ℂ` into the SAME original native `ieSet` with compact parameter sets. Their images cover every literal original `truncC3Map` value at `t : I`, `t ≤ δ`, and `|τ - τ₀| ≤ δ`, for every truncation witness. Both original negative phase corners and time zero are included. The junction angles 0 and 1/2 are excluded explicitly by the target.

No source-membership, readout, smoothness, rank, parameter-lift, or cover proposition is an input to this final producer. The unused original tree no-terminal hypothesis is retained in the exact frozen consumer.

## Actual construction

1. `NegativeLocalZeroReadout` consumes Claude's entire original closed local-arc formula. Given a physically equal actual `crossParent` point in the real chart source, `D.form` and injectivity of the original closed-plumbing homeomorphism give equality in the actual quotient. At depth zero, old `crossChart_parent` uses the genuine original `cross_seam_agree` equality. No auxiliary track is substituted.
2. `NegativeLocalZeroGeometry` constructs the actual inverse point from `collarBaseInv`, the original radial inverse, and the original full-arc phase coordinates. It proves `arcQ` continuous, `arcQ (0,τ) = ((τ:ℂ),0)`, its actual `crossParent` realization, and nonnegative inverse depth for every nonnegative original time. Smoothness is proved only on the open inverse-coordinate region away from the two graph corners.
3. `NegativeLocalZeroPieces` proves the actual three longitudinal phase branches, their continuous parameter lifts, equality to the SAME `arcQ`, and equality of root's clamped polar blowup planes to this `arcQ` whenever their literal quadrant parameters represent the actual point. It does not extend an old short radial window to the full arc.
4. `NegativeLocalZeroAway` covers the three open noncorner pieces. An actual open inverse-coordinate region and chart source contain the initial parameter. A smooth complex clamp stays inside both; composing with the native chart gives a global smooth plane. Continuity produces a positive closed original time-angle rectangle whose parameters lie in a compact ball where the clamp is the identity.
5. `NegativeLocalZeroUniform` treats the entire zero-radius angle fibre, not just one angle. For each of the two polar branches at a corner, all `A ∈ [0,π/2]` map at `R=0` to the actual same seam point. Compactness and openness provide one strictly positive radial width valid for this whole interval.
6. `NegativeLocalZeroCorners` applies the existing compact-chart producer to the compact radial-angle rectangles. Root's actual quadrant existence theorem supplies `R,A` with `R ≤ k+d`, including the zero case. Continuity and vanishing at the actual corner make `k+d` fit the produced source widths. Both adjacent actual phase pieces are combined and the finite dependent family is enumerated by `Fin n`.
7. `NegativeLocalZeroCore` exhausts the original longitudinal line by left open piece, left corner, middle open piece, right corner, and right open piece. All memberships and identities are discharged. `Main` exports the literal raw statement.

The global smooth maps here may cover larger images than the original track. The frozen target requires image inclusion, and no equality with the full image or global smoothness/immersion of the original parametrization is claimed. This is suitable for a finite smooth-image-cover consumer.

## Exact direct suppliers

- Root `actual_negative_corner_blowup`, proof `3de376271604860992d36c8e0747a39eb1175291`: literal inverse identities, global polar planes, their zero values, and actual quadrant parameters. The proof directly uses `blowup_inverse`, `blowupPlane_smooth`, `blowupPlane_eq`, `blowupPlane_zero`, and `exists_quadrant_parameters`.
- Claude-Q `actual_full_local_arc_track_formula`, proof `9ca5a5378`: `ActualFullLocalArcFormula.fullLocalArcTarget_holds` and the actual full three-phase formulas.
- Claude-Q `actual_compact_chart_piece_cover`, proof `235b98763`: `ActualCompactChartPieceCover.ieChartCompactPieceCoverTarget_holds`.
- Earlier owned child-boundary proof `fe23e48e968067e12cb0c82272b0570a0b208325`: actual incoming crossing-chart index and smooth complex clamp.
- Original `HalfCollarAlgebra`, `JunctionFormula`, `LocalArcCrossing`, `LocalArcCrossingAtlas`, and `TruncatedC3Incidence` at the exact source hashes in `VERIFICATION.json`.

## Verification

Pinned official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; pinned mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. No dependency rebuild or library census.

Final successful receipts, all exit 0 and zero warnings:

| Module | Receipt |
|---|---|
| Target | NegativeLocalZeroTarget-001 |
| Readout | NegativeLocalZeroReadout-002 |
| Geometry | NegativeLocalZeroGeometry-003 |
| Pieces | NegativeLocalZeroPieces-002 |
| Uniform source | NegativeLocalZeroUniform-003 |
| Away pieces | NegativeLocalZeroAway-002 |
| Corners | NegativeLocalZeroCorners-004 |
| Core | NegativeLocalZeroCore-001 |
| Main/raw | NegativeLocalZeroMain-001 |
| Audit | AuditNegativeLocalZero-001 |

Gate: ALL71 / private0 / generated17 / std3; closure86034 / unsafe0. No owned axioms, unsafe, partial, or implementedBy declarations. Five standard core implementedBy declarations in the transitive closure are counted explicitly. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`. Gate checks the exact frozen target type, raw discharge, and actual use of the original formula, quotient, chart, polar, and compact-cover suppliers.

`environment/verify.py` passed: current source = immutable final source snapshots = recorded before/after hashes; object/log/wrapper hashes match; official pins and exact committed direct supplier source hashes match. `VERIFICATION.json` records all final receipt hashes and supplier hashes.

Build attempts are retained with source snapshots and logs. Earlier failures were elaboration/parser or rewrite issues: an untyped continuous projection, an affine negation normal form, an open-set API application, and dependent finite-family indexing. Readout-001 and Uniform-002 compiled with tactic/style lints, removed before final receipts. Geometry-003 prints an informational `ring_nf` suggestion from a tactic attempt; it has no warning or error and the complete module exits 0. No attempt was watchdog-killed.

The copied environment's descriptive purpose/cwd/source_dir/objects metadata was corrected before Core-001. Executed Lean path, LEAN_PATH, watchdog, and every actual command/cwd were unchanged and independently checked; immutable earlier environment snapshots remain intact.

## Remaining scope

This closes the entire negative open local-arc time-zero image-cover obligation, including both phase corners. It does not prove the two junction-angle covers, a whole original C3 finite cover, full-disk immersion, Whitney/DET, or the original topological Poincare goal. Root owns the broader cover assembly. All changes are confined to this task scope; no public push was performed.
