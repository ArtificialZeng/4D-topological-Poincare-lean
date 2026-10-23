# REPORT — CL-ACTUAL-MULTIPORT-ANNULAR-COVER

Contract: integration `9be6c8075`, `coord/lead/tasks/CL-ACTUAL-MULTIPORT-ANNULAR-COVER/TASK.md`. Author: Claude-Q,
branch `agent/claude-q`, exclusive scope `research/git_claude/actual_multiport_annular_cover/`.
Commits: ACK `3372101fc`, freeze `7e4aed6f4`, proof `f8e988d4f`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualMultiportAnnularNext.annularCoverTarget` (sha `e473837c`) is PROVED:
`Poincare4D.ActualMultiportAnnularProof.annularCoverTarget_holds`. It is
`multiportAnnularCoverTarget ∧ admissibleRadiiTarget`, its axioms are `[propext, Classical.choice, Quot.sound]`, and it
is compiled through the frozen `@exactRaw` (raw sha `c4e34da0`).

The setting: every `n`, original `sign`, and `W R : Fin n → ℝ` with `r_k < R k < W k` and
`hscope k : univ ×ˢ closedBall 0 (W k) ⊆ originalOpenCoordinates sign k`. Everything is on the actual
`B = ActualReembeddingContract.PositiveBoundary sign` with `e_k = widePositiveChart sign k (W k) (hscope k)`.
1. `isOpen_inner`, `isOpen_wideOpen`, `isCompact_annulus` (and closed, by T2), `isClosed_cut`, `isClosed_exterior`.
2. `cut_eq`: `cut = exterior ∪ ⋃ k, annulus k`. Zero-kink signs (`n = 0`) are included; nothing is special-cased.
3. `annulus_inter_exterior`: `annulus k ∩ exterior = rim k`. `annulus_disjoint`: distinct annuli are disjoint. This is
   proved, not assumed.
4. `annulusHomeomorph k : loopCircle × (sphere 1 × I) ≃ₜ annulus k`. EVERY forward value is literally
   `e_k (z, ⟨(r_k + (R k − r_k)·u) • θ, _⟩)` (`annulusHomeomorph_apply`, by `rfl`), and the ball membership is proved
   for every `θ`, `u`. There is no endpoint omission and `r_k` is not shrunk.
5. `admissible_radii`: for every original `sign`, `W k := ` the choice from root's `exists_original_larger_radius` and
   `R k := (r_k + W k)/2` are admissible.

The only inputs are `sign` and admissible scalar radii. All topology, disjointness and the homeomorphism are outputs.

## Route

- `inner_eq`: on the closed `r_k`-disk the original positive tube IS the expanded chart (root's
  `widePositiveChart_restrict`), so `inner k = e_k '' {‖·‖ < r_k}`, which is open.
- The cover and intersections come from injectivity of each open chart (`isOpenEmbedding_widePositiveChart`) within one
  port. Across ports they use root's EXISTING `ActualMultiportCoreNDR.wideCharts_disjoint`, reused as is.
- `annParam` is an explicit polar homeomorphism onto the chart-coordinate annulus. `annulusHomeomorph` is `annParam`,
  then the chart restricted as an embedding (`IsEmbedding.toHomeomorph`), then `Homeomorph.setCongr`.
- Compactness: the annulus is a continuous image of the compact `loopCircle × (sphere 1 × I)`.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| MultiportAnnularTarget | -001 **exit 1 (kept)**; -002 exit 0, 0 warnings | e473837c | 186d7c36 |
| MultiportAnnularRaw | -001 exit 0, 0 warnings | c4e34da0 | efd5e5f3 |
| MultiportAnnular | -001 exit 0, 0 warnings | 6c5d02f6 | 7c910333 |
| GateMultiportAnnular | -001 exit 0, 0 warnings | d9eb52a1 | a388684a |

- Target-001 failed on `loopCircle` being out of scope. The fix was a header-only `open DifferentialGeometry.Topology`;
  the mathematics is unchanged.
- Environment sha `b1300503…`: own objects, then root's COMMITTED 37-entry MC `LEAN_PATH` (git HEAD). Root's working
  copy currently lists one more entry (my retiming objects); that path is not needed here and was deliberately not
  taken from the uncommitted copy.
- Supplier receipts were checked against the live sources and objects (ActualAttachingTubeChart-003,
  ActualAttachingTubeRadius-001, ActualAttachingTubeTarget-002, MultiportNDRGeometry-002, AttachingCoreNDRTarget-002,
  ReembeddingCoreTarget-002). Pins are in `SUPPLIER_PINS.json`.

Gate results:
- **ALL49** (private 0, generated 15): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 42,583 constants.
- **USES**: `wideCharts_disjoint`, `widePositiveChart`, `isOpenEmbedding_widePositiveChart`,
  `widePositiveChart_restrict`, `exists_original_larger_radius`, `originalPositiveTube`, `annulusHomeomorph`,
  `annParam`, `inner_eq`.
- Root's live `OriginalPortRay`/`OriginalPortRayEnds` are NOT imported.
- Collaring-type names: none in the frozen target and none in the closure.

Development: 4 probe runs, 2 failing (see `PROBE_PROVENANCE.md`).

## Not claimed (plainly OPEN)

Rays and their global gluing (root), the full Stage MC, smooth/Kirby structure, Lemmas 4.3–5.1, infinite Casson, DET
and the product. The original theorem is incomplete. There is no completion percentage.
