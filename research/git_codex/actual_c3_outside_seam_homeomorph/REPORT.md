# CX-RESUME-C3-OUTSIDE-SEAM-HOMEOMORPH

Status: author compiled, std3/safety PASS. No independent semantic acceptance claimed.

## Exact supplier

Import `SeamHomeomorphMain`. `Poincare4D.ActualC3OutsideSeamHomeomorph.seamSourceChartTarget_holds` has the exact original `Poincare4D.ActualC3OutsideSeamSource.seamSourceChartTarget`, frozen by root6d962e038. The author alias was compiled and committed before proof in41b1ec3e0; literal raw consumer is `seamSourceChart_raw`.

For EVERY original T,w, construct an actual `OpenPartialHomeomorph (ℝ×ℝ) (OriginalExpandedDisk T w)` whose complete source is sourceBox=(-1/64,1/64)×(1/2,1), whose complete target is the requested lower-half annulus inside the SAME original expanded disk, and whose complex value is exactly the original piecewise-radius sourceMap on the entire source.

Immediate reusable suppliers: `seamHomeomorph T w : sourceBox ≃ₜ targetSet T w`; `seamChart`; `seamChart_source`; `seamChart_target`; `seamChart_value`.

## Construction and real dependencies

The forward subtype map uses the original sourceMap. Existing radius bounds place it inside the original disk and exact target; no surrogate disk is selected. The inverse is exactly `(depth m ‖z‖, angle z)`. Root85ec0fdb7's `depth_radius`, `radius_depth`, `sourceMap_norm`, `angle_sourceMap`, `polar_inverse`, `sourceMap_continuous`, `depth_continuous`, `angle_continuousOn` give both inverse laws and continuity. No polar geometry is re-proved. The root target is open by its norm/im inequalities, so Mathlib's open-subtype partial homeomorphisms wrap the explicit subtype homeomorphism.

The source genuinely crosses zero: `seamChart_both_sides` witnesses depth -1/128,0,+1/128 at angle3/4. `seamChart_zero_norm` proves the central point is on the ORIGINAL radius-R time-zero circle.

## Verification

Official Lean4.35.0 final Target001/Core003/Main001/Audit001 exit0, zero warnings. Failed Core001/002 are preserved: only open-subtype coercion/rewrite packaging failed; the explicit subtype homeomorphism and its inverse/continuity compiled in those attempts. The diagnostic SeamSubtypeProbe only prints Mathlib API declarations. Final all-owned gate checks30 declarations (private0/generated4) with only propext/Classical.choice/Quot.sound; zero owned axioms/unsafe/partial/implementedBy. Transitive closure28,643 has no unsafe constant; five inherited core implementedBy constants are separately counted. It verifies actual use of the root polar ingredients and exact source/target/value producers, plus expression equality of the frozen target type. Final receipt-source hashes checked.

Build: `python3 research/git_codex/actual_c3_outside_seam_homeomorph/environment/build.py <Module>`. Existing source-bound supplier objects are reused; no clean whole-project build is claimed.

## Honest scope

This is a two-sided TOPOLOGICAL chart on the original disk across the original time-zero seam. The piecewise depth coordinate is not claimed smooth in the original complex coordinates. The actual native-map seam formula/rank is root/Claude's next consumer. No whole-disk immersion, framing, Whitney/DET, Casson standardness, actual cancellation or original theorem completion follows merely from this source chart.
