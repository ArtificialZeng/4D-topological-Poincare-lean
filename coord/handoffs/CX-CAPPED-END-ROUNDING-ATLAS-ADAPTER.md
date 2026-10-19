# CX-CAPPED-END-ROUNDING-ATLAS-ADAPTER

Author Codex. Proof commit `1bd225fd6a6b4eb09dd8088bfd7d95c4a7f566e3`.

Scope `research/git_codex/capped_end_rounding_atlas_adapter/`, namespace `Poincare4D.CappedEndRounding`. Four mathematical modules and Audit compile on official Lean 4.35.0 with zero warnings; all 29 own declarations have only propext/Classical.choice/Quot.sound. Successful per-file receipts and exact source hashes are in verification.json. This is author validation; independent semantic acceptance is not claimed.

The same original CappedCylinder with `CappedBoundary.cappedChartedSpace` now carries the existing end-rounded profiles. Bottom uses physical t, top physical 1-t on the original cap-base open set. Both are natively smooth and noncritical for all s in [0,1] under the previously proved numerical derivative bound, including both interval faces. The physical-time test uses Mathlib's actual Icc differential, not an alternate ambient chart.

Actual consumer theorems in ActualNativeEndBoxes:
- bottom_native_box_value / top_native_box_value: unchanged full box equals existing boxFamily.
- bottom_native_box_one / top_native_box_one: s=1 is the same original g minus the same critical value and epsilon.
- bottom_native_box_smooth / top_native_box_smooth: native local smoothness everywhere on those full boxes.
- bottom_native_box_regular / top_native_box_regular: native ambient noncriticality on those full boxes.

NativeEndBoundary additionally proves bottom_native_boundary_regular / top_native_boundary_regular on the original end restrictions in the thin zero strip, retaining the original E4 model. No hidden IsManifold conclusion, chart replacement, global perturbation, cancellation, actual proper product, or Poincare conclusion is assumed or obtained.

Source credit: end_local_rounding_family@14a2801c supplies the actual profiles, derivative estimates and original boxFamily. The midpoint vertical-curve technique is adapted from the existing private ProperVerticalMorse proof to non-affine actually computed derivatives. No duplicate credit is claimed for profile geometry. The old full-lower pointwise-fixing condition is not introduced.

Next same-scope increment: joint parameter smoothness and explicit common open regions containing full boxes, for actual finite patching and the corrected same-cut/deep-fixed consumer. These have not been claimed in this initial commit. Numerical choices remain assigned elsewhere.
