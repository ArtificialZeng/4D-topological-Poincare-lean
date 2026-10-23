# Native open-band gluing

Task CX-ACTUAL-NATIVE-OPEN-BAND-GLUING, integration `470ca73c2`.
Author Codex `/root/relative_three_stage_next`. Status AUTHOR_VERIFIED; independent
semantic acceptance is a separate step. Only this assigned scope is changed.

## Actual proved result

`Poincare4D.ActualNativeOpenBandGluing.actual_native_clean_open_band_map` works for
arbitrary `X` with only `TopologicalSpace X`. It retains the literal original
`movingZero`, `stationaryZero`, `stationaryModel`, and all FourSpace source geometry.
Its frozen/raw exact type is in NativeOpenBandTarget.lean / NativeOpenBandRaw.lean.

Inputs: closed S in X; delta into X; actual moving map M; actual Fm/Fs; global
continuity of Fm; an open O carrying the complete stationary zero section and
continuousOn Fs O; both zero equations; the full moving-plane equation
`forall p, p.2.im = 0 -> Fm p = M p`; stationary membership on O; clean open
diameter; and **eventual equality of the full four-dimensional maps** at both
corners. Equality only on the zero section is not substituted for these germs.

Outputs are actual open U/V containing the moving/stationary zero sections and
one `F : C(U union V, X)` with all three exact equations:
- F(z,0) = delta z wherever the zero point belongs to the actual union;
- F(p) lies in S iff p lies in the original stationaryModel;
- on U and the whole p.2.im = 0 plane, F(p) = M(p).

Moving membership is a proved intermediate result. It is not an input. No linear
or smooth operations are performed on the native target X.

## Genuine proof and minimal helper ports

Source proof: research/whitney_boundary_realization/CleanOpenBandMap.lean:23.
Its `OpenBandGluing.exists_exact_open_band_glue` was inspected: contrary to a
possible generic reading, its maps and output really have codomain FourSpace.
Only that codomain is generalized in `exists_native_exact_open_band_glue`, with
its actual normal-separation/open-neighborhood construction and continuous
piecewise map retained. The normal space is still the original FourSpace source;
no separation axiom on X is added.

`native_band_germs_from_corners` reuses the already proved literal set identity
`movingZero_inter_stationaryZero`, rather than repeating its geometry.
The original stationaryModel and its closedness, compactness of both actual
zero sections, and their intersection theorem are reused unchanged.

The main proof chooses the actual open full-germ equality region W. Closedness
of S makes Fm preimage S-complement open. Away from the two corners, original
diameter avoidance supplies the needed clean moving region. At the corners,
full germ equality transfers stationary membership. The exact open-band glue
then shrinks both actual bands so all remaining overlap is in that equality
region, and builds the continuous native F.

## Remaining genuine inputs and immediate scope boundary

The original native moving and stationary band producers and their actual corner
germs remain to be supplied. The stationary cleaning result `60cf09e52` is a
relevant consumer-side supplier, but this task does not discharge its geometric
input equations. M is an explicit actual map with an explicit full-plane equation,
not a substitute for demonstrating the original source-sheet parametrization.

One precise retained limitation: `hFm : Continuous Fm` is GLOBAL, as in the old
theorem. A genuine native partial chart provides continuity only on its source.
It cannot automatically satisfy this premise; this report makes no global
extension claim. The proof can subsequently be localized to an open movingZero
neighborhood, with ContinuousOn there, before application to a chart-only band.
That local variant is not the frozen target proved in this commit.

Full BoundaryData, framed embedded Whitney disks, ambient isotopy, DET, relative
three-stage reembedding, Casson standardness and the original theorem remain open.

## Evidence and reproduction

Official Lean 4.35.0; all modules Target/Helpers/Core/Raw/Audit pass on attempt 001,
zero diagnostics. Target was compiled and hash-frozen before Helpers/Core existed.
Run `python3 environment/build.py MODULE` from this scope, or the full scoped path
from codex-desk. Existing pinned environment/coordinate objects were reused;
no old dependency bank or foreign mathematical source was rebuilt or modified.

AuditNativeOpenBand-001 checks all 5 owned declarations, transitive axioms limited
to propext/Classical.choice/Quot.sound, no owned axiom/unsafe/partial/implementedBy,
and exact definitional equality of frozen target, main and expanded raw types.
The raw #print axioms also reports exactly the three standard axioms.
See VERIFICATION.json and source-bound receipt/log/snapshot files.
