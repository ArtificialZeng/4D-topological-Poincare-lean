# Actual moving side and two corner germs: bounded next-consumer report

This is a source-level specification report, not a proof of the moving band, corner compatibility, Whitney move, DET, or the original Poincare theorem. The existing unsigned stationary result remains valid with its existing hypotheses. No mathematical source outside this scope was modified.

## Existing same-witness result

Proof `62de1d7aeaeddc820ec0edecdc8ee1b84de29ead` in
`../actual_original_adapted_stationary_assembly/source/OriginalAdaptedStationaryTarget.lean`
constructs the same original `Bnew`, clearing, whole-boundary `Phi`, and stationary source chart `c`. It supplies an actual partial diffeomorphism `D0` whose underlying function is

```lean
Phi ∘ stationaryBoundaryMap
  (Phi.symm ∘ globalHalfDiskMap Bnew.beta)
  (Phi.symm ∘ cleared ∘ c.symm)
```

and a same-function restriction `D` with the exact complete-fiber stationary membership equivalence. This is an actual stationary chart. It does not assert the full four-dimensional corner germ of `CircularStationaryBand`.

## Exact missing corner equality

Write `delta`, `chi`, and `stationary` for the three actual representatives in the SAME `Phi` coordinates. At `axis e`, the derivative of the baseline stationary map in the transverse vector `(0,1)` is

```text
- fourthDirection (delta ∘ UpperArc.radial) stationary e.
```

For the intended `nativeCornerMap delta chi stationary`, that column at either endpoint is

```text
fderiv R chi (e : Complex) I.
```

The other relevant normal column is the stationary sheet column. No current result identifies the displayed transverse columns or supplies equality of the complete nonlinear maps on a neighborhood. Equality of the zero plane, equality on the stationary hyperplane, and equality of the first three columns do not prove the full germ.

Precise existing sources under the project reference directory:

- `research/whitney_boundary_realization/StationaryBoundaryChart.lean`:
  `stationaryBoundaryMap`, `hasFDerivAt_stationaryBoundaryMap`; the source normal is rotated by `swapNormal z = (z.im,-z.re)`.
- `research/whitney_boundary_realization/CircularCornerMap.lean`:
  `nativeCornerMap_whole_stationary` proves equality only for `p.2.re = 0`.
- `research/whitney_boundary_realization/NativeCornerJet.lean`:
  `hasFDerivAt_nativeCornerMap` gives the actual corner derivative.
- `research/whitney_boundary_realization/CircularStationaryBand.lean`:
  `exists_circular_stationary_band` constructs a DIFFERENT, endpoint-patched map `Fs`; its output includes both full germs to `nativeCornerMap`.
- `research/whitney_boundary_realization/InverseCornerBand.lean`:
  `physical_band_corner_germ` consumes the two already-produced full germs. It does not manufacture a germ from axis equality.

Thus shrinking the old `D` or composing it with the actual inverse UpperArc chart does not supply the missing equality. This is an absent interface, not a contradiction in the unsigned stationary theorem.

## Independent obligation A: original right source chart

Frozen specification commit: `2ba05a34e968f23404bb50595d5103a92ecafdc2`.
Declaration:
`Poincare4D.ActualOriginalCornerCompatibilityNext.originalMovingSourceChartTarget`.
Source: `source/OriginalMovingSourceTarget.lean`.
Target002 compiled with official Lean 4.35.0, exit 0, zero warnings. This elaborates a proposition; it is NOT a proof of that proposition.

Inputs: the literal original `A`, `gammaL`, `gammaR`, matched `E`, whole `W`, protected disk `B`, and fixed `Phi`, with its actual frontier-times-zero source and lens-zero formula.

Output: a new right-sheet source chart `cM`, an open real interval neighborhood `J`, and an open complex neighborhood `Uchi`; the exact real inverse clock is `gammaR ((t+1)/2)`, and the actual original right sphere composed with `cM.symm` agrees with the same half-disk on the real edge. Its map on `Uchi` is genuinely smooth, is defined within `cM.target`, and maps into `Phi.target`.

This target does not reselect the existing stationary `c`, replace `Phi`, or assume a moving band or endpoint sign.

Existing producer pieces:

1. `../actual_original_stationary_source_chart/source/OriginalSourceArcGeometry.lean`:
   `ribbon_source_smooth` and `ribbon_source_rank`, instantiated on the ACTUAL right ribbon `E.edges.F.V`.
2. Original `A.arcs.pair.right_injective` and `E.edges.F.right_arc` give the right source arc injectivity, just as the proved left construction does.
3. `StationarySphereArcChart.exists_original_sphere_arc_chart` and `StationarySourceClock.stationaryClock` give the compact original source chart and the real clock.
4. The right version of `OriginalCornerOpenIdentity.beta_left_open` must actually be proved. The literal two-sided corner identities are
   `cornerSourceZero (0,t) = upper t` and
   `cornerSourceOne (0,1-t) = upper t`, with `PrescribedPatchData.second_edge`.
5. `HalfDiskOriginalConsumer.originalCoordinates_real` and the genuine `globalHalfDiskMap_eqOn` convert the lens upper edge to the physical half-disk real diameter.

The implementation is assigned to the separate right-source author, not implemented here. That author is also retaining the full inverse sphere-variation formula, which the minimal target does not require.

## Independent obligation B: actual signed coordinate conversion

`source/OriginalSignedCornerTarget.lean` defines the separate signed intermediate obligation. It keeps fixed `Phi`, the stationary `c`, right `cM`, the disk, and the clearing. Its only sign premise is the already-existing signed consumer's actual condition:

```lean
actualCoorientedArcIndex O T Q S a gammaL 0 +
  actualCoorientedArcIndex O T Q S a gammaL 1 = 0
```

Its output is the actual endpoint-volume product:

```lean
let delta := Phi.symm ∘ globalHalfDiskMap B.beta
let chi := Phi.symm ∘ originalSphereMap Q S b ∘ cM.symm
let stationary := Phi.symm ∘ cleared ∘ c.symm
0 < cornerEndpointVolume delta chi stationary (-1) *
    cornerEndpointVolume delta chi stationary 1
```

where `cornerEndpointVolume` is literally
`volumeCovector (boundaryColumns delta chi e) (fderiv R stationary (e:Complex) I)`.
The target requires only the actual chart sources and original real-axis identities plus the clearing's true original-sheet source germs. It does not assume either desired positive volume, corner compatibility, canonical normal derivatives of the arbitrary source charts, or an ambient orientation equal to +1.

Required proof mechanism:

- Derive actual disk endpoint tangent columns from the SAME original corner patch and real/circle edge clocks.
- Transport both whole sheet derivatives through the SAME `Phi.symm`.
- Prove the orientation factors of each actual source chart are nonzero and have constant sign along its own closed source arc.
- Prove the actual ambient-coordinate comparison factor has constant sign along the connected original arc in `Phi.target` (or a stronger connected-boundary formulation).
- Relate the real determinant signs to the ACTUAL cooriented index pair. Their common change-of-coordinate factors cancel with positive product. Do not set any of them to +1 by convention.
- The opposite endpoint circle tangent rotations then change the negative intersection-determinant product into the positive displayed volume product.

The earlier source-chart construction uses `sphereVariation gamma`, whose virtual normal derivative is `canonicalNativeNormal gamma`, but its public `exists_original_sphere_arc_chart` output discarded the full function equation returned by the compact inverse selector. The 62de public `c` therefore must not be treated as having an exposed canonical normal derivative. Either prove the general chart-factor constancy or explicitly strengthen the SAME construction before relying on that equation.

After the positive product is established, preserve the original stationary `c`: use one common reflection of the NEW right source's imaginary coordinate,
`R_sigma(t+iv) = t+i*sigma*v`, `sigma = 1` or `-1`. This preserves its real clock and changes both moving-normal columns by the same sign. It supplies the two positive corner inequalities without silently replacing the old stationary witness.

## Genuine upstream sign callers and retained gaps

The original `TubeArcData` in `codex-3/.../whole_whitney_collar/source/WholeCollarTarget.lean` has actual two-endpoint transversality and original arc identities. It does not include opposite intersection signs. `RichBoundaryGeometry` and the unsigned 62de conclusion do not discharge that condition.

Existing verified interfaces, not vanishing producers:

- `../actual_endpoint_sign_bridge/source/EndpointSignBridgeConsumer.lean`:
  `compatible_of_actual_opposite_native_indices` consumes the actual zero sum;
  `compatible_of_geometrically_identified_labels` additionally requires the labels to equal both actual geometric readings, rather than assigning that equality.
- `../actual_cooriented_boundary_pair/source/CoorientedBoundaryFinal.lean`:
  `exact_raw_cooriented_boundary_consumer_v2` is the exact equivalence between endpoint compatibility, opposite endpoint determinants, and native index zero sum.
- `codex-2/.../actual_native_endpoint_orientation/source/NativeEndpointOrientationMain.lean`:
  `nativeEndpointOrientationConstancyTarget_holds` proves the actual orientation correction factor is common when an actual ambient orientation is supplied.
- `codex-2/.../actual_native_original_sheet_index/source/NativeSheetIndexCancellation.lean`:
  `original_band_two_endpoint_geometric_sum_zero_iff` identifies zero sums for the actual original belt/attaching spheres and actual native readings. Its docstring correctly says it proves neither sum zero.
- `codex-4/.../smooth_signed_whitney_boundaries/source/SmoothSignedBoundaryTarget.lean`:
  the actual group-ring zero sum produces a matching with sign reversal. The sign is still an input label; the geometric sign identification must come from the actual-index chain.
- `codex-3/.../signed_whitney_fillings/source/NativeSignedWhitneyConsumer.lean`:
  `native_signed_whitney_core` retains the same distinction in the actual full-level component.

Consequently the signed coordinate target is a legitimate downstream obligation of the existing signed caller. It is not an unconditional strengthening of 62de, and does not itself eliminate the upstream geometric pairing/vanishing requirement.

## Independent obligation C: local corner patching (parent-owned)

Parent implements the local-domain version of the genuine circular moving and stationary band construction, using explicit intermediate clean-three-column and positive-volume hypotheses. It must produce both complete nonlinear corner germs while preserving the real moving hyperplane and the imaginary stationary hyperplane. No false global inverse-chart smoothness is needed.

The final actual caller must supply those inputs internally from the original right-source result and the signed coordinate result. Then construct the compact stationary chart of the patched map, rerun the proved complete-fiber cleaning, and use the parent's physical stationary transport followed by `actual_local_native_open_band`.

This leaves three non-overlapping active responsibilities: A constructs the real right representative; B proves its actual signed coordinate input; C constructs the local patched bands. The full original final assembly remains unproved.
