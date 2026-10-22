# Same-original plumbing: orientation-sign leaf for the next producer

Status: bounded source audit only. No Lean source was edited or compiled. The targets below are proposed statements, not established declarations. Scope is deliberately **sign agreement for the same G**, not a claim of arbitrary-G finite kinky-handle standardness. Original Freedman/Poincaré remains incomplete.

## Immediate consumer and exact raw target

CLI4's supported same-G normalization is author-compiled at `3db263ebafd80b21cf2cd2a11e0aaca20695f27a` (reported ALL97 by root). Its endpoint is

```lean
T 1 (u,w) = (reflection left w, reflection right u)
```

The existing `Poincare4D.KinkyPlumbing.signedSwap negative`, however, uses **one** Bool and applies the same conjugation to both exchanged factors. The missing leaf is the following statement, under the ordinary surrounding manifold instances already used by `GlobalPlumbingTarget.lean`:

```lean
-- Proposed target; not compiled in this audit.
def actualOrientedPlumbingSignsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) [ContractibleSpace S]
    (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
    ∀ i : P.representatives,
      0 < normalDet (G.jets.left i).change *
          normalDet (G.jets.right i).change
```

Here names are opened from `Poincare4D.ActualGlobalPlumbingCompatibility`, the existing self-pair packet namespace, and `Poincare4D.ActualTriangularPlumbingIsotopy`. Preserve the **same G** and its free thickening, paired centers, native jets and original chart. The explicit `oX` is a genuine geometric input; it must not be omitted, silently manufactured from source contractibility, or replaced by an assumed sign equation.

Required immediate producer corollaries, all for the same `G` and `i`:

1. `0 < normalDet left ↔ 0 < normalDet right`.
2. `reflection left = reflection right` as real continuous linear equivalences of ℂ.
3. With `negative := decide (normalDet left < 0)`, for every `u w : ℂ`,
   `(reflection left w, reflection right u) = KinkyPlumbing.signedSwap negative (u,w)`.
4. Substitute this exact equality into the existing supported endpoint formula. Retain every support, inverse, original-axis and room assertion from CLI4; do not create a replacement normalization.

A smaller proof may first accept `J : PlumbingJetData d S P`, since the evidence used is `G.jets`; the final consumer must instantiate `J := G.jets` explicitly.

## Actual existing equations to consume

Integration-relative files and one-based lines:

- `research/git_codex/actual_global_plumbing_compatibility/source/GlobalPlumbingTarget.lean:20`: `TriangularChange` with `Lambda (u,w)=(u+A w,B w)`.
- Same file:36–57: `FreeImmersion`, especially `open_Omega`, `source_sub`, `smooth`, `zero`, `jets`, `rank`. The derivative is injective on the actual open room `Omega ×ˢ ball 0 rho`; dimensions are both four, so it is bijective there.
- Same file:61–76: `BranchJet.native_full_jet` compares the **full** derivative of `localMap ∘ change.Lambda` at `(0,0)` with the actual free `H` derivative at `(x,0)`, including the native tangent transport.
- Same file:79–85: `PlumbingJetData.left/right` use the two centers of the **same** representative and `H0/H1 (P.normal_form i)`.
- Same file:90–118: `CompatiblePlumbingData.jets`, actual positive rooms, and exact original branch matching. No orientation is currently a field.
- `research/git_codex/actual_global_plumbing_compatibility/source/GlobalPlumbingChartJets.lean:81`: `both_actual_chart_jets P J i`. Its conclusions are literally

```lean
mfderiv JFour ICoord C.chart (d x) ∘L
  mfderiv (IPlane.prod IPlane) JFour J.free.H (x,0)
    = (J.left i).change.Lambda.toContinuousLinearMap

mfderiv JFour ICoord (swappedChart C.chart) (d y) ∘L
  mfderiv (IPlane.prod IPlane) JFour J.free.H (y,0)
    = (J.right i).change.Lambda.toContinuousLinearMap
```

where `C := P.normal_form i`, `x := i.val.val.1`, `y := i.val.val.2`. Reuse this theorem instead of reconstructing the jet argument.

- `research/git_codex/actual_double_point_plumbing/source/DoublePointPlumbingTarget.lean:21,24`: `H0 C := C.chart.symm`, `H1 C z := C.chart.symm (z.2,z.1)`. Thus the coordinate swap is exactly the real 2+2 interchange; its determinant is **+1**.
- `stable435/formal/Poincare4D/PlumbingPushOffLocalSigns.lean`: `Poincare4D.PlumbingPushOffLocalSigns.det_planeSwap` and `det_signedSwap` already establish these model determinants. `KinkyPlumbing.lean:39–56` fixes the standard convention.

## Proof mechanism and pitfalls

Use `F := G.jets.free`, the open source manifold `O := F.Omega ×ˢ ball (0:ℂ) F.rho`, and `H : O → X` induced by `F.H`. Convert `oX` to a `SmoothOrientation` and pull it back through the actual bijective derivative of H. Compare that orientation with the ordinary orientation of ℂ×ℂ, restricted to O.

The agreement predicate is locally constant on O. Pull it back along the continuous zero-section `S → O`, `z ↦ (z,0)`. **Only S is known connected**; there is no assumption that all of `F.Omega` or O is connected. Contractibility of S supplies its connectedness. This yields the same orientation sign for the free derivatives at both original paired centers. At their common image point, the same chart and its swapped chart have equal orientation sign because `det swap = +1`. The two equations above then identify the signs of the two triangular Lambdas. Finally prove/reuse `det Lambda = det B` for the block-triangular formula.

Useful existing DG suppliers (DG root recorded in SOURCE_PINS.json):

- `Topology/Manifold/SmoothOrientationCompatible.lean:153`, `smoothOrientationOfManifoldOrientation`; line148, `exists_manifoldOrientation_eq_of_smoothOrientation` for return transport.
- `Topology/Manifold/SmoothOrientationPullback.lean:155`, `pullbackSmoothOrientation I J f hf hbij o`. It supports **different source and target model vector spaces**, and does not require globally injective f.
- `Topology/Manifold/SmoothOrientationComparison.lean:21`, `smoothOrientation_agreement_locallyConstant`.
- `Topology/Manifold/SmoothOrientationOpen.lean:25`, `restrictSmoothOrientation`.
- `Topology/Manifold/SmoothOrientationComposition.lean:85`, `bijective_mfderiv_open_val`, and line101 `pullbackSmoothOrientation_open_val_apply`.
- `Topology/Manifold/LocalDiffeomorph/Orientation.lean:99`, `IsLocalDiffeomorph.orientation_agreement_isLocallyConstant`, has no injectivity requirement, but its signature shares one model vector space E for both manifolds. The direct ℂ×ℂ → E4 application has a **model mismatch**. Prefer the smooth-orientation pullback route above, or explicitly transport models. Do not use the earlier `localDiffeomorph_orientation_dichotomy`, which additionally assumes injectivity.

Source contractibility alone trivializes a pulled-back bundle. It does not make the two orientations in the same target tangent space agree after two different source points are identified. Some compatible ambient orientation along this geometry is necessary for this argument; a global `oX` is a sufficient clean input, but claiming global orientability is logically necessary in every possible weaker formulation would be too strong.

Algebraically, the unequal-reflection endpoint has determinant −1, whereas every standard `signedSwap` has determinant +1. An orientation-preserving isotopy cannot remove that mismatch. This is an obstruction to the proposed comparison under the stated coordinate constraints, not a newly constructed counterexample to Freedman or a proof that no unmarked homeomorphism could exist.

## Separate actual P → W → regular-level orientation producer

The actual `X` is `FullLevel U g c` with `actualFullLevelSmoothChartedSpace`, **not** the puncture P. Do not give X a simply-connected instance merely because P is contractible. Do not use the desired final product homeomorphism to orient W.

The geometric producer has the following three genuinely separate obligations:

**O-P.** On the same already-smoothed original puncture P, obtain
`Nonempty (DifferentialGeometry.ManifoldOrientation 𝓘(ℝ,Euclidean4) P 4)`.
DG `Topology/Manifold/Orientation.lean:436`, `exists_manifoldOrientation_of_simply_connected`, supplies this from the actual simply-connected puncture instance and `finrank Euclidean4=4`. This theorem is dimension-general but its direct statement is boundaryless.

**O-W.** Produce `SmoothOrientation nativeModel (CappedCylinder (U:Set P))` from the orientation of P, without any product conclusion about W. The actual atlas is the open subset of `P × unitInterval`: `research/parallel_codex/capped_cobordism_boundary/CappedBoundary.lean:20,24,32`, `cappedOpen`, `cappedChartedSpace`, `isManifold_capped`. Use DG `DifferentialGeometry.productOrientation` (`ProductOrientation.lean:282`) plus an orientation of the actual interval, then restrict to `cappedOpen U`. The interval orientation can be pulled back from ℝ: DG `DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc` (`Interval/Tangent.lean:14`) is the actual derivative of `Subtype.val : Icc a b → ℝ` as a continuous linear equivalence, with `contMDiff_subtypeVal_Icc`. Existing smooth-orientation pullback/conversion/restriction APIs handle the differing models. This is a precise small producer obligation; no completed project-specific `cappedOrientation` declaration was located in the inspected source scope.

**O-X.** On the **same** full-level atlas, construct
`SmoothOrientation (𝓡∂ 4) (FullLevel U g c)` from O-W and the original three-stratum regularity assumptions `hg/hrI/hrB/hrT` used by its existing atlas. Existing project suppliers:

- `actual_regular_middle_level_smooth/ActualFullLevelSmoothStructure.lean:62,67,73`: actual atlas, manifold instance, smooth actual inclusion into W.
- `actual_regular_level_tangent/ActualLevelTangent.lean:30`: `actualFullLevel_inclusion_derivative_injective`; line76 `actualFullLevel_native_derivative_ne_zero`.
- `actual_regular_level_tangent/ActualLevelTangentIdentification.lean:29`: `actualFullLevel_inclusion_range_eq_ker`, including physical-boundary points.

DG `Topology/Manifold/AmbientSplitOrientation.lean:217`, `ambientSplitSmoothOrientation`, consumes the actual inclusion `f`, its C¹ proof, a continuous normal field `ν x : ℝ →L[ℝ] TangentSpace nativeModel (f x)`, bijectivity of `(a,v) ↦ ν x a + df_x v`, and the ambient `SmoothOrientation`. This supports boundary models. Produce ν from a continuous right inverse of the actual nonzero dg; use the range=kernel theorem for the splitting. A native transverse field already associated with the chosen regular band may be reused only if its same-level equation `dg(ν 1) ≠ 0` is actually available. Arbitrary pointwise choice of ν is insufficient: its tangent-bundle continuity must be proved. This producer, including continuous ν, is separately open in the inspected scope.

The immediate signs theorem may therefore be dispatched with explicit `oX`; O-P/O-W/O-X must remain listed separately until the actual consumer supplies it. This audit does not certify the entire original smoothing chain; it only identifies the orientation leaf under the already-established smooth P used by the actual W construction.

## Remaining finite-pair boundary (not part of the immediate sign task)

`FiniteKinkPorts` fixes centers `4*k ± 1`, port radius `1/4`, normal radius `1/8`, and outer radius `4*(n+1)`. `FiniteKinkPlumbing.outerMark` is the entire marked `S¹ × D²`, with the normal parameter retained pointwise. The actual original source from `PlumbingPastingOriginalConsumer.lean:26,47` is `planeCoordinates ⁻¹' lens`; its existing `e : Lens ≃ₜ ClosedDisk` is a **homeomorphism**, not a supplied smooth disk diffeomorphism.

An exact reusable **single parametrized disk** relocation API is DG `Topology/Manifold/ManifoldIsotopyExtension.lean:55`, `exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius`: it outputs a jointly smooth isotopy and inverse, endpoint `J 1 (φ₀ x)=φ₁ x` on the whole input closed ball, and compact support inside V, given both disk images in open V, the segment of centers in V, and equal determinant signs. Taking `V ⊆ interior S` fixes the whole original boundary pointwise. It is Euclidean dimension-general (transport ℂ ↔ Euc2 explicitly). It does **not** by itself supply a simultaneous finite disk relocation avoiding all other prescribed disks.

`PlanarJordan/FiniteDiskReplacement.lean:89`, `exists_diffeomorph_eqOn_compl_finite_disjoint_disks`, smooths an **already supplied homeomorphism** and preserves its disk images; it does not construct the relocation. `Homeomorph/JordanDiskMove.lean:91`, `exists_image_closed_region_eqOn_compl`, is setwise topological disk motion, not prescribed smooth parameter matching. No exact ready finite **pointwise parametrized** disk relocation theorem was established by this bounded audit. Retained boundary parameter transport, finite relocation, normal-radius matching, supported local-to-global chart conjugacy and quotient pair assembly remain separate obligations after signs; none follows merely from successful local matrix normalization.
