# Exact original native-zero consumer stitches

Status: bounded source-grounded specification complete. Existing packets supply the geometry and zero dictionaries. Two concrete assembly leaves remain for the Root consumer: make the old internal orientation proof importable through the actual namespace forest, and record the identity of the two fixed metric-source conversions as pointwise equations. Neither requires new geometric assumptions. All four obligations below are design/composition work, not new suppliers certified by this report.

Only this REPORT and SPEC.json were written. No compiler, Git, network, source/cache/parent edits, or model delegation. Prior inherited axis/choice/shell proofs and gate artifacts authored by this reviewer are consumed as existing interfaces, not independently reaccepted. The completed global-role major review is not repeated.

## 1. Internal orientation: real API, concrete loader mismatch

`codex/.../actual_regular_level_orientation/source/RegularLevelOrientationOriginal.lean:23–35` defines the actual bottom homotopy equivalence and proves `original_puncture_simply_connected U R : SimplyConnectedSpace P` from SAME R's retraction, deformation and `R.simply_connected`. It does not assume that a regular level is simply connected.

`RegularLevelOrientationConsumers.lean:40–58` supplies

```lean
exists_actual_full_level_orientation_of_simply_connected
  U R.function R.data.smooth R.data.sublevels α hrI hrB hrT
```

under the internally installed `SimplyConnectedSpace P`. Here `hrI` is `fun y _ => bandInteriorRegular Rband α hα y.val y.property`; `hrB` and `hrT` are the SAME band's actual physical end regularity. The conclusion is `Nonempty (ManifoldOrientation JFour (FullLevel U R.function α) 4)` in the actual canonical full-level atlas. `bandLevelChartedSpace` is that same atlas constructor; only proof arguments differ, so proof irrelevance suffices. No level SC, orientation, tangent lift or successful framing input is needed. `actual_original_orientation_from_realization` is also available for a genuine `RegularAt` package; the direct Consumers API avoids repackaging the three band regularity fields.

The old named object files exist in Root's current environment. That alone does not establish importability. The real import chain is Original → Consumers → Main → Capped; Capped imports original DG ProductOrientation and Interval.Tangent, while Main imports AmbientSplitOrientation, which imports SplitInducedOrientation. The earliest `DifferentialGeometry` namespace directory is

```
actual_original_signed_corner_coordinates/supplier_overlay/DifferentialGeometry
```

It lacks precisely these four checked files:

- `Topology/Manifold/ProductOrientation.olean`
- `Topology/Manifold/Interval/Tangent.olean`
- `Topology/Manifold/SplitInducedOrientation.olean`
- `Topology/Manifold/AmbientSplitOrientation.olean`

Later exact candidate files exist, including the old orientation objects/reference overlay. The earliest forest already contains the checked required SmoothOrientation, Local, Pullback, Compatible and SmoothMapDifferentialCoordinates modules. This is a concrete source/import-path mismatch; no fresh import/compiler test was performed here.

`NativeProductOrientationReuse` is already in Root's inherited environment and is byte-identical to the complete primary ProductOrientation source. It supplies the exact original declarations through its explicit new module name; it is not an alias satisfying an old import of `DifferentialGeometry.Topology.Manifold.ProductOrientation`.

Minimal faithful repair: consume that existing product reuse; reuse whole primary Interval/Tangent and SplitInducedOrientation under distinct local module names; reuse whole AmbientSplitOrientation with only its SplitInducedOrientation import replaced; then reuse whole old Capped, Main, Consumers, Original in that order with only the exact missing/reused import edges replaced. SPEC.json enumerates seven distinct proposed modules and every replacement. Existing old Target and Normal have no ProductOrientation import and can remain the existing providers. Do not import the old Capped/Main/Consumers/Original through another edge. Before introducing exact reused declarations, an author-owned preflight must establish absence of their complete public/private/generated families; already-present product declarations must be consumed once. Preserve full bodies/namespaces, exact source/object/receipt pins and import manifests. Do not mutate an overlay, cache, alias, parent or global tree. The design has not itself been compiled.

## 2. Exact source parameters, never ranges in place of points

`NativeMeetingSignTarget.lean:37–58` defines

```lean
cellSphereDiffeomorph := equalSetDiffeomorph _ cellBoundary3_set_eq_sphere
sliceMap O T a := normalSlice O T a ∘ cellSphereDiffeomorph.symm
```

The actual `CanonicalCellSphere.lean:17–23` defines `cellBoundary3Sphere := Homeomorph.setCongr cellBoundary3_set_eq_sphere` with the SAME equality of subsets of E3. Both preserve the underlying E3 vector. Thus the needed equality is literal at every unchanged source point:

```lean
∀ z : CleanSphereArcs.SphereTwo,
  cellSphereDiffeomorph.symm z = cellBoundary3Sphere.symm z
```

This is a small uncompiled bookkeeping leaf: subtype extensionality plus the underlying-value identities after unfolding the equality transport. Do not merely assume `rfl` succeeds through the opaque equality theorem. If needed, retain the explicit fixed homeomorphism `h := cellSphereDiffeomorph.symm.toHomeomorph.trans cellBoundary3Sphere`; all maps then have explicit precomposition by h, and underlying E3 equality proves h is identity. This uses no arbitrary source choice, reflection or degree sign.

The first design raw in SPEC.json packages that inverse-source identity and, for every actual smooth tube, `sliceMap O T a = nativeTubeSphere O T a`. It has no desired zero or incidence assumptions and is not claimed compiled.

For original3, `OriginalSphereIdentificationTarget.lean:46–50` defines the actual source as `bandAttachingSphere ... (cellBoundary3Sphere.symm z)`. The already proved `OriginalSphereIdentificationConsumer.original_selected_family_sheet_identities` (lines 129–150) identifies it pointwise with the true attaching-tube normal-zero slice, for ANY already selected original belt parameter. Together with `bandAttachingTube_zero_section` and the inverse-source equality, this yields `sliceMap Q₃ d₃ z₃ = originalAttachingFamily D₃ hOld₃ B α hα` as continuous maps, not just equal ranges.

The newly successful `actual_native_three_inverse_source_identity` proves at the identical z:

```lean
(B.maps α hα t ht).symm
  (originalAttachingFamily D₃ hOld₃ B t ht z)
  = originalAttachingFamily D₃ hOld₃ B α hα z
```

Its Core proof uses SAME B's cocycle and inverse law. No source reparametrization or homotopic substitute appears.

For radial2, `RadialReadNormalProductTarget.lean:51–53` defines the actual source conversion `(identity negative vector, cellBoundary3Sphere w.2)`. The supplied `d w = er (radialProductSource w)` and whole physical `er` formula show at true normal zero, after the same inverse-source identity,

```lean
(sliceMap Vr d z₁ z).val =
  radialOutgoingPoint F W₂.A p₂ hk₂ (zeroOpenCore,z)
```

The newly successful `actual_radial_zero_source_identity` then gives exactly

```lean
(F.interior.D p₂.val).χ
  (recombine (F.interior.hk p₂.val) 0
    (Real.sqrt (2*(W₂.A.qI p₂).ε) • positiveDirection F p₂ hk₂ z))
```

This is the actual `small` endpoint formula of the existing shell at SAME z. Equality in the actual full-level subtype follows by subtype extensionality. `metric_original_slice_range` is useful for sets only and is not used to justify any of these pointwise/source-class equations.

## 3. Exact zero dictionary and SAME-B degree transport

Keep SAME W₂/A₂/S₂/a₂/R₂ and the supplied radial witness T₂, L, Vr, d. Put `kₜ := originalAttachingFamily D₃ hOld₃ B t ht`, `kα := originalAttachingFamily D₃ hOld₃ B α hα` and `back := (B.maps α hα t ht).symm` as a continuous map. The last field of `sameBandRadialCollapseProperty` is an equality of homology MAPS for every unchanged working source f and every n. Specialize f=kₜ, n=2, then evaluate on `integralCanonicalSphereClass`. Use the new point identity to replace back ∘ kₜ by kα.

The arbitrary-target homeomorphism for `actual_native_tube_role_read_zero` is exactly

```lean
eY := normalCoreIdentity.onePointCongr
  : OnePoint (NormalBall 1) ≃ₜ OnePoint OpenCore
```

`normalCoreIdentity` preserves the same negative vector; no angular choice. Definitions give

```lean
tubeReadToTarget Vr d eY kα = (radialCollapseRead Vr d).comp kα
```

by continuous-map extensionality. Instantiate role-read-zero on X=`FullLevel U g α`, internally produced `oAlpha`, O=Vr, T=d, r=1, Q=the SAME transported actual native3 open Q₃, S=`bandAttachingTube D₃ hOld₃ B α hα`, s=`handleRadius D₃`, and `eS=e₃:=normalDiskOnePointSphere _ (beltNormalRadius_pos D₃)`. Take a=z₁ true radius-one normal zero and b=z₃ true original3 normal zero. Its output is the zero equivalence for ANY target eY and one genuine role unit chosen before all normal values. The chosen unit is a comparison factor, not a claim that an incidence degree is a unit.

The degree side is `tubeIncidenceDegree Q₃ d₃ e₃ (sliceMap Vr d z₁)`. Consume the existing `actual_small_native_belt_band_shell` at target t=α, SAME B/Rband and its actual hα/hOld₂. Its genuine shell Homotopy K joins the small sphere to the exact old2 normal-zero family. Apply the already existing

```lean
collapseHomotopy Q₃ d₃ e₃ K
euclideanSphereDegree_eq_of_homotopy ...
```

No new continuity proof is needed for the collapse. Then `tube_incidence_parallel Q₃ d₃ e₃ O₂ d₂ z₂ ν`, with O₂/d₂ the SAME old original belt tube transported to α, supplies every ν. Its nativeTubeSphere endpoints rewrite to the actual `originalParallelBeltFamily` using the source equality and the existing definitions. Keep e₃ fixed throughout.

The exact chain is therefore

```
H₂(Rt ∘ kₜ)(canonical)=0
↔ H₂(radialCollapseRead Vr d ∘ back ∘ kₜ)(canonical)=0
↔ H₂(tubeReadToTarget Vr d eY (sliceMap Q₃ d₃ z₃))(canonical)=0
↔ tubeIncidenceDegree Q₃ d₃ e₃ (sliceMap Vr d z₁)=0
↔ tubeIncidenceDegree Q₃ d₃ e₃
     (originalParallelBeltFamily D₂ hOld₂ B α hα ν)=0.
```

No range equality replaces a map; no equality of all normal parameters to zero is assumed. Parallel transport is an actual Homotopy and preserves the degree against the fixed Q₃/d₃/e₃.

## 4. Four bounded obligations and original packet retention

O1: enact the explicit orientation loader reuse plan, then call the existing internal-SC orientation API on SAME α and R.data.sublevels.

O2: prove the fixed inverse-source identity, then the full continuous-map identities for original3, radial2 and original old2 at the unchanged z. This is the only source-conversion bookkeeping leaf identified.

O3: compose the existing genuine shell collapse Homotopy and native parallel Homotopy to prove the actual fixed-target degree equality for every ν.

O4: assemble the zero chain and close Root's current `nativeOriginalReadZeroProperty`. For the full original target, call `actual_original_adjacent_radial_native_read` using SAME OriginalRealization R, R.data, R.data.smooth and refined F. Copy the existing entire stage existential tuple and its native3 working-read packet, then append the new property and actual hOld₂. Do not reselect A₂, R₂, B, source3, class or native3 K/hK/n/LES fields. Root's `OriginalNativeReadZeroTarget-002` is a real successful raw receipt, not a proved consumer supplier.

The result is zero equivalence only. Actual vanishing, coefficient ±1, relative C2, framing, determinant/Whitney/Casson/cancellation, stronger whole-normal/Thom suppliers and the full original theorem are not supplied by this design.

## Evidence and limits

SPEC.json pins only directly used current sources, first object candidates/resolved objects, successful receipts, snapshots/logs, and the precise old orientation/primary donor records. Current successor Core/Main receipts were checked against their actual source and object SHA256 values. No independent recompilation occurred. The source-conversion raw and proposed reuse module names are uncompiled design contracts.

Older records retain missing driver/environment-snapshot/object digest and historical RSS-protection limits individually. CanonicalCellSphere's old successful receipt binds the source but has no historical object digest; its current object hash is a present-file pin only. Later original DG object candidates do not certify their importability through the earlier namespace directory. No library-wide provenance sweep was performed.
