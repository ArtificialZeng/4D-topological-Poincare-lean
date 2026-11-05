# Native normal-product outward orientation source dossier

The genuine product-orientation producer already exists and is selected. The remaining mathematical leaf is the **pointwise native product reading / pulled-back ambient orientation dictionary**. It must retain K, C, the exact outward source chart sign, and the exact ambient native correction. This helper supplies no proof of global role symmetry.

Task `CX-NATIVE-TUBE-PRODUCT-ORIENTATION-SPEC-20261105` at integration `9684a3d877c61ec750f4ccff8449a8820e8c6288`. Only REPORT.md and SPEC.json were written; no Lean/compiler, Git, source/parent/cache/environment edits, network or models. Mathematical ownership stays with `actual_native_tube_role_coefficient`.

## Existing real producers

`DifferentialGeometry.productOrientation I J hm hn oM oN` (ProductOrientation:282) returns a true `ManifoldOrientation (I.prod J) (M × N) (m+n)`. Its characterization:287 orients the actual `productTangentBasis I J b c`, in first-factor/second-factor order. `RegularLevelOrientationCapped:31–37` already uses it then converts/restricts the resulting smooth orientation; receipt `RegularLevelOrientationCapped-001.json` is exit0 with unchanged source and selected recorded-object match. This producer is sufficient for normal2 × sphere2; no supplied compatible product frame is needed.

The actual normal domain and atlas are `SmoothNormalProductDomain:11,15,18,25,26`. Pull the standard Euclidean orientation through the actual open inclusion. The sphere factor must be pulled through the real equal-set `cellSphereDiffeomorph` (NativeMeetingSignTarget:37), not an arbitrary sphere homeomorphism. The fixed fold `productFourEquiv:25` orders normal then sphere.

**Provider limitation:** DG primary sources `SphereOrientation` (:537/:542 canonical outward sphere orientation and characterization) and `SphereOutwardOrientationComparison` (:29 volume-ray equality) exist, but **neither has a provider in the current role environment**. Do not add/import them by assumption. The recommended existing-provider route is `PinnedSphereOutwardOrientation.sphereOutwardOrientation_chart_isLocallyConstant:242`, on the exact volume-ray field used by `SphereOutwardClassTarget.actualSphereOutwardOrientation:20`. Convert its actual trivialization to preferred-chart differential using `SmoothOrientationCompatible:110`; this gives `SmoothOrientation`. Conversion:148 gives a `ManifoldOrientation` with exactly the same field. `SphereOutwardClassCore.actual_sphere_outward_locality:31` is an already-proved specialized witness. No new sphere donor is required.

## Exact remaining leaf and downstream DAG

Construct the two factor orientations, apply `productOrientation` and its actual basis characterization, and convert back to smooth orientation (:153). Prove its native tangent-coordinate sign is `integerSign (normalBallMatrix b).det * outwardChartSign ...`. This first reading is missing work, not a success assumption. `normalBallValueDerivative:32` is the actual normal inclusion with its own chart derivative. Keep K in the formula.

Pull the genuine ambient orientation through actual `wholeTube Q S`. `ParallelSliceDifferentials:20,25,29` provides its real derivative equivalence, smoothness and exact `mfderiv` equality, so no inverse/bijectivity premise is added. Prove the four-factor correction equals the equality-sign of this pullback and the genuine product orientation. Use actual `coordinateTubeDerivativeAt:46`, `tubeAmbientEquiv:69`, matrix C:86 and exact fold:25. Reuse `NativeFrameOrientationAlgebra.native_orientation_comparison:22`; do not reprove the local block swap. `ActualChartDerivatives.chartTangentEquiv_eq_model:31` is a SAME-point identity derived from `mfderiv_extChartAt_self`, not an unrelated-fiber identification.

Then `SmoothOrientationComparison.smoothOrientation_agreement_locallyConstant:21` gives constancy of the **combined comparison**. Restrict along `z ↦ (b,cellSphereDiffeomorph.symm z)` on the actual sphere and use preconnectedness. Mathlib `Analysis/Normed/Module/Connected.lean:234,239` supplies connectedness/preconnectedness of the actual unit sphere in dimension3 if no subtype instance is inferred. This gives the existing `nativeTubeFixedNormalOrientationTarget` directly.

The already-authored finite reduction selects actual a0,b0; `NativeTubeRoleFiniteReduction:94–98` uses true `tube_incidence_parallel` in both directions to reach all normal values. No full-normal orientation constancy is necessary for this consumer. The stronger frozen all-normal target remains separate unless actual ball×sphere preconnectedness is additionally proved.

The following is an executable-style **DESIGN declaration skeleton**, not checked or proved by this readonly helper. Integrate with existing raw namespace/openings/imports, adding the already-selected ProductOrientation and SmoothOrientationComparison imports. Both desired readings are outputs of ONE existential genuine orientation, with no compatible-frame/sign-success premise. No `0<s` is needed merely to orient a possibly empty domain; downstream existing targets retain positivity for choosing points.

```lean
-- DESIGN: not compiled or proved by this readonly helper.
-- Place under the raw target imports and namespace/openings already in use.
open DifferentialGeometry.Topology.Manifold ActualOrientedPlumbingSigns
open ActualNativeOrientationNextSpec TransverseSphereIntersections
abbrev ProductPlane := EuclideanSpace ℝ (Fin 2)

def standardNormalProductOrientation :
    Orientation ℝ (ProductPlane × ProductPlane)
      (Fin (Module.finrank ℝ (ProductPlane × ProductPlane))) := by
  simpa [ProductPlane, NativeFour, Module.finrank_prod] using
    (Orientation.map (Fin (Module.finrank ℝ NativeFour))
      productFourEquiv.symm.toLinearEquiv standardNativeOrientation)

def actualTubePulledOrientation {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {s : ℝ} (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q) :
    SmoothOrientation NormalProductModel (NormalSphereProduct s) :=
  pullbackSmoothOrientation NormalProductModel JFour (wholeTube Q S)
    (wholeTube_smooth Q S)
    (fun w => by
      rw [← wholeTubeDerivativeAt_eq Q S w]
      exact (wholeTubeDerivativeAt Q S w).bijective)
    (ambientSmoothOrientation oX)

-- ONE producer obligation; desired reading/comparison is OUTPUT, not a premise.
def nativeTubeProductOrientationDictionaryDesign : Prop :=
  ∀ s : ℝ, ∃ oP : SmoothOrientation NormalProductModel (NormalSphereProduct s),
    (∀ (b : NormalBall s) (v : CellBoundary 3),
      (if oP.val (b,v) = standardNormalProductOrientation then (1 : ℤ) else -1) =
        integerSign (normalBallMatrix b).det *
          outwardChartSign (sourceSphere v) (sourceSphere v)
            (mem_chart_source ActualSphereChartLocalIndex.E (sourceSphere v))) ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
      (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
      (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
      (b : NormalBall s) (v : CellBoundary 3),
      nativeTubeOutwardCorrection oX Q S b v =
        (if (actualTubePulledOrientation oX Q S).val (b,v) = oP.val (b,v)
          then (1 : ℤ) else -1)
```

## Exact source/provider evidence

Environment `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_native_tube_role_coefficient/environment/environment.json` SHA256 `aecc624b3a73529f8d0dc998e7e2725de671f0a0818730152d1c145d59b05af2`, 1405 ordered paths, unchanged. SPEC.json records exact source paths, first-provider zero-based index, first symlink path and resolved target, receipt paths/digests, exit codes, source matches and stored-object matches. ProductOrientation first resolves from current `actual_canonical_plumbing_realization/reference_overlay` to `actual_regular_level_orientation/objects`; SmoothOrientation modules first resolve from current `actual_original_signed_corner_coordinates/supplier_overlay` to `actual_oriented_plumbing_signs/dependency_objects`. Their read source copies are byte-identical to DG primary sources.

| Module | Exact typed pointers / lines | Source SHA256 |
|---|---|---|
| `NativeTubeOrientationTarget` | 18 correction;31 full target | `a95123a845a6f28d36a7f3ac2706e8e234850dd9a8f86799b2b0d7a840caa96f` |
| `NativeTubeFixedNormalTarget` | 16 sufficient fixed-normal target | `6fd866326acdf4321c4f68b960124841c58cbcd1653b72f191bc693f7ca3f018` |
| `DifferentialGeometry.Topology.Manifold.ProductOrientation` | 18 tangentProdEquiv;23 productTangentBasis;282 productOrientation;287 characterization | `2f7101bd1bb6e00610702090b3b2e6cfae3eec1087b9596a6ea83c10f6762e35` |
| `RegularLevelOrientationCapped` | 27-37 genuine product producer in actual use | `8fb9915466b7b02c5a07d195409255b19ac12cc73324aab7d5f16017a910296f` |
| `PinnedSphereOutwardOrientation` | 49 outward volume-ray;242 chart locality | `39388cc677f630ab8a5d65bcb20510e9e66afa27b668c06ba7aec46077974d4f` |
| `SphereOutwardClassTarget` | 20 actual outward field;25 actual chart sign | `6b437cf1c95d17f813de858add3d090a5b4b922fb0f30b6e3ca96dadeae23d1d` |
| `SphereOutwardClassCore` | 31 specialized actual outward locality | `8a4c4a242099c21c79e37d990b019dd08072789e5aea06d260593a17a6c2bfb3` |
| `NativeMeetingSignTarget` | 25 normal-first fold;37 actual cellSphereDiffeomorph;69 inverse actual tube derivative;83 K;86 C | `39a565f314c3c715f1cf301cf7b23742fe225107e218fc42c9e64cf8ceeeedc4` |
| `NativeFrameOrientationAlgebra` | 22 native_orientation_comparison | `b46387dffbbefcaf06eecf2cdf52490100aad436babd2fe39b11e3fbaf3d2942` |
| `FreePullbackOrientation` | 55 ambientSmoothOrientation;59 actual pullback pattern | `64c39c74f63c658e12a4cde10962b6d8d590e53780a7b80243aea16ec2642e00` |
| `ParallelSliceDifferentials` | 20 wholeTubeDerivativeAt;25 smooth;29 mfderiv equality | `1de4f75cc6617d7ecd0407348be6f5179e0e539df1c69eb950be7b7494b73edf` |
| `ActualChartDerivatives` | 17 actual own-point derivative;31 chartTangentEquiv_eq_model | `10bdeab99768a4ccaf12c94f56645c3d01e1d3de3876c0ee0f445379564ca5da` |
| `NormalReadingDifferentials` | 32 actual normalBallValueDerivative | `5fe52406eb451de672d2393811698c6423b35d377e5fa7ac417a7a7aa95dfc08` |
| `NormalCoordinateChainRule` | 36 actual sphere factor;46 coordinateTubeDerivativeAt | `28cf63dd72c43ab92da2c5fa4d5fcf41c47ed3a86514efcd6ba7d32dcb088fa9` |
| `SmoothNormalProductDomain` | 11 ball;15/18 actual atlas;25/26 model/source | `f3cc4b79d977b426c68331004f64c4cef906b14984ec2db7eb9db43613c236a7` |
| `DifferentialGeometry.Topology.Manifold.SmoothOrientation` | 24 actual structure;44 Euclidean producer | `a76e1c5faafff313753523bff4d99f921eae7c64fb38fba8807daf27640cc5a5` |
| `DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison` | 21 agreement locally constant;41 equality at one point;48 same or opposite | `174ef2361ae72ecdce1d85266f00420575ef8e69463529336b754c6b4c1627da` |
| `DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible` | 110 trivialization=preferred-chart;121 tangentChart=preferred-chart;148 exact conversion;153 reverse | `b2d70c2f07698e456e6a59d93b3b6243d53290c9a0c56d97c6d962e3ba71367a` |
| `DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback` | 155 actual derivative pullback;161 exact value | `8d6674b002a004d40ab7805cb140e185f189ea186839aada837ab219b30d7ba9` |
| `DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition` | 85 actual open-val derivative bijective;101 exact pullback value | `7aba4dcc0dc024d57bf73d775ccf894e06755638c96f2e0548c295b87c196c1a` |

Existing success pointers include ProductOrientation-001, RegularLevelOrientationCapped-001, PinnedSphereOutwardOrientation-002, SphereOutwardClassCore-005, NativeMeetingSignTarget-005, NativeFrameOrientationAlgebra-003 and the SmoothOrientation supplier receipts listed in SPEC.json. Where these record object digests, the selected current object matched. Legacy ParallelSliceDifferentials-005 / ActualChartDerivatives-001 / SmoothNormalProductDomain-002 pin source and exit0 but omit historical object/log digests; they are not promoted to modern binary bindings. Other entries assert source/API and current first provider only. No new library build or independent acceptance gate was run.

Individual preferred-chart sign factors are not asserted globally continuous. This is a comparison of true smooth tangent/relative orientations, not an absolute ambient H4 generator, which can vanish. The pointwise dictionary above remains the mathematical author's next proof leaf. No global unit, role symmetry, Whitney cancellation, basis, or full original theorem is accepted here.
