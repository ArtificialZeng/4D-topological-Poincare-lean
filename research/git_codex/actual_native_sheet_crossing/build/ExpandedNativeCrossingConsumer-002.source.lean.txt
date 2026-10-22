import CrossingAssembly
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeSheetCrossing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open ActualGlobalBoundaryTwistInsertion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualSheetCrossingTransversalitySpec ActualNativeTwistRoomFull ActualPostInsertionSelfpairSpec
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}




/-- Literal unchanged native original-sheet range complement for every supplied SAME replacement. -/
theorem exact_native_sheet_crossing_raw_consumer :
∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ)
    (V D : Set ActualBoundaryTwistStrip.Plane),
    1/4<τ → τ<3/4 → flatTime τ=1/4 → 0<deriv flatTime τ →
    (0<ε ∧ IsOpen V ∧ rectangle⊆V ∧
  (∃ L : ActualBoundaryTwistStrip.Four ≃ᵃ[ℝ] ActualBoundaryTwistStrip.Four, ∀ x, L x=affine τ ε x) ∧
  (∀ q∈V, affine τ ε (straightBaseline q)∈room.chart.source ∧
    ∀ sg, affine τ ε (patch sg q)∈room.chart.source) ∧
  (∀ q∈rectangle, nativeBaseline room τ ε q∈U ∧ ∀ sg, nativePatch room τ ε sg q∈U) ∧
  (∀ q∈rectangle, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta ∧
    oldSource τ ε q∈interior B.K ∧
    oldSource τ ε q∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
    oldSource τ ε q∈lens ∧ (0<q.2 → oldSource τ ε q∈interior lens))) → ((∀ sg, ContMDiffOn planeModel JFour ∞ (nativePatch room τ ε sg) V ∧
    InjOn (nativePatch room τ ε sg) rectangle ∧
    EqOn (nativePatch room τ ε sg) (nativeBaseline room τ ε)
      (V ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2}) ∧
    (∀ u∈Icc (0:ℝ) 1, nativePatch room τ ε sg (u,0)=
      B.beta (planeCoordinates.symm (lowerRibbonSource (0,time τ ε (u,0))))) ∧
    (∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
      (nativePatch room τ ε sg (u,v)∈range (normalSlice O T a) ↔
        v=0 ∨ (u=τ ∧ v=1/2))) ∧
    nativePatch room τ ε sg (τ,1/2)=
      normalSlice O T a (room.sphere.chart (1/2,extraTransverse sg ε)) ∧
    nativePatch room τ ε sg (τ,1/2)∉
      (normalSlice O T a) '' (γL '' {t | |t-1/2|<room.sphere.delta}) ∧
    (∀ q∈V, (affine τ ε (patch sg q) 0,affine τ ε (patch sg q) 1)∈room.sphere.chart.source ∧
      ∃ z : NormalBall r,
        z.val=a.val+(affine τ ε (patch sg q) 2) • E.edges.F.P.normal (affine τ ε (patch sg q) 0)+
          (affine τ ε (patch sg q) 3) • normalQuarterTurn (E.edges.F.P.normal (affine τ ε (patch sg q) 0)) ∧
        nativePatch room τ ε sg q=(T (z,room.sphere.chart
          (affine τ ε (patch sg q) 0,affine τ ε (patch sg q) 1))).val)) ∧
  (∀ q∈rectangle, nativeBaseline room τ ε q=B.beta (planeCoordinates.symm (oldSource τ ε q)))) →
    0<η → IsOpen D → rectangle⊆D →
    (∀ sg : Bool,
    let z := sourceMap τ ε (τ,1/2)
    let p := room.sphere.chart (1/2,extraTransverse sg ε)
    ∃ h : normalSlice O T a p = replacement room τ ε η D sg z,
      IsCompl (mfderiv IPlane JFour (replacement room τ ε η D sg) z).range
        (((ActualImmersionSelfPairs.tangentTransport h).toContinuousLinearMap.comp
          (mfderiv ActualNativeTwistRoom.sphereModel JFour (normalSlice O T a) p)).range)) := nativeSheetCrossingTarget_holds

/-- Literal original-data telescope with no successful room or complement input. -/
theorem exact_original_native_sheet_crossing_expanded_consumer :
∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N)
    (U : Set X), IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (room : NativeRoom A E W F N B) (τ ε η : ℝ)
      (V D : Set ActualBoundaryTwistStrip.Plane),
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      (0<ε ∧ IsOpen V ∧ rectangle⊆V ∧
  (∃ L : ActualBoundaryTwistStrip.Four ≃ᵃ[ℝ] ActualBoundaryTwistStrip.Four, ∀ x, L x=affine τ ε x) ∧
  (∀ q∈V, affine τ ε (straightBaseline q)∈room.chart.source ∧
    ∀ sg, affine τ ε (patch sg q)∈room.chart.source) ∧
  (∀ q∈rectangle, nativeBaseline room τ ε q∈U ∧ ∀ sg, nativePatch room τ ε sg q∈U) ∧
  (∀ q∈rectangle, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta ∧
    oldSource τ ε q∈interior B.K ∧
    oldSource τ ε q∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
    oldSource τ ε q∈lens ∧ (0<q.2 → oldSource τ ε q∈interior lens))) ∧ ((∀ sg, ContMDiffOn planeModel JFour ∞ (nativePatch room τ ε sg) V ∧
    InjOn (nativePatch room τ ε sg) rectangle ∧
    EqOn (nativePatch room τ ε sg) (nativeBaseline room τ ε)
      (V ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2}) ∧
    (∀ u∈Icc (0:ℝ) 1, nativePatch room τ ε sg (u,0)=
      B.beta (planeCoordinates.symm (lowerRibbonSource (0,time τ ε (u,0))))) ∧
    (∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
      (nativePatch room τ ε sg (u,v)∈range (normalSlice O T a) ↔
        v=0 ∨ (u=τ ∧ v=1/2))) ∧
    nativePatch room τ ε sg (τ,1/2)=
      normalSlice O T a (room.sphere.chart (1/2,extraTransverse sg ε)) ∧
    nativePatch room τ ε sg (τ,1/2)∉
      (normalSlice O T a) '' (γL '' {t | |t-1/2|<room.sphere.delta}) ∧
    (∀ q∈V, (affine τ ε (patch sg q) 0,affine τ ε (patch sg q) 1)∈room.sphere.chart.source ∧
      ∃ z : NormalBall r,
        z.val=a.val+(affine τ ε (patch sg q) 2) • E.edges.F.P.normal (affine τ ε (patch sg q) 0)+
          (affine τ ε (patch sg q) 3) • normalQuarterTurn (E.edges.F.P.normal (affine τ ε (patch sg q) 0)) ∧
        nativePatch room τ ε sg q=(T (z,room.sphere.chart
          (affine τ ε (patch sg q) 0,affine τ ε (patch sg q) 1))).val)) ∧
  (∀ q∈rectangle, nativeBaseline room τ ε q=B.beta (planeCoordinates.symm (oldSource τ ε q)))) ∧ ((∀ q∈V, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta) ∧
  EqOn (nativeBaseline room τ ε) (fun q=>B.beta (planeCoordinates.symm (oldSource τ ε q))) V ∧
  ∀ sg, EqOn (nativePatch room τ ε sg) (fun q=>B.beta (planeCoordinates.symm (oldSource τ ε q)))
    (V ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2})) ∧
      (0<η ∧ (negativeCutoff η)=negativeCutoff η ∧ ContDiff ℝ ∞ (negativeCutoff η) ∧
  (∀ v, 0≤(negativeCutoff η) v ∧ (negativeCutoff η) v≤1) ∧ (∀ v, -η/2≤v → (negativeCutoff η) v=1) ∧ (∀ v, v≤-η → (negativeCutoff η) v=0) ∧
  ContDiff ℝ ∞ (sourceMap τ ε) ∧ ContDiff ℝ ∞ (inverseSource τ ε) ∧
  (∀ q, inverseSource τ ε (sourceMap τ ε q)=q) ∧
  (∀ z, sourceMap τ ε (inverseSource τ ε z)=z) ∧
  IsOpen D ∧ rectangle⊆D ∧ sourceSupport η⊆D ∧ D⊆V ∧
  IsCompact (sourceMap τ ε '' sourceSupport η) ∧
  (∀ sg q, q∈D → affine τ ε (cutPatch (negativeCutoff η) sg q)∈room.chart.source) ∧
  (∀ q∈D, planeCoordinates (sourceMap τ ε q)∈lens → 0≤q.2) ∧
  ∀ sg,
    ContMDiff IPlane JFour ∞ (replacement room τ ε η D sg) ∧
    EqOn (replacement room τ ε η D sg) (fun z=>room.chart (affine τ ε (cutPatch (negativeCutoff η) sg (inverseSource τ ε z))))
      (sourceMap τ ε '' D) ∧
    (∀ q∈rectangle, replacement room τ ε η D sg (sourceMap τ ε q)=nativePatch room τ ε sg q) ∧
    (∀ z∈planeCoordinates ⁻¹' frontier lens, replacement room τ ε η D sg z=B.beta z) ∧
    EqOn (replacement room τ ε η D sg) B.beta
      (sourceMap τ ε '' (D ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2})) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, z∉sourceMap τ ε '' sourceSupport η → replacement room τ ε η D sg z=B.beta z) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, Injective (mfderiv IPlane JFour (replacement room τ ε η D sg) z)) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, JFour.IsInteriorPoint (replacement room τ ε η D sg z)) ∧
    (∀ q∈rectangle,
      mfderiv IPlane JFour (replacement room τ ε η D sg) (sourceMap τ ε q)=
        (tangentSpaceCast JFour (nativePatch room τ ε sg q) (replacement room τ ε η D sg (sourceMap τ ε q)) :
          TangentSpace JFour (nativePatch room τ ε sg q) →L[ℝ]
          TangentSpace JFour (replacement room τ ε η D sg (sourceMap τ ε q))) ∘L
        ((mfderiv sourceModel JFour room.chart (affine τ ε (patch sg q))) ∘L
          ((fderiv ℝ (affine τ ε ∘ patch sg) q) ∘L
            fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q))))) ∧
      (∀ sg : Bool,
    let z := sourceMap τ ε (τ,1/2)
    let p := room.sphere.chart (1/2,extraTransverse sg ε)
    ∃ h : normalSlice O T a p = replacement room τ ε η D sg z,
      IsCompl (mfderiv IPlane JFour (replacement room τ ε η D sg) z).range
        (((ActualImmersionSelfPairs.tangentTransport h).toContinuousLinearMap.comp
          (mfderiv ActualNativeTwistRoom.sphereModel JFour (normalSlice O T a) p)).range)) := originalNativeSheetCrossingTarget_holds

/-- Full actual retained global ledger PLUS native crossing, on the SAME returned witnesses. -/
theorem exact_same_ledger_native_crossing_expanded_consumer :
∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N)
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (mate : ActualIntersection f g ≃ ActualIntersection f g)
    (sign : ActualIntersection f g→ℤ)
    (P : PositiveIndex sign→LiftedSmoothPair JFour f g)
    (Dold : PositiveIndex sign→C(ClosedDisk,X)),
    SignedFamilyGeometry f g mate sign (fun p=>(P p).smooth.pair) Dold →
    ∀ p : PositiveIndex sign,
    A.arcs.leftExtension=(P p).smooth.leftExtension →
    A.arcs.rightExtension=(P p).smooth.rightExtension →
    (∀ u,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    ∃ (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ)
      (V D : Set ActualBoundaryTwistStrip.Plane),
      IsOpen U ∧ B.beta ActualOriginalDiskIsolation.p0 ∈ U ∧
      Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)) ∧
      Disjoint U (range (normalSlice Q S b)) ∧
      1/4 < τ ∧ τ < 3/4 ∧ flatTime τ = 1/4 ∧ 0 < deriv flatTime τ ∧
      (0<ε ∧ IsOpen V ∧ rectangle⊆V ∧
  (∃ L : ActualBoundaryTwistStrip.Four ≃ᵃ[ℝ] ActualBoundaryTwistStrip.Four, ∀ x, L x=affine τ ε x) ∧
  (∀ q∈V, affine τ ε (straightBaseline q)∈room.chart.source ∧
    ∀ sg, affine τ ε (patch sg q)∈room.chart.source) ∧
  (∀ q∈rectangle, nativeBaseline room τ ε q∈U ∧ ∀ sg, nativePatch room τ ε sg q∈U) ∧
  (∀ q∈rectangle, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta ∧
    oldSource τ ε q∈interior B.K ∧
    oldSource τ ε q∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
    oldSource τ ε q∈lens ∧ (0<q.2 → oldSource τ ε q∈interior lens))) ∧ ((∀ sg, ContMDiffOn planeModel JFour ∞ (nativePatch room τ ε sg) V ∧
    InjOn (nativePatch room τ ε sg) rectangle ∧
    EqOn (nativePatch room τ ε sg) (nativeBaseline room τ ε)
      (V ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2}) ∧
    (∀ u∈Icc (0:ℝ) 1, nativePatch room τ ε sg (u,0)=
      B.beta (planeCoordinates.symm (lowerRibbonSource (0,time τ ε (u,0))))) ∧
    (∀ u v, 0≤u → u≤1 → 0≤v → v≤2 →
      (nativePatch room τ ε sg (u,v)∈range (normalSlice O T a) ↔
        v=0 ∨ (u=τ ∧ v=1/2))) ∧
    nativePatch room τ ε sg (τ,1/2)=
      normalSlice O T a (room.sphere.chart (1/2,extraTransverse sg ε)) ∧
    nativePatch room τ ε sg (τ,1/2)∉
      (normalSlice O T a) '' (γL '' {t | |t-1/2|<room.sphere.delta}) ∧
    (∀ q∈V, (affine τ ε (patch sg q) 0,affine τ ε (patch sg q) 1)∈room.sphere.chart.source ∧
      ∃ z : NormalBall r,
        z.val=a.val+(affine τ ε (patch sg q) 2) • E.edges.F.P.normal (affine τ ε (patch sg q) 0)+
          (affine τ ε (patch sg q) 3) • normalQuarterTurn (E.edges.F.P.normal (affine τ ε (patch sg q) 0)) ∧
        nativePatch room τ ε sg q=(T (z,room.sphere.chart
          (affine τ ε (patch sg q) 0,affine τ ε (patch sg q) 1))).val)) ∧
  (∀ q∈rectangle, nativeBaseline room τ ε q=B.beta (planeCoordinates.symm (oldSource τ ε q)))) ∧ ((∀ q∈V, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta) ∧
  EqOn (nativeBaseline room τ ε) (fun q=>B.beta (planeCoordinates.symm (oldSource τ ε q))) V ∧
  ∀ sg, EqOn (nativePatch room τ ε sg) (fun q=>B.beta (planeCoordinates.symm (oldSource τ ε q)))
    (V ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2})) ∧
      (0<η ∧ (negativeCutoff η)=negativeCutoff η ∧ ContDiff ℝ ∞ (negativeCutoff η) ∧
  (∀ v, 0≤(negativeCutoff η) v ∧ (negativeCutoff η) v≤1) ∧ (∀ v, -η/2≤v → (negativeCutoff η) v=1) ∧ (∀ v, v≤-η → (negativeCutoff η) v=0) ∧
  ContDiff ℝ ∞ (sourceMap τ ε) ∧ ContDiff ℝ ∞ (inverseSource τ ε) ∧
  (∀ q, inverseSource τ ε (sourceMap τ ε q)=q) ∧
  (∀ z, sourceMap τ ε (inverseSource τ ε z)=z) ∧
  IsOpen D ∧ rectangle⊆D ∧ sourceSupport η⊆D ∧ D⊆V ∧
  IsCompact (sourceMap τ ε '' sourceSupport η) ∧
  (∀ sg q, q∈D → affine τ ε (cutPatch (negativeCutoff η) sg q)∈room.chart.source) ∧
  (∀ q∈D, planeCoordinates (sourceMap τ ε q)∈lens → 0≤q.2) ∧
  ∀ sg,
    ContMDiff IPlane JFour ∞ (replacement room τ ε η D sg) ∧
    EqOn (replacement room τ ε η D sg) (fun z=>room.chart (affine τ ε (cutPatch (negativeCutoff η) sg (inverseSource τ ε z))))
      (sourceMap τ ε '' D) ∧
    (∀ q∈rectangle, replacement room τ ε η D sg (sourceMap τ ε q)=nativePatch room τ ε sg q) ∧
    (∀ z∈planeCoordinates ⁻¹' frontier lens, replacement room τ ε η D sg z=B.beta z) ∧
    EqOn (replacement room τ ε η D sg) B.beta
      (sourceMap τ ε '' (D ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2})) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, z∉sourceMap τ ε '' sourceSupport η → replacement room τ ε η D sg z=B.beta z) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, Injective (mfderiv IPlane JFour (replacement room τ ε η D sg) z)) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, JFour.IsInteriorPoint (replacement room τ ε η D sg z)) ∧
    (∀ q∈rectangle,
      mfderiv IPlane JFour (replacement room τ ε η D sg) (sourceMap τ ε q)=
        (tangentSpaceCast JFour (nativePatch room τ ε sg q) (replacement room τ ε η D sg (sourceMap τ ε q)) :
          TangentSpace JFour (nativePatch room τ ε sg q) →L[ℝ]
          TangentSpace JFour (replacement room τ ε η D sg (sourceMap τ ε q))) ∘L
        ((mfderiv sourceModel JFour room.chart (affine τ ε (patch sg q))) ∘L
          ((fderiv ℝ (affine τ ε ∘ patch sg) q) ∘L
            fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q))))) ∧
      ((∀ p ∈ selfPairs B.beta complexLens,
    p.1 ∉ insertedRectangle τ ε ∧ p.2 ∉ insertedRectangle τ ε) ∧
  ∀ sg : Bool,
    EqOn (replacement room τ ε η D sg) B.beta (complexLens \ insertedRectangle τ ε) ∧
    (∀ q ∈ rectangle, ∀ z ∈ complexLens,
      (replacement room τ ε η D sg (sourceMap τ ε q) = B.beta z ↔
        z = sourceMap τ ε q ∧ patch sg q = straightBaseline q)) ∧
    selfPairs (replacement room τ ε η D sg) complexLens = selfPairs B.beta complexLens ∧
    (∀ p ∈ selfPairs B.beta complexLens,
      replacement room τ ε η D sg =ᶠ[𝓝 p.1] B.beta ∧ replacement room τ ε η D sg =ᶠ[𝓝 p.2] B.beta) ∧
    NativeSelfTransverse (replacement room τ ε η D sg) complexLens ∧
    selfTriples (replacement room τ ε η D sg) complexLens = ∅ ∧
    (selfPairs (replacement room τ ε η D sg) complexLens).Finite ∧
    (∀ z ∈ planeCoordinates ⁻¹' frontier lens, ∀ y ∈ complexLens,
      replacement room τ ε η D sg z = replacement room τ ε η D sg y → z = y) ∧
    (∀ z ∈ complexLens,
      (replacement room τ ε η D sg z ∈ range (normalSlice O T a) ↔
        B.beta z ∈ range (normalSlice O T a) ∨ z = sourceMap τ ε (τ,1/2))) ∧
    B.beta (sourceMap τ ε (τ,1/2)) ∉ range (normalSlice O T a) ∧
    (∀ z ∈ complexLens,
      (replacement room τ ε η D sg z ∈ range (normalSlice Q S b) ↔
        B.beta z ∈ range (normalSlice Q S b)))) ∧ (∀ sg : Bool,
    let z := sourceMap τ ε (τ,1/2)
    let p := room.sphere.chart (1/2,extraTransverse sg ε)
    ∃ h : normalSlice O T a p = replacement room τ ε η D sg z,
      IsCompl (mfderiv IPlane JFour (replacement room τ ε η D sg) z).range
        (((ActualImmersionSelfPairs.tangentTransport h).toContinuousLinearMap.comp
          (mfderiv ActualNativeTwistRoom.sphereModel JFour (normalSlice O T a) p)).range)) := combinedLedgerNativeCrossingTarget_holds
end Poincare4D.ActualNativeSheetCrossing
