import InsertionFinal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalBoundaryTwistInsertion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

theorem actual_global_boundary_twist_insertion_raw_consumer :
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set ActualBoundaryTwistStrip.Plane)
    (B : ProtectedGenericDisk W.collar F N) (U : Set X),
    IsOpen U → A.arcs.leftExtension (1/2)∈U →
    ∃ (room : NativeRoom A E W F N B) (τ ε η : ℝ) (χ : ℝ→ℝ)
      (V D : Set ActualBoundaryTwistStrip.Plane) (β : Bool→ℂ→X),
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      (  0<ε ∧ IsOpen V ∧ rectangle⊆V ∧
  (∃ L : ActualBoundaryTwistStrip.Four ≃ᵃ[ℝ] ActualBoundaryTwistStrip.Four, ∀ x, L x=affine τ ε x) ∧
  (∀ q∈V, affine τ ε (straightBaseline q)∈room.chart.source ∧
    ∀ sg, affine τ ε (patch sg q)∈room.chart.source) ∧
  (∀ q∈rectangle, nativeBaseline room τ ε q∈U ∧ ∀ sg, nativePatch room τ ε sg q∈U) ∧
  (∀ q∈rectangle, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta ∧
    oldSource τ ε q∈interior B.K ∧
    oldSource τ ε q∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
    oldSource τ ε q∈lens ∧ (0<q.2 → oldSource τ ε q∈interior lens))) ∧ (  (∀ sg, ContMDiffOn planeModel JFour ∞ (nativePatch room τ ε sg) V ∧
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
  (∀ q∈rectangle, nativeBaseline room τ ε q=B.beta (planeCoordinates.symm (oldSource τ ε q)))) ∧ (  (∀ q∈V, |time τ ε q-1/2|<room.delta ∧ |ε*q.2|<room.delta) ∧
  EqOn (nativeBaseline room τ ε) (fun q=>B.beta (planeCoordinates.symm (oldSource τ ε q))) V ∧
  ∀ sg, EqOn (nativePatch room τ ε sg) (fun q=>B.beta (planeCoordinates.symm (oldSource τ ε q)))
    (V ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2})) ∧
      (  0<η ∧ χ=negativeCutoff η ∧ ContDiff ℝ ∞ χ ∧
  (∀ v, 0≤χ v ∧ χ v≤1) ∧ (∀ v, -η/2≤v → χ v=1) ∧ (∀ v, v≤-η → χ v=0) ∧
  ContDiff ℝ ∞ (sourceMap τ ε) ∧ ContDiff ℝ ∞ (inverseSource τ ε) ∧
  (∀ q, inverseSource τ ε (sourceMap τ ε q)=q) ∧
  (∀ z, sourceMap τ ε (inverseSource τ ε z)=z) ∧
  IsOpen D ∧ rectangle⊆D ∧ sourceSupport η⊆D ∧ D⊆V ∧
  IsCompact (sourceMap τ ε '' sourceSupport η) ∧
  (∀ sg q, q∈D → affine τ ε (cutPatch χ sg q)∈room.chart.source) ∧
  (∀ q∈D, planeCoordinates (sourceMap τ ε q)∈lens → 0≤q.2) ∧
  ∀ sg,
    ContMDiff IPlane JFour ∞ (β sg) ∧
    EqOn (β sg) (fun z=>room.chart (affine τ ε (cutPatch χ sg (inverseSource τ ε z))))
      (sourceMap τ ε '' D) ∧
    (∀ q∈rectangle, β sg (sourceMap τ ε q)=nativePatch room τ ε sg q) ∧
    (∀ z∈planeCoordinates ⁻¹' frontier lens, β sg z=B.beta z) ∧
    EqOn (β sg) B.beta
      (sourceMap τ ε '' (D ∩ {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2})) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, z∉sourceMap τ ε '' sourceSupport η → β sg z=B.beta z) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, Injective (mfderiv IPlane JFour (β sg) z)) ∧
    (∀ z∈planeCoordinates ⁻¹' lens, JFour.IsInteriorPoint (β sg z)) ∧
    (∀ q∈rectangle,
      mfderiv IPlane JFour (β sg) (sourceMap τ ε q)=
        (tangentSpaceCast JFour (nativePatch room τ ε sg q) (β sg (sourceMap τ ε q)) :
          TangentSpace JFour (nativePatch room τ ε sg q) →L[ℝ]
          TangentSpace JFour (β sg (sourceMap τ ε q))) ∘L
        ((mfderiv sourceModel JFour room.chart (affine τ ε (patch sg q))) ∘L
          ((fderiv ℝ (affine τ ε ∘ patch sg) q) ∘L
            fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q))))) := globalBoundaryTwistInsertionTarget_holds
end Poincare4D.ActualGlobalBoundaryTwistInsertion
