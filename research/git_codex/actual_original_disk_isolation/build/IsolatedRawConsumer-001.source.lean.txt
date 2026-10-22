import IsolatedFitting
import CollarCollisionReadout
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalDiskIsolation
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting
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


/-- Every original source neighborhood produces an actual exterior isolator. -/
theorem exact_exterior_isolation_raw_consumer :
∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set ActualBoundaryTwistStrip.Plane)
    (B : ProtectedGenericDisk W.collar F N),
    ∀ P : Set ℂ, IsOpen P → p0∈P →
    ∃ U : Set X, IsOpen U ∧ B.beta p0∈U ∧ Disjoint U (B.beta '' (complexLens \ P)) := exteriorIsolationTarget_holds

/-- Literal full original telescope: no supplied room, isolator, scale or fitting success. -/
theorem exact_isolated_fitting_expanded_consumer :
∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set ActualBoundaryTwistStrip.Plane)
    (B : ProtectedGenericDisk W.collar F N),
    ∃ room : NativeRoom A E W F N B,
      room.chart ActualNativeTwistRoom.center=B.beta p0 ∧ (IsOpen (sourcePatch room.delta) ∧ p0∈sourcePatch room.delta ∧
  ∀ z∈sourcePatch room.delta,
    planeCoordinates z∈interior B.K ∧
    planeCoordinates z∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
    baselineCoordinate z∈room.chart.source ∧
    B.beta z=room.chart (baselineCoordinate z) ∧
    B.beta z∈room.chart.target ∧
    room.chart.symm (B.beta z)=baselineCoordinate z) ∧
      ∃ U : Set X, IsOpen U ∧ B.beta p0∈U ∧
      Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)) ∧
      ∃ τ : ℝ, 1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      positiveGeometryAt τ ∧ positiveNormalAt τ ∧ positiveCircleAt τ ∧
      ∃ ε : ℝ, ∃ V : Set ActualBoundaryTwistStrip.Plane,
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
        (∀ q∈V, planeCoordinates.symm (oldSource τ ε q)∈sourcePatch room.delta ∧
          sourceReadout (planeCoordinates.symm (oldSource τ ε q))=(ε*q.2,time τ ε q)) ∧
        (∀ sg q, q∈rectangle → ∀ y∈complexLens \ sourcePatch room.delta,
          nativePatch room τ ε sg q≠B.beta y) := isolatedFittingTarget_holds
end Poincare4D.ActualOriginalDiskIsolation
