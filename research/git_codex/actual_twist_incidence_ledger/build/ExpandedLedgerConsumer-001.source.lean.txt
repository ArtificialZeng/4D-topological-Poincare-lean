import RetainedSignedLedger
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwistIncidenceLedger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualTwistIncidenceNextSpec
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


/-- Literal unchanged actual two-sign model statement. -/
theorem exact_model_raw_consumer :
∀ (sg : Bool) (q : ActualBoundaryTwistStrip.Plane),
    ((patch sg q) 1=0 ∧ (patch sg q) 3=0) ↔ patch sg q=straightBaseline q := modelBaselineIntersectionTarget_holds

/-- Literal original source-point classifier in the produced collar. -/
theorem exact_inside_P_raw_consumer :
∀ (room : NativeRoom A E W F N B) (U : Set X) (τ ε : ℝ)
    (V : Set ActualBoundaryTwistStrip.Plane),fittingData room U τ ε V →
    ∀ (sg : Bool) (q : ActualBoundaryTwistStrip.Plane),q∈rectangle →
    ∀ z : ℂ,z∈sourcePatch room.delta →
      (nativePatch room τ ε sg q=B.beta z ↔
        z=planeCoordinates.symm (oldSource τ ε q) ∧ patch sg q=straightBaseline q) := insidePCollisionTarget_holds

/-- Full literal SAME-original/family telescope, without supplied hOther or fitting success. -/
theorem exact_retained_signed_ledger_expanded_consumer :
∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N)
    (f g : C(CleanSphereArcs.SphereTwo,X))
    (mate : ActualIntersection f g ≃ ActualIntersection f g)
    (sign : ActualIntersection f g→ℤ)
    (P : PositiveIndex sign→LiftedSmoothPair JFour f g)
    (D : PositiveIndex sign→C(ClosedDisk,X)),
    SignedFamilyGeometry f g mate sign (fun p=>(P p).smooth.pair) D →
    ∀ p : PositiveIndex sign,
    A.arcs.leftExtension=(P p).smooth.leftExtension →
    A.arcs.rightExtension=(P p).smooth.rightExtension →
    (∀ u,g u=normalSlice Q S b (cellBoundary3Sphere.symm u)) →
    ∃ room : NativeRoom A E W F N B,
      room.chart ActualNativeTwistRoom.center=B.beta ActualOriginalDiskIsolation.p0 ∧
      (IsOpen (sourcePatch room.delta) ∧ p0∈sourcePatch room.delta ∧
  ∀ z∈sourcePatch room.delta,
    planeCoordinates z∈interior B.K ∧
    planeCoordinates z∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
    baselineCoordinate z∈room.chart.source ∧
    B.beta z=room.chart (baselineCoordinate z) ∧
    B.beta z∈room.chart.target ∧
    room.chart.symm (B.beta z)=baselineCoordinate z) ∧
      ∃ U : Set X,IsOpen U ∧ B.beta ActualOriginalDiskIsolation.p0∈U ∧
      Disjoint U (B.beta '' (ActualOriginalDiskIsolation.complexLens \ sourcePatch room.delta)) ∧
      Disjoint U (range (normalSlice Q S b)) ∧
      ∃ τ : ℝ,1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      positiveGeometryAt τ ∧ positiveNormalAt τ ∧ positiveCircleAt τ ∧
      ∃ ε : ℝ,∃ V : Set ActualBoundaryTwistStrip.Plane,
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
      (∀ q∈V,planeCoordinates.symm (oldSource τ ε q)∈sourcePatch room.delta ∧
        sourceReadout (planeCoordinates.symm (oldSource τ ε q))=(ε*q.2,time τ ε q)) ∧
      ∀ (sg : Bool) (q : ActualBoundaryTwistStrip.Plane),q∈rectangle →
        nativePatch room τ ε sg q∉range (normalSlice Q S b) ∧
        ∀ z : ℂ,z∈ActualOriginalDiskIsolation.complexLens →
          (nativePatch room τ ε sg q=B.beta z ↔
            z=planeCoordinates.symm (oldSource τ ε q) ∧ patch sg q=straightBaseline q) := retainedSignedIsolationLedgerTarget_holds
end Poincare4D.ActualTwistIncidenceLedger
