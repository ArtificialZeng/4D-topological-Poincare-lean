import NativeRoomAssembly
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoomFull
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney SameRichCollarGenericDisk
open ActualNativeTwistRoom ActualLowerWhitneyRepresentative
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

theorem expandedNativeRoomTarget_holds :
    expandedNativeRoomTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) := by
  intro A γL γR E W F N B
  obtain ⟨R⟩ := native_room A γL γR E W F N B
  exact ⟨R.sphere,R.delta,R.chart,R.positive,R.delta_sphere,R.source_box,R.center_source,
    R.center_value,R.target_tube,R.smooth,R.inverse_smooth,R.formula,R.baseline,R.sheet,
    R.sheet_values,R.canonical_lift,R.source_side,R.source_interior⟩

/-- Exact unchanged predecessor terminal is directly exported. -/
theorem exact_original_native_room_consumer :
    ActualNativeTwistRoom.actualNativeTwistRoomTarget (O:=O) (T:=T) (Q:=Q) (S:=S) (a:=a) (b:=b) :=
  actualNativeTwistRoomTarget_holds

/-- Literal expanded original marked room, with no successful-room input. -/
theorem exact_expanded_raw_consumer :
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set Plane)
    (B : ProtectedGenericDisk W.collar F N),
    ∃ (R : SphereRoom γL) (d : ℝ) (Phi : OpenPartialHomeomorph Four X),
      0<d ∧ d≤R.delta ∧ box d⊆Phi.source ∧ ActualNativeTwistRoom.center∈Phi.source ∧
      Phi ActualNativeTwistRoom.center=A.arcs.leftExtension (1/2) ∧ Phi.target⊆O ∧
      ContMDiffOn sourceModel JFour ∞ Phi Phi.source ∧
      ContMDiffOn JFour sourceModel ∞ Phi.symm Phi.target ∧
      (∀ q∈Phi.source, (q 0,q 1)∈R.chart.source ∧ ∃ z : NormalBall r,
        z.val=a.val+q 2 • E.edges.F.P.normal (q 0)+q 3 • normalQuarterTurn (E.edges.F.P.normal (q 0)) ∧
        Phi q=(T (z,R.chart (q 0,q 1))).val) ∧
      (∀ t σ, |t-1/2|<d → |σ|<d →
        lowerRibbonSource (σ,t)∈interior B.K ∧
        lowerRibbonSource (σ,t)∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
        Phi ![t,0,σ,0]=B.beta (planeCoordinates.symm (lowerRibbonSource (σ,t)))) ∧
      (∀ q∈Phi.source, (Phi q∈range (normalSlice O T a) ↔ q 2=0 ∧ q 3=0)) ∧
      (∀ t v, |t-1/2|<d → |v|<d → Phi ![t,v,0,0]=normalSlice O T a (R.chart (t,v))) ∧
      (∀ t, |t-1/2|<d → ∃ h : Phi ![t,0,0,0]=normalSlice O T a (γL t),
        h ▸ mfderiv sourceModel JFour Phi ![t,0,0,0] ![0,1,0,0]=lowerNativeLift O T a γL R.normal t) ∧
      (∀ t σ, |t-1/2|<d → 0≤σ → σ<d → lowerRibbonSource (σ,t)∈lens) ∧
      (∀ t σ, |t-1/2|<d → 0<σ → σ<d → lowerRibbonSource (σ,t)∈interior lens) := expandedNativeRoomTarget_holds
end Poincare4D.ActualNativeTwistRoomFull
