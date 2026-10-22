import InsertedCollarTarget
import OpenRegularRoom
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualInsertedWholeCollar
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




/-- A genuinely NEW whole collar of the SAME literal replacement.  The old
open ribbon atlas is deliberately not required.  All old endpoint corner germs
must remain actual ambient open germs. No successful new collar is an input. -/
theorem rectangle_time_strict (room : NativeRoom A E W F N B) {U : Set X}
    {τ ε : ℝ} {V : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) {q : ActualBoundaryTwistStrip.Plane} (hq : q∈rectangle) :
    0 < (oldSource τ ε q).1 ∧ (oldSource τ ε q).1 < 1 := by
  obtain ⟨p,hp,he⟩ := (hf.2.2.2.2.2.2 q hq).2.2.2.1
  have ht := hp.2
  have he1 := congrArg Prod.fst he
  change p.2 = (oldSource τ ε q).1 at he1
  rw [←he1]
  constructor <;> linarith [ht.1,ht.2,E.edges.F.width_pos]

theorem original_corners_outside_rectangle (room : NativeRoom A E W F N B) {U : Set X}
    {τ ε : ℝ} {V : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) :
    planeCoordinates.symm ((0:ℝ),(0:ℝ)) ∉ insertedRectangle τ ε ∧
    planeCoordinates.symm ((1:ℝ),(0:ℝ)) ∉ insertedRectangle τ ε := by
  constructor
  · rintro ⟨q,hq,he⟩
    have h := rectangle_time_strict room hf hq
    have he' := congrArg (fun z : ℂ => (planeCoordinates z).1) he
    simp only [sourceMap,ContinuousLinearEquiv.apply_symm_apply] at he'
    linarith [h.1]
  · rintro ⟨q,hq,he⟩
    have h := rectangle_time_strict room hf hq
    have he' := congrArg (fun z : ℂ => (planeCoordinates z).1) he
    simp only [sourceMap,ContinuousLinearEquiv.apply_symm_apply] at he'
    linarith [h.2]

theorem replacement_old_corner_germ (room : NativeRoom A E W F N B) {U : Set X}
    {τ ε η : ℝ} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (hg : originalGermLaws room τ ε V)
    (hη : 0<η) (hDV : D⊆V) (sg : Bool)
    {p : WholeWhitneyCollar.Plane} (hp : p∈frontier lens)
    (hout : planeCoordinates.symm p∉insertedRectangle τ ε) :
    (fun z => replacement room τ ε η D sg (planeCoordinates.symm z)) =ᶠ[𝓝 p] W.collar.map := by
  have hz : planeCoordinates.symm p∈complexLens := by
    change planeCoordinates (planeCoordinates.symm p)∈lens
    rw [planeCoordinates.apply_symm_apply]
    exact CollarFillingInsertion.isClosed_lens.closure_eq ▸ hp.1
  have h := ActualGlobalPostInsertionLedger.replacement_germ_outside_rectangle room hf hg hη hDV sg hz hout
  have hc := h.comp_tendsto (planeCoordinates.symm.continuous.continuousAt.tendsto (x:=p))
  filter_upwards [hc,isOpen_interior.mem_nhds (B.frontier_K hp)] with z hz hk
  exact hz.trans (B.eq_open hk)

theorem original_corner_germs (room : NativeRoom A E W F N B) {U : Set X}
    {τ ε η : ℝ} {V D : Set ActualBoundaryTwistStrip.Plane}
    (hf : fittingData room U τ ε V) (hg : originalGermLaws room τ ε V)
    (hη : 0<η) (hDV : D⊆V) (sg : Bool) :
    (fun z => replacement room τ ε η D sg (planeCoordinates.symm z)) =ᶠ[𝓝 ((0:ℝ),(0:ℝ))] W.collar.map ∧
    (fun z => replacement room τ ε η D sg (planeCoordinates.symm z)) =ᶠ[𝓝 ((1:ℝ),(0:ℝ))] W.collar.map := by
  have h0 : ((0:ℝ),(0:ℝ))∈frontier lens :=
    (CollarFillingInsertion.lens_frontier_iff (lensDiam 0)).mpr (Or.inl rfl)
  have h1 : ((1:ℝ),(0:ℝ))∈frontier lens :=
    (CollarFillingInsertion.lens_frontier_iff (lensDiam 1)).mpr (Or.inl rfl)
  have hout := original_corners_outside_rectangle room hf
  exact ⟨replacement_old_corner_germ room hf hg hη hDV sg h0 hout.1,
    replacement_old_corner_germ room hf hg hη hDV sg h1 hout.2⟩
#print axioms original_corner_germs
end Poincare4D.ActualInsertedWholeCollar
