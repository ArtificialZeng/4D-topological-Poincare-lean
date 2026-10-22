import BoundaryEdgeCurves
import BoundaryVertexNonzero

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualWholeWhitneyBoundarySection
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

variable {W : OpenWholeCollar O T Q S a b E}
  {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

def edgePoint (side : Bool) (t : ℝ) : WholeWhitneyCollar.Plane :=
  if side then upper t else WholeWhitneyCollar.diam t

def edgeCurveClass (B : ProtectedGenericDisk W.collar F N) (ε : ℝ)
    (side : Bool) (t : unitInterval) : DiskNormalQuotient B.beta (planeCoordinates.symm (edgePoint side t)) :=
  Submodule.Quotient.mk (tangentSpaceCast JFour (edgeCurve E ε side t).proj
    (B.beta (planeCoordinates.symm (edgePoint side t))) (edgeCurve E ε side t).2)

theorem edgeCurveClass_zero (B : ProtectedGenericDisk W.collar F N) (ε : ℝ) (side : Bool) :
    edgeCurveClass B ε side 0 ≠ 0 := by
  unfold edgeCurveClass
  rw [edgeCurve_zero]
  cases side
  · exact beta_zero_vertex_nonzero B
  · change (Submodule.Quotient.mk (tangentSpaceCast JFour _
      (B.beta (planeCoordinates.symm (upper 0))) _) : DiskNormalQuotient B.beta (planeCoordinates.symm (upper 0))) ≠ 0
    have hp : upper (0:ℝ)=WholeWhitneyCollar.diam 0 := by simp [upper,WholeWhitneyCollar.diam]
    rw [hp]
    convert beta_zero_vertex_nonzero B using 1; rfl

theorem edgeCurveClass_one (B : ProtectedGenericDisk W.collar F N) (ε : ℝ) (side : Bool) :
    edgeCurveClass B ε side 1 ≠ 0 := by
  unfold edgeCurveClass
  rw [edgeCurve_one]
  cases side
  · exact beta_one_vertex_nonzero B
  · change (Submodule.Quotient.mk (tangentSpaceCast JFour _
      (B.beta (planeCoordinates.symm (upper 1))) _) : DiskNormalQuotient B.beta (planeCoordinates.symm (upper 1))) ≠ 0
    have hp : upper (1:ℝ)=WholeWhitneyCollar.diam 1 := by simp [upper,WholeWhitneyCollar.diam]
    rw [hp]
    convert beta_one_vertex_nonzero B using 1; rfl

theorem actual_edge_curves_nonzero (B : ProtectedGenericDisk W.collar F N)
    (hcompat : EndpointCompatibility E) :
    ∃ ε : ℝ, (ε=1 ∨ ε= -1) ∧ ∀ (side : Bool) (t : unitInterval), edgeCurveClass B ε side t ≠ 0 := by
  obtain ⟨ε,hε,hL0,hL1⟩ := beta_four_corner_blends B hcompat
  refine ⟨ε,hε,?_⟩
  intro side t
  by_cases hz : t=0
  · subst t; exact edgeCurveClass_zero B ε side
  by_cases ho : t=1
  · subst t; exact edgeCurveClass_one B ε side
  have ht : (t:ℝ) ∈ Ioo (0:ℝ) 1 := by
    constructor
    · exact lt_of_le_of_ne t.property.1 (fun h => hz (Subtype.ext h.symm))
    · exact lt_of_le_of_ne t.property.2 (fun h => ho (Subtype.ext h))
  by_cases h0 : (t:ℝ) ≤ endpointRoom E/2
  · have hc : edgeCurve E ε side t=zeroBlendCurve E ε side t := by
      rw [edgeCurve,ite_eq_left h0]
    unfold edgeCurveClass
    rw [hc]
    have hroom : (t:ℝ) ∈ Ioo 0 (endpointRoom E) := by
      exact ⟨ht.1,by linarith [endpointRoom_pos E]⟩
    have hq : clippedCornerTime E t = ⟨(t:ℝ),ht.1.le,hroom.2.le⟩ := Subtype.ext (min_eq_left h0)
    dsimp only [zeroBlendCurve]
    rw [hq]
    dsimp only
    cases side
    · have hh := hL0 t hroom (cornerCutoff (endpointRoom E) t) (cornerCutoff_mem _ _)
      convert hh using 1; rfl
    · have hh := beta_zero_upper_blend B hroom (cornerCutoff (endpointRoom E) t)
      convert hh using 1; rfl
  · by_cases h1 : 1-endpointRoom E/2 ≤ (t:ℝ)
    · have hc : edgeCurve E ε side t=oneBlendCurve E ε side (reverseTime t) := by
        rw [edgeCurve,ite_eq_right h0,ite_eq_left h1]
      unfold edgeCurveClass
      rw [hc]
      have hroom : (t:ℝ) ∈ Ioo (1-endpointRoom E) 1 := by
        exact ⟨by linarith [endpointRoom_pos E],ht.2⟩
      have hq : clippedCornerTime E (reverseTime t) =
          ⟨1-(t:ℝ),by linarith [ht.2],by linarith [hroom.1]⟩ :=
        Subtype.ext (min_eq_left (by change 1-(t:ℝ) ≤ endpointRoom E/2; linarith))
      dsimp only [oneBlendCurve]
      rw [hq]
      dsimp only
      rw [sub_sub_cancel]
      cases side
      · have hh := hL1 t hroom (cornerCutoff (endpointRoom E) (1-(t:ℝ))) (cornerCutoff_mem _ _)
        convert hh using 1; rfl
      · have hh := beta_one_upper_blend B hroom (cornerCutoff (endpointRoom E) (1-(t:ℝ)))
        convert hh using 1; rfl
    · have hc : edgeCurve E ε side t=⟨edgeBase E side t,middleNative E ε side t⟩ := by
        rw [edgeCurve,ite_eq_right h0,ite_eq_right h1]
      unfold edgeCurveClass
      rw [hc]
      cases side
      · have he0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
        have hh := smul_ne_zero he0 (beta_canonical_lower_ne_zero B ht)
        convert hh using 1 <;> rfl
      · exact beta_upper_normal_ne_zero B ht

theorem edge_curves_match_zero (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (ε : ℝ) :
    edgeCurve E ε false 0 = edgeCurve E ε true 0 := by
  rw [edgeCurve_zero,edgeCurve_zero]
  exact zero_corner_common_value E

theorem edge_curves_match_one (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (ε : ℝ) :
    edgeCurve E ε false 1 = edgeCurve E ε true 1 := by
  rw [edgeCurve_one,edgeCurve_one]
  exact one_corner_common_value E

def frontierNativeCurve (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (ε : ℝ) :
    Frontier → TangentBundle JFour X :=
  pasteFrontierCurves (edgeCurve E ε false) (edgeCurve E ε true)

theorem frontierNativeCurve_continuous (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (ε : ℝ) :
    Continuous (frontierNativeCurve E ε) :=
  pasteFrontierCurves_continuous
    ⟨edgeCurve E ε false,edgeCurve_continuous E ε false⟩
    ⟨edgeCurve E ε true,edgeCurve_continuous E ε true⟩
    (edge_curves_match_zero E ε) (edge_curves_match_one E ε)

theorem frontierNativeCurve_lower (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (t : unitInterval) : frontierNativeCurve E ε (lowerFrontier t) = edgeCurve E ε false t :=
  pasteFrontierCurves_lower _ _ t

theorem frontierNativeCurve_upper (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (ε : ℝ) (t : unitInterval) : frontierNativeCurve E ε (upperFrontier t) = edgeCurve E ε true t :=
  pasteFrontierCurves_upper _ _ (edge_curves_match_zero E ε) (edge_curves_match_one E ε) t

theorem beta_edge_value (B : ProtectedGenericDisk W.collar F N) (side : Bool) (t : unitInterval) :
    B.beta (planeCoordinates.symm (edgePoint side t))=edgeBase E side t := by
  cases side
  · exact (B.left t).trans (E.edges.F.left_arc t).symm
  · exact (B.right t).trans (E.edges.F.right_arc t).symm

theorem frontierNativeCurve_base (B : ProtectedGenericDisk W.collar F N) (ε : ℝ) (p : Frontier) :
    (frontierNativeCurve E ε p).proj = B.beta (frontierBase p) := by
  obtain ⟨t,hp | hp⟩ := CollarFillingInsertion.frontier_lens_edges p.property
  · have he : p=lowerFrontier t := Subtype.ext hp
    rw [he,frontierNativeCurve_lower,edgeCurve_base]
    exact (beta_edge_value B false t).symm
  · have he : p=upperFrontier t := Subtype.ext hp
    rw [he,frontierNativeCurve_upper,edgeCurve_base]
    exact (beta_edge_value B true t).symm

def actualFrontierLift (B : ProtectedGenericDisk W.collar F N) (ε : ℝ) (p : Frontier) :
    TangentSpace JFour (B.beta (frontierBase p)) :=
  tangentSpaceCast JFour (frontierNativeCurve E ε p).proj (B.beta (frontierBase p))
    (frontierNativeCurve E ε p).2

theorem actualFrontierLift_continuous (B : ProtectedGenericDisk W.collar F N) (ε : ℝ) :
    Continuous (fun p : Frontier => (⟨B.beta (frontierBase p),actualFrontierLift B ε p⟩ : TangentBundle JFour X)) := by
  apply native_cast_continuous _ _ (frontierNativeCurve_base B ε)
  exact frontierNativeCurve_continuous E ε

theorem actualFrontierLift_nonzero (B : ProtectedGenericDisk W.collar F N) (ε : ℝ)
    (h : ∀ (side : Bool) (t : unitInterval), edgeCurveClass B ε side t ≠ 0) (p : Frontier) :
    (Submodule.Quotient.mk (actualFrontierLift B ε p) : DiskNormalQuotient B.beta (frontierBase p)) ≠ 0 := by
  obtain ⟨t,hp | hp⟩ := CollarFillingInsertion.frontier_lens_edges p.property
  · have he : p=lowerFrontier t := Subtype.ext hp
    subst p
    unfold actualFrontierLift
    rw [frontierNativeCurve_lower]
    exact h false t
  · have he : p=upperFrontier t := Subtype.ext hp
    subst p
    unfold actualFrontierLift
    rw [frontierNativeCurve_upper]
    exact h true t

/-- The EXACT frozen full target: actual chosen E/W/beta, actual native
lift on the ENTIRE literal frontier, canonical quotient topology, nonzero
including BOTH vertices, and both actual prescribed middle equations. The
only geometric sign input is the explicit EndpointCompatibility E. -/
theorem actualWholeBoundarySectionTarget_holds : actualWholeBoundarySectionTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E W F N B hcompat
  obtain ⟨ε,hε,hne⟩ := actual_edge_curves_nonzero B hcompat
  refine ⟨{
    sign := ε
    sign_unit := hε
    lift := actualFrontierLift B ε
    native_continuous := actualFrontierLift_continuous B ε
    quotient_continuous := native_frontier_quotient_continuous B.beta _ (actualFrontierLift_continuous B ε)
    nonzero := actualFrontierLift_nonzero B ε hne
    lower_middle := ?_
    upper_middle := ?_
  }⟩
  · intro t ht0 ht1
    unfold actualFrontierLift
    rw [frontierNativeCurve_lower,edgeCurve_middle E ε false t ht0 ht1]
    rfl
  · intro t ht0 ht1
    unfold actualFrontierLift
    rw [frontierNativeCurve_upper,edgeCurve_middle E ε true t ht0 ht1]
    rfl

end Poincare4D.ActualWholeWhitneyBoundarySection
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.actual_edge_curves_nonzero
#print axioms Poincare4D.ActualWholeWhitneyBoundarySection.actualWholeBoundarySectionTarget_holds
