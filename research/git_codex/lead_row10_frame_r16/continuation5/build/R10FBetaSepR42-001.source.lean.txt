import R10FDesignSupportR42
import R10FComponentsR42

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open IdealHandleModel ActualAlphaDesign
open ThreadingContract (OpenCollar)
open GlobalSelfPlumbing (normalRadius)

section Gap

variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)

theorem bareGap_subset_support (j : B.Unexplored) : B.bareGap j ⊆ B.support :=
  fun _ h => Or.inl (mem_iUnion.mpr ⟨j,h⟩)

theorem bareGap_preconnected (j : B.Unexplored) : IsPreconnected (B.bareGap j) :=
  (isPreconnected_connectedComponentIn).closure

theorem bareGap_q_constant (j : B.Unexplored) {x y : D.Retained}
    (hx : x ∈ B.bareGap j) (hy : y ∈ B.bareGap j) : B.q x = B.q y := by
  let f : B.bareGap j → B.support := fun z => ⟨z.val, bareGap_subset_support B j z.2⟩
  haveI : PreconnectedSpace (B.bareGap j) :=
    isPreconnected_iff_preconnectedSpace.mp (bareGap_preconnected B j)
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hpre : IsPreconnected (range f) := isPreconnected_range hf
  have hxy : f ⟨y,hy⟩ ∈ connectedComponent (f ⟨x,hx⟩) :=
    hpre.subset_connectedComponent (mem_range_self _) (mem_range_self _)
  apply (B.q_eq_iff_of_mem_support (bareGap_subset_support B j hx) (bareGap_subset_support B j hy)).mpr
  exact componentLabel_eq_iff.mpr hxy

theorem bareGap_eq_gapFor_mk (j : B.Unexplored) :
    B.bareGap j = gapForR4 B (ConnectedComponents.mk j) := by
  let j' : B.Unexplored := Quotient.out (ConnectedComponents.mk j)
  change closure (connectedComponentIn B.openDesignᶜ j.val) =
    closure (connectedComponentIn B.openDesignᶜ j'.val)
  have he : ConnectedComponents.mk j' = ConnectedComponents.mk j := Quotient.out_eq _
  have hj : j ∈ connectedComponent j' := componentLabel_eq_iff.mp he
  have hs : connectedComponent j = connectedComponent j' := (connectedComponent_eq hj).symm
  rw [connectedComponentIn_eq_image j.property, connectedComponentIn_eq_image j'.property, hs]

end Gap

/-- An open neighborhood of a collar point contains another point with the
same tangential coordinate. -/
theorem collar_open_has_other {T : LevelTree} {k : ℝ} {U : Set (OpenCollar T k)}
    (hU : IsOpen U) (x : OpenCollar T k) (hx : x ∈ U) :
    ∃ y ∈ U, y ≠ x := by
  let j : ball (0 : ℂ) normalRadius → OpenCollar T k :=
    fun z => ⟨(x.val.1,z),x.2⟩
  have hj : Continuous j := (continuous_const.prodMk continuous_id).subtype_mk _
  let V : Set ℂ := Subtype.val '' (j ⁻¹' U)
  have hV : IsOpen V := (isOpen_ball.isOpenEmbedding_subtypeVal).isOpenMap _ (hU.preimage hj)
  have hmem : x.val.2.val ∈ V := ⟨x.val.2,hx,rfl⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV _ hmem
  have hball' : x.val.2.val + ((ε/2 : ℝ) : ℂ) ∈ ball x.val.2.val ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  obtain ⟨z,hz,he⟩ := hball hball'
  refine ⟨j z,hz,?_⟩
  intro hjz
  have hzv := congrArg (fun u : OpenCollar T k => u.val.2.val) hjz
  change z.val = x.val.2.val at hzv
  rw [hzv] at he
  exact (Complex.ofReal_ne_zero.mpr (half_pos hε).ne') (add_eq_left.mp he.symm)

section Meeting

variable {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
  {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)

theorem beta_collared_read (x : OpenCollar T M.B.cut) :
    M.r (M.B.q (M.B.collar x)) = M.qA (M.designLift x).val := by
  rw [← M.collar_lift x, M.representative, M.f_rep]

theorem beta_collared_injective : Injective (M.B.q ∘ M.B.collar) := by
  have hrel := (actualAlphaRecognition_holds T O.base_infinite O.readout O.readout_valid M.θ M.admissible).2.2
    M.qA M.alpha_exact
  obtain ⟨a,_,ha⟩ := hrel.2.1 (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  intro x y h
  have hr := congrArg M.r h
  change M.r (M.B.q (M.B.collar x)) = M.r (M.B.q (M.B.collar y)) at hr
  rw [beta_collared_read M x, beta_collared_read M y] at hr
  have he := a.injective ((ha _ (M.collar_protected x)).trans
    (hr.trans (ha _ (M.collar_protected y)).symm))
  have hl : M.designLift x = M.designLift y := Subtype.ext he
  apply M.B.collar_embedding.injective
  rw [← M.collar_lift x, ← M.collar_lift y, hl]

theorem collar_avoids_bareGap (u : OpenCollar T M.B.cut) (j : M.B.Unexplored) :
    M.B.collar u ∉ M.B.bareGap j := by
  intro hu
  have hnot : M.B.collar u ∉ interior (M.B.bareGap j) := by
    intro hi
    obtain ⟨v,hv,hvu⟩ := collar_open_has_other
      (isOpen_interior.preimage M.B.collar.continuous) u hi
    exact hvu (beta_collared_injective M (bareGap_q_constant M.B j (interior_subset hv) hu))
  have hf : M.B.collar u ∈ frontier (M.B.bareGap j) := ⟨subset_closure hu,hnot⟩
  rw [bareGap_eq_gapFor_mk] at hf
  exact collar_avoids_gapFrontier M u (ConnectedComponents.mk j) hf

/-- The canonical meeting already supplies separation. The α restriction is
used only for injectivity along the collar itself. -/
theorem sep_of_meeting : betaCollarSeparationTargetR4 M.B := by
  apply disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ (h | h)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact collar_avoids_bareGap M u j hj
  · obtain ⟨n,hn⟩ := mem_iUnion.mp h
    exact collar_avoids_disk M u n hn

end Meeting
end Poincare4D.R10F.R42
