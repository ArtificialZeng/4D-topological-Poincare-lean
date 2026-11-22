import R10FBetaSepR42
import IdealStepThree

/-! Protection holds on the whole protected design, including limit points
of the selected open collar. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open IdealDesign IdealHandleModel ActualAlphaDesign

theorem protected_design_has_other {S : CantorTreeCode} {U : Set (designCarrier S)}
    (hU : IsOpen U) (x : designCarrier S) (hx : x ∈ U) (hp : x.val ∈ protectedCollar) :
    ∃ y ∈ U, y.val ∈ protectedCollar ∧ y ≠ x := by
  let f : ball (0 : ℂ) 4 → Handle := fun w =>
    ⟨(x.val.val.1,w.val),x.val.2.1,mem_ball_zero_iff.mp w.2⟩
  have hf : Continuous f := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hfp (w : ball (0 : ℂ) 4) : f w ∈ protectedCollar := hp
  let j : ball (0 : ℂ) 4 → designCarrier S :=
    fun w => ⟨f w,protected_mem_carrier S (hfp w)⟩
  have hj : Continuous j := hf.subtype_mk _
  let w : ball (0 : ℂ) 4 := ⟨x.val.val.2,mem_ball_zero_iff.mpr x.val.2.2⟩
  have hw : j w = x := rfl
  let V : Set ℂ := Subtype.val '' (j ⁻¹' U)
  have hV : IsOpen V := isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
    (hU.preimage hj)
  have hwU : w ∈ j ⁻¹' U := by
    change j w ∈ U
    rw [hw]
    exact hx
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV w.val ⟨w,hwU,rfl⟩
  have hpt : w.val + ((ε/2 : ℝ) : ℂ) ∈ ball w.val ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    linarith
  obtain ⟨z,hz,hzw⟩ := hball hpt
  refine ⟨j z,hz,hfp z,?_⟩
  intro he
  have hzv : z.val = w.val := congrArg (fun a : designCarrier S => a.val.val.2) he
  rw [hzv] at hzw
  exact (Complex.ofReal_ne_zero.mpr (half_pos hε).ne') (add_eq_left.mp hzw.symm)

section Meeting

variable {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
  {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)

def meetDesign (x : designCarrier O.readout) : D.Retained :=
  M.g (designProjection O.readout x)

theorem meetDesign_continuous : Continuous (meetDesign M) :=
  M.g.continuous.comp continuous_quot_mk

theorem meetDesign_read (x : designCarrier O.readout) :
    M.r (M.B.q (meetDesign M x)) = M.qA x.val :=
  (M.representative _).trans (M.f_rep x)

theorem meetDesign_avoids_core {x : designCarrier O.readout} (hx : x.val ∈ protectedCollar)
    (U : Set Handle) (hU : U ⊆ innerCore) :
    meetDesign M x ∉ M.g '' designSubset O.readout U := by
  rintro ⟨_,⟨a,ha,rfl⟩,he⟩
  have hs := protected_design_singleton hx (M.g_embedding.injective he.symm)
  exact protected_not_inner hx (hs.symm ▸ hU ha)

theorem protected_design_avoids_support {x : designCarrier O.readout}
    (hx : x.val ∈ protectedCollar) : meetDesign M x ∉ M.B.support := by
  rintro (h | h)
  · obtain ⟨j,hj⟩ := mem_iUnion.mp h
    have hfar : meetDesign M x ∉ interior (M.B.bareGap j) := by
      intro hi
      obtain ⟨y,hy,hyp,hyx⟩ := protected_design_has_other
        (isOpen_interior.preimage (meetDesign_continuous M)) x hi hx
      have hq := bareGap_q_constant M.B j (interior_subset hy) hj
      have hqA := congrArg M.r hq
      rw [meetDesign_read M y, meetDesign_read M x] at hqA
      have hrel := (actualAlphaRecognition_holds T O.base_infinite O.readout O.readout_valid
        M.θ M.admissible).2.2 M.qA M.alpha_exact
      obtain ⟨a,_,ha⟩ := hrel.2.1 (fun _ => 1) continuous_const (fun _ => zero_lt_one)
      exact hyx (Subtype.ext (a.injective ((ha _ hyp).trans (hqA.trans (ha _ hx).symm))))
    have hf : meetDesign M x ∈ frontier (M.B.bareGap j) := ⟨subset_closure hj,hfar⟩
    rw [bareGap_eq_gapFor_mk] at hf
    obtain ⟨i,hi⟩ := M.gapIndex.surjective (ConnectedComponents.mk j)
    rw [← hi, ← M.gap_frontier] at hf
    exact meetDesign_avoids_core M hx _ (modelHole_frontier_in_core O.readout i) hf
  · obtain ⟨n,z,hz⟩ := mem_iUnion.mp h
    have hr : M.diskParam n z ∈ designSubset O.readout (modelDisk M.θ (M.diskIndex n)) := by
      rw [← M.diskParam_range]
      exact mem_range_self z
    exact meetDesign_avoids_core M hx _ (modelDisk_in_core M.admissible (M.diskIndex n))
      ⟨_,hr,(M.disk_transport n z).trans hz⟩

end Meeting
end Poincare4D.R10F.R42
