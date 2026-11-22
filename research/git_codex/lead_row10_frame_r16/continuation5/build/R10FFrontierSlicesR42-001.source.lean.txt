import R10FClosedEmbeddingR42

/-! The missing top slice is special. Every branch whose ternary height
is in the retained interval has an explicit open-design representative. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace Poincare4D.R10F.R42

open IdealDesign IdealHandleModel ActualAlphaDesign JointAssociation JointAssociationR4
open BingShrinking.Whitehead (Ambient)

theorem three_base_not_typeIII_interior (z : Handle) (hz : z.val.1 = 3) :
    z ∉ interior typeIII := by
  intro hi
  obtain ⟨ε,he,hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hi
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := lt_min (half_pos he) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self he)
  have hδ1 : δ ≤ 1/2 := min_le_right _ _
  let w : Handle := ⟨(((3 + δ : ℝ) : ℂ),z.val.2),by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith, z.2.2⟩
  have hw : dist w z = δ := by
    change dist ((((3 + δ : ℝ) : ℂ),z.val.2) : ℂ × ℂ) z.val = δ
    rw [Prod.dist_eq, dist_self, hz, dist_eq_norm, Complex.ofReal_add, Complex.ofReal_ofNat,
      add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, max_eq_left hδ.le]
  have hm := (interior_subset (hball (show w ∈ ball z ε by rwa [mem_ball,hw]))).1
  change ‖((3 + δ : ℝ) : ℂ)‖ ≤ 3 at hm
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hm
  linarith

theorem frontierSlice_nonempty_of_height (S : CantorTreeCode) (c : ℕ → Bool)
    (h0 : 0 ≤ cantorHeight c) (h1 : cantorHeight c < 1) :
    (frontierSlice S c).Nonempty := by
  let X : DesignAnnular := ⟨((0 : Real.Angle),cantorHeight c,(3 : ℂ)),
    h0,h1,by norm_num⟩
  let z := designChart X
  have hz : z.val.1 = 3 := rfl
  have hcarrier : z ∈ designCarrier S := by
    rintro (h | h)
    · exact three_base_not_typeIII_interior z hz h
    · obtain ⟨e,h⟩ := mem_iUnion.mp h
      obtain ⟨p,h⟩ := mem_iUnion.mp h
      obtain ⟨_,hp⟩ := mem_iUnion.mp h
      obtain ⟨a,ha,haz⟩ := interior_subset hp
      have hf : ‖z.val.1‖ < 3 := by
        rw [← haz]
        exact (closedHole_subset_coreU e p ha).2
      rw [hz] at hf
      norm_num at hf
  let a : designCarrier S := ⟨z,hcarrier⟩
  exact ⟨designProjection S a,a,⟨X,⟨rfl,by norm_num⟩,rfl⟩,rfl⟩

theorem frontierSlice_bottom_nonempty (S : CantorTreeCode) :
    (frontierSlice S (fun _ => false)).Nonempty := by
  have h : cantorHeight (fun _ => false) = 0 := by simp [cantorHeight]
  exact frontierSlice_nonempty_of_height S _ (by rw [h]) (by rw [h]; norm_num)

end Poincare4D.R10F.R42
