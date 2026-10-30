import PlanarWholeDiskMotion

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFinitePlanarClosedDiskMotion
open Set Function Metric Topology

/-- The exact frozen whole-foot theorem, including its reversing exterior mark. -/
theorem finitePlanarClosedDiskTarget_holds :
    Poincare4D.ActualOriginalFiniteSourceFootNormalization.finitePlanarClosedDiskTarget := by
  intro ι _ c t R Q a b hR hQ ha hb hc ht hcd htd
  let sc : ℝ := Q/R
  have hsc : 0<sc := div_pos hQ hR
  have hscR : sc*R=Q := div_mul_cancel₀ Q hR.ne'
  let E : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph.trans (Homeomorph.smulOfNeZero sc hsc.ne')
  have hE : ∀ z, E z=sc • star z := fun _ => rfl
  have hdist : ∀ x y, dist (E x) (E y)=sc*dist x y := by
    intro x y
    rw [hE,hE,dist_eq_norm,← smul_sub,← star_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos hsc,norm_star,dist_eq_norm]
  have hnorm : ∀ z, ‖E z‖=sc*‖z‖ := by
    intro z
    rw [hE,norm_smul,Real.norm_eq_abs,abs_of_pos hsc,norm_star]
  let C : ι → ℂ := fun i => E (c i)
  have hpre : ∀ i x, x∈closedBall (C i) (sc*a) → E.symm x∈closedBall (c i) a := by
    intro i x hx
    rw [mem_closedBall] at hx ⊢
    have he := hdist (E.symm x) (c i)
    rw [E.apply_symm_apply] at he
    change dist x (C i)=sc*dist (E.symm x) (c i) at he
    rw [he] at hx
    exact (mul_le_mul_iff_right₀ hsc).mp hx
  have hCU : ∀ i, closedBall (C i) (sc*a)⊆ball (0:ℂ) Q := by
    intro i x hx
    have hy := hc i (hpre i x hx)
    rw [mem_ball_zero_iff] at hy ⊢
    have he := hnorm (E.symm x)
    rw [E.apply_symm_apply] at he
    rw [he,← hscR]
    exact mul_lt_mul_of_pos_left hy hsc
  have hCd : Pairwise (fun i j => Disjoint (closedBall (C i) (sc*a)) (closedBall (C j) (sc*a))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact Set.disjoint_left.mp (hcd hij) (hpre i x hxi) (hpre j x hxj)
  obtain ⟨F,hFfix,hFval⟩ := whole_disks_compact_motion C t Q (sc*a) b hQ (mul_pos hsc ha) hb hCU ht hCd htd
  refine ⟨E.trans F,?_,?_⟩
  · intro z hz
    have hz' : E z∉ball (0:ℂ) Q := by
      intro h
      apply hz
      rw [mem_ball_zero_iff,hnorm,← hscR] at h
      rw [mem_ball_zero_iff]
      exact (mul_lt_mul_iff_right₀ hsc).mp h
    change F (E z)=(Q/R) • star z
    rw [hFfix _ hz',hE]
  · intro i u hu
    have hu' : ‖sc • star u‖≤ sc*a := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hsc,norm_star]
      exact mul_le_mul_of_nonneg_left hu hsc.le
    have headd : E (c i+u)=C i+sc • star u := by
      rw [hE,star_add,smul_add]
      rfl
    change F (E (c i+u))=t i+(b/a) • star u
    rw [headd,hFval i _ hu',smul_smul]
    congr 1
    congr 1
    field_simp

end Poincare4D.ActualFinitePlanarClosedDiskMotion
#print axioms Poincare4D.ActualFinitePlanarClosedDiskMotion.finitePlanarClosedDiskTarget_holds
