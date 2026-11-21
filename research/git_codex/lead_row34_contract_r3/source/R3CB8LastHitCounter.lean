import R3CB8LastHit

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap ContDiff

namespace Poincare4D.Row34R31
namespace LastHitCounter

abbrev Space := ℝ × ℝ × ℂ

def profile (x : ℝ) : ℝ := 1 + x^2 * (1 + 8*x)

def shear : Space ≃ₜ Space where
  toFun p := (p.1,p.2.1 + profile p.1,p.2.2)
  invFun p := (p.1,p.2.1 - profile p.1,p.2.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by unfold profile; fun_prop
  continuous_invFun := by unfold profile; fun_prop

theorem shear_regular : ContDiff ℝ ∞ shear ∧ ContDiff ℝ ∞ shear.symm := by
  constructor
  · change ContDiff ℝ ∞ (fun p : Space => (p.1,p.2.1 + profile p.1,p.2.2))
    unfold profile
    fun_prop
  · change ContDiff ℝ ∞ (fun p : Space => (p.1,p.2.1 - profile p.1,p.2.2))
    unfold profile
    fun_prop

def quad (p : Space) : ℝ := p.1^2 + p.2.1^2 + ‖p.2.2‖^2
def innerBall : Set Space := shear ⁻¹' {p | quad p ≤ 2}

private theorem continuous_quad : Continuous quad := by unfold quad; fun_prop

theorem innerBall_closed : IsClosed innerBall :=
  (isClosed_le continuous_quad continuous_const).preimage shear.continuous

theorem innerBall_compact : IsCompact innerBall := by
  have hclosed : IsClosed {p | quad p ≤ 2} := isClosed_le continuous_quad continuous_const
  have hb : ({p | quad p ≤ 2} : Set Space) ⊆ Metric.closedBall 0 2 := by
    intro p hp
    change quad p ≤ 2 at hp
    unfold quad at hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff,
      Real.norm_eq_abs,Real.norm_eq_abs]
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,?_⟩ <;>
      nlinarith [sq_nonneg p.1,sq_nonneg p.2.1,sq_nonneg ‖p.2.2‖]
  have J := (isCompact_closedBall (0 : Space) 2).of_isClosed_subset hclosed hb
  have hEq : innerBall = shear.symm '' {p | quad p ≤ 2} := by
    ext p
    constructor
    · intro hp
      exact ⟨shear p,hp,shear.symm_apply_apply p⟩
    · rintro ⟨x,hx,rfl⟩
      change quad (shear (shear.symm x)) ≤ 2
      rwa [shear.apply_symm_apply]
  rw [hEq]
  exact J.image shear.symm.continuous

def rays : C(Circle × unitInterval,Space) :=
  ⟨fun p => ((p.2 : ℝ) - 3/4,0,(p.1 : ℂ)),by fun_prop⟩

theorem rays_embedding : IsEmbedding rays := by
  apply (rays.continuous.isClosedEmbedding ?_).isEmbedding
  intro u v h
  apply Prod.ext
  · exact Subtype.ext (congrArg (fun p : Space => p.2.2) h)
  · apply Subtype.ext
    have hh : (u.2 : ℝ) - 3/4 = (v.2 : ℝ)-3/4 := congrArg (fun p : Space => p.1) h
    linarith

private theorem quad_ray (z : Circle) (t : unitInterval) :
    quad (shear (rays (z,t))) = ((t : ℝ)-3/4)^2 + profile ((t : ℝ)-3/4)^2 + 1 := by
  change ((t : ℝ)-3/4)^2 + (0 + profile ((t : ℝ)-3/4))^2 + ‖(z : ℂ)‖^2 = _
  rw [zero_add,Circle.norm_coe,one_pow]

def early : unitInterval := ⟨1/4,by constructor <;> norm_num⟩
def tangentTime : unitInterval := ⟨3/4,by constructor <;> norm_num⟩

theorem enter_interior (z : Circle) : rays (z,early) ∈ interior innerBall := by
  let U := (shear : Space → Space) ⁻¹' {p | quad p < 2}
  have hU : IsOpen U := (isOpen_lt continuous_quad continuous_const).preimage shear.continuous
  have hsub : U ⊆ innerBall := fun _ hy => (show quad _ < 2 from hy).le
  have hm : rays (z,early) ∈ U := by
    change quad (shear (rays (z,early))) < 2
    rw [quad_ray]
    norm_num [early,profile]
  exact interior_maximal hsub hU hm

theorem only_contact_near_end (z : Circle) (t : unitInterval) (ht : (5/8 : ℝ) ≤ t.val)
    (hm : rays (z,t) ∈ innerBall) : t = tangentTime := by
  change quad (shear (rays (z,t))) ≤ 2 at hm
  rw [quad_ray] at hm
  let x : ℝ := (t : ℝ) - 3/4
  have hx : 0 ≤ 1+8*x := by dsimp [x]; linarith
  have hp : 1 ≤ profile x := by
    unfold profile
    linarith [mul_nonneg (sq_nonneg x) hx]
  have hz : x = 0 := by
    change x^2 + profile x ^ 2 + 1 ≤ 2 at hm
    have hsq : 1 ≤ profile x ^ 2 := by nlinarith
    have he : x^2 ≤ 0 := by linarith
    by_contra hn
    exact (not_lt_of_ge he) (sq_pos_of_ne_zero hn)
  apply Subtype.ext
  change (t : ℝ) = 3/4
  dsimp [x] at hz
  linarith

theorem tangent_hits (z : Circle) : rays (z,tangentTime) ∈ innerBall := by
  change quad (shear (rays (z,tangentTime))) ≤ 2
  rw [quad_ray]
  norm_num [tangentTime,profile]

theorem contacts : RayContacts rays innerBall := by
  refine ⟨innerBall_closed,fun z => ⟨early,by norm_num [early],interior_subset (enter_interior z)⟩,?_⟩
  intro z hz
  have he := only_contact_near_end z 1 (by norm_num) hz
  have h := congrArg (fun t : unitInterval => (t : ℝ)) he
  norm_num [tangentTime] at h

theorem stop_eq (z : Circle) : contacts.stop z = tangentTime := by
  apply only_contact_near_end z (contacts.stop z) _ (contacts.hit z)
  have hh := contacts.largest (tangent_hits z)
  exact (by norm_num [tangentTime] : (5/8 : ℝ) ≤ tangentTime.val).trans hh

/-- A compact smooth ball in four dimensions has a last tangency although
each ray also meets its interior strictly earlier. -/
theorem no_inner_access (z : Circle) :
    ¬ ∃ t : unitInterval, (contacts.stop z : ℝ) - 1/8 < (t : ℝ) ∧
      rays (z,t) ∈ interior innerBall := by
  rintro ⟨t,ht,hi⟩
  rw [stop_eq] at ht
  have ht' : (5/8 : ℝ) ≤ t.val := by
    change (3/4 : ℝ) - 1/8 < (t : ℝ) at ht
    linarith
  have h := only_contact_near_end z t ht' (interior_subset hi)
  rw [h,← stop_eq z] at hi
  exact (contacts.stop_frontier z).2 hi

end LastHitCounter
end Poincare4D.Row34R31
