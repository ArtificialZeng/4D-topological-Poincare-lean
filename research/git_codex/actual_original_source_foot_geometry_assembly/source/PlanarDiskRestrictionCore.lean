import ActualFiniteSourceFootTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootNormalization
open Set Function Metric Topology

/-- The exterior conjugation formula determines membership of the ENTIRE
closed source disk, using injectivity and an explicit exterior preimage. -/
theorem sourceFoot_unitClosedBall_iff (h : ℂ ≃ₜ ℂ) (Q : ℝ) (hQ : 0<Q)
    (hext : ∀ z, z∉ball (0:ℂ) 1 → h z=Q • star z) (z : ℂ) :
    z∈closedBall (0:ℂ) 1 ↔ h z∈closedBall (0:ℂ) Q := by
  simp only [mem_closedBall_zero_iff]
  constructor
  · intro hz
    by_contra hn
    have hy : Q<‖h z‖ := lt_of_not_ge hn
    let w : ℂ := Q⁻¹ • star (h z)
    have hQi : 0<Q⁻¹ := inv_pos.mpr hQ
    have hwNorm : ‖w‖=Q⁻¹*‖h z‖ := by
      simp only [w,norm_smul,Real.norm_eq_abs,abs_of_pos hQi,norm_star]
    have hw : 1<‖w‖ := by
      rw [hwNorm]
      calc
        1=Q⁻¹*Q := (inv_mul_cancel₀ hQ.ne').symm
        _<Q⁻¹*‖h z‖ := mul_lt_mul_of_pos_left hy hQi
    have hwOut : w∉ball (0:ℂ) 1 := by
      intro hwb
      exact not_lt_of_ge hw.le (mem_ball_zero_iff.mp hwb)
    have heq : h w=h z := by
      rw [hext w hwOut]
      change Q • star (Q⁻¹ • star (h z))=h z
      simp only [star_smul,star_trivial,star_star,smul_smul]
      rw [mul_inv_cancel₀ hQ.ne',one_smul]
    have hwz : w=z := h.injective heq
    rw [hwz] at hw
    exact not_lt_of_ge hz hw
  · intro hy
    by_contra hn
    have hz : 1<‖z‖ := lt_of_not_ge hn
    have hzOut : z∉ball (0:ℂ) 1 := by
      intro hzb
      exact not_lt_of_ge hz.le (mem_ball_zero_iff.mp hzb)
    have hNorm : ‖h z‖=Q*‖z‖ := by
      rw [hext z hzOut]
      simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hQ,norm_star]
    have ht : Q<Q*‖z‖ := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hz hQ
    rw [hNorm] at hy
    exact not_lt_of_ge hy ht

/-- Actual affine formula on the WHOLE source foot gives the WHOLE target
closed disk, with its inverse (a/b) conjugation constructed explicitly. -/
theorem sourceFoot_closedBall_image (h : ℂ ≃ₜ ℂ) (c t : ℂ) (a b : ℝ)
    (ha : 0<a) (hb : 0<b)
    (hfoot : ∀ u, ‖u‖≤a → h (c+u)=t+(b/a) • star u) :
    h '' closedBall c a=closedBall t b := by
  apply Set.Subset.antisymm
  · rintro y ⟨z,hz,rfl⟩
    have hu : ‖z-c‖≤a := by simpa only [dist_eq_norm] using mem_closedBall.mp hz
    have hf := hfoot (z-c) hu
    have hsum : c+(z-c)=z := by abel
    rw [hsum] at hf
    apply mem_closedBall.mpr
    rw [hf,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos hb ha),norm_star]
    calc
      (b/a)*‖z-c‖≤(b/a)*a := mul_le_mul_of_nonneg_left hu (div_nonneg hb.le ha.le)
      _=b := div_mul_cancel₀ b ha.ne'
  · intro y hy
    let u : ℂ := (a/b) • star (y-t)
    have hyt : ‖y-t‖≤b := by simpa only [dist_eq_norm] using mem_closedBall.mp hy
    have hu : ‖u‖≤a := by
      simp only [u,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos ha hb),norm_star]
      calc
        (a/b)*‖y-t‖≤(a/b)*b := mul_le_mul_of_nonneg_left hyt (div_nonneg ha.le hb.le)
        _=a := div_mul_cancel₀ a hb.ne'
    refine ⟨c+u,?_,?_⟩
    · apply mem_closedBall.mpr
      simpa only [dist_eq_norm,add_sub_cancel_left] using hu
    · rw [hfoot u hu]
      change t+(b/a) • star ((a/b) • star (y-t))=y
      simp only [star_smul,star_trivial,star_star,smul_smul]
      have hs : (b/a)*(a/b)=(1:ℝ) := by field_simp [ha.ne',hb.ne']
      rw [hs,one_smul]
      abel

theorem sourceFoot_openBall_image (h : ℂ ≃ₜ ℂ) (c t : ℂ) (a b : ℝ)
    (ha : 0<a) (hb : 0<b)
    (hfoot : ∀ u, ‖u‖≤a → h (c+u)=t+(b/a) • star u) :
    h '' ball c a=ball t b := by
  calc
    h '' ball c a=h '' interior (closedBall c a) := by rw [interior_closedBall']
    _=interior (h '' closedBall c a) := h.image_interior _
    _=ball t b := by rw [sourceFoot_closedBall_image h c t a b ha hb hfoot,interior_closedBall']

/-- True open-foot membership iff for arbitrary ambient z, needed by the
actual OutsideBase restriction; no successful outside map is an input. -/
theorem sourceFoot_openBall_iff (h : ℂ ≃ₜ ℂ) (c t : ℂ) (a b : ℝ)
    (ha : 0<a) (hb : 0<b)
    (hfoot : ∀ u, ‖u‖≤a → h (c+u)=t+(b/a) • star u) (z : ℂ) :
    z∈ball c a ↔ h z∈ball t b := by
  rw [←sourceFoot_openBall_image h c t a b ha hb hfoot]
  constructor
  · intro hz
    exact ⟨z,hz,rfl⟩
  · rintro ⟨w,hw,he⟩
    exact (h.injective he) ▸ hw

end Poincare4D.ActualOriginalFiniteSourceFootNormalization
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.sourceFoot_unitClosedBall_iff
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.sourceFoot_closedBall_image
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.sourceFoot_openBall_iff
