import ClaspOriginalBandCoordinates

/-! Explicit angular straightening of the original displaced-port rays. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspSourcePlacement
open Set Metric Topology

abbrev Shift := Icc (-1/3:ℝ) (1/3)

theorem shift_abs (a : Shift) : |(a:ℝ)|≤1/3 := abs_le.mpr ⟨by convert a.property.1 using 1; ring,a.property.2⟩

theorem shift_sq (a : Shift) : (a:ℝ)^2≤1/9 := by
  have h:=sq_le_sq₀ (abs_nonneg (a:ℝ)) (by norm_num : (0:ℝ)≤1/3) |>.mpr (shift_abs a)
  rw [sq_abs] at h
  nlinarith

theorem ray_ne_zero (a : Shift) (q : Circle) : (q:ℂ)-(a:ℝ)≠0 := by
  intro h
  have hn:=congrArg norm (sub_eq_zero.mp h)
  rw [Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs] at hn
  have hh:=shift_abs a
  linarith

def ray (a : Shift) (q : Circle) : Circle :=
  ⟨(‖(q:ℂ)-(a:ℝ)‖⁻¹:ℝ) • ((q:ℂ)-(a:ℝ)),by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖(‖(q:ℂ)-(a:ℝ)‖⁻¹:ℝ) • ((q:ℂ)-(a:ℝ))‖=1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ray_ne_zero a q))]⟩

def rayLength (a : Shift) (q : Circle) : ℝ :=
  Real.sqrt (1-(a:ℝ)^2+(a:ℝ)^2*(q:ℂ).re^2)-(a:ℝ)*(q:ℂ).re

theorem rayLength_pos (a : Shift) (q : Circle) : 0<rayLength a q := by
  have ha:=shift_sq a
  have hnon : 0≤1-(a:ℝ)^2+(a:ℝ)^2*(q:ℂ).re^2 := by nlinarith [mul_nonneg (sq_nonneg (a:ℝ)) (sq_nonneg (q:ℂ).re)]
  have hs:=Real.sq_sqrt hnon
  have ht:=Real.sqrt_nonneg (1-(a:ℝ)^2+(a:ℝ)^2*(q:ℂ).re^2)
  dsimp [rayLength]
  nlinarith [sq_nonneg ((a:ℝ)*(q:ℂ).re)]

theorem rayLength_equation (a : Shift) (q : Circle) :
    rayLength a q ^ 2 + 2*(a:ℝ)*(q:ℂ).re*rayLength a q+(a:ℝ)^2=1 := by
  have ha:=shift_sq a
  have hnon : 0≤1-(a:ℝ)^2+(a:ℝ)^2*(q:ℂ).re^2 := by nlinarith [mul_nonneg (sq_nonneg (a:ℝ)) (sq_nonneg (q:ℂ).re)]
  have hs:=Real.sq_sqrt hnon
  dsimp [rayLength]
  nlinarith

def unray (a : Shift) (q : Circle) : Circle :=
  ⟨(a:ℝ)+(rayLength a q:ℝ) • (q:ℂ),by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖(a:ℝ)+(rayLength a q:ℝ) • (q:ℂ)‖=1
    have hq : (q:ℂ).re^2+(q:ℂ).im^2=1 := by
      simpa only [Complex.normSq_apply,pow_two] using Circle.normSq_coe q
    have he:=rayLength_equation a q
    have hn:=Complex.normSq_eq_norm_sq ((a:ℝ)+(rayLength a q:ℝ) • (q:ℂ))
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul,zero_add] at hn
    have hf : ((a:ℝ)+rayLength a q*(q:ℂ).re)^2+
        (rayLength a q*(q:ℂ).im)^2=1 := by
      nlinarith [mul_pos (rayLength_pos a q) (rayLength_pos a q)]
    nlinarith [norm_nonneg ((a:ℝ)+(rayLength a q:ℝ) • (q:ℂ))]⟩

theorem ray_unray (a : Shift) (q : Circle) : ray a (unray a q)=q := by
  apply Subtype.ext
  have he : (unray a q:ℂ)-(a:ℝ)=(rayLength a q:ℝ) • (q:ℂ) := by
    change (a:ℂ)+(rayLength a q:ℝ) • (q:ℂ)-(a:ℝ)=_
    abel
  change (‖(unray a q:ℂ)-(a:ℝ)‖⁻¹:ℝ) • ((unray a q:ℂ)-(a:ℝ))=(q:ℂ)
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (rayLength_pos a q),Circle.norm_coe,
    mul_one,smul_smul,inv_mul_cancel₀ (ne_of_gt (rayLength_pos a q)),one_smul]

theorem norm_sum_sq (a r : ℝ) (q : Circle) :
    ‖(a:ℂ)+r • (q:ℂ)‖^2=a^2+2*a*(q:ℂ).re*r+r^2 := by
  have hq : (q:ℂ).re^2+(q:ℂ).im^2=1 := by
    simpa only [Complex.normSq_apply,pow_two] using Circle.normSq_coe q
  rw [←Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,zero_add]
  nlinarith [congrArg (fun x : ℝ => r^2*x) hq]

theorem positive_root_unique (a : Shift) (x r s : ℝ) (hr : 0<r) (hs : 0<s)
    (her : r^2+2*(a:ℝ)*x*r+(a:ℝ)^2=1)
    (hes : s^2+2*(a:ℝ)*x*s+(a:ℝ)^2=1) : r=s := by
  have hf : (r-s)*(r+s+2*(a:ℝ)*x)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with h|h
  · exact sub_eq_zero.mp h
  · have ha:=shift_sq a
    nlinarith [mul_pos hr hs]

theorem ray_reconstruct (a : Shift) (q : Circle) :
    (q:ℂ)=(a:ℝ)+‖(q:ℂ)-(a:ℝ)‖ • (ray a q:ℂ) := by
  change (q:ℂ)=(a:ℝ)+‖(q:ℂ)-(a:ℝ)‖ •
    ((‖(q:ℂ)-(a:ℝ)‖⁻¹:ℝ) • ((q:ℂ)-(a:ℝ)))
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (ray_ne_zero a q)),one_smul]
  abel

theorem ray_injective (a : Shift) : Function.Injective (ray a) := by
  intro p q h
  have hp:=ray_reconstruct a p
  have hq:=ray_reconstruct a q
  rw [h] at hp
  have ep : ‖(p:ℂ)-(a:ℝ)‖^2+2*(a:ℝ)*(ray a q:ℂ).re*‖(p:ℂ)-(a:ℝ)‖+(a:ℝ)^2=1 := by
    have hn:=norm_sum_sq (a:ℝ) ‖(p:ℂ)-(a:ℝ)‖ (ray a q)
    rw [←hp,Circle.norm_coe] at hn
    nlinarith
  have eq : ‖(q:ℂ)-(a:ℝ)‖^2+2*(a:ℝ)*(ray a q:ℂ).re*‖(q:ℂ)-(a:ℝ)‖+(a:ℝ)^2=1 := by
    have hn:=norm_sum_sq (a:ℝ) ‖(q:ℂ)-(a:ℝ)‖ (ray a q)
    rw [←hq,Circle.norm_coe] at hn
    nlinarith
  have he:=positive_root_unique a (ray a q:ℂ).re _ _
    (norm_pos_iff.mpr (ray_ne_zero a p)) (norm_pos_iff.mpr (ray_ne_zero a q)) ep eq
  apply Subtype.ext
  rw [hp,he,←hq]

theorem unray_ray (a : Shift) (q : Circle) : unray a (ray a q)=q :=
  ray_injective a (ray_unray a (ray a q))

theorem continuous_ray : Continuous (fun p : Shift × Circle => ray p.1 p.2) := by
  apply Continuous.subtype_mk
  have hz : Continuous (fun p : Shift × Circle => (p.2:ℂ)-(p.1:ℝ)) := by fun_prop
  exact (hz.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (ray_ne_zero p.1 p.2))).smul hz

theorem continuous_unray : Continuous (fun p : Shift × Circle => unray p.1 p.2) := by
  apply Continuous.subtype_mk
  have ha : Continuous (fun p : Shift × Circle => ((p.1:ℝ):ℂ)) := by fun_prop
  have hr : Continuous (fun p : Shift × Circle => rayLength p.1 p.2) := by
    unfold rayLength
    fun_prop
  exact ha.add (hr.smul (continuous_subtype_val.comp continuous_snd))

/-- The positive-ray quadratic inverse is a proved homeomorphism, with a
continuous family in the displacement of the port. -/
def angular (a : Shift) : Circle ≃ₜ Circle where
  toFun := unray a
  invFun := ray a
  left_inv := ray_unray a
  right_inv := unray_ray a
  continuous_toFun := continuous_unray.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_ray.comp (continuous_const.prodMk continuous_id)

theorem angular_zero (q : Circle) : angular ⟨0,by norm_num⟩ q=q := by
  apply Subtype.ext
  simp [angular,unray,rayLength]

end Poincare4D.ClaspSourcePlacement
