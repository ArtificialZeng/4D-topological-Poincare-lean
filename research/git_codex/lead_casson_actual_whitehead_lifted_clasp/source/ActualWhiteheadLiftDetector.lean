import ActualWhiteheadLiftedClasp

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Metric Real Topology
open BingShrinking.Whitehead

/-- The horizontal excess over the original capsule's straight range. -/
def capsuleExcess (s : ℝ) : ℝ := max 0 (max (spanA - s) (s - spanB))

def capsuleGauge (p : ℝ × ℝ) : ℝ :=
  p.2 ^ 2 + (capsuleExcess p.1 / spanD) ^ 2

private theorem excess_le_cap (s t : ℝ) :
    capsuleExcess s ≤ spanCap t ↔ spanA - spanCap t ≤ s ∧ s ≤ spanB + spanCap t := by
  rw [capsuleExcess,max_le_iff,max_le_iff]
  constructor
  · rintro ⟨_,hA,hB⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hA,hB⟩
    exact ⟨spanCap_nonneg t,by linarith,by linarith⟩

private theorem excess_lt_cap (s t : ℝ) (ht : |t| < 1) :
    capsuleExcess s < spanCap t ↔ spanA - spanCap t < s ∧ s < spanB + spanCap t := by
  have hs := (sq_lt_sq₀ (abs_nonneg t) zero_le_one).mpr ht
  rw [sq_abs] at hs
  have hcap : 0 < spanCap t := mul_pos spanD_pos (Real.sqrt_pos.mpr (by linarith))
  rw [capsuleExcess,max_lt_iff,max_lt_iff]
  constructor
  · rintro ⟨_,hA,hB⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨hA,hB⟩
    exact ⟨hcap,by linarith,by linarith⟩

private theorem capsuleRatio_nonneg (s : ℝ) : 0 ≤ capsuleExcess s / spanD :=
  div_nonneg (le_max_left _ _) spanD_pos.le

private theorem cap_sqrt_sq (t : ℝ) (ht : |t| ≤ 1) :
    (Real.sqrt (1 - t ^ 2)) ^ 2 = 1 - t ^ 2 := by
  have hs := (sq_le_sq₀ (abs_nonneg t) zero_le_one).mpr ht
  rw [sq_abs] at hs
  exact Real.sq_sqrt (by linarith)

theorem capsuleGauge_le_one_iff (p : ℝ × ℝ) : capsuleGauge p ≤ 1 ↔ p ∈ spanDomain := by
  constructor
  · intro h
    have hsq : |p.2| ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [sq_abs]
      change p.2 ^ 2 + (capsuleExcess p.1 / spanD) ^ 2 ≤ 1 at h
      nlinarith [sq_nonneg (capsuleExcess p.1 / spanD)]
    have ht := (sq_le_sq₀ (abs_nonneg p.2) zero_le_one).mp hsq
    have hr : capsuleExcess p.1 / spanD ≤ Real.sqrt (1 - p.2 ^ 2) := by
      apply (sq_le_sq₀ (capsuleRatio_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [cap_sqrt_sq _ ht]
      change p.2 ^ 2 + (capsuleExcess p.1 / spanD) ^ 2 ≤ 1 at h
      linarith
    have he : capsuleExcess p.1 ≤ spanCap p.2 := by
      rw [spanCap,mul_comm]
      exact (div_le_iff₀ spanD_pos).mp hr
    exact mem_spanDomain.mpr ⟨ht,(excess_le_cap _ _).mp he⟩
  · intro hp
    obtain ⟨ht,hA,hB⟩ := mem_spanDomain.mp hp
    have he := (excess_le_cap _ _).mpr ⟨hA,hB⟩
    rw [spanCap,mul_comm] at he
    have hr := (div_le_iff₀ spanD_pos).mpr he
    have hsq := (sq_le_sq₀ (capsuleRatio_nonneg _) (Real.sqrt_nonneg _)).mpr hr
    rw [cap_sqrt_sq _ ht] at hsq
    change p.2 ^ 2 + (capsuleExcess p.1 / spanD) ^ 2 ≤ 1
    linarith

theorem capsuleGauge_lt_one_iff (p : ℝ × ℝ) : capsuleGauge p < 1 ↔ p ∈ spanInner := by
  constructor
  · intro h
    have hsq : |p.2| ^ 2 < (1 : ℝ) ^ 2 := by
      rw [sq_abs]
      change p.2 ^ 2 + (capsuleExcess p.1 / spanD) ^ 2 < 1 at h
      nlinarith [sq_nonneg (capsuleExcess p.1 / spanD)]
    have ht := (sq_lt_sq₀ (abs_nonneg p.2) zero_le_one).mp hsq
    have hr : capsuleExcess p.1 / spanD < Real.sqrt (1 - p.2 ^ 2) := by
      apply (sq_lt_sq₀ (capsuleRatio_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [cap_sqrt_sq _ ht.le]
      change p.2 ^ 2 + (capsuleExcess p.1 / spanD) ^ 2 < 1 at h
      linarith
    have he : capsuleExcess p.1 < spanCap p.2 := by
      rw [spanCap,mul_comm]
      exact (div_lt_iff₀ spanD_pos).mp hr
    exact mem_spanInner.mpr ⟨ht,(excess_lt_cap _ _ ht).mp he⟩
  · intro hp
    obtain ⟨ht,hA,hB⟩ := mem_spanInner.mp hp
    have he := (excess_lt_cap _ _ ht).mpr ⟨hA,hB⟩
    rw [spanCap,mul_comm] at he
    have hr := (div_lt_iff₀ spanD_pos).mpr he
    have hsq := (sq_lt_sq₀ (capsuleRatio_nonneg _) (Real.sqrt_nonneg _)).mpr hr
    rw [cap_sqrt_sq _ ht.le] at hsq
    change p.2 ^ 2 + (capsuleExcess p.1 / spanD) ^ 2 < 1
    linarith

theorem capsuleGauge_eq_one_iff (p : ℝ × ℝ) : capsuleGauge p = 1 ↔ p ∈ spanEdge := by
  rw [mem_spanEdge,← capsuleGauge_le_one_iff,← capsuleGauge_lt_one_iff,not_lt]
  exact ⟨fun h => ⟨h.le,h.ge⟩,fun h => le_antisymm h.1 h.2⟩

private theorem WI_nonzero (s : ℝ) : WI s ≠ 0 := by
  intro h
  have he := WI_re_add_im s
  rw [h,Complex.zero_re,Complex.zero_im] at he
  norm_num at he

/-- The normal coordinate straightens the actual lifted capsule at every
real angle with the original (WI). -/
def straightenedLiftCoordinate (x : ℝ × ℂ) : ℂ := x.2 / WI x.1

theorem straightenedLiftCoordinate_read (p : ℝ × ℝ) :
    straightenedLiftCoordinate (liftedSpan p) = (p.2 : ℂ) :=
  mul_div_cancel_right₀ _ (WI_nonzero _)

private theorem coordinate_real_iff (x : ℝ × ℂ) :
    (straightenedLiftCoordinate x).im = 0 ↔
      x = liftedSpan (x.1,(straightenedLiftCoordinate x).re) := by
  constructor
  · intro h
    refine Prod.ext (by rfl) ?_
    have he : straightenedLiftCoordinate x = ((straightenedLiftCoordinate x).re : ℂ) :=
      Complex.ext (by simp) (by simpa using h)
    change x.2 = ((straightenedLiftCoordinate x).re : ℂ) * WI x.1
    rw [← he, straightenedLiftCoordinate,div_mul_cancel₀ _ (WI_nonzero _)]
  · intro h
    conv_lhs => rw [h]
    rw [straightenedLiftCoordinate_read]
    exact Complex.ofReal_im _

/-- An explicit complex detector with zero set the complete lifted
prototype core. Its normalization is defined on that exact complement. -/
def liftDetector (x : ℝ × ℂ) : ℂ :=
  ((capsuleGauge (x.1,(straightenedLiftCoordinate x).re) - 1 : ℝ) : ℂ) +
    ((straightenedLiftCoordinate x).im : ℂ) * Complex.I

theorem liftDetector_zero_iff (x : ℝ × ℂ) :
    liftDetector x = 0 ↔ x ∈ liftedSpan '' spanEdge := by
  constructor
  · intro hx
    have h₁ := congrArg Complex.re hx
    have h₂ := congrArg Complex.im hx
    simp [liftDetector,Complex.mul_re] at h₁
    simp [liftDetector,Complex.mul_im] at h₂
    have hg : capsuleGauge (x.1,(straightenedLiftCoordinate x).re) = 1 := by linarith
    exact ⟨_,(capsuleGauge_eq_one_iff _).mp hg,((coordinate_real_iff x).mp h₂).symm⟩
  · rintro ⟨p,hp,rfl⟩
    rw [liftDetector,straightenedLiftCoordinate_read]
    change ((capsuleGauge p - 1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 0
    rw [(capsuleGauge_eq_one_iff p).mpr hp]
    simp

theorem continuous_liftDetector : Continuous liftDetector := by
  have hcoord : Continuous straightenedLiftCoordinate :=
    continuous_snd.div (continuous_WI.comp continuous_fst) (fun x => WI_nonzero x.1)
  have hre : Continuous fun x : ℝ × ℂ =>
      capsuleGauge (x.1,(straightenedLiftCoordinate x).re) - 1 := by
    unfold capsuleGauge capsuleExcess
    fun_prop
  exact (Complex.continuous_ofReal.comp hre).add
    ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp hcoord)).mul continuous_const)

def normalizedLiftDetector : C(↥((liftedSpan '' spanEdge)ᶜ),Circle) := by
  let X := ↥((liftedSpan '' spanEdge)ᶜ)
  have hp (x : X) : 0 < ‖liftDetector x.val‖ :=
    norm_pos_iff.mpr (fun h => x.property ((liftDetector_zero_iff _).mp h))
  refine ⟨fun x => ⟨liftDetector x.val / (‖liftDetector x.val‖ : ℂ),?_⟩,?_⟩
  · apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (hp x).le,div_self (hp x).ne']
  · apply Continuous.subtype_mk
    have hv : Continuous (Subtype.val : X → ℝ × ℂ) := continuous_subtype_val
    let f := continuous_liftDetector.comp hv
    exact f.div (Complex.continuous_ofReal.comp f.norm)
      (fun x => Complex.ofReal_ne_zero.mpr (hp x).ne')

end Poincare4D.ActualDesignDatum
