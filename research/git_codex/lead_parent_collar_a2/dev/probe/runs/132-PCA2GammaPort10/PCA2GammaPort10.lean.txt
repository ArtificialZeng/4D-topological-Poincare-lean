import PCA2OutsideBox9

/-! Local-side gamma geometry needed for cone_far; no outside-strip injectivity is proved here. -/
noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.PCA2
open GlobalSelfPlumbing (portRadius)

theorem gamma_local_port {a u : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/64) (hu : |u| ≤ 1/16) :
    ‖BoundaryPeriodicOutside.gamma (-a) u-1‖ ≤ portRadius ∧
      (0 < a → ‖BoundaryPeriodicOutside.gamma (-a) u-1‖ < portRadius) := by
  let B := 1-3*a-15*a^2-10*a^3
  let C := 1-3*a-3*a^2
  have h2 : a^2 ≤ (1/64 : ℝ)^2 := pow_le_pow_left₀ ha ha' 2
  have h3 : a^3 ≤ (1/64 : ℝ)^3 := pow_le_pow_left₀ ha ha' 3
  have h3' : a^3 ≤ a^2/64 := by
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha')]
  have h4 : a^4 ≤ a^2/4096 := by
    have h := mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
    nlinarith only [h]
  have h2' : a^2 ≤ a/64 := by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha')]
  have hB : 0 ≤ B := by dsimp [B]; norm_num at h2 h3; nlinarith
  have hBC : B ≤ C := by dsimp [B,C]; nlinarith [pow_nonneg ha 3,sq_nonneg a]
  have hC : 0 ≤ C := hB.trans hBC
  have hC1 : C ≤ 1 := by dsimp [C]; nlinarith [sq_nonneg a]
  have hBCsq : B^2 ≤ C^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hBC) (add_nonneg hB hC)]
  let z : ℂ := ⟨-B/4*Real.sin (u/2), C/4*Real.cos (u/2)⟩
  have hz : ‖z‖ ≤ C/4 := by
    rw [Complex.norm_def]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    dsimp only [z]
    simp only [Complex.normSq_mk]
    have hm := mul_le_mul_of_nonneg_right hBCsq (sq_nonneg (Real.sin (u/2)))
    have hs : C^2*(Real.sin (u/2)^2+Real.cos (u/2)^2) = C^2 := by rw [Real.sin_sq_add_cos_sq,mul_one]
    nlinarith only [hm,hs]
  let e : ℂ := ⟨-6*a^2-4*a^3,-4*u*(a+a^2)^2⟩
  have hA : |e.re| ≤ 7*a^2 := by
    dsimp [e]
    rw [abs_of_nonpos (by nlinarith [pow_nonneg ha 3,sq_nonneg a])]
    nlinarith only [h3']
  have hH : (a+a^2)^2 ≤ 2*a^2 := by nlinarith only [h3',h4]
  have hI : |e.im| ≤ a^2 := by
    change |-4*u*(a+a^2)^2| ≤ _
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (a+a^2))]
    norm_num
    have hh := mul_le_mul_of_nonneg_right (show 4*|u| ≤ 1/4 by linarith) (sq_nonneg (a+a^2))
    nlinarith only [hh,hH,sq_nonneg a]
  have he : ‖e‖ ≤ 8*a^2 :=
    (Complex.norm_le_abs_re_add_abs_im e).trans (by linarith only [hA,hI])
  have hid : BoundaryPeriodicOutside.gamma (-a) u-1 = z+e := by
    apply Complex.ext
    · simp only [Complex.sub_re,Complex.one_re,Complex.add_re,BoundaryPeriodicOutside.gamma_re]
      dsimp only [z,e,B,C]
      unfold BoundaryPeriodicOutside.gammaX BoundaryPeriodicOutside.hump
      ring
    · simp only [Complex.sub_im,Complex.one_im,Complex.add_im,BoundaryPeriodicOutside.gamma_im,sub_zero]
      dsimp only [z,e,B,C]
      unfold BoundaryPeriodicOutside.gammaY BoundaryPeriodicOutside.hump
      ring
  have hbound : ‖BoundaryPeriodicOutside.gamma (-a) u-1‖ ≤ C/4+8*a^2 := by
    rw [hid]
    exact (norm_add_le z e).trans (add_le_add hz he)
  constructor
  · exact hbound.trans (by norm_num [portRadius]; dsimp [C]; nlinarith only [h2',ha])
  · intro hapos
    exact hbound.trans_lt (by norm_num [portRadius]; dsimp [C]; nlinarith only [h2',hapos])

end Poincare4D.ParentCollarLead.PCA2
