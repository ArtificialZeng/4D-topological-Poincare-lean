import Poincare4D.BoundaryPeriodicOutside
import Poincare4D.CocoreAttachmentHeight
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Local inverses of the literal outside Bezier base on its entire middle
face. The transverse parameter is an arbitrary real number. The actual
derivative is diagonal with two negative entries, so local invertibility
is derived by the inverse function theorem, with no injectivity premise. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CutFacePlanarChart

open Set Metric Topology
open GlobalSelfPlumbing BoundaryPeriodicOutside

private theorem hasDerivAt_hump (t : ℝ) : HasDerivAt hump (1-2*t) t := by
  have h := (hasDerivAt_id t).mul ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
  convert h using 1
  · ext x
    rfl
  · simp only [id_eq, Pi.sub_apply]
    ring

/-- The entire middle face is the previously checked actual cut-disk height. -/
theorem gamma_midpoint (u : ℝ) :
    gamma (1/2) u = Complex.I * (CocoreAttachmentChart.height u : ℂ) := by
  apply Complex.ext
  · rw [gamma_re]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
    norm_num [gammaX]
  · rw [gamma_im]
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add]
    dsimp [gammaY, hump, portRadius, CocoreAttachmentChart.height]
    ring

def longitudinalSlope (u : ℝ) : ℝ := -3+(9/8:ℝ)*Real.sin (u/2)

theorem longitudinalSlope_le (u : ℝ) : longitudinalSlope u ≤ -(15/8:ℝ) := by
  dsimp [longitudinalSlope]
  linarith [Real.sin_le_one (u/2)]

theorem longitudinalSlope_neg (u : ℝ) : longitudinalSlope u < 0 :=
  (longitudinalSlope_le u).trans_lt (by norm_num)

theorem hasDerivAt_longitudinal_re (u : ℝ) :
    HasDerivAt (fun t => (gamma t u).re) (longitudinalSlope u) (1/2) := by
  have hh := hasDerivAt_hump (1/2)
  have h := (((hasDerivAt_const (1/2:ℝ) 1).sub
    ((hasDerivAt_id (1/2:ℝ)).const_mul 2))).mul
    ((((hasDerivAt_const (1/2:ℝ) 1).add (hh.const_mul 2)).sub
      (((hasDerivAt_const (1/2:ℝ) portRadius).add
        (hh.const_mul (5*portRadius))).mul_const (Real.sin (u/2)))))
  convert h using 1
  · ext t
    simp only [gamma_re, gammaX]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, id_eq]
  · norm_num [longitudinalSlope, hump, portRadius]
    ring

theorem hasDerivAt_longitudinal_im (u : ℝ) :
    HasDerivAt (fun t => (gamma t u).im) 0 (1/2) := by
  have hh := hasDerivAt_hump (1/2)
  have h := (((hasDerivAt_const (1/2:ℝ) portRadius).add
    (hh.const_mul (3*portRadius))).mul_const (Real.cos (u/2))).sub
      ((hh.pow 2).const_mul (4*u))
  convert h using 1
  · ext t
    simp only [gamma_im, gammaY]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
  · norm_num [hump, portRadius]

theorem hasDerivAt_transverse_re (u : ℝ) :
    HasDerivAt (fun v => (gamma (1/2) v).re) 0 u := by
  simpa only [gamma_midpoint, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero] using
      hasDerivAt_const u (0:ℝ)

theorem hasDerivAt_transverse_im (u : ℝ) :
    HasDerivAt (fun v => (gamma (1/2) v).im) (deriv CocoreAttachmentChart.height u) u := by
  simpa only [gamma_midpoint, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, zero_add,
    CocoreAttachmentChart.deriv_height] using CocoreAttachmentChart.hasDerivAt_height u

abbrev PlanarSource := ℝ × ℝ

def planarMap (p : PlanarSource) : Plane := gamma p.1 p.2

def planarDerivative (u : ℝ) : PlanarSource →L[ℝ] Plane :=
  fderiv ℝ planarMap (1/2, u)

theorem hasFDerivAt_planarMap (u : ℝ) :
    HasFDerivAt planarMap (planarDerivative u) (1/2, u) :=
  (contDiff_gamma.differentiable (by simp) (1/2, u)).hasFDerivAt

theorem hasStrictFDerivAt_planarMap (u : ℝ) :
    HasStrictFDerivAt planarMap (planarDerivative u) (1/2, u) :=
  contDiff_gamma.hasStrictFDerivAt (by simp)

theorem planarDerivative_first (u : ℝ) :
    (planarDerivative u (1, 0)).re = longitudinalSlope u ∧
      (planarDerivative u (1, 0)).im = 0 := by
  have h := (hasFDerivAt_planarMap u).comp_hasDerivAt (1/2:ℝ)
    ((hasDerivAt_id (1/2:ℝ)).prodMk (hasDerivAt_const (1/2:ℝ) u))
  exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt (1/2:ℝ) h).unique
      (hasDerivAt_longitudinal_re u),
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (1/2:ℝ) h).unique
      (hasDerivAt_longitudinal_im u)⟩

theorem planarDerivative_second (u : ℝ) :
    (planarDerivative u (0, 1)).re = 0 ∧
      (planarDerivative u (0, 1)).im = deriv CocoreAttachmentChart.height u := by
  have h := (hasFDerivAt_planarMap u).comp_hasDerivAt u
    ((hasDerivAt_const u (1/2:ℝ)).prodMk (hasDerivAt_id u))
  exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt u h).unique
      (hasDerivAt_transverse_re u),
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u h).unique
      (hasDerivAt_transverse_im u)⟩

/-- Exact real two-dimensional derivative matrix, in the original (t,u)
coordinates and the complex real/imaginary output coordinates. -/
theorem planarDerivative_apply (u : ℝ) (p : PlanarSource) :
    planarDerivative u p = ((longitudinalSlope u * p.1 : ℝ) : ℂ) +
      Complex.I * ((deriv CocoreAttachmentChart.height u * p.2 : ℝ) : ℂ) := by
  have he : p = p.1 • (1, 0) + p.2 • (0, 1) := by ext <;> simp
  rw [he, map_add, map_smul, map_smul]
  apply Complex.ext <;>
    simp [(planarDerivative_first u).1, (planarDerivative_first u).2,
      (planarDerivative_second u).1, (planarDerivative_second u).2] <;> ring

def jacobian (u : ℝ) : ℝ := longitudinalSlope u * deriv CocoreAttachmentChart.height u

theorem jacobian_lower_bound (u : ℝ) : (15/256:ℝ) ≤ jacobian u := by
  have ha : (15/8:ℝ) ≤ -longitudinalSlope u := by linarith [longitudinalSlope_le u]
  have hb : (1/32:ℝ) ≤ -deriv CocoreAttachmentChart.height u := by
    linarith [CocoreAttachmentChart.deriv_height_le u]
  have h := mul_le_mul ha hb (by norm_num : (0:ℝ) ≤ 1/32) (by linarith : 0 ≤ -longitudinalSlope u)
  dsimp [jacobian]
  nlinarith

theorem jacobian_pos (u : ℝ) : 0 < jacobian u :=
  (by norm_num : (0:ℝ) < 15/256).trans_le (jacobian_lower_bound u)

theorem injective_planarDerivative (u : ℝ) : Function.Injective (planarDerivative u) := by
  have ha := (longitudinalSlope_neg u).ne
  have hb := (CocoreAttachmentChart.deriv_height_neg u).ne
  have hker (p : PlanarSource) (hp : planarDerivative u p = 0) : p = 0 := by
    rw [planarDerivative_apply] at hp
    have hx := congrArg Complex.re hp
    have hy := congrArg Complex.im hp
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero,
      Complex.zero_re] at hx
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.zero_im] at hy
    exact Prod.ext ((mul_eq_zero.mp hx).resolve_left ha) ((mul_eq_zero.mp hy).resolve_left hb)
  intro p q hpq
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, hpq, sub_self]

theorem bijective_planarDerivative (u : ℝ) : Function.Bijective (planarDerivative u) := by
  have hi := injective_planarDerivative u
  have hd : Module.finrank ℝ PlanarSource = Module.finrank ℝ Plane := by
    simp [PlanarSource, Complex.finrank_real_complex]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

def planarDerivativeEquiv (u : ℝ) : PlanarSource ≃L[ℝ] Plane :=
  ContinuousLinearEquiv.ofBijective (planarDerivative u)
    (LinearMap.ker_eq_bot.mpr (bijective_planarDerivative u).1)
    (LinearMap.range_eq_top.mpr (bijective_planarDerivative u).2)

@[simp] theorem planarDerivativeEquiv_apply (u : ℝ) (p : PlanarSource) :
    planarDerivativeEquiv u p = planarDerivative u p := rfl

/-- Actual inverse-function chart at every point of the full middle face. -/
def localChart (u : ℝ) : OpenPartialHomeomorph PlanarSource Plane :=
  (hasStrictFDerivAt_planarMap u).toOpenPartialHomeomorph planarMap
    (f' := planarDerivativeEquiv u)

@[simp] theorem localChart_apply (u : ℝ) (p : PlanarSource) :
    localChart u p = gamma p.1 p.2 := rfl

theorem center_mem_localChart_source (u : ℝ) : (1/2, u) ∈ (localChart u).source :=
  (hasStrictFDerivAt_planarMap u).mem_toOpenPartialHomeomorph_source
    (f' := planarDerivativeEquiv u)

theorem center_mem_localChart_target (u : ℝ) :
    Complex.I * (CocoreAttachmentChart.height u : ℂ) ∈ (localChart u).target := by
  simpa only [localChart_apply, gamma_midpoint] using
    (localChart u).map_source (center_mem_localChart_source u)

theorem localChart_symm_center (u : ℝ) :
    (localChart u).symm (Complex.I * (CocoreAttachmentChart.height u : ℂ)) = (1/2, u) := by
  rw [← gamma_midpoint, ← localChart_apply u (1/2, u)]
  exact (localChart u).left_inv (center_mem_localChart_source u)

theorem localChart_symm_gamma (u : ℝ) (p : PlanarSource) (hp : p ∈ (localChart u).source) :
    (localChart u).symm (gamma p.1 p.2) = p :=
  (localChart u).left_inv hp

theorem gamma_localChart_symm (u : ℝ) (z : Plane) (hz : z ∈ (localChart u).target) :
    gamma ((localChart u).symm z).1 ((localChart u).symm z).2 = z :=
  (localChart u).right_inv hz

theorem isOpenEmbedding_localChart (u : ℝ) :
    IsOpenEmbedding (fun p : (localChart u).source => gamma p.1.1 p.1.2) :=
  (localChart u).isOpenEmbedding_restrict

theorem exists_openEmbedding (u : ℝ) :
    ∃ U : Set PlanarSource, IsOpen U ∧ (1/2, u) ∈ U ∧
      IsOpenEmbedding (fun p : U => gamma p.1.1 p.1.2) :=
  ⟨(localChart u).source, (localChart u).open_source,
    center_mem_localChart_source u, isOpenEmbedding_localChart u⟩

end Poincare4D.CutFacePlanarChart
