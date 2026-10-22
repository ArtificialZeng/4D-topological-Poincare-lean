import SourceSaturationTarget
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped ContDiff
namespace Poincare4D.NativeInteriorWorkingRegion

/-- Smooth polynomial squared radius, including at the origin. -/
def squaredRadius (z : ℂ) : ℝ := z.re^2 + z.im^2

def radialCutoff (a b s : ℝ) : ℝ := Real.smoothTransition ((s-a)/(b-a))

def radialRadicand (a b s : ℝ) : ℝ :=
  1-radialCutoff a b s + radialCutoff a b s * (a/s)

def radialFactor (a b s : ℝ) : ℝ := Real.sqrt (radialRadicand a b s)

/-- Defined on the whole plane. The cutoff makes the apparent division by
squared radius locally irrelevant near zero. -/
def radialSaturation (a b : ℝ) (z : ℂ) : ℂ :=
  radialFactor a b (squaredRadius z) • z

theorem norm_sq_squaredRadius (z : ℂ) : ‖z‖^2=squaredRadius z := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  dsimp [squaredRadius]
  ring

theorem squaredRadius_nonneg (z : ℂ) : 0 ≤ squaredRadius z := by
  rw [←norm_sq_squaredRadius]
  exact sq_nonneg _

theorem squaredRadius_smooth : ContDiff ℝ ∞ squaredRadius :=
  (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

theorem radialCutoff_smooth (a b : ℝ) : ContDiff ℝ ∞ (radialCutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b-a))

theorem radialCutoff_bounds (a b s : ℝ) : radialCutoff a b s ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem radialCutoff_zero (a b s : ℝ) (hab : a<b) (hs : s ≤ a) :
    radialCutoff a b s=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (by linarith)

theorem radialCutoff_one (a b s : ℝ) (hab : a<b) (hs : b ≤ s) :
    radialCutoff a b s=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  linarith

theorem radialRadicand_one (a b s : ℝ) (hab : a<b) (hs : s ≤ a) :
    radialRadicand a b s=1 := by
  simp only [radialRadicand,radialCutoff_zero a b s hab hs,sub_zero,zero_mul,add_zero]

theorem radialFactor_one (a b s : ℝ) (hab : a<b) (hs : s ≤ a) :
    radialFactor a b s=1 := by
  rw [radialFactor,radialRadicand_one a b s hab hs,Real.sqrt_one]

theorem radialSaturation_eq_id (a b : ℝ) (hab : a<b) (z : ℂ)
    (hz : squaredRadius z ≤ a) : radialSaturation a b z=z := by
  rw [radialSaturation,radialFactor_one a b _ hab hz,one_smul]

theorem radialRadicand_pos (a b s : ℝ) (ha : 0<a) (hab : a<b)
    (_hs : 0 ≤ s) : 0<radialRadicand a b s := by
  by_cases hsa : s ≤ a
  · rw [radialRadicand_one a b s hab hsa]
    norm_num
  · have hspos : 0<s := by linarith
    have hc := radialCutoff_bounds a b s
    change 0<1-radialCutoff a b s + radialCutoff a b s*(a/s)
    by_cases hcp : 0<radialCutoff a b s
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hc.2) (mul_pos hcp (div_pos ha hspos))
    · have hc0 : radialCutoff a b s=0 := by linarith [hc.1]
      rw [hc0]
      norm_num

/-- The exact convex combination governing the true output squared norm. -/
theorem radialRadicand_mul (a b s : ℝ) (ha : 0<a) (hab : a<b) :
    radialRadicand a b s*s=(1-radialCutoff a b s)*s+radialCutoff a b s*a := by
  by_cases hs : s=0
  · subst s
    rw [radialCutoff_zero a b 0 hab ha.le]
    simp
  · unfold radialRadicand
    calc
      (1-radialCutoff a b s+radialCutoff a b s*(a/s))*s =
          (1-radialCutoff a b s)*s+radialCutoff a b s*((a/s)*s) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hs]

theorem radialSaturation_norm_sq (a b : ℝ) (ha : 0<a) (hab : a<b) (z : ℂ) :
    ‖radialSaturation a b z‖^2 =
      (1-radialCutoff a b (squaredRadius z))*squaredRadius z +
        radialCutoff a b (squaredRadius z)*a := by
  rw [radialSaturation,norm_smul]
  unfold radialFactor
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (radialRadicand_pos a b _ ha hab (squaredRadius_nonneg z)).le,
    norm_sq_squaredRadius]
  exact radialRadicand_mul a b _ ha hab

/-- Global smoothness is proved, including at zero, by a genuine open
identity neighborhood there and the positive square-root formula elsewhere. -/
theorem radialSaturation_smooth (a b : ℝ) (ha : 0<a) (hab : a<b) :
    ContDiff ℝ ∞ (radialSaturation a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hsmall : squaredRadius z<a
  · have ho : IsOpen {w : ℂ | squaredRadius w<a} :=
      isOpen_lt squaredRadius_smooth.continuous continuous_const
    have he : radialSaturation a b =ᶠ[𝓝 z] id := by
      filter_upwards [ho.mem_nhds hsmall] with w hw
      exact radialSaturation_eq_id a b hab w hw.le
    exact contDiffAt_id.congr_of_eventuallyEq he
  · have hspos : 0<squaredRadius z := by linarith
    have hs := squaredRadius_smooth.contDiffAt (x:=z)
    have hc := (radialCutoff_smooth a b).contDiffAt.comp z hs
    have hr : ContDiffAt ℝ ∞ (fun w : ℂ => radialRadicand a b (squaredRadius w)) z :=
      (contDiffAt_const.sub hc).add (hc.mul (contDiffAt_const.div hs hspos.ne'))
    have hf := hr.sqrt (radialRadicand_pos a b _ ha hab (squaredRadius_nonneg z)).ne'
    exact hf.smul contDiffAt_id

end Poincare4D.NativeInteriorWorkingRegion
