import HalfDiskSmoothExtensionTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfDiskSmoothDomainExtension
open ActualHalfDiskLensCoordinates ActualLensEdgeExchange

def cutoff (v : ℝ) : ℝ := Real.smoothTransition (4 * v + 3)
def sourceModification (z : ℂ) : ℂ := ⟨z.re, cutoff z.im * z.im⟩

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

theorem cutoff_nonneg (v : ℝ) : 0 ≤ cutoff v := Real.smoothTransition.nonneg _
theorem cutoff_le_one (v : ℝ) : cutoff v ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_zero {v : ℝ} (hv : v ≤ -(3/4:ℝ)) : cutoff v = 0 := by
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutoff_one {v : ℝ} (hv : -(1/2:ℝ) ≤ v) : cutoff v = 1 := by
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem modified_height_lower_bound (v : ℝ) : -(3/4:ℝ) ≤ cutoff v * v := by
  by_cases hlow : v ≤ -(3/4:ℝ)
  · rw [cutoff_zero hlow, zero_mul]; norm_num
  · have hv : -(3/4:ℝ) < v := lt_of_not_ge hlow
    by_cases hn : 0 ≤ v
    · exact le_trans (by norm_num : -(3/4:ℝ) ≤ 0) (mul_nonneg (cutoff_nonneg v) hn)
    · have hm := mul_le_mul_of_nonpos_right (cutoff_le_one v) (le_of_not_ge hn)
      linarith

theorem sourceModification_smooth : ContDiff ℝ ∞ sourceModification := by
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (Complex.reCLM.contDiff.prodMk
      ((cutoff_smooth.comp Complex.imCLM.contDiff).mul Complex.imCLM.contDiff))

@[simp] theorem sourceModification_re (z : ℂ) : (sourceModification z).re = z.re := rfl

theorem sourceModification_in_source (z : ℂ) : sourceModification z ∈ sourceHalfPlane := by
  change -1 < cutoff z.im * z.im
  linarith [modified_height_lower_bound z.im]

theorem sourceModification_eq {z : ℂ} (hz : -(1/2:ℝ) ≤ z.im) :
    sourceModification z = z := by
  apply Complex.ext
  · rfl
  · change cutoff z.im * z.im = z.im
    rw [cutoff_one hz, one_mul]

theorem sourceModification_eqOn : EqOn sourceModification id preservedStrip := by
  intro z hz
  exact sourceModification_eq (le_of_lt hz)

theorem preservedStrip_isOpen : IsOpen preservedStrip :=
  isOpen_lt continuous_const Complex.continuous_im

theorem upperHalfDisk_subset_strip : upperHalfDisk ⊆ preservedStrip := by
  intro z hz
  change -(1/2:ℝ) < z.im
  linarith [hz.2]

def globalLensCoordinates : ℂ → ℝ × ℝ := toLens ∘ sourceModification

def globalOriginalCoordinates : ℂ → ℝ × ℝ := sigma ∘ globalLensCoordinates

theorem globalLensCoordinates_smooth : ContDiff ℝ ∞ globalLensCoordinates := by
  exact smooth_toLens.comp_contDiff sourceModification_smooth
    sourceModification_in_source

theorem globalLensCoordinates_eqOn : EqOn globalLensCoordinates toLens preservedStrip := by
  intro z hz
  change toLens (sourceModification z) = toLens z
  rw [sourceModification_eq (le_of_lt hz)]

theorem globalOriginalCoordinates_smooth : ContDiff ℝ ∞ globalOriginalCoordinates :=
  contDiff_sigma.comp globalLensCoordinates_smooth

theorem globalOriginalCoordinates_eqOn :
    EqOn globalOriginalCoordinates originalCoordinates preservedStrip := by
  intro z hz
  exact congrArg sigma (globalLensCoordinates_eqOn hz)

theorem halfDiskSmoothDomainExtensionTarget_holds : halfDiskSmoothDomainExtensionTarget := by
  exact ⟨sourceModification, sourceModification_smooth, sourceModification_re,
    sourceModification_in_source, sourceModification_eqOn, preservedStrip_isOpen,
    upperHalfDisk_subset_strip, globalLensCoordinates_smooth, globalLensCoordinates_eqOn,
    globalOriginalCoordinates_smooth, globalOriginalCoordinates_eqOn⟩

end Poincare4D.ActualHalfDiskSmoothDomainExtension
