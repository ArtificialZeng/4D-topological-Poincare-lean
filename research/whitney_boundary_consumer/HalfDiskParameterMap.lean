import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! A whole-plane map whose restriction to the closed unit disk is the
vertical half-disk parametrization. Only the two actual source corners are
excluded from its global smoothness statement. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter
open Set Filter Metric Topology
open scoped ContDiff

def corners : Set ℂ := {-1, 1}
def height (z : ℂ) : ℝ := 1 - z.re ^ 2
def rootSize (z : ℂ) : ℝ := Real.sqrt (height z ^ 2 + z.im ^ 4)
def theta (z : ℂ) : ℝ := Real.smoothTransition (3 * height z / rootSize z - 1)
def radicand (z : ℂ) : ℝ := theta z * height z + (1 - theta z) * (2 * rootSize z)
def phi (z : ℂ) : ℂ := ⟨z.re, (z.im + Real.sqrt (radicand z)) / 2⟩
def vertical (z : ℂ) : ℂ := ⟨z.re, (z.im + Real.sqrt (height z)) / 2⟩

theorem continuous_height : Continuous height := by unfold height; fun_prop
theorem contDiff_height : ContDiff ℝ ∞ height :=
  contDiff_const.sub (Complex.reCLM.contDiff.pow 2)
theorem continuous_rootSize : Continuous rootSize :=
  Real.continuous_sqrt.comp ((continuous_height.pow 2).add (Complex.continuous_im.pow 4))

theorem rootSize_nonneg (z : ℂ) : 0 ≤ rootSize z := Real.sqrt_nonneg _

theorem rootSize_sq (z : ℂ) : rootSize z ^ 2 = height z ^ 2 + z.im ^ 4 :=
  Real.sq_sqrt (by positivity)

theorem height_le_rootSize (z : ℂ) : height z ≤ rootSize z := by
  have hs := rootSize_sq z
  have hn := rootSize_nonneg z
  nlinarith [sq_nonneg (z.im ^ 2)]

theorem rootSize_eq_zero_iff (z : ℂ) : rootSize z = 0 ↔ z ∈ corners := by
  constructor
  · intro hz
    have hs := rootSize_sq z
    rw [hz] at hs
    have hi4 : z.im ^ 4 = 0 := by nlinarith [sq_nonneg (height z), sq_nonneg (z.im ^ 2)]
    have hi : z.im = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hi4
    have hh : height z = 0 := by nlinarith
    have hx : (z.re - 1) * (z.re + 1) = 0 := by dsimp [height] at hh; nlinarith
    rcases mul_eq_zero.mp hx with hx | hx
    · have hr : z.re = 1 := by linarith
      have he : z = 1 := Complex.ext (by simpa using hr) (by simpa using hi)
      simp [corners, he]
    · have hr : z.re = -1 := by linarith
      have he : z = -1 := Complex.ext (by simpa using hr) (by simpa using hi)
      simp [corners, he]
  · intro hz
    simp only [corners, mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> norm_num [rootSize, height]

theorem rootSize_pos {z : ℂ} (hz : z ∉ corners) : 0 < rootSize z :=
  lt_of_le_of_ne (rootSize_nonneg z) (Ne.symm (fun h => hz ((rootSize_eq_zero_iff z).mp h)))

theorem theta_nonneg (z : ℂ) : 0 ≤ theta z := Real.smoothTransition.nonneg _
theorem theta_le_one (z : ℂ) : theta z ≤ 1 := Real.smoothTransition.le_one _

theorem theta_eq_zero_of_height_nonpos {z : ℂ} (hz : height z ≤ 0) : theta z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hh : 3 * height z / rootSize z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (rootSize_nonneg z)
  linarith

theorem radicand_nonneg (z : ℂ) : 0 ≤ radicand z := by
  by_cases hh : height z ≤ 0
  · rw [radicand, theta_eq_zero_of_height_nonpos hh]
    simpa only [zero_mul, sub_zero, one_mul, zero_add] using
      mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (rootSize_nonneg z)
  · exact add_nonneg (mul_nonneg (theta_nonneg z) (le_of_not_ge hh))
      (mul_nonneg (sub_nonneg.mpr (theta_le_one z)) (by positivity [rootSize_nonneg z]))

theorem radicand_le_two_rootSize (z : ℂ) : radicand z ≤ 2 * rootSize z := by
  have hh := height_le_rootSize z
  have hd := rootSize_nonneg z
  have ht := theta_nonneg z
  have hm : theta z * (height z - 2 * rootSize z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ht (by linarith)
  dsimp [radicand]
  nlinarith

theorem radicand_pos {z : ℂ} (hz : z ∉ corners) : 0 < radicand z := by
  have hd := rootSize_pos hz
  by_cases hh : height z ≤ 0
  · rw [radicand, theta_eq_zero_of_height_nonpos hh]
    simpa only [zero_mul, sub_zero, one_mul, zero_add] using
      mul_pos (by norm_num : (0 : ℝ) < 2) hd
  · have hhpos : 0 < height z := lt_of_not_ge hh
    by_cases ht : theta z = 1
    · simp [radicand, ht, hhpos]
    · have htlt : theta z < 1 := lt_of_le_of_ne (theta_le_one z) ht
      exact add_pos_of_nonneg_of_pos (mul_nonneg (theta_nonneg z) hhpos.le)
        (mul_pos (sub_pos.mpr htlt) (by positivity))

theorem contDiffAt_rootSize {z : ℂ} (hz : z ∉ corners) : ContDiffAt ℝ ∞ rootSize z := by
  have harg : ContDiff ℝ ∞ (fun w : ℂ => height w ^ 2 + w.im ^ 4) := by
    exact (contDiff_height.pow 2).add (Complex.imCLM.contDiff.pow 4)
  apply harg.contDiffAt.sqrt
  intro he
  apply hz
  apply (rootSize_eq_zero_iff z).mp
  simp [rootSize, he]

theorem contDiffAt_theta {z : ℂ} (hz : z ∉ corners) : ContDiffAt ℝ ∞ theta z :=
  Real.smoothTransition.contDiffAt.comp z
    (((contDiffAt_const.mul contDiff_height.contDiffAt).div
      (contDiffAt_rootSize hz) (ne_of_gt (rootSize_pos hz))).sub contDiffAt_const)

theorem contDiffAt_radicand {z : ℂ} (hz : z ∉ corners) : ContDiffAt ℝ ∞ radicand z :=
  ((contDiffAt_theta hz).mul contDiff_height.contDiffAt).add
    ((contDiffAt_const.sub (contDiffAt_theta hz)).mul
      (contDiffAt_const.mul (contDiffAt_rootSize hz)))

theorem continuous_radicand : Continuous radicand := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ corners
  · have hd : rootSize z = 0 := (rootSize_eq_zero_iff z).mpr hz
    have ht : radicand z = 0 := by
      have hn := radicand_nonneg z
      have hb := radicand_le_two_rootSize z
      rw [hd] at hb
      linarith
    have hlim : Tendsto (fun w : ℂ => 2 * rootSize w) (𝓝 z) (𝓝 0) := by
      have hc : ContinuousAt (fun w : ℂ => 2 * rootSize w) z :=
        ((continuous_const : Continuous (fun _ : ℂ => (2 : ℝ))).mul continuous_rootSize).continuousAt
      change Tendsto (fun w : ℂ => 2 * rootSize w) (𝓝 z) (𝓝 (2 * rootSize z)) at hc
      simpa only [hd, mul_zero] using hc
    have hs := squeeze_zero radicand_nonneg radicand_le_two_rootSize hlim
    change Tendsto radicand (𝓝 z) (𝓝 (radicand z))
    rw [ht]
    exact hs
  · exact (contDiffAt_radicand hz).continuousAt

theorem continuous_phi : Continuous phi := by
  have hy : Continuous (fun z : ℂ => (z.im + Real.sqrt (radicand z)) / 2) := by
    exact (Complex.continuous_im.add (Real.continuous_sqrt.comp continuous_radicand)).div_const 2
  convert (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp hy).mul
      (continuous_const : Continuous (fun _ : ℂ => Complex.I))) using 1
  funext z
  apply Complex.ext <;> simp [phi]

theorem contDiffAt_phi {z : ℂ} (hz : z ∉ corners) : ContDiffAt ℝ ∞ phi z := by
  have hy : ContDiffAt ℝ ∞ (fun w : ℂ => (w.im + Real.sqrt (radicand w)) / 2) z :=
    (Complex.imCLM.contDiff.contDiffAt.add
      ((contDiffAt_radicand hz).sqrt (ne_of_gt (radicand_pos hz)))).div_const 2
  have hx : ContDiffAt ℝ ∞ (fun w : ℂ => (w.re : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z Complex.reCLM.contDiff.contDiffAt
  have hc : ContDiffAt ℝ ∞ (fun w : ℂ => (((w.im + Real.sqrt (radicand w)) / 2 : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hy
  convert hx.add (hc.mul (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℂ => Complex.I) z)) using 1
  funext w
  apply Complex.ext <;> simp [phi]

theorem contDiffOn_phi : ContDiffOn ℝ ∞ phi cornersᶜ :=
  fun _ hz => (contDiffAt_phi hz).contDiffWithinAt

theorem height_ge_im_sq_of_mem_closedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    z.im ^ 2 ≤ height z := by
  have hn := mem_closedBall_zero_iff.mp hz
  have hs := Complex.sq_norm z
  dsimp [Complex.normSq, height] at *
  nlinarith [norm_nonneg z]

theorem height_pos_of_mem_closedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hne : z ∉ corners) : 0 < height z := by
  have hh := height_ge_im_sq_of_mem_closedBall hz
  have hn : 0 ≤ height z := (sq_nonneg z.im).trans hh
  by_contra hnot
  have he : height z = 0 := le_antisymm (le_of_not_gt hnot) hn
  have hi : z.im = 0 := by nlinarith
  apply hne
  apply (rootSize_eq_zero_iff z).mp
  simp [rootSize, he, hi]

theorem transition_argument_gt_one_of_mem_closedBall {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) (hne : z ∉ corners) :
    1 < 3 * height z / rootSize z - 1 := by
  have hh := height_pos_of_mem_closedBall hz hne
  have hy := height_ge_im_sq_of_mem_closedBall hz
  have hd := rootSize_pos hne
  have hs := rootSize_sq z
  have hy4 : z.im ^ 4 ≤ height z ^ 2 := by
    have hm := mul_nonneg (sub_nonneg.mpr hy) (add_nonneg hh.le (sq_nonneg z.im))
    nlinarith
  have hsq : rootSize z ^ 2 < ((3 / 2 : ℝ) * height z) ^ 2 := by
    nlinarith [sq_pos_of_pos hh]
  have hlt : rootSize z < (3 / 2 : ℝ) * height z :=
    (sq_lt_sq₀ hd.le (by positivity)).mp hsq
  have hdiv : 2 < 3 * height z / rootSize z := (lt_div_iff₀ hd).mpr (by linarith)
  linarith

theorem phi_eventuallyEq_vertical {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hne : z ∉ corners) : phi =ᶠ[𝓝 z] vertical := by
  have hc : ContinuousAt (fun w : ℂ => 3 * height w / rootSize w - 1) z :=
    ((continuous_const.mul continuous_height).continuousAt.div continuous_rootSize.continuousAt
      (ne_of_gt (rootSize_pos hne))).sub continuousAt_const
  have hgt := transition_argument_gt_one_of_mem_closedBall hz hne
  have hn : {w : ℂ | 1 < 3 * height w / rootSize w - 1} ∈ 𝓝 z :=
    hc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)
  filter_upwards [hn] with w hw
  have ht : theta w = 1 := Real.smoothTransition.one_of_one_le hw.le
  simp [phi, vertical, radicand, ht]

theorem phi_eq_vertical_of_mem_closedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    phi z = vertical z := by
  by_cases hne : z ∈ corners
  · simp only [corners, mem_insert_iff, mem_singleton_iff] at hne
    rcases hne with rfl | rfl <;> simp [phi, vertical, radicand, rootSize, height]
  · exact (phi_eventuallyEq_vertical hz hne).self_of_nhds

end Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter
