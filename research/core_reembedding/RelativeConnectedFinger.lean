import ConnectedFingerModel
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A compactly source-supported pair birth on ONE connected source plane.
The cutoff is constant on every possible new double fiber.  Smooth regularity
at every time, exact fibers and actual ordered derivatives are derived from
these maps.  No global complement pi-one conclusion is included. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.RelativeConnectedFinger
open Set Metric Topology KinkyPlumbing Filter
open scoped ContDiff Manifold

def cutoffX : ContDiffBump (0 : ℝ) where
  rIn := 5 / 4
  rOut := 3 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def cutoffY : ContDiffBump (0 : ℝ) where
  rIn := 1 / 64
  rOut := 1 / 32
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def a : ℝ := (1 / 128) ^ 2

theorem a_pos : 0 < a := by norm_num [a]

def weight (z : Plane) : ℝ := cutoffX z.re * cutoffY z.im

def map (t : ℝ) (z : Plane) : Ambient :=
  (((z.re ^ 2 : ℝ) : Plane) + (z.im : Plane) * Complex.I,
    ((z.re * (z.re ^ 2 - 1) : ℝ) : Plane) +
      ((z.re * (z.im ^ 2 + a - (t + a) * weight z) : ℝ) : Plane) * Complex.I)

theorem contDiff_weight : ContDiff ℝ ∞ weight :=
  (cutoffX.contDiff.comp Complex.reCLM.contDiff).mul
    (cutoffY.contDiff.comp Complex.imCLM.contDiff)

theorem contDiff_joint : ContDiff ℝ ∞ (fun p : ℝ × Plane => map p.1 p.2) := by
  let hr : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2.re) :=
    Complex.reCLM.contDiff.comp contDiff_snd
  let hi : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2.im) :=
    Complex.imCLM.contDiff.comp contDiff_snd
  exact ((Complex.ofRealCLM.contDiff.comp (hr.pow 2)).add
    ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const)).prodMk
    ((Complex.ofRealCLM.contDiff.comp (hr.mul ((hr.pow 2).sub contDiff_const))).add
      ((Complex.ofRealCLM.contDiff.comp (hr.mul (((hi.pow 2).add contDiff_const).sub
        ((contDiff_fst.add contDiff_const).mul (contDiff_weight.comp contDiff_snd))))).mul contDiff_const))

theorem map_initial (z : Plane) : map (-a) z = ConnectedFinger.map (-a) z := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [map, ConnectedFinger.map, -Complex.ofReal_pow]

theorem contDiff_map (t : ℝ) : ContDiff ℝ ∞ (map t) :=
  contDiff_joint.comp (contDiff_const.prodMk contDiff_id)

theorem weight_nonneg (z : Plane) : 0 ≤ weight z :=
  mul_nonneg cutoffX.nonneg cutoffY.nonneg

theorem weight_le_one (z : Plane) : weight z ≤ 1 := by
  exact (mul_le_mul_of_nonneg_right cutoffX.le_one cutoffY.nonneg).trans
    (by simpa using (cutoffY.le_one (x := z.im)))

private theorem cutoffX_one {x : ℝ} (hx : x = 1 ∨ x = -1) : cutoffX x = 1 := by
  apply cutoffX.one_of_mem_closedBall
  rcases hx with rfl | rfl <;> norm_num [cutoffX]

/-- On the plateau the whole map agrees, including all transverse coordinates. -/
theorem map_eq_polynomial {t : ℝ} {z : Plane}
    (hx : |z.re| ≤ 5 / 4) (hy : |z.im| ≤ 1 / 64) :
    map t z = ConnectedFinger.map t z := by
  have hcx : cutoffX z.re = 1 := cutoffX.one_of_mem_closedBall (by simpa [cutoffX] using hx)
  have hcy : cutoffY z.im = 1 := cutoffY.one_of_mem_closedBall (by simpa [cutoffY] using hy)
  apply Prod.ext <;> apply Complex.ext <;>
    simp [map, ConnectedFinger.map, weight, hcx, hcy, pow_two]

theorem map_eventually_eq_polynomial {t : ℝ} {z : Plane}
    (hx : |z.re| < 5 / 4) (hy : |z.im| < 1 / 64) :
    map t =ᶠ[𝓝 z] ConnectedFinger.map t := by
  have h : IsOpen {v : Plane | |v.re| < 5 / 4 ∧ |v.im| < 1 / 64} :=
    (isOpen_lt Complex.continuous_re.abs continuous_const).inter
      (isOpen_lt Complex.continuous_im.abs continuous_const)
  filter_upwards [h.mem_nhds ⟨hx, hy⟩] with v hv
  exact map_eq_polynomial hv.1.le hv.2.le

/-- Exact global fibers, before imposing a small positive parameter. -/
theorem map_eq_iff (t : ℝ) (z v : Plane) : map t z = map t v ↔
    z = v ∨ (z.im = v.im ∧ z.im ^ 2 + a = (t + a) * cutoffY z.im ∧
      ((z.re = 1 ∧ v.re = -1) ∨ (z.re = -1 ∧ v.re = 1))) := by
  constructor
  · intro h
    have hsq : z.re ^ 2 = v.re ^ 2 := by
      simpa only [map, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
        using congrArg (fun p : Ambient => p.1.re) h
    have hy : z.im = v.im := by
      simpa only [map, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
        using congrArg (fun p : Ambient => p.1.im) h
    have hc : z.re * (z.re ^ 2 - 1) = v.re * (v.re ^ 2 - 1) := by
      simpa only [map, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
        using congrArg (fun p : Ambient => p.2.re) h
    by_cases he : z.re = v.re
    · exact Or.inl (Complex.ext he hy)
    have hn : z.re = -v.re := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left he
    have hx : z.re ≠ 0 := by intro hz; apply he; linarith
    have hvn : v.re = -z.re := by linarith
    have hzero : z.re * (z.re ^ 2 - 1) = 0 := by
      rw [hvn] at hc
      linear_combination (1 / 2 : ℝ) * hc
    have hsq1 : z.re ^ 2 = 1 := by
      have hh := (mul_eq_zero.mp hzero).resolve_left hx
      linarith
    have hc1 : z.re = 1 ∨ z.re = -1 := by
      exact sq_eq_one_iff.mp hsq1
    have hc2 : v.re = 1 ∨ v.re = -1 := by
      rcases hc1 with h | h <;> simp [hvn, h]
    have hd := congrArg (fun p : Ambient => p.2.im) h
    have hcx := cutoffX_one hc1
    have hcv := cutoffX_one hc2
    simp only [map, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero,
      zero_add, weight, hcx, hcv, one_mul, ← hy] at hd
    rw [hvn] at hd
    have htime : z.im ^ 2 + a = (t + a) * cutoffY z.im := by
      have hh : z.re * (z.im ^ 2 + a - (t + a) * cutoffY z.im) = 0 := by
        linear_combination (1 / 2 : ℝ) * hd
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hx)
    refine Or.inr ⟨hy, htime, ?_⟩
    rcases hc1 with hh | hh
    · exact Or.inl ⟨hh, by linarith⟩
    · exact Or.inr ⟨hh, by linarith⟩
  · rintro (rfl | ⟨hy, ht, hh | hh⟩)
    · rfl
    all_goals
      apply Prod.ext <;> apply Complex.ext <;>
        simp only [map, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_add, sub_self, weight, hh.1, hh.2,
          cutoffX_one (Or.inl rfl), cutoffX_one (Or.inr rfl), one_mul, ← hy, ht] <;> ring

theorem injective_before {t : ℝ} (ht : t < 0) : Function.Injective (map t) := by
  intro z v h
  rcases (map_eq_iff t z v).mp h with he | he
  · exact he
  have h0 := cutoffY.nonneg (x := z.im)
  have h1 := cutoffY.le_one (x := z.im)
  have h := he.2.1
  by_cases hta : 0 ≤ t + a
  · have hprod : (t + a) * cutoffY z.im ≤ t + a := by nlinarith
    nlinarith [sq_nonneg z.im]
  · have hprod : (t + a) * cutoffY z.im ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hta) h0
    nlinarith [sq_nonneg z.im, a_pos]

theorem positive_fibers {s : ℝ} (hs0 : 0 < s) (hs : s < 1 / 64) (z v : Plane) :
    map (s ^ 2) z = map (s ^ 2) v ↔
      z = v ∨ (z.im = v.im ∧ (z.im = s ∨ z.im = -s) ∧
        ((z.re = 1 ∧ v.re = -1) ∨ (z.re = -1 ∧ v.re = 1))) := by
  rw [map_eq_iff]
  constructor
  · rintro (he | ⟨hy, ht, hp⟩)
    · exact Or.inl he
    right
    have hle := cutoffY.le_one (x := z.im)
    have hprod : (s ^ 2 + a) * cutoffY z.im ≤ s ^ 2 + a := by nlinarith [a_pos, sq_nonneg s]
    have hb : |z.im| ≤ s := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hc : cutoffY z.im = 1 := cutoffY.one_of_mem_closedBall (by
      simpa [cutoffY] using hb.trans hs.le)
    rw [hc, mul_one] at ht
    have he : z.im ^ 2 = s ^ 2 := by linarith
    exact ⟨hy, sq_eq_sq_iff_eq_or_eq_neg.mp he, hp⟩
  · rintro (he | ⟨hy, h | h, hp⟩)
    · exact Or.inl he
    all_goals
      right
      have hc : cutoffY z.im = 1 := cutoffY.one_of_mem_closedBall (by
        simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, cutoffY, h,
          abs_neg, abs_of_pos hs0]
        exact hs.le)
      exact ⟨hy, by rw [hc]; simp [h], hp⟩

/-- The entire source exterior, including a neighborhood of the radius-two
boundary, is fixed at every time. -/
theorem fixed_off_rectangle (t : ℝ) {z : Plane}
    (hz : 3 / 2 ≤ |z.re| ∨ 1 / 32 ≤ |z.im|) : map t z = map (-a) z := by
  have hc : weight z = 0 := by
    rcases hz with hx | hy
    · rw [weight, cutoffX.zero_of_le_dist (by simpa [cutoffX] using hx), zero_mul]
    · rw [weight, cutoffY.zero_of_le_dist (by simpa [cutoffY] using hy), mul_zero]
  simp [map, hc]

theorem fixed_of_norm_ge (t : ℝ) {z : Plane} (hz : 7 / 4 ≤ ‖z‖) : map t z = map (-a) z := by
  apply fixed_off_rectangle t
  by_contra hn
  simp only [not_or, not_le] at hn
  have hre := abs_lt.mp hn.1
  have him := abs_lt.mp hn.2
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg z]

/-- A real smooth perturbation in only the last real coordinate. -/
def sourceWeight (z : Plane) : ℝ := z.re * weight z

def verticalDerivative (t : ℝ) (z : Plane) : Plane →L[ℝ] Ambient :=
  (0 : Plane →L[ℝ] Plane).prod
    ((NormalSectionLocalIndices.complexMul Complex.I).comp
      (Complex.ofRealCLM.comp ((t + a) • fderiv ℝ sourceWeight z)))

def derivative (t : ℝ) (z : Plane) : Plane →L[ℝ] Ambient :=
  ConnectedFinger.derivative (-a) z - verticalDerivative t z

theorem hasFDerivAt_map (t : ℝ) (z : Plane) : HasFDerivAt (map t) (derivative t z) z := by
  have hq : ContDiff ℝ ∞ sourceWeight := Complex.reCLM.contDiff.mul contDiff_weight
  have hv := (hasFDerivAt_const (0 : Plane) z).prodMk
    ((Complex.ofRealCLM.hasFDerivAt.comp z
      ((hq.differentiable (by simp) z).hasFDerivAt.const_mul (t + a))).mul_const Complex.I)
  convert (ConnectedFinger.hasFDerivAt_map (-a) z).sub hv using 1
  · funext v
    apply Prod.ext <;> apply Complex.ext
    all_goals simp [map, ConnectedFinger.map, sourceWeight]
    ring
  · ext u <;> simp [derivative, verticalDerivative, NormalSectionLocalIndices.complexMul]
    all_goals ring

@[simp] theorem fderiv_map (t : ℝ) (z : Plane) : fderiv ℝ (map t) z = derivative t z :=
  (hasFDerivAt_map t z).fderiv

theorem injective_derivative (t : ℝ) (z : Plane) : Function.Injective (derivative t z) := by
  intro u v h
  have h1 := congrArg (fun p : Ambient => p.1.re) h
  have h2 := congrArg (fun p : Ambient => p.1.im) h
  have h3 := congrArg (fun p : Ambient => p.2.re) h
  change (((ConnectedFinger.derivative (-a) z) u).1 - 0).re =
    (((ConnectedFinger.derivative (-a) z) v).1 - 0).re at h1
  change (((ConnectedFinger.derivative (-a) z) u).1 - 0).im =
    (((ConnectedFinger.derivative (-a) z) v).1 - 0).im at h2
  simp only [sub_zero, ConnectedFinger.derivative_fst_re] at h1
  simp only [sub_zero, ConnectedFinger.derivative_fst_im] at h2
  change (((ConnectedFinger.derivative (-a) z) u).2 -
    Complex.I * (((t + a) * (fderiv ℝ sourceWeight z) u : ℝ) : Plane)).re =
    (((ConnectedFinger.derivative (-a) z) v).2 -
    Complex.I * (((t + a) * (fderiv ℝ sourceWeight z) v : ℝ) : Plane)).re at h3
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, sub_zero,
    ConnectedFinger.derivative_snd_re] at h3
  apply Complex.ext _ h2
  by_cases hz : z.re = 0
  · simpa [hz] using h3
  · exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hz) h1

theorem isImmersionAt_map (t : ℝ) (z : Plane) :
    _root_.Manifold.IsImmersionAt 𝓘(ℝ, Plane) 𝓘(ℝ, Ambient) ∞ (map t) z := by
  apply DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_mfderiv
    (by simp) (contDiff_map t).contMDiff z
  rw [mfderiv_eq_fderiv, fderiv_map]
  exact (NormedSpace.fromTangentSpace (map t z)).symm.injective.comp
    ((injective_derivative t z).comp (NormedSpace.fromTangentSpace z).injective)

/-- Germ equality derives the real frame from the actual cutoff map. -/
theorem fderiv_at_pair {s : ℝ} (hs : |s| < 1 / 64) (positive : Bool) :
    fderiv ℝ (map (s ^ 2)) (if positive then ConnectedFinger.positiveSource s else
      ConnectedFinger.negativeSource s) =
    fderiv ℝ (ConnectedFinger.map (s ^ 2))
      (if positive then ConnectedFinger.positiveSource s else ConnectedFinger.negativeSource s) := by
  apply Filter.EventuallyEq.fderiv_eq
  apply map_eventually_eq_polynomial
  · cases positive <;> norm_num
  · cases positive <;> simpa using hs

def crossingFrame (y : ℝ) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (map (y ^ 2)) (ConnectedFinger.positiveSource y)).coprod
    (fderiv ℝ (map (y ^ 2)) (ConnectedFinger.negativeSource y))

theorem det_crossingFrame {y : ℝ} (hy : |y| < 1 / 64) :
    (crossingFrame y).toLinearMap.det = -32 * y := by
  have hp := fderiv_at_pair hy true
  have hn := fderiv_at_pair hy false
  simp only [↓reduceIte, Bool.false_eq_true] at hp hn
  rw [crossingFrame, hp, hn]
  exact ConnectedFinger.det_crossingFrame y

end Poincare4D.CoreReembedding.RelativeConnectedFinger
