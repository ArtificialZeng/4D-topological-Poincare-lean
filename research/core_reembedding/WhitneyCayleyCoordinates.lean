import ConnectedWhitneyDisk

/-! Actual circle/line coordinates for the parabolic Whitney lens. This is
the geometric bridge to the existing four-dimensional Whitney isotopy in
DifferentialGeometry.Topology.Morse.Handle.Middle.Geometry.MiddleWhitney. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.WhitneyCayleyCoordinates
open Set Metric Topology KinkyPlumbing
open scoped ContDiff

def forward (s : ℝ) (z : Plane) : Plane :=
  ⟨s * z.re / (1 + z.im),
    (s * z.re / (1 + z.im)) ^ 2 + s ^ 2 * (z.im - 1) / (1 + z.im)⟩

def denominator (s : ℝ) (w : Plane) : ℝ := s ^ 2 - w.im + w.re ^ 2

def backward (s : ℝ) (w : Plane) : Plane :=
  ⟨2 * s * w.re / denominator s w,
    (s ^ 2 + w.im - w.re ^ 2) / denominator s w⟩

def source : Set Plane := {z | -1 < z.im}
def target (s : ℝ) : Set Plane := {w | w.im < w.re ^ 2 + s ^ 2}

theorem source_denominator_pos {z : Plane} (hz : z ∈ source) : 0 < 1 + z.im := by
  dsimp [source] at hz
  linarith

theorem target_denominator_pos (s : ℝ) {w : Plane} (hw : w ∈ target s) :
    0 < denominator s w := by
  dsimp [target] at hw
  dsimp [denominator]
  linarith

theorem denominator_forward (s : ℝ) {z : Plane} (hz : z ∈ source) :
    denominator s (forward s z) = 2 * s ^ 2 / (1 + z.im) := by
  have hd := ne_of_gt (source_denominator_pos hz)
  dsimp [denominator, forward]
  field_simp
  ring

theorem forward_mem_target {s : ℝ} (hs : 0 < s) {z : Plane} (hz : z ∈ source) :
    forward s z ∈ target s := by
  have hd : 0 < denominator s (forward s z) := by
    rw [denominator_forward s hz]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hs)) (source_denominator_pos hz)
  dsimp [target, denominator] at *
  linarith

theorem one_add_backward_im (s : ℝ) {w : Plane} (hw : w ∈ target s) :
    1 + (backward s w).im = 2 * s ^ 2 / denominator s w := by
  have hd := ne_of_gt (target_denominator_pos s hw)
  dsimp [backward]
  field_simp
  simp [denominator]
  ring

theorem backward_mem_source {s : ℝ} (hs : 0 < s) {w : Plane} (hw : w ∈ target s) :
    backward s w ∈ source := by
  have h : 0 < 1 + (backward s w).im := by
    rw [one_add_backward_im s hw]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hs)) (target_denominator_pos s hw)
  dsimp [source]
  linarith

theorem backward_forward {s : ℝ} (hs : 0 < s) {z : Plane} (hz : z ∈ source) :
    backward s (forward s z) = z := by
  have hd := ne_of_gt (source_denominator_pos hz)
  have hs0 := ne_of_gt hs
  apply Complex.ext
  · change 2 * s * (forward s z).re / denominator s (forward s z) = z.re
    rw [denominator_forward s hz]
    dsimp [forward]
    field_simp
  · change (s ^ 2 + (forward s z).im - (forward s z).re ^ 2) /
      denominator s (forward s z) = z.im
    rw [denominator_forward s hz]
    dsimp [forward]
    field_simp
    ring

theorem forward_backward {s : ℝ} (hs : 0 < s) {w : Plane} (hw : w ∈ target s) :
    forward s (backward s w) = w := by
  have hd := ne_of_gt (target_denominator_pos s hw)
  have hs0 := ne_of_gt hs
  have hx : (forward s (backward s w)).re = w.re := by
    change s * (backward s w).re / (1 + (backward s w).im) = w.re
    rw [one_add_backward_im s hw]
    dsimp [backward]
    field_simp
  apply Complex.ext hx
  change (forward s (backward s w)).re ^ 2 +
    s ^ 2 * ((backward s w).im - 1) / (1 + (backward s w).im) = w.im
  rw [hx, one_add_backward_im s hw]
  dsimp [backward]
  field_simp
  simp [denominator]
  ring

theorem continuousOn_forward (s : ℝ) : ContinuousOn (forward s) source := by
  have hd : ∀ z ∈ source, 1 + z.im ≠ 0 := fun z hz => ne_of_gt (source_denominator_pos hz)
  have hx : ContinuousOn (fun z : Plane => s * z.re / (1 + z.im)) source :=
    (continuous_const.mul Complex.continuous_re).continuousOn.div
    (continuous_const.add Complex.continuous_im).continuousOn hd
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hx.prodMk ((hx.pow 2).add
    ((continuous_const.mul (Complex.continuous_im.sub continuous_const)).continuousOn.div
      (continuous_const.add Complex.continuous_im).continuousOn hd)))

theorem continuousOn_backward (s : ℝ) : ContinuousOn (backward s) (target s) := by
  have hd : Continuous (denominator s) :=
    (continuous_const.sub Complex.continuous_im).add (Complex.continuous_re.pow 2)
  have hn : ∀ w ∈ target s, denominator s w ≠ 0 :=
    fun w hw => ne_of_gt (target_denominator_pos s hw)
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    (((continuous_const.mul Complex.continuous_re).continuousOn.div hd.continuousOn hn).prodMk
    (((continuous_const.add Complex.continuous_im).sub (Complex.continuous_re.pow 2)).continuousOn.div
      hd.continuousOn hn))

theorem contDiffOn_forward (s : ℝ) : ContDiffOn ℝ ∞ (forward s) source := by
  have hr : ContDiffOn ℝ ∞ (fun z : Plane => z.re) source := Complex.reCLM.contDiff.contDiffOn
  have hi : ContDiffOn ℝ ∞ (fun z : Plane => z.im) source := Complex.imCLM.contDiff.contDiffOn
  have hd : ∀ z ∈ source, 1 + z.im ≠ 0 := fun z hz => ne_of_gt (source_denominator_pos hz)
  have hx : ContDiffOn ℝ ∞ (fun z : Plane => s * z.re / (1 + z.im)) source :=
    (contDiffOn_const.mul hr).div (contDiffOn_const.add hi) hd
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
    (hx.prodMk ((hx.pow 2).add
      ((contDiffOn_const.mul (hi.sub contDiffOn_const)).div (contDiffOn_const.add hi) hd)))

theorem contDiffOn_backward (s : ℝ) : ContDiffOn ℝ ∞ (backward s) (target s) := by
  have hr : ContDiffOn ℝ ∞ (fun z : Plane => z.re) (target s) := Complex.reCLM.contDiff.contDiffOn
  have hi : ContDiffOn ℝ ∞ (fun z : Plane => z.im) (target s) := Complex.imCLM.contDiff.contDiffOn
  have hd : ContDiffOn ℝ ∞ (denominator s) (target s) :=
    (contDiffOn_const.sub hi).add (hr.pow 2)
  have hn : ∀ w ∈ target s, denominator s w ≠ 0 :=
    fun w hw => ne_of_gt (target_denominator_pos s hw)
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn
    (((contDiffOn_const.mul hr).div hd hn).prodMk
      (((contDiffOn_const.add hi).sub (hr.pow 2)).div hd hn))

def chart {s : ℝ} (hs : 0 < s) : OpenPartialHomeomorph Plane Plane where
  toFun := forward s
  invFun := backward s
  source := source
  target := target s
  map_source' := fun _ hz => forward_mem_target hs hz
  map_target' := fun _ hw => backward_mem_source hs hw
  left_inv' := fun _ hz => backward_forward hs hz
  right_inv' := fun _ hw => forward_backward hs hw
  open_source := isOpen_lt continuous_const Complex.continuous_im
  open_target := isOpen_lt Complex.continuous_im ((Complex.continuous_re.pow 2).add continuous_const)
  continuousOn_toFun := continuousOn_forward s
  continuousOn_invFun := continuousOn_backward s

theorem line_to_lower_parabola (s x : ℝ) :
    forward s (x : Plane) = (⟨s * x, (s * x) ^ 2 - s ^ 2⟩ : Plane) := by
  apply Complex.ext <;> simp [forward, sub_eq_add_neg]

theorem circle_to_upper_line (s : ℝ) {z : Plane} (hz : z.re ^ 2 + z.im ^ 2 = 1)
    (hs : z ∈ source) : (forward s z).im = 0 := by
  have hd := ne_of_gt (source_denominator_pos hs)
  dsimp [forward]
  field_simp
  nlinarith [sq_nonneg s]

theorem real_mem_target {s : ℝ} (hs : 0 < s) (r : ℝ) :
    (r : Plane) ∈ target s := by
  change 0 < r ^ 2 + s ^ 2
  exact add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_pos hs)

theorem backward_real_on_circle {s : ℝ} (hs : 0 < s) (r : ℝ) :
    (backward s (r : Plane)).re ^ 2 + (backward s (r : Plane)).im ^ 2 = 1 := by
  have hd : s ^ 2 + r ^ 2 ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hs) (sq_nonneg r))
  simp only [backward, denominator, Complex.ofReal_im, sub_zero, Complex.ofReal_re, add_zero]
  field_simp
  ring

end Poincare4D.CoreReembedding.WhitneyCayleyCoordinates
