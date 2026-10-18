import ChartImmersionMove
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A Casson finger in the coordinates of the actual two-endpoint arc chart.
The starting sheet is `(0,w)`, the exit sheet is `(1+i*u,v)`, and the disk
containing the arc is `(z,0)`. Both transverse width and longitudinal
overshoot tend to zero with the radius. This permits use inside an arbitrary
open neighborhood of the compact arc, unlike a fixed-size model. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.StraightArcCassonMove
open Set Filter Metric Topology
open scoped ContDiff
abbrev Ambient := ℂ × ℂ

def bump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℂ) where
  rIn := 2*r
  rOut := 4*r
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def weight (r : ℝ) (hr : 0 < r) (w : ℂ) : ℝ :=
  bump r hr w / (1 + Complex.normSq w)

def height (r t : ℝ) : ℝ := (1+r^2)*Real.smoothTransition t

def move (r : ℝ) (hr : 0 < r) (t : ℝ) (w : ℂ) : Ambient :=
  (((height r t * weight r hr w : ℝ) : ℂ),w)

def exitSheet (z : ℂ) : Ambient := (1+(z.re : ℂ)*Complex.I,(z.im : ℂ))

theorem denominator_pos (w : ℂ) : 0 < 1 + Complex.normSq w := by
  have := Complex.normSq_nonneg w
  positivity

theorem contDiff_weight (r : ℝ) (hr : 0 < r) : ContDiff ℝ ∞ (weight r hr) := by
  have hq : ContDiff ℝ ∞ (fun w : ℂ => Complex.normSq w) := by
    change ContDiff ℝ ∞ (fun w : ℂ => w.re*w.re+w.im*w.im)
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact (bump r hr).contDiff.div (contDiff_const.add hq)
    (fun w => (denominator_pos w).ne')

theorem contDiff_move (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => move r hr p.1 p.2) := by
  have ht : ContDiff ℝ ∞ (height r) :=
    contDiff_const.mul Real.smoothTransition.contDiff
  exact (Complex.ofRealCLM.contDiff.comp
    ((ht.comp contDiff_fst).mul ((contDiff_weight r hr).comp contDiff_snd))).prodMk contDiff_snd

theorem move_initial (r : ℝ) (hr : 0 < r) (w : ℂ) : move r hr 0 w = (0,w) := by
  simp [move,height]

theorem move_fixed (r : ℝ) (hr : 0 < r) (t : ℝ) {w : ℂ} (hw : 4*r ≤ ‖w‖) :
    move r hr t w = (0,w) := by
  have hb : bump r hr w = 0 := (bump r hr).zero_of_le_dist (by simpa [bump] using hw)
  simp [move,weight,hb]

theorem move_injective (r : ℝ) (hr : 0 < r) (t : ℝ) : Function.Injective (move r hr t) := by
  intro z w he
  exact congrArg Prod.snd he

theorem move_immersion (r : ℝ) (hr : 0 < r) (t : ℝ) (w : ℂ) :
    Function.Injective (fderiv ℝ (move r hr t) w) := by
  have hs : Differentiable ℝ (move r hr t) :=
    ((contDiff_move r hr).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hd := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp w (hs w).hasFDerivAt
  have he : (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ (move r hr t) w) =
      ContinuousLinearMap.id ℝ ℂ := by
    have h := hd.fderiv
    change fderiv ℝ (fun z : ℂ => z) w = _ at h
    simpa using h.symm
  intro u v huv
  have hh := congrArg (ContinuousLinearMap.snd ℝ ℂ ℂ) huv
  change ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ (move r hr t) w)) u =
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ (move r hr t) w)) v at hh
  simpa only [he,ContinuousLinearMap.id_apply] using hh

theorem weight_nonneg (r : ℝ) (hr : 0 < r) (w : ℂ) : 0 ≤ weight r hr w :=
  div_nonneg (bump r hr).nonneg (denominator_pos w).le

theorem weight_le_one (r : ℝ) (hr : 0 < r) (w : ℂ) : weight r hr w ≤ 1 := by
  apply (div_le_one (denominator_pos w)).mpr
  exact (bump r hr).le_one.trans (by have := Complex.normSq_nonneg w; linarith)

theorem weight_plateau (r : ℝ) (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ 2*r) :
    weight r hr w = 1/(1+Complex.normSq w) := by
  rw [weight,(bump r hr).one_of_mem_closedBall (by simpa [bump] using hw)]

theorem final_height_eq_one_iff (r : ℝ) (hr : 0 < r) (w : ℂ) :
    height r 1 * weight r hr w = 1 ↔ Complex.normSq w = r^2 := by
  have hc : height r 1 = 1+r^2 := by simp [height]
  rw [hc,weight,← mul_div_assoc]
  constructor
  · intro h
    have he : (1+r^2)*bump r hr w = 1+Complex.normSq w :=
      (div_eq_one_iff_eq (denominator_pos w).ne').mp h
    have hb := (bump r hr).le_one (x := w)
    have hq : Complex.normSq w ≤ r^2 := by
      have hm := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1+r^2 by positivity)
      nlinarith
    have hn : ‖w‖ ≤ 2*r := by
      rw [Complex.normSq_eq_norm_sq] at hq
      nlinarith [norm_nonneg w]
    rw [(bump r hr).one_of_mem_closedBall (by simpa [bump] using hn)] at he
    nlinarith
  · intro hq
    have hn : ‖w‖ ≤ 2*r := by
      rw [Complex.normSq_eq_norm_sq] at hq
      nlinarith [norm_nonneg w]
    rw [(bump r hr).one_of_mem_closedBall (by simpa [bump] using hn),hq,mul_one]
    exact div_self (by positivity)

/-- Exactly two new intersection pairs, including the cutoff transition. -/
theorem final_intersections (r : ℝ) (hr : 0 < r) (w z : ℂ) :
    move r hr 1 w = exitSheet z ↔
      (w = (r : ℂ) ∧ z = (r : ℂ)*Complex.I) ∨
      (w = (-r : ℂ) ∧ z = (-r : ℂ)*Complex.I) := by
  constructor
  · intro he
    have h₁ := congrArg (fun p : Ambient => p.1.re) he
    have h₂ := congrArg (fun p : Ambient => p.1.im) he
    have h₃ := congrArg (fun p : Ambient => p.2.re) he
    have h₄ := congrArg (fun p : Ambient => p.2.im) he
    simp only [move,exitSheet,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,mul_one,sub_zero,add_zero,zero_add] at h₁ h₂ h₃ h₄
    have hsq := (final_height_eq_one_iff r hr w).mp h₁
    have hw : w.re^2 = r^2 := by simpa [Complex.normSq_apply,h₄,pow_two] using hsq
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hw) with hw|hw
    · left
      exact ⟨Complex.ext (by simpa using hw) (by simpa using h₄),
        Complex.ext (by simpa using h₂.symm) (by simpa [← h₃] using hw)⟩
    · right
      exact ⟨Complex.ext (by simpa using hw) (by simpa using h₄),
        Complex.ext (by simpa using h₂.symm) (by simpa [← h₃] using hw)⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · have hh := (final_height_eq_one_iff r hr (r : ℂ)).mpr (by simp [Complex.normSq_apply,pow_two])
      apply Prod.ext
      · simp [move,exitSheet,hh]
      · simp [move,exitSheet]
    · have hh := (final_height_eq_one_iff r hr (-r : ℂ)).mpr (by simp [Complex.normSq_apply,pow_two])
      apply Prod.ext
      · simp [move,exitSheet,hh]
      · simp [move,exitSheet]

/-- The moved sheet is disjoint from the whole closed longitudinal disk strip
up to the exit edge: its sole intersection with the disk plane has passed
beyond the edge. -/
theorem final_avoids_disk (r : ℝ) (hr : 0 < r) (w z : ℂ) (hz : z.re ≤ 1) :
    move r hr 1 w ≠ (z,0) := by
  intro he
  have hw : w = 0 := congrArg Prod.snd he
  subst w
  have hb : bump r hr 0 = 1 := (bump r hr).one_of_mem_closedBall (by simp [bump]; positivity)
  have hh := congrArg (fun p : Ambient => p.1.re) he
  simp [move,height,weight,hb,-Complex.ofReal_pow] at hh
  nlinarith [sq_pos_of_pos hr]

theorem move_height_bounds (r : ℝ) (hr : 0 < r) (t : ℝ) (w : ℂ) :
    0 ≤ (move r hr t w).1.re ∧ (move r hr t w).1.re ≤ 1+r^2 := by
  change 0 ≤ height r t * weight r hr w ∧ height r t * weight r hr w ≤ 1+r^2
  have ht0 : 0 ≤ height r t := mul_nonneg (by positivity) (Real.smoothTransition.nonneg t)
  have ht1 : height r t ≤ 1+r^2 := by
    exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) (by positivity)).trans_eq (mul_one _)
  exact ⟨mul_nonneg ht0 (weight_nonneg r hr w),
    (mul_le_mul_of_nonneg_left (weight_le_one r hr w) ht0).trans (by simpa using ht1)⟩

def slope (r x : ℝ) : ℝ := -(2*(1+r^2)*x)/(1+x^2)^2

def movingDerivative (r x : ℝ) : ℂ →L[ℝ] Ambient :=
  ((slope r x) • (Complex.ofRealCLM.comp Complex.reCLM)).prod (ContinuousLinearMap.id ℝ ℂ)

def exitDerivative : ℂ →L[ℝ] Ambient :=
  (Complex.reCLM.smulRight Complex.I).prod (Complex.ofRealCLM.comp Complex.imCLM)

theorem hasFDerivAt_exitSheet (z : ℂ) : HasFDerivAt exitSheet exitDerivative z := by
  convert ((Complex.ofRealCLM.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).mul_const Complex.I).const_add 1 |>.prodMk
    (Complex.ofRealCLM.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt) using 1
  · rfl
  · apply ContinuousLinearMap.ext
    intro w
    simp [exitDerivative,Complex.real_smul,mul_comm]

theorem hasFDerivAt_move_crossing (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : |x| < 2*r) :
    HasFDerivAt (move r hr 1) (movingDerivative r x) (x : ℂ) := by
  have hdq : HasFDerivAt (fun w : ℂ => 1+Complex.normSq w)
      ((2*x) • Complex.reCLM) (x : ℂ) := by
    convert ((Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
      (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)).const_add (1 : ℝ) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro w
      simp only [add_apply,smul_apply,
        Complex.reCLM_apply,Complex.imCLM_apply,Complex.ofReal_re,Complex.ofReal_im,
        smul_eq_mul,zero_mul,add_zero]
      ring
  have hi := (hasDerivAt_inv (denominator_pos (x : ℂ)).ne').comp_hasFDerivAt (x : ℂ) hdq
  have hm := (Complex.ofRealCLM.hasFDerivAt.comp (x : ℂ) (hi.const_mul (1+r^2))).prodMk
    (hasFDerivAt_id (x : ℂ))
  have hderiv : HasFDerivAt (fun w : ℂ => (((1+r^2)*(1+Complex.normSq w)⁻¹ : ℝ),w) : ℂ → Ambient)
      (movingDerivative r x) (x : ℂ) := by
    convert hm using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro w
      apply Prod.ext
      · simp [movingDerivative,slope,Complex.real_smul,div_eq_mul_inv,-Complex.ofReal_pow]
        ring_nf
      · rfl
  apply hderiv.congr_of_eventuallyEq
  have hn : ball (0 : ℂ) (2*r) ∈ 𝓝 (x : ℂ) := isOpen_ball.mem_nhds (by simpa using hx)
  filter_upwards [hn] with w hw
  have hw' : ‖w‖ ≤ 2*r := (by simpa using hw : ‖w‖ < 2*r).le
  simp [move,height,weight_plateau r hr hw',div_eq_mul_inv]

theorem slope_ne_zero (r x : ℝ) (hx : x ≠ 0) : slope r x ≠ 0 := by
  apply div_ne_zero
  · exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) hx)
  · positivity

/-- The two actual sheet derivatives span the ambient four-space at each new
intersection. No transverse normal chart is an assumption. -/
theorem crossing_bijective (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : x = r ∨ x = -r) :
    Function.Bijective ((fderiv ℝ (move r hr 1) (x : ℂ)).coprod
      (fderiv ℝ exitSheet ((x : ℂ)*Complex.I))) := by
  have hx0 : x ≠ 0 := by
    rcases hx with h|h
    · rw [h]; exact hr.ne'
    · rw [h]; exact neg_ne_zero.mpr hr.ne'
  have hsmall : |x| < 2*r := by
    rcases hx with h|h <;> rw [h] <;> simpa [abs_of_pos hr] using (by linarith : r < 2*r)
  rw [(hasFDerivAt_move_crossing r hr x hsmall).fderiv,(hasFDerivAt_exitSheet _).fderiv]
  let A := (movingDerivative r x).coprod exitDerivative
  have hinj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro p he
    have h₁ := congrArg (fun q : Ambient => q.1.re) he
    have h₂ := congrArg (fun q : Ambient => q.1.im) he
    have h₃ := congrArg (fun q : Ambient => q.2.re) he
    have h₄ := congrArg (fun q : Ambient => q.2.im) he
    simp [A,movingDerivative,exitDerivative,Complex.real_smul] at h₁ h₂ h₃ h₄
    have hu : p.1.re = 0 := h₁.resolve_left (slope_ne_zero r x hx0)
    apply Prod.ext <;> apply Complex.ext
    · exact hu
    · exact h₄
    · exact h₂
    · simpa [hu] using h₃
  exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

end Poincare4D.CoreReembedding.StraightArcCassonMove
