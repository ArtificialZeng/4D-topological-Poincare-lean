import PCollStatements

/-!
# LEAD-CL-PARENT-COLLAR: estimate E (proves `pcollEstimateTarget`)

The `Re ζ`-output of the inverse corner map `cornerInv negative d` is `(1 + 16|Im ζ|)`-Lipschitz in the
regularisation parameter `d ≥ 0`.  Ingredients: `√(a² + d²)` is monotone and `1`-Lipschitz in `d ≥ 0`
(`sq_up`, `sq_mono`) and `1`-Lipschitz in `a` (`sq_lip_a`); hence `smoothWeight` is `4`-Lipschitz in `d`
(`weight_lip`, gap `= 1/8`), `smoothGraph` is `1`-Lipschitz in `d` (`graph_lip`), and `t ↦ t − smoothGraph d t`
is `4`-Lipschitz (`tgraph_lip`).
-/

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

theorem sqrt_le_add {x y c : ℝ} (_hy : 0 ≤ y) (hc : 0 ≤ c) (h : x ≤ (Real.sqrt y + c) ^ 2) :
    Real.sqrt x ≤ Real.sqrt y + c := by
  calc Real.sqrt x ≤ Real.sqrt ((Real.sqrt y + c) ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt y + c := Real.sqrt_sq (by positivity)

theorem sq_mono {a d d' : ℝ} (h0 : 0 ≤ d') (h : d' ≤ d) :
    Real.sqrt (a ^ 2 + d' ^ 2) ≤ Real.sqrt (a ^ 2 + d ^ 2) :=
  Real.sqrt_le_sqrt (by nlinarith)

theorem le_sq_right {a d : ℝ} (h0 : 0 ≤ d) : d ≤ Real.sqrt (a ^ 2 + d ^ 2) := by
  calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq h0).symm
    _ ≤ Real.sqrt (a ^ 2 + d ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])

theorem abs_le_sq_left (a d : ℝ) : |a| ≤ Real.sqrt (a ^ 2 + d ^ 2) := by
  calc |a| = Real.sqrt (a ^ 2) := (Real.sqrt_sq_eq_abs a).symm
    _ ≤ Real.sqrt (a ^ 2 + d ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg d])

theorem sq_up {a d d' : ℝ} (h0 : 0 ≤ d') (h : d' ≤ d) :
    Real.sqrt (a ^ 2 + d ^ 2) ≤ Real.sqrt (a ^ 2 + d' ^ 2) + (d - d') := by
  apply sqrt_le_add (by positivity) (by linarith)
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + d' ^ 2 by positivity)
  have hge := le_sq_right (a := a) h0
  nlinarith

theorem sq_lip_a (a a' d : ℝ) :
    Real.sqrt (a ^ 2 + d ^ 2) ≤ Real.sqrt (a' ^ 2 + d ^ 2) + |a - a'| := by
  apply sqrt_le_add (by positivity) (abs_nonneg _)
  have hs := Real.sq_sqrt (show 0 ≤ a' ^ 2 + d ^ 2 by positivity)
  have hv := abs_le_sq_left a' d
  have h1 : a' * (a - a') ≤ |a'| * |a - a'| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |a'| * |a - a'| ≤ Real.sqrt (a' ^ 2 + d ^ 2) * |a - a'| :=
    mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have h3 : |a - a'| ^ 2 = (a - a') ^ 2 := sq_abs _
  nlinarith

theorem sq_lip_abs (a a' d : ℝ) :
    |Real.sqrt (a ^ 2 + d ^ 2) - Real.sqrt (a' ^ 2 + d ^ 2)| ≤ |a - a'| := by
  have h1 := sq_lip_a a a' d
  have h2 := sq_lip_a a' a d
  rw [abs_sub_comm a' a] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem weight_eq (d d' σ : ℝ) :
    smoothWeight d σ - smoothWeight d' σ =
      4 * ((Real.sqrt ((σ - gap / 2) ^ 2 + d ^ 2) - Real.sqrt ((σ - gap / 2) ^ 2 + d' ^ 2)) -
        (Real.sqrt ((σ + gap / 2) ^ 2 + d ^ 2) - Real.sqrt ((σ + gap / 2) ^ 2 + d' ^ 2))) := by
  have hg : gap = 1 / 8 := by
    simp only [BoundaryPeriodicLocal.gap, GlobalSelfPlumbing.portRadius, GlobalSelfPlumbing.normalRadius]
    norm_num
  simp only [smoothWeight]
  rw [hg]; ring

theorem weight_lip_le {d d' : ℝ} (h0 : 0 ≤ d') (h : d' ≤ d) (σ : ℝ) :
    |smoothWeight d σ - smoothWeight d' σ| ≤ 4 * (d - d') := by
  rw [weight_eq]
  have a1 := sq_mono (a := σ - gap / 2) h0 h
  have a2 := sq_up (a := σ - gap / 2) h0 h
  have b1 := sq_mono (a := σ + gap / 2) h0 h
  have b2 := sq_up (a := σ + gap / 2) h0 h
  rw [abs_le]; constructor <;> nlinarith

theorem weight_lip {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (σ : ℝ) :
    |smoothWeight d σ - smoothWeight d' σ| ≤ 4 * |d - d'| := by
  rcases le_total d' d with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ d - d')]; exact weight_lip_le hd' h σ
  · rw [abs_sub_comm, abs_sub_comm d d', abs_of_nonneg (by linarith : 0 ≤ d' - d)]
    exact weight_lip_le hd h σ

theorem graph_eq (d d' t : ℝ) :
    smoothGraph d t - smoothGraph d' t =
      (Real.sqrt ((t - Real.pi / 2) ^ 2 + d ^ 2) - Real.sqrt ((t - Real.pi / 2) ^ 2 + d' ^ 2)) -
        (Real.sqrt ((t - 3 * Real.pi / 2) ^ 2 + d ^ 2) - Real.sqrt ((t - 3 * Real.pi / 2) ^ 2 + d' ^ 2)) := by
  simp only [smoothGraph, smoothMax]; ring

theorem graph_lip_le {d d' : ℝ} (h0 : 0 ≤ d') (h : d' ≤ d) (t : ℝ) :
    |smoothGraph d t - smoothGraph d' t| ≤ d - d' := by
  rw [graph_eq]
  have a1 := sq_mono (a := t - Real.pi / 2) h0 h
  have a2 := sq_up (a := t - Real.pi / 2) h0 h
  have b1 := sq_mono (a := t - 3 * Real.pi / 2) h0 h
  have b2 := sq_up (a := t - 3 * Real.pi / 2) h0 h
  rw [abs_le]; constructor <;> linarith

theorem graph_lip {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (t : ℝ) :
    |smoothGraph d t - smoothGraph d' t| ≤ |d - d'| := by
  rcases le_total d' d with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ d - d')]; exact graph_lip_le hd' h t
  · rw [abs_sub_comm, abs_sub_comm d d', abs_of_nonneg (by linarith : 0 ≤ d' - d)]
    exact graph_lip_le hd h t

theorem tgraph_eq (d t : ℝ) :
    t - smoothGraph d t = 2 * t - 2 * Real.pi - Real.sqrt ((t - Real.pi / 2) ^ 2 + d ^ 2) +
      Real.sqrt ((t - 3 * Real.pi / 2) ^ 2 + d ^ 2) := by
  simp only [smoothGraph, smoothMax]; ring

theorem tgraph_lip (d t t' : ℝ) :
    |(t - smoothGraph d t) - (t' - smoothGraph d t')| ≤ 4 * |t - t'| := by
  rw [tgraph_eq, tgraph_eq]
  have h1 := sq_lip_abs (t - Real.pi / 2) (t' - Real.pi / 2) d
  have h2 := sq_lip_abs (t - 3 * Real.pi / 2) (t' - 3 * Real.pi / 2) d
  have e1 : t - Real.pi / 2 - (t' - Real.pi / 2) = t - t' := by ring
  have e2 : t - 3 * Real.pi / 2 - (t' - 3 * Real.pi / 2) = t - t' := by ring
  rw [e1] at h1; rw [e2] at h2
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have c1 := le_abs_self (t - t')
  have c2 := neg_abs_le (t - t')
  rw [abs_le]; constructor <;> linarith

/-- The imaginary part read off the corner target. -/
def imOf (negative : Bool) (y : ℝ × ℝ × ℝ) : ℝ := y.2.2 + epsilon negative * y.2.1 - phaseConstant negative

/-- The base angle `β` at parameter `d`. -/
def betaOf (negative : Bool) (d : ℝ) (y : ℝ × ℝ × ℝ) : ℝ :=
  y.2.1 - epsilon negative * smoothWeight d y.1 * imOf negative y

theorem cornerInv_re (negative : Bool) (d : ℝ) (y : ℝ × ℝ × ℝ) :
    (cornerInv negative d y).2.re =
      if negative then betaOf negative d y + y.1 - smoothGraph d (betaOf negative d y - y.1)
      else 2 * betaOf negative d y - Real.pi := by
  cases negative <;> simp [cornerInv, collarAngleInv, collarBaseInv, betaOf, imOf]

theorem beta_lip (negative : Bool) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (y : ℝ × ℝ × ℝ) :
    |betaOf negative d y - betaOf negative d' y| ≤ 4 * |imOf negative y| * |d - d'| := by
  have he : |epsilon negative| = 1 := by cases negative <;> simp [BoundaryPeriodicLocal.epsilon]
  have hw := weight_lip hd hd' y.1
  have : betaOf negative d y - betaOf negative d' y =
      -(epsilon negative * (smoothWeight d y.1 - smoothWeight d' y.1) * imOf negative y) := by
    simp only [betaOf]; ring
  rw [this, abs_neg, abs_mul, abs_mul, he, one_mul]
  calc |smoothWeight d y.1 - smoothWeight d' y.1| * |imOf negative y|
      ≤ (4 * |d - d'|) * |imOf negative y| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    _ = 4 * |imOf negative y| * |d - d'| := by ring

/-- **Estimate E.** -/
theorem cornerInv_re_lip (negative : Bool) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') (y : ℝ × ℝ × ℝ) :
    |(cornerInv negative d y).2.re - (cornerInv negative d' y).2.re| ≤
      (1 + 16 * |imOf negative y|) * |d - d'| := by
  have hb := beta_lip negative hd hd' y
  have hI := abs_nonneg (imOf negative y)
  have hD := abs_nonneg (d - d')
  rw [cornerInv_re, cornerInv_re]
  cases negative
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : 2 * betaOf false d y - Real.pi - (2 * betaOf false d' y - Real.pi) =
        2 * (betaOf false d y - betaOf false d' y) := by ring
    rw [this, abs_mul, abs_two]
    nlinarith
  · simp only [↓reduceIte]
    set β := betaOf true d y
    set β' := betaOf true d' y
    have ht := tgraph_lip d (β - y.1) (β' - y.1)
    have hg := graph_lip hd hd' (β' - y.1)
    have e : β + y.1 - smoothGraph d (β - y.1) - (β' + y.1 - smoothGraph d' (β' - y.1)) =
        ((β - y.1) - smoothGraph d (β - y.1) - ((β' - y.1) - smoothGraph d (β' - y.1))) -
          (smoothGraph d (β' - y.1) - smoothGraph d' (β' - y.1)) := by ring
    have e2 : β - y.1 - (β' - y.1) = β - β' := by ring
    rw [e2] at ht
    rw [e]
    calc _ ≤ |(β - y.1) - smoothGraph d (β - y.1) - ((β' - y.1) - smoothGraph d (β' - y.1))| +
          |smoothGraph d (β' - y.1) - smoothGraph d' (β' - y.1)| := abs_sub _ _
      _ ≤ 4 * (4 * |imOf true y| * |d - d'|) + |d - d'| := by nlinarith
      _ = (1 + 16 * |imOf true y|) * |d - d'| := by ring

theorem pcollEstimate_holds : pcollEstimateTarget := by
  intro negative d d' hd hd' y
  exact cornerInv_re_lip negative hd hd' y

end Poincare4D.ParentCollarLead

#print axioms Poincare4D.ParentCollarLead.pcollEstimate_holds
