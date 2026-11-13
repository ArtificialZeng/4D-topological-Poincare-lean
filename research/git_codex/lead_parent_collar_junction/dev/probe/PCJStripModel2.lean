import PCJStripBounds2

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

/-- Shrinking the threshold before the profile gives a certified mismatch budget. -/
theorem pcj_exists_strip_threshold2 {A : ℝ} (hA : 1 / 2 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ c ≤ pcjC ∧ c < 1 / 8 ∧ c * (A + 2) * jB ≤ 1 / 16 := by
  have hB := jB_nonneg
  let d := (A + 2) * jB
  have hd : 0 ≤ d := mul_nonneg (by linarith) hB
  let c := min pcjC (1 / (16 * (1 + d)))
  have hc : 0 < c := lt_min pcj_constants.2.2.2.1 (by positivity)
  have hcC : c ≤ pcjC := min_le_left _ _
  refine ⟨c, hc, hcC, hcC.trans_lt pcj_constants.2.2.2.2, ?_⟩
  rw [mul_assoc]
  change c * d ≤ 1 / 16
  calc
    _ ≤ (1 / (16 * (1 + d))) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd
    _ = d / (16 * (1 + d)) := by ring
    _ ≤ 1 / 16 := (div_le_iff₀ (by positivity : 0 < 16 * (1 + d))).2 (by nlinarith)

theorem pcj_strip_budget2 {a A c : ℝ} (ha : 1 / 2 ≤ a) (hA : a ≤ A)
    (hc : c * (A + 2) * jB ≤ 1 / 16) {j : Bool} {lam : ℝ → ℝ} {δ L κ ρ η : ℝ}
    (hp : IsProfile lam δ L κ) (hη : 0 < η) (hκ : κ ≤ c * η)
    {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) (hi : q.1.im ≤ 0) :
    |(pcjCutoffT2 j lam η q - pcjDepthT2 lam q) * pcjConeY2 j lam q *
      (1 + (a - 3 / 2) * pcjConeY2 j lam q / 2) * stD (pcjConeY2 j lam q)| ≤ 1 / 16 := by
  have hB := jB_nonneg
  have hAp : 0 ≤ A + 2 := by linarith
  calc
    _ ≤ (κ / η) * (A + 2) * jB := pcj_strip_mismatch2 ha hA hp hη hq hi
    _ ≤ c * (A + 2) * jB := by gcongr; exact (div_le_iff₀ hη).2 hκ
    _ ≤ _ := hc

/-- Retain distinct depth and effective-cutoff coefficients in the cone row. -/
def pcjStripD2 (a : ℝ) (j : Bool) (y t u : ℝ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (⟨jSide j * pcjSlope a (3 / 2) y * v.1.re +
      (u * Real.smoothTransition y - t * y * (1 + (a - 3 / 2) * y / 2) * stD y) * v.1.im,
     v.1.im⟩, ⟨jSide j * v.2.re / 2, v.2.im⟩)

/-- The whole-strip mismatch fits inside the positive model margin. -/
theorem pcj_strip_coercive2 {a y t u C p : ℝ} (ha : 1 / 2 ≤ a) (hC : 1 ≤ C)
    (hp0 : 0 < p) (hp : p ≤ 1 / (2 * C ^ 2)) (hcr : |pcjCr a y u| ≤ C)
    (hE : |(u - t) * y * (1 + (a - 3 / 2) * y / 2) * stD y| ≤ 1 / 16)
    (j : Bool) (v : ℂ × ℂ) : p / 8 * nsq v ≤ jPair p j (pcjStripD2 a j y t u v) v := by
  let e := (u - t) * y * (1 + (a - 3 / 2) * y / 2) * stD y
  have hm := pcj_model_coercive ha hC hp0 hp hcr j v
  have hn : 0 ≤ nsq v := by unfold nsq; positivity
  have hxy : |v.1.re * v.1.im| ≤ nsq v / 2 := by
    apply abs_le.2
    constructor <;> unfold nsq <;>
      nlinarith [sq_nonneg (v.1.re + v.1.im), sq_nonneg (v.1.re - v.1.im),
        sq_nonneg v.2.re, sq_nonneg v.2.im]
  have hErr : |p * jSide j * e * v.1.re * v.1.im| ≤ p / 32 * nsq v := by
    calc
      _ = p * |e| * |v.1.re * v.1.im| := by
        rw [show p * jSide j * e * v.1.re * v.1.im = p * jSide j * e * (v.1.re * v.1.im) by ring]
        simp only [abs_mul, abs_of_pos hp0, abs_jSide, mul_one]
      _ ≤ p * (1 / 16) * (nsq v / 2) := by gcongr
      _ = _ := by ring
  have he : jPair p j (pcjStripD2 a j y t u v) v =
      jPair p j (pcjModelD a j y u v) v - p * jSide j * e * v.1.re * v.1.im := by
    cases j <;> simp [pcjStripD2, pcjModelD, pcjCr, jPair, jSide, e] <;> ring
  rw [he]
  have hle := le_abs_self (p * jSide j * e * v.1.re * v.1.im)
  nlinarith

end Poincare4D.ParentCollarLead
