import PCollStatementsR2
import RevPCCore

/-!
# LEAD-CL-PARENT-COLLAR rev 2: sanity of the redesigned cone

* `jLocalR2_core`, `jPolarR2_core`: on the closed core cylinder (`‖ζ‖ ≤ δ`, `Im x ≤ 0`) the redesigned cone equals
  the OLD `jPolarC` for EVERY admissible profile and every `η₀` (through the review's `RevPC.jPolarR_core`); so the
  depth-zero trace is unchanged.
* `jLocalR2_far`: outside the junction box (`|X| ≥ η₀`) the redesign is literally `jLocalR`.
* `jLocalR2_normal`, `jLocalR2_phase`: the normal radius and both phases are untouched (boundary reading).
-/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

theorem jCut_far {η₀ X : ℝ} (hη : 0 < η₀) (hX : η₀ ≤ |X|) : jCut η₀ X = 0 := by
  unfold jCut
  apply Real.smoothTransition.zero_of_nonpos
  have : 1 ≤ |X| / η₀ := by rw [le_div_iff₀ hη]; linarith
  have e : 2 * |X| / η₀ = 2 * (|X| / η₀) := by ring
  rw [e]; linarith

theorem jLocalR2_far (negative j : Bool) (lam : ℝ → ℝ) {η₀ : ℝ} (hη : 0 < η₀) (q : ℂ × ℂ)
    (hX : η₀ ≤ |q.1.re - jTau j|) : jLocalR2 negative j lam η₀ q = jLocalR negative j lam q := by
  unfold jLocalR2
  rw [jCut_far hη hX, zero_mul]
  simp only [sub_zero]

theorem jLocalR2_normal (negative j : Bool) (lam : ℝ → ℝ) (η₀ : ℝ) (q : ℂ × ℂ) :
    (jLocalR2 negative j lam η₀ q).1.im = (jLocalR negative j lam q).1.im ∧
      (jLocalR2 negative j lam η₀ q).2 = (jLocalR negative j lam q).2 := ⟨rfl, rfl⟩

theorem jLocalR2_core (negative j : Bool) (lam : ℝ → ℝ) {δ L κ : ℝ} (hp : IsProfile lam δ L κ) (η₀ : ℝ)
    (q : ℂ × ℂ) (hD : q.1.im ≤ 0) (hζ : ‖q.2‖ ≤ δ) :
    jLocalR2 negative j lam η₀ q = jLocalR negative j lam q := by
  have hr : regDepth lam (-q.1.im) q.2 = -q.1.im := regDepth_core lam hp (by linarith) hζ
  unfold jLocalR2
  rw [hr, sub_self, mul_zero]
  simp only [sub_zero]

theorem jPolarR2_core (negative j : Bool) (lam : ℝ → ℝ) {δ L κ : ℝ} (hp : IsProfile lam δ L κ) (η₀ : ℝ)
    (q : ℂ × ℂ) (hD : q.1.im ≤ 0) (hζ : ‖q.2‖ ≤ δ) :
    jPolarR2 negative j lam η₀ q = jPolarC negative j q := by
  rw [← RevPC.jPolarR_core negative j lam hp q hD hζ]
  unfold jPolarR2 jPolarR
  rw [jLocalR2_core negative j lam hp η₀ q hD hζ]

end Poincare4D.ParentCollarLead

#print axioms Poincare4D.ParentCollarLead.jPolarR2_core
