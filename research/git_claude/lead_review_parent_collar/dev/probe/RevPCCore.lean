import PCollSanity
noncomputable section
set_option autoImplicit false
namespace Poincare4D.RevPC
open Poincare4D.ParentCollarLead ThreeStageSmoothAtlas

/-- On the closed core cylinder `‖ζ‖ ≤ δ`, `D ≥ 0`, the corrected local collar is the OLD one for EVERY
admissible profile (not only `λ = 0`). -/
theorem collarRealR_core (negative : Bool) (lam : ℝ → ℝ) {δ L κ : ℝ} (hp : IsProfile lam δ L κ)
    (p : (ℝ × ℂ) × ℝ) (hD : 0 ≤ p.2) (hζ : ‖p.1.2‖ ≤ δ) :
    collarRealR negative lam p = collarReal negative p := by
  unfold collarRealR collarCoordR collarReal
  rw [regDepth_core lam hp hD hζ]

theorem jPolarR_core (negative j : Bool) (lam : ℝ → ℝ) {δ L κ : ℝ} (hp : IsProfile lam δ L κ)
    (q : ℂ × ℂ) (hD : q.1.im ≤ 0) (hζ : ‖q.2‖ ≤ δ) :
    jPolarR negative j lam q = jPolarC negative j q := by
  have hr : regDepth lam (-q.1.im) q.2 = -q.1.im := regDepth_core lam hp (by linarith) hζ
  have h0 := jPolarR_zero negative j q hD
  have hz : regDepth (fun _ => 0) (-q.1.im) q.2 = -q.1.im := regDepth_zero _ _ (by linarith)
  have e1 : jLocalR negative j lam q = jLocalR negative j (fun _ => 0) q := by
    simp only [jLocalR, hr, hz]
  have e2 : jWeightR j lam q = jWeightR j (fun _ => 0) q := by
    simp only [jWeightR, hr, hz]
  rw [← h0]; unfold jPolarR; rw [e1, e2]

end Poincare4D.RevPC
