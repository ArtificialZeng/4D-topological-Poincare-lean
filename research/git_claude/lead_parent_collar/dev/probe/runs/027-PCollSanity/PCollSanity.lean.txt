import PCollHomeo

/-!
# LEAD-CL-PARENT-COLLAR: sanity — with the zero profile the corrected formulas are literally the old ones

* `collarRealR_zero`: `collarRealR negative 0 = collarReal negative` at every depth `D ≥ 0`.
* `jLocalR_zero`, `jWeightR_zero`, `jPolarR_zero`: at `Im x ≤ 0` the corrected cone equals the old `jLocal`,
  the old closed weight `jWC` (including its zero-depth trace branch) and the old `jPolarC`.
* `regDepth_core`: on the closed core (`‖ζ‖ ≤ δ`, `D ≥ 0`) every admissible profile gives `regDepth = D`, so the
  corrected formulas coincide with the old ones on the closed tube; `regDepth_pos_annulus`: on the open annulus
  `‖ζ‖ > δ` the regularised depth is positive at EVERY depth.
-/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

theorem regDepth_zero (D : ℝ) (ζ : ℂ) (hD : 0 ≤ D) : regDepth (fun _ => 0) D ζ = D := by
  simp [regDepth, Real.sqrt_sq hD]

theorem collarRealR_zero (negative : Bool) (p : (ℝ × ℂ) × ℝ) (hD : 0 ≤ p.2) :
    collarRealR negative (fun _ => 0) p = collarReal negative p := by
  simp only [collarRealR, collarCoordR, regDepth_zero p.2 p.1.2 hD]
  rfl

theorem jLocalR_zero (negative j : Bool) (q : ℂ × ℂ) (h : q.1.im ≤ 0) :
    jLocalR negative j (fun _ => 0) q = jLocal negative j q := by
  simp only [jLocalR, regDepth_zero (-q.1.im) q.2 (by linarith)]
  rfl

theorem jWeightR_zero (j : Bool) (q : ℂ × ℂ) (h : q.1.im ≤ 0) :
    jWeightR j (fun _ => 0) q = jWC j q := by
  rw [jWeightR, jWC, regDepth_zero (-q.1.im) q.2 (by linarith)]
  rcases lt_or_eq_of_le h with h' | h'
  · have h1 : 0 < -q.1.im := by linarith
    rw [if_pos h1, if_pos h']; rfl
  · have h1 : ¬ (0 < -q.1.im) := by rw [h']; simp
    have h2 : ¬ (q.1.im < 0) := by rw [h']; simp
    rw [if_neg h1, if_neg h2]

theorem jPolarR_zero (negative j : Bool) (q : ℂ × ℂ) (h : q.1.im ≤ 0) :
    jPolarR negative j (fun _ => 0) q = jPolarC negative j q := by
  rw [jPolarR, jPolarC, jLocalR_zero negative j q h, jWeightR_zero j q h]

theorem regDepth_core (lam : ℝ → ℝ) {δ L κ : ℝ} (hp : IsProfile lam δ L κ) {D : ℝ} {ζ : ℂ} (hD : 0 ≤ D)
    (hζ : ‖ζ‖ ≤ δ) : regDepth lam D ζ = D := by
  simp [regDepth, hp.2.1 _ hζ, Real.sqrt_sq hD]

theorem regDepth_pos_annulus (lam : ℝ → ℝ) {δ L κ : ℝ} (hp : IsProfile lam δ L κ) (D : ℝ) {ζ : ℂ}
    (hζ : δ < ‖ζ‖) : 0 < regDepth lam D ζ := by
  have := hp.2.2.1 _ hζ
  exact Real.sqrt_pos.2 (by positivity)

end Poincare4D.ParentCollarLead
