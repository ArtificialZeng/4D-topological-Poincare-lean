import DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle
import ActualJointRoundingContract

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualInteriorMorseCorrection

open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment

variable {m k : ℕ} {hk : k ≤ m + 1} {c η : ℝ}
  {H : Type} {X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {f : X → ℝ}
  {D : MorseChart (m + 1) k hk c I f} {q : RoundingData D η}

/-- The actual interior correction: the literal sublevel isotopy family minus the
affine reference `f - c + ε(1-2s)`. -/
def interiorCorrection (z : X × ℝ) : ℝ :=
  morseSublevelIsotopyFamily hk c q.ε q.r q.δ q.R₀ q.R₁ D z.2 z.1 -
    (f z.1 - c + q.ε * (1 - 2 * z.2))

/-- The literal correction collapses to `(1-s)` times the rounded-function defect. -/
theorem interiorCorrection_eq (z : X × ℝ) :
    interiorCorrection (hk := hk) (c := c) (D := D) (q := q) z =
      (1 - z.2) * (morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D z.1 - f z.1 - q.ε) := by
  simp only [interiorCorrection, morseSublevelIsotopyFamily]
  ring

/-- The correction vanishes at the final parameter `s = 1`. -/
theorem interiorCorrection_at_one (x : X) :
    interiorCorrection (hk := hk) (c := c) (D := D) (q := q) (x, 1) = 0 := by
  rw [interiorCorrection_eq]
  ring

/-- CP1: the correction is jointly smooth on the original chart and function. -/
theorem contMDiff_interiorCorrection [T2Space X]
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : X × ℝ => interiorCorrection (hk := hk) (c := c) (D := D) (q := q) z) := by
  have hEq : (fun z : X × ℝ => interiorCorrection (hk := hk) (c := c) (D := D) (q := q) z) =
      fun z : X × ℝ =>
        (1 - z.2) * (morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D z.1 - f z.1 - q.ε) :=
    funext fun z => interiorCorrection_eq z
  rw [hEq]
  have hH : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : X × ℝ =>
        morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D z.1 - f z.1 - q.ε) := by
    have hg : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : X × ℝ => morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ D z.1) :=
      (contMDiff_morseRoundedFunction hk c q.ε q.r q.δ q.R₀ q.R₁ q.R₂ D hf
        q.R₀_R₁ q.R₀_nonneg q.R₁_R₂ q.R₂_le q.R₂_smooth).comp contMDiff_fst
    have hf' : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : X × ℝ => f z.1) := hf.comp contMDiff_fst
    have hc : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
        (fun _ : X × ℝ => q.ε) := contMDiff_const
    exact (hg.sub hf').sub hc
  have h1s : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun z : X × ℝ => (1 - z.2)) := contMDiff_const.sub contMDiff_snd
  exact h1s.mul hH

end Poincare4D.ActualInteriorMorseCorrection

#print axioms Poincare4D.ActualInteriorMorseCorrection.contMDiff_interiorCorrection
#print axioms Poincare4D.ActualInteriorMorseCorrection.interiorCorrection_eq
