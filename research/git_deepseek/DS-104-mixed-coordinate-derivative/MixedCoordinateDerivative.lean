import Mathlib.Analysis.Calculus.FDeriv.Prod

noncomputable section
set_option autoImplicit false
open Function

namespace Poincare4D.MixedCoordinateDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem mixed_fderiv_injective (α : ℝ→E) (β : ℝ→F) (z : ℝ×ℝ)
    (hα : DifferentiableAt ℝ α z.1) (hβ : DifferentiableAt ℝ β z.2)
    (hαv : fderiv ℝ α z.1 (1:ℝ)≠0)
    (hβv : fderiv ℝ β z.2 (1:ℝ)≠0) :
    Injective (fderiv ℝ (fun w : ℝ×ℝ => (β w.2,α w.1)) z) := by
  -- Name the two actual one-dimensional derivatives.
  set A : ℝ →L[ℝ] F := fderiv ℝ β z.2 with hA
  set B : ℝ →L[ℝ] E := fderiv ℝ α z.1 with hB
  have hA1 : A 1 ≠ 0 := by simpa [hA] using hβv
  have hB1 : B 1 ≠ 0 := by simpa [hB] using hαv
  -- A real-source CLM is determined by its value at 1: f r = r • f 1.
  have hcoefA (r : ℝ) : A r = r • A 1 := by
    simpa using A.map_smul r (1 : ℝ)
  have hcoefB (r : ℝ) : B r = r • B 1 := by
    simpa using B.map_smul r (1 : ℝ)
  have hAinj : Function.Injective A := by
    intro r s hrs
    have h0 : (r - s) • A 1 = 0 := by
      rw [sub_smul, ← hcoefA r, ← hcoefA s, hrs, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hA1
  have hBinj : Function.Injective B := by
    intro r s hrs
    have h0 : (r - s) • B 1 = 0 := by
      rw [sub_smul, ← hcoefB r, ← hcoefB s, hrs, sub_self]
    rcases smul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hB1
  -- Actual derivative of the coordinate swap via the two one-variable derivatives.
  have hβ' : HasFDerivAt (fun w : ℝ × ℝ => β w.2)
      (A.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
    simpa [hA, Function.comp_def] using hβ.hasFDerivAt.comp z hasFDerivAt_snd
  have hα' : HasFDerivAt (fun w : ℝ × ℝ => α w.1)
      (B.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z := by
    simpa [hB, Function.comp_def] using hα.hasFDerivAt.comp z hasFDerivAt_fst
  have hg : HasFDerivAt (fun w : ℝ × ℝ => (β w.2, α w.1))
      ((A.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        (B.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) z := hβ'.prodMk hα'
  have hf : fderiv ℝ (fun w : ℝ × ℝ => (β w.2, α w.1)) z =
      (A.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
        (B.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) := hg.fderiv
  rw [hf]
  intro x y hxy
  -- Equality of images gives equality of the two coordinate images.
  have h1 : A x.2 = A y.2 := by
    have := congrArg Prod.fst hxy
    simpa using this
  have h2 : B x.1 = B y.1 := by
    have := congrArg Prod.snd hxy
    simpa using this
  exact Prod.ext (hBinj h2) (hAinj h1)

end Poincare4D.MixedCoordinateDerivative
