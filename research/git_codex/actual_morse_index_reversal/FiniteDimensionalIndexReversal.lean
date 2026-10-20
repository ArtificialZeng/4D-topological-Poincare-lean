import DifferentialGeometry.Topology.Morse.Rearrangement.NegDual

noncomputable section
set_option autoImplicit false
open scoped Manifold ContDiff

namespace Poincare4D.ActualMorseIndexReversal
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ E H} {f : X→ℝ} {p:X}

/-- The genuine signature theorem with arbitrary finite-dimensional model,
not only a function model `Fin n -> R`. No numerical rank certificate is an
input: nondegeneracy forces the actual Hessian radical to vanish. -/
theorem morseIndex_neg_add_finrank (hp:IsNondegenerateCriticalPointAt I f p) :
    morseIndex I (fun x=>-f x) p+morseIndex I f p=Module.finrank ℝ E := by
  let Q:=hessianAt I f p
  have hrad:Q.radical=⊥:=by
    rw [QuadraticMap.radical_eq_ker_associated,←LinearMap.separatingLeft_iff_ker_eq_bot]
    exact hp.2
  have h:=QuadraticForm.sigPos_add_sigNeg_add_radical (𝕜:=ℝ) (Q:=Q)
  rw [hrad,finrank_bot,add_zero] at h
  simpa only [morseIndex,NegDual.hessianAt_neg,sigNeg_neg] using h

end Poincare4D.ActualMorseIndexReversal
