import ActualWhitneyCircle
import LocalDerivativeHint

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open DifferentialGeometry.Topology
open Poincare4D.WhitneyBoundaryCircle

namespace Poincare4D.ActualIntervalWhitneyCircle

/-- The physical curves need injectivity and regular velocities on the actual
closed parameter interval. The second source curve may leave its disk elsewhere. -/
def intervalWhitneyCircleTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X],
  ∀ (A B : ℝ → X)
    (_hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (_hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (_hAinj : InjOn A (Icc (0:ℝ) 1)) (_hBinj : InjOn B (Icc (0:ℝ) 1))
    (_hvA : ∀ t ∈ Icc (0:ℝ) 1, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1 : ℝ) ≠ 0)
    (_hvB : ∀ t ∈ Icc (0:ℝ) 1, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1 : ℝ) ≠ 0)
    (_h0 : A 0 = B 0) (_h1 : A 1 = B 1)
    (_hcross : ∀ s t : unitInterval, A (s : ℝ) = B (t : ℝ) ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)),
    ∃ e : C(loopCircle, X), IsClosedEmbedding e ∧
      (∀ s : unitInterval, e (firstHalf s) = A (s : ℝ)) ∧
      (∀ s : unitInterval, e (secondHalf s) = B (s : ℝ)) ∧
      Set.range e =
        Set.range (fun s : unitInterval => A (s : ℝ)) ∪
        Set.range (fun s : unitInterval => B (s : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) (1/2), e (t : loopCircle) = A (2*t)) ∧
      (∀ t ∈ Icc (1/2 : ℝ) 1, e (t : loopCircle) = B (2-2*t)) ∧
      ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
        (fun t : ℝ => e (t : loopCircle)) (Ioo (0 : ℝ) (1/2)) ∧
      ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
        (fun t : ℝ => e (t : loopCircle)) (Ioo (1/2 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) (1/2),
        mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
          (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
      (∀ t ∈ Ioo (1/2 : ℝ) 1,
        mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
          (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0)

end Poincare4D.ActualIntervalWhitneyCircle
#print axioms Poincare4D.ActualIntervalWhitneyCircle.intervalWhitneyCircleTarget
