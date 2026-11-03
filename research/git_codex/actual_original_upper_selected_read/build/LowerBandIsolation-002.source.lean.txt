import UpperSelectedReadTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalUpperSelectedRead

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Original critical-value isolation makes the actual entire lower shell regular
on all three strata. The same rounding is retained; positivity of its own scale
and `A.b ≤ r` suffice, without a new regularity or positive-radius input. -/
theorem lowerBandRegularity_of_isolation
    (F : JointFamily U g f₀ f₁ u v N) {ρ r : ℝ}
    (A : JointRoundings F c ρ) (hba : A.b ≤ r)
    (hgiso : ∀ x, g x ∈ Icc (c-r) (c+r) →
      IsCriticalPointAt nativeModel g x → g x = c)
    (hf₀iso : ∀ x, f₀ x ∈ Icc (c-r) (c+r) →
      IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x → f₀ x = c)
    (hf₁iso : ∀ x, f₁ x ∈ Icc (c-r) (c+r) →
      IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x → f₁ x = c) :
    lowerBandRegularity F A := by
  have hshell (s : ℝ) (hs : s ∈ Icc (c-A.b) (c-A.b/4)) :
      s ∈ Icc (c-r) (c+r) := by
    constructor
    · linarith [hs.1]
    · linarith [hs.2, A.positive]
  have hbelow (s : ℝ) (hs : s ∈ Icc (c-A.b) (c-A.b/4)) : s < c := by
    linarith [hs.2, A.positive]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hcrit
    exact (ne_of_lt (hbelow (g x) hx)) (hgiso x (hshell (g x) hx) hcrit)
  · intro x hx hcrit
    exact (ne_of_lt (hbelow (f₀ x) hx)) (hf₀iso x (hshell (f₀ x) hx) hcrit)
  · intro x hx hcrit
    exact (ne_of_lt (hbelow (f₁ x) hx)) (hf₁iso x (hshell (f₁ x) hx) hcrit)

#print axioms lowerBandRegularity_of_isolation

end Poincare4D.ActualOriginalUpperSelectedRead
