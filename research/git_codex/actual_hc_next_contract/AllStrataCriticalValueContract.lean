import JointHandleSeparation

/-! A specification for the next independent producer. Definitions below are
proof obligations, not axioms and not claims that the obligations are proved. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.HCAllStrataCriticalValueContract
open DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U : Set P))}
variable (F : JointFamily U g f₀ f₁ u v N)

/-- The three finite sets refer to the same original slab and original maps. -/
def allCriticalValues : Finset ℝ :=
  (F.interior.finite.image g).toFinset ∪
  (F.bottom.finite.image f₀).toFinset ∪ (F.top.finite.image f₁).toFinset

/-- Checkpoint 1: no artificial value, and every actual stratum is represented. -/
def ExactMembershipCheckpoint : Prop := ∀ c : ℝ, c ∈ allCriticalValues F ↔
  (∃ x : CappedCylinder (U : Set P), g x ∈ Icc u v ∧
    IsCriticalPointAt ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)) g x ∧ g x = c) ∨
  (∃ x : P, f₀ x ∈ Icc u v ∧
    IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₀ x ∧ f₀ x = c) ∨
  (∃ x : U, f₁ x ∈ Icc u v ∧
    IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₁ x ∧ f₁ x = c)

/-- These are endpoint-only regularity inputs already supplied at the actual
exhaustion levels. They do not ban end-critical points inside the slab. -/
def RegularEndpoints : Prop :=
  (∀ x, g x = u → ¬IsCriticalPointAt ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)) g x) ∧
  (∀ x, g x = v → ¬IsCriticalPointAt ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)) g x) ∧
  (∀ x, f₀ x = u → ¬IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₀ x) ∧
  (∀ x, f₀ x = v → ¬IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₀ x) ∧
  (∀ x, f₁ x = u → ¬IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₁ x) ∧
  (∀ x, f₁ x = v → ¬IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₁ x)

/-- Checkpoint 2: a genuine common band isolates an entire value fiber across
all three strata; multiplicity and simultaneous end/interior values are allowed. -/
def CommonBandCheckpoint : Prop :=
  RegularEndpoints (U := U) (g := g) (f₀ := f₀) (f₁ := f₁) (u := u) (v := v) →
  ∀ c ∈ allCriticalValues F, ∃ ε : ℝ, 0 < ε ∧
    Icc (c - ε) (c + ε) ⊆ Ioo u v ∧
    (∀ x, g x ∈ Icc (c - ε) (c + ε) →
      IsCriticalPointAt ((𝓘(ℝ, Euclidean4)).prod (𝓡∂ 1)) g x → g x = c) ∧
    (∀ x, f₀ x ∈ Icc (c - ε) (c + ε) →
      IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₀ x → f₀ x = c) ∧
    (∀ x, f₁ x ∈ Icc (c - ε) (c + ε) →
      IsCriticalPointAt (𝓘(ℝ, Euclidean4)) f₁ x → f₁ x = c)

#check ExactMembershipCheckpoint
#check CommonBandCheckpoint
end Poincare4D.HCAllStrataCriticalValueContract
