import PrototypeQuotientNullity
import WhiteheadLimitQuotient
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BingShrinking.Whitehead.ThreadedQuotientImageNullityContract
open PrototypeLimitQuotientContract
/-- These are exactly the existing all-gap producer's output hypotheses. -/
def FamilyInput (W : List Bool → ℝ) (θ : List Bool → ℝ × ℝ → ℝ)
    (ε κ : List Bool → ℝ) : Prop :=
  ∀ v, 0 < ε v ∧ 0 < κ v ∧ ε v + κ v < (1 / 3 : ℝ) ^ (v.length + 1) ∧
    TaggedOutput Unit v (ε v) (κ v) (W v) (fun _ => θ v)
def UniformThreadedImageNullityCheckpoint : Prop :=
  ∀ (W : List Bool → ℝ) (θ : List Bool → ℝ × ℝ → ℝ) (ε κ : List Bool → ℝ),
    FamilyInput W θ ε κ → ∀ η : ℝ, 0 < η → ∃ N : ℕ,
      ∀ v : List Bool, N ≤ v.length →
        ∀ x ∈ placedDisk v (θ v), ∀ y ∈ placedDisk v (θ v),
          dist (levelCollapse x) (levelCollapse y) < η
def FiniteLargeThreadedImagesCheckpoint : Prop :=
  ∀ (W : List Bool → ℝ) (θ : List Bool → ℝ × ℝ → ℝ) (ε κ : List Bool → ℝ),
    FamilyInput W θ ε κ → ∀ η : ℝ, 0 < η →
      {v : List Bool | η ≤ diam (levelCollapse '' placedDisk v (θ v))}.Finite
end Poincare4D.BingShrinking.Whitehead.ThreadedQuotientImageNullityContract
