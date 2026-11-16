import B2SStatements
import B2SBirthPatch
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

/-- Candidate bounded worker tasks; these definitions assert no existence proof. -/
def WFlatCutoff : Prop := ∀ V : Set E5, IsOpen V → (0:E5) ∈ V →
  ∃ (χ : E5 → ℝ) (O K : Set E5), ContDiff ℝ ∞ χ ∧ IsOpen O ∧ (0:E5) ∈ O ∧
    IsCompact K ∧ K ⊆ V ∧ EqOn χ 1 O ∧ EqOn χ 0 Kᶜ

def WBirthNondegenerate : Prop := ∀ r : ℝ, 0 < r →
  IsNondegenerateCriticalPointAt 𝓘(ℝ,E5) (birth (3*r^2)) (axis r) ∧
  IsNondegenerateCriticalPointAt 𝓘(ℝ,E5) (birth (3*r^2)) (axis (-r))

def WBirthOrbit : Prop := ∀ r : ℝ, 0 < r → ∃ gamma : ℝ → E5,
  (∀ t, HasDerivAt gamma (birthVector (3*r^2) (gamma t)) t) ∧
  Tendsto gamma atBot (nhds (axis (-r))) ∧ Tendsto gamma atTop (nhds (axis r))

def WFiniteRadialGap : Prop := ∀ (n : ℕ) (p q : Fin n → ℂ),
  (∀ i, ‖p i‖ ≠ ‖q i‖) → ∃ ε : ℝ, 0 < ε ∧
    ∀ (u v : Fin n → ℂ), (∀ i, dist (u i) (p i) < ε) →
      (∀ i, dist (v i) (q i) < ε) → ∀ i, ‖u i‖ ≠ ‖v i‖

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : Section10Skeleton.RelTriad U}

def WChangesTrans (D : BoundaryData Z) : Prop := ∀ S T R : MorseState D,
  Changes S T → Changes T R → Changes S R
end Poincare4D.B2S
