import IdealCompactAssemblyTarget
import IdealAmbientRelationTarget

/-!
LEAD-CX-H10 phase 1: unproved compact-to-Ambient localization endpoint.
This is an intermediate alpha-minus statement, not the whole-handle alpha target.
Continuous source majorants make the noncompact approximation quantifier explicit.
The collar is fixed by agreement with the quotient map, not an ill-typed h x = x.
-/
set_option autoImplicit false
namespace Poincare4D.IdealWholeModel
open Set Topology
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- The source-majorant form of noncompact approximation relative to A. -/
def MajorantNearHomeomorphismRel {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (q : X → Y) (A : Set X) : Prop :=
  ∀ η : X → ℝ, Continuous η → (∀ x : X, 0 < η x) →
    ∃ h : X ≃ₜ Y, (∀ x : X, dist (q x) (h x) < η x) ∧ ∀ x ∈ A, h x = q x

/-- Unproved: quotient existence, canonical quotient homeomorphism, properness
and relative majorant approximation on the entire Ambient. The exterior is
singleton and fixed; no type III or attaching-circle completion is claimed. -/
def idealAmbientLocalizationTarget : Prop :=
  idealStepThreeTarget →
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) →
    (∃ (Y : Type) (_ : MetricSpace Y) (q : Ambient → Y), IsAmbientMinusQuotient P θ q) ∧
    (∃ h : Ambient ≃ₜ AmbientMinusQuotient P θ,
      ∀ x : Ambient, x ∉ coreU → h x = ambientMinusProjection P θ x) ∧
    ∀ {Y : Type} [MetricSpace Y] (q : Ambient → Y), IsAmbientMinusQuotient P θ q →
      IsProperMap q ∧ ∀ A : Set Ambient, IsClosed A →
      ∀ m : ℕ, (∀ x ∈ A, x ∉ stage4 P m) →
        (∀ e, ∀ p ∈ P e, ∀ x ∈ A, x ∉ placedDisk p (θ e p)) →
        (∀ e, ∀ p ∈ P e, ∀ x ∈ A, x ∉ closedHole e p) →
          MajorantNearHomeomorphismRel q (A ∪ coreUᶜ)

end Poincare4D.IdealWholeModel
