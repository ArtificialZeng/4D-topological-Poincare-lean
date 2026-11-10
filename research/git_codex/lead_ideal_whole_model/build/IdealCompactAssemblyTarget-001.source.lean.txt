import IdealAssemblyTarget
import IdealStepThreeTarget

/-!
LEAD-CX-H10 phase 1: statement only; no theorem is proved in this module.
The explicit Step 3 hypothesis supplies the hole charts formerly called hstar.
The source, maps, relative sets and both conclusions are literally those of
IdealAssemblyTarget. This is a compact-core endpoint, not Theorem 8.1 on a handle.
-/
set_option autoImplicit false
namespace Poincare4D.IdealWholeModel
open Set
open Poincare4D.IdealDesign
open Poincare4D.BingShrinking (NearHomeomorphismRel restrictPiece)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- Unproved corollary shape: Step 3 supplies all local star-like hole charts. -/
def idealCompactAssemblyTarget : Prop :=
  idealStepThreeTarget →
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) →
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
    ∀ {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ →
    ∀ {Y : Type} [MetricSpace Y] (α₃ : X₂ → Y), IsHoleQuotient P π α₂ α₃ →
      ∀ A : Set ↥coreK, IsClosed A → ∀ m : ℕ, (∀ x ∈ A, (x : Ambient) ∉ stage4 P m) →
        (∀ e, ∀ p ∈ P e, ∀ x ∈ A, (x : Ambient) ∉ placedDisk p (θ e p)) →
        (∀ e, ∀ p ∈ P e, ∀ x ∈ A, (x : Ambient) ∉ closedHole e p) →
        NearHomeomorphismRel α₃ (α₂ '' (restrictPiece π coreK '' A)) ∧
        NearHomeomorphismRel (α₃ ∘ α₂ ∘ restrictPiece π coreK) A

end Poincare4D.IdealWholeModel
