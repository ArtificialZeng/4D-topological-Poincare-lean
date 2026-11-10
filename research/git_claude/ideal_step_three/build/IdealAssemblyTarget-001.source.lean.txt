import IdealHolesTarget
import StarLikeChart

/-!
# Theorem 8.1 on the compact core for a path design, CONDITIONAL on Step 3 (frozen target)

Freedman 1982, §8 (pp. 426–431): `α = α₃ ∘ α₂ ∘ α₁`, each factor approximable by homeomorphisms, hence `α`
(Fact 7.1).

**This statement is a conditional reduction.** Its hypothesis `hstar` — every hole image has a star-like chart in
the Step 2 quotient — is the content of Freedman's Step 3 (Stages 1–4, pp. 429–430; Theorem 7.4 with Addenda C and
E) and is NOT proved (`SPEC.md` of this scope). The statement records exactly what Step 3 has to deliver and that
nothing else is missing for the composite on the core.

**`idealAssemblyTarget`.** For a path design `P` (no empty paths), a disk family `θ` for a tolerance below the gaps,
all of whose disks have separated hatch pieces, a Step 1 map `π`, a disk quotient `α₂` and a hole quotient `α₃`
(both into metric spaces): IF every hole image `holeImage π α₂ e p`, `p ∈ P e`, has a star-like chart, THEN
1. `α₃` is approximable by homeomorphisms which agree with it on the image of the collar `{x | x ∉ coreU}`;
2. the composite `α₃ ∘ α₂ ∘ restrictPiece π coreK : ↥coreK → Y` is approximable by homeomorphisms which agree with
   it on the collar.

Not claimed: the hypothesis `hstar` (Step 3); Theorem 8.1; a statement on the whole non-compact model; the type III
element and the attaching region; the adapter to actual tubes; standardness; DET; Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking (NearHomeomorphismRel restrictPiece StarLikeChart)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- **Theorem 8.1 on the compact core, conditional on star-like charts of the hole images (Step 3).** -/
def idealAssemblyTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) →
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
    ∀ {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ →
    ∀ {Y : Type} [MetricSpace Y] (α₃ : X₂ → Y), IsHoleQuotient P π α₂ α₃ →
      (∀ e, ∀ p ∈ P e, Nonempty (StarLikeChart (holeImage π α₂ e p))) →
      NearHomeomorphismRel α₃ (α₂ '' (restrictPiece π coreK '' {x : ↥coreK | (x : Ambient) ∉ coreU})) ∧
      NearHomeomorphismRel (α₃ ∘ α₂ ∘ restrictPiece π coreK) {x : ↥coreK | (x : Ambient) ∉ coreU}

end Poincare4D.IdealDesign
