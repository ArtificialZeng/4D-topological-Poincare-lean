import IdealHolesTarget
import StarLikeChart

/-!
# The composite on the compact core for a path design, CONDITIONAL on Step 3 (frozen target, revision 2)

Freedman 1982, §8 (pp. 426–431): `α = α₃ ∘ α₂ ∘ α₁`, each factor approximable by homeomorphisms, hence `α`
(Fact 7.1).

**This statement is a conditional reduction.** Its hypothesis `hstar` — every hole image has a star-like chart in
the Step 2 quotient — is the content of Freedman's Step 3 (Stages 1–4, pp. 429–430; Theorem 7.4 with Addenda C and
E) and is NOT proved (`SPEC.md` of this scope). The statement records exactly what Step 3 has to deliver and that
nothing else is missing for the composite on the core.

**`idealAssemblyTarget`.** For a path design `P` (no empty paths), a disk family `θ` for a tolerance below the gaps,
all of whose disks have separated hatch pieces, a Step 1 map `π`, a disk quotient `α₂` and a hole quotient `α₃`
(both into metric spaces): IF every hole image `holeImage π α₂ e p`, `p ∈ P e`, has a star-like chart, THEN for
every closed set `A` of the core which misses some stage `stage4 P m`, every placed disk and every closed hole
1. `α₃` is approximable by homeomorphisms which agree with it on the image of `A`;
2. the composite `α₃ ∘ α₂ ∘ restrictPiece π coreK : ↥coreK → Y` is approximable by homeomorphisms which agree with
   it on `A`.

The collar `{x | x ∉ coreU}` is such a set (`m = 0`; `idealCoreTarget`).

Revision 2 (independent pre-proof review `REVIEW-H1H2-20261110.md`, MINOR 1): revision 1 had the collar only; the
relative set is now any such `A`, as in revision 2 of `idealStepTwoTarget`.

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

/-- **The composite on the compact core, conditional on star-like charts of the hole images (Step 3).** -/
def idealAssemblyTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) →
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
    ∀ {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ →
    ∀ {Y : Type} [MetricSpace Y] (α₃ : X₂ → Y), IsHoleQuotient P π α₂ α₃ →
      (∀ e, ∀ p ∈ P e, Nonempty (StarLikeChart (holeImage π α₂ e p))) →
      ∀ A : Set ↥coreK, IsClosed A → ∀ m : ℕ, (∀ x ∈ A, (x : Ambient) ∉ stage4 P m) →
        (∀ e, ∀ p ∈ P e, ∀ x ∈ A, (x : Ambient) ∉ placedDisk p (θ e p)) →
        (∀ e, ∀ p ∈ P e, ∀ x ∈ A, (x : Ambient) ∉ closedHole e p) →
        NearHomeomorphismRel α₃ (α₂ '' (restrictPiece π coreK '' A)) ∧
        NearHomeomorphismRel (α₃ ∘ α₂ ∘ restrictPiece π coreK) A

end Poincare4D.IdealDesign
