import IdealDiskSepTarget
import IdealDiskDisjointTarget
import IdealStepOneTarget
import Localization

/-!
# Steps 1 and 2 for a path design on a compact core (frozen targets, revision 2)

Freedman 1982, §8 (pp. 426–427): `α₁` divides out the Whitehead continua and is approximable by homeomorphisms
(Step 1); `α₂` divides out the disks `α₁(dᵢ)`, a null family of flat 2-cells, and is approximable by
homeomorphisms by Theorem 7.2 (Step 2). The shrinking theorems of the October library are stated for compact metric
spaces, so both steps are stated on a compact core of the model.

* `coreK`: the compact core `{X | X.2.1 ∈ [-1, 2] ∧ ‖X.2.2‖ ≤ 3}` of `Ambient = Real.Angle × ℝ × ℂ`;
  `coreU`: the open set `{X | X.2.1 ∈ (-1, 2) ∧ ‖X.2.2‖ < 3}`.
* `restrictPiece π coreK : ↥coreK → ↥(π '' coreK)` (October library): the restriction of a Step 1 map `π`.
* `IsDiskQuotient P θ π α₂`: `α₂` is a continuous surjection of `↥(π '' coreK)` onto a (metric) space which
  identifies two points exactly if they are equal or lie in the image `π '' placedDisk p (θ e p)` of one disk.

**`idealCoreTarget`** (the core contains the design). `coreK` is compact, `coreU` is open, `coreU ⊆ coreK`, the
frontier of `coreK` misses `coreU`; for every path design `P`: every stage and every closed hole lies in `coreU`;
for a design without empty paths and a disk family for a tolerance below the gaps every placed disk lies in `coreU`;
and for every Step 1 map `π`: `coreU` is saturated, `π '' coreU` is open and lies in `π '' coreK`.

**`idealStepTwoTarget`.** For a path design `P` (no empty paths), a disk family `θ` for a tolerance below the gaps,
all of whose disks have separated hatch pieces, and a Step 1 map `π`:
1. (Step 1 on the core) for every depth `m`, `restrictPiece π coreK` is approximable by homeomorphisms
   `↥coreK ≃ₜ ↥(π '' coreK)` which agree with it off the stage `stage4 P m`.
2. A disk quotient `α₂` into a metric space exists.
3. (Step 2) Every disk quotient `α₂` into a metric space is approximable by homeomorphisms which agree with it on
   any given closed set which misses the images of all disks.
4. The image of the collar `{x | x ∉ coreU}` under `restrictPiece π coreK` is closed and misses the images of all
   disks (so 1 and 3 compose relative to the collar).

Revision 2 (2026-11-10), after the independent review `REVIEW-STEP2-20261110.md` of revision 1 (commit
`eb3ca7f97`): the imports no longer include `IdealLemma81Target`; the facts about the core are a frozen statement;
clauses 1 and 3 are stated relative to the complement of any stage and to any closed set missing the disk images
(revision 1 had the collar only), and clause 4 is new. The exact text of revision 2 was not re-reviewed.

Not claimed: Step 3 (the elements `Qᵢ`, star-like neighbourhoods); the composite; Theorem 8.1; a statement on the
whole non-compact model; the adapter to actual tubes; standardness; DET; Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking (NearHomeomorphismRel restrictPiece)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- The compact core of the model. -/
def coreK : Set Ambient := {X | X.2.1 ∈ Icc (-1 : ℝ) 2 ∧ ‖X.2.2‖ ≤ 3}

/-- The open part of the core. -/
def coreU : Set Ambient := {X | X.2.1 ∈ Ioo (-1 : ℝ) 2 ∧ ‖X.2.2‖ < 3}

/-- A quotient map of the core of the Step 1 quotient by the images of the disks (Freedman's `α₂`). -/
def IsDiskQuotient (P : List Bool → Set (List Step)) (θ : List Bool → List Step → ℝ × ℝ → ℝ) {Q : Type}
    [MetricSpace Q] (π : Ambient → Q) {X₂ : Type} [TopologicalSpace X₂] (α₂ : ↥(π '' coreK) → X₂) : Prop :=
  Continuous α₂ ∧ Function.Surjective α₂ ∧
    ∀ u v : ↥(π '' coreK), α₂ u = α₂ v ↔
      u = v ∨ ∃ e : List Bool, ∃ p ∈ P e,
        (u : Q) ∈ π '' placedDisk p (θ e p) ∧ (v : Q) ∈ π '' placedDisk p (θ e p)

/-- **The compact core contains the design.** -/
def idealCoreTarget : Prop :=
  IsCompact coreK ∧ IsOpen coreU ∧ coreU ⊆ coreK ∧ Disjoint (frontier coreK) coreU ∧
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P →
    (∀ n : ℕ, stage4 P n ⊆ coreU) ∧
    (∀ (e : List Bool) (p : List Step), closedHole e p ⊆ coreU) ∧
    (∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
      (∀ e, ([] : List Step) ∉ P e) → (∀ e, ρ e < rightEndpoint e - leftEndpoint e) →
      IsDiskFamily P ρ ε κ W θ → ∀ e, ∀ p ∈ P e, placedDisk p (θ e p) ⊆ coreU) ∧
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
      (∀ x ∈ coreU, ∀ y, π y = π x → y ∈ coreU) ∧ IsOpen (π '' coreU) ∧ π '' coreU ⊆ π '' coreK

/-- **Steps 1 and 2 for a path design on the compact core.** -/
def idealStepTwoTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) →
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
      (∀ m : ℕ, NearHomeomorphismRel (restrictPiece π coreK) {x : ↥coreK | (x : Ambient) ∉ stage4 P m}) ∧
      (∃ (X₂ : Type) (_ : MetricSpace X₂) (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂) ∧
      (∀ {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ →
        ∀ A : Set ↥(π '' coreK), IsClosed A →
          (∀ e, ∀ p ∈ P e, ∀ u ∈ A, (u : Q) ∉ π '' placedDisk p (θ e p)) → NearHomeomorphismRel α₂ A) ∧
      IsClosed (restrictPiece π coreK '' {x : ↥coreK | (x : Ambient) ∉ coreU}) ∧
      ∀ e, ∀ p ∈ P e, ∀ u ∈ restrictPiece π coreK '' {x : ↥coreK | (x : Ambient) ∉ coreU},
        (u : Q) ∉ π '' placedDisk p (θ e p)

end Poincare4D.IdealDesign
