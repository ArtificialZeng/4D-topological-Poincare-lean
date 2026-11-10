import IdealHoleConeTarget
import IdealHolesTarget
import StarLikeChart

/-!
# Step 3 for a path design: the three comparison statements and the star-like charts (frozen targets)

Freedman 1982, §8 Step 3 (pp. 429–431); route `SPEC.md` §§3, 6–9 of this scope. Notation of
`IdealHoleConeTarget.lean`: for `p ∈ P e`, a quotient `qc : ↥coreK → Xc` of the compact core by `𝒢_c` (the disk of
`(e, p)` and the elements of Wh in the closed hole) and a quotient `qm : ↥coreK → Xm` by the model decomposition
`𝒢_mod` at a ratio `lam₁ > 1` (the disk and the radial copies of those elements at the ratios `0 < lam ≤ lam₁`).
`holeSet e p` is the closed hole as a subset of the core.

Four statements. The first three are the leaves H4, H6, H8 of the route; the fourth is Step 3 itself and follows
from them (leaf H9).

* **`idealHoleETarget` ((E′), the relative Addendum E).** For a disk family all of whose disks have separated
  hatch pieces, a Step 1 map `π`, a disk quotient `α₂` and a quotient `qc` by `𝒢_c`: there is a homeomorphism
  `b' : Xc ≃ₜ X₂` with `b' (qc x) = α₂ (restrictPiece π coreK x)` for every point `x` of the closed hole.
* **`idealHoleCTarget` ((C′), Theorem 7.4 with Addendum C as a statement about pairs).** There is `Λ₀ > 1` such
  that for every `1 < lam₁ < Λ₀`, every quotient `qc` by `𝒢_c` and every quotient `qm` by `𝒢_mod` at the ratio
  `lam₁` there is a homeomorphism `a' : Xc ≃ₜ Xm` which carries the image of the closed hole onto the image of the
  closed hole.
* **`idealHoleMTarget` ((M), the cone chart).** There is `Λ₀ > 1` such that for every `1 < lam₁ < Λ₀` and every
  quotient `qm` by `𝒢_mod` at the ratio `lam₁` the image of the closed hole has a star-like chart in `Xm`.
* **`idealStepThreeTarget` (Step 3).** For a disk family all of whose disks have separated hatch pieces, a Step 1
  map `π` and a disk quotient `α₂`: every hole image `holeImage π α₂ e p`, `p ∈ P e`, has a star-like chart in the
  Step 2 quotient. This is the hypothesis `hstar` of the conditional `idealAssemblyTarget`.

None of the four is proved by this file. Not claimed: Theorem 8.1 on the whole model, the type III element, the
attaching region, the adapter to actual tubes, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking (restrictPiece StarLikeChart)
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- The closed hole of `(e, p)` as a subset of the compact core. -/
def holeSet (e : List Bool) (p : List Step) : Set ↥coreK := {x | (x : Ambient) ∈ closedHole e p}

/-- **(E′): the quotient by `𝒢_c` is homeomorphic to the Step 2 quotient, relative to the hole.** -/
def idealHoleETarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) →
    ∀ (e : List Bool), ∀ p ∈ P e,
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
    ∀ {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ →
    ∀ {Xc : Type} [MetricSpace Xc] (qc : ↥coreK → Xc), IsHoleCQuotient P θ e p qc →
      ∃ b' : Xc ≃ₜ X₂, ∀ x ∈ holeSet e p, b' (qc x) = α₂ (restrictPiece π coreK x)

/-- **(C′): the quotients by `𝒢_c` and by `𝒢_mod` are homeomorphic as pairs with the image of the hole.** -/
def idealHoleCTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    ∀ (e : List Bool), ∀ p ∈ P e, ∃ Λ₀ : ℝ, 1 < Λ₀ ∧ ∀ lam₁ : ℝ, 1 < lam₁ → lam₁ < Λ₀ →
      ∀ {Xc : Type} [MetricSpace Xc] (qc : ↥coreK → Xc), IsHoleCQuotient P θ e p qc →
      ∀ {Xm : Type} [MetricSpace Xm] (qm : ↥coreK → Xm), IsHoleModQuotient P θ e p lam₁ qm →
        ∃ a' : Xc ≃ₜ Xm, a' '' (qc '' holeSet e p) = qm '' holeSet e p

/-- **(M): the image of the hole in the model quotient has a star-like chart.** -/
def idealHoleMTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    ∀ (e : List Bool), ∀ p ∈ P e, ∃ Λ₀ : ℝ, 1 < Λ₀ ∧ ∀ lam₁ : ℝ, 1 < lam₁ → lam₁ < Λ₀ →
      ∀ {Xm : Type} [MetricSpace Xm] (qm : ↥coreK → Xm), IsHoleModQuotient P θ e p lam₁ qm →
        Nonempty (StarLikeChart (qm '' holeSet e p))

/-- **Step 3: every hole image has a star-like chart in the Step 2 quotient.** -/
def idealStepThreeTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → (∀ e, ([] : List Step) ∉ P e) →
  ∀ (ρ ε κ : List Bool → ℝ) (W : List Bool → List Step → ℝ) (θ : List Bool → List Step → ℝ × ℝ → ℝ),
    (∀ e, ρ e < rightEndpoint e - leftEndpoint e) → IsDiskFamily P ρ ε κ W θ →
    (∀ e, ∀ p ∈ P e, IsDiskSep e (lastSign p) (relBelow P e p) (θ e p)) →
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
    ∀ {X₂ : Type} [MetricSpace X₂] (α₂ : ↥(π '' coreK) → X₂), IsDiskQuotient P θ π α₂ →
      ∀ (e : List Bool), ∀ p ∈ P e, Nonempty (StarLikeChart (holeImage π α₂ e p))

end Poincare4D.IdealDesign
