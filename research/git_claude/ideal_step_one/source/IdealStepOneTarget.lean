import IdealStagesTarget
import DefiningSequence

/-!
# Ideal design I5c: Freedman §8 Step 1 for a path design (frozen target)

Freedman 1982, §8: "Consider the family of closed sets {the components of `⋂ Xₙ`} called Wh" (p. 425) and
"Step 1. Divide out to points the generalized Whitehead continua of Wh. These lie at Cantor-set levels … The
projection map is `α₁`. By Theorem 7.4, Addendum D, `α₁` is ABH" (p. 427).

`stage4 P n` are the four-dimensional stages of the path design `P`, unions of the pieces `piece4 e p`
(`IdealStagesTarget`).

* `SameStagePiece P n x y`: the points `x`, `y` lie in one piece of depth `n`.
* `IsStepOneMap P π`: `π` is a quotient map of the decomposition: a continuous closed surjection such that two
  points have the same image exactly if they are equal or lie in one piece at every depth.

**`idealStepOneTarget`.** For every path design:
1. a Step 1 map onto a metric space exists;
2. for every Step 1 map `π` onto a metric space `Q`:
   * the stages are a defining sequence for `π`;
   * the fibre of a point of `⋂ₙ stage4 P n` is its component in that intersection (an element of Wh), and the
     fibre of every other point is the point;
   * `π` is approximable by homeomorphisms: for every `m` and `ε > 0` there is a homeomorphism `Ambient ≃ₜ Q`
     within `ε` of `π` which agrees with `π` off the stage of depth `m`.

Revision 2 (2026-11-10, before any proof was officially compiled, after the independent review of revision 1):
`m + 1` becomes `m` (review finding 1).

Not claimed: control relative to the disks (Lemma 8.1), the position of the disks in `Q`, Steps 2–3, Theorem 8.1,
the comparison with the tubes of an actual Casson handle, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Set
open Poincare4D.BingShrinking (DefiningSequenceData)
open Poincare4D.BingShrinking.Whitehead (Ambient)

/-- Two points lie in one piece of depth `n`. -/
def SameStagePiece (P : List Bool → Set (List Step)) (n : ℕ) (x y : Ambient) : Prop :=
  ∃ (e : List Bool) (p : List Step), e.length = n ∧ p ∈ P e ∧ x ∈ piece4 e p ∧ y ∈ piece4 e p

/-- A quotient map of the decomposition of the stages (Freedman's `α₁`). -/
def IsStepOneMap (P : List Bool → Set (List Step)) {Q : Type} [TopologicalSpace Q] (π : Ambient → Q) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ IsClosedMap π ∧
    ∀ x y : Ambient, π x = π y ↔ x = y ∨ ∀ n : ℕ, SameStagePiece P n x y

/-- **Step 1 for a path design.** -/
def idealStepOneTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P →
    (∃ (Q : Type) (_ : MetricSpace Q) (π : Ambient → Q), IsStepOneMap P π) ∧
    ∀ {Q : Type} [MetricSpace Q] (π : Ambient → Q), IsStepOneMap P π →
      DefiningSequenceData π (stage4 P) ∧
      (∀ x ∈ ⋂ n, stage4 P n, π ⁻¹' {π x} = connectedComponentIn (⋂ n, stage4 P n) x) ∧
      (∀ x, x ∉ ⋂ n, stage4 P n → π ⁻¹' {π x} = {x}) ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε → ∃ h : Ambient ≃ₜ Q,
        (∀ x, dist (h x) (π x) < ε) ∧ ∀ x, x ∉ stage4 P m → h x = π x

end Poincare4D.IdealDesign
