import IdealStagesTarget
import DefiningSequence

/-!
# Ideal design I5b: the stages of a path design shrink (frozen target)

Freedman 1982, §8 Step 1 (p. 427): "Divide out to points the generalized Whitehead continua of Wh. These lie at
Cantor-set levels … By Theorem 7.4, Addendum D, `α₁` is ABH." Addendum D (p. 424) is the shrinking of the stages:
the next stage can be made small inside the present one, because the levels of the middle third are free.

`stage4 P n` are the four-dimensional stages of the path design `P` (`IdealStagesTarget`): the union of the pieces
`tube p × cellN e`, `|e| = n`, `p ∈ P e`, with padded cells.

**`idealStageShrinkTarget`.** For every path design the stages shrink in the sense of the library
(`ShrinksInside`, module `DefiningSequence`): for every stage `i` and every `ε > 0` there are a later stage `j` and
a homeomorphism of the ambient space which is the identity off `stage4 P i`, keeps every point of `stage4 P i` in
its component, and makes every component of `stage4 P j` smaller than `ε`.

Not claimed: the decomposition space and the quotient map (I5c), control relative to the disks (Lemma 8.1),
Steps 2–3, Theorem 8.1, standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.IdealDesign

open Poincare4D.BingShrinking (ShrinksInside)
open Poincare4D.BingShrinking.Whitehead (Ambient)

/-- **The stages of a path design shrink.** -/
def idealStageShrinkTarget : Prop :=
  ∀ (P : List Bool → Set (List Step)), IsPathDesign P → ShrinksInside (stage4 P) (∅ : Set Ambient)

end Poincare4D.IdealDesign
