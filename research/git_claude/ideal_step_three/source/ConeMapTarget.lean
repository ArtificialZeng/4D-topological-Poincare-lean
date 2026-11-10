import StarLike

/-!
# The cone of a quotient (frozen target)

Freedman 1982, §8, Step 3, Stage 3 (p. 430): "If one were to look for the base `Z` of the cone, it would be `S³`
divided by the generalized Whitehead continua". Generic bookkeeping: a continuous surjection `g : Z₀ → Z` of the
bases induces a map of the cones (`Cone`, October library: `Z × ℝ` with the heights `≤ 0` collapsed) whose fibres
are the radial copies of the fibres of `g`.

**`coneMapTarget`.** For topological spaces `Z₀`, `Z` and a continuous surjection `g : Z₀ → Z` there is a continuous
surjection `G : Cone Z₀ → Cone Z` with `G (mk (z, t)) = mk (g z, t)`, such that
`G (mk (z, t)) = G (mk (z', t'))` exactly if `g z = g z'` and `t = t'`, or `t ≤ 0` and `t' ≤ 0`; and for every
`q : Z → ℝ` it carries the closed star of `q ∘ g` onto the closed star of `q`.

Not claimed: that `G` is a quotient map or closed; any particular cone, the design, Step 3, Theorem 8.1,
standardness, DET, Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ConeMap

open Set
open Poincare4D.BingShrinking (Cone closedStar)

/-- **The cone of a quotient.** -/
def coneMapTarget : Prop :=
  ∀ {Z₀ Z : Type} [TopologicalSpace Z₀] [TopologicalSpace Z] (g : Z₀ → Z), Continuous g → Function.Surjective g →
    ∃ G : Cone Z₀ → Cone Z, Continuous G ∧ Function.Surjective G ∧
      (∀ (z : Z₀) (t : ℝ), G (Cone.mk (z, t)) = Cone.mk (g z, t)) ∧
      (∀ (z z' : Z₀) (t t' : ℝ), G (Cone.mk (z, t)) = G (Cone.mk (z', t')) ↔
        (g z = g z' ∧ t = t') ∨ (t ≤ 0 ∧ t' ≤ 0)) ∧
      ∀ q : Z → ℝ, G '' closedStar (fun z => q (g z)) = closedStar q

end Poincare4D.ConeMap
