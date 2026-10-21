import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Poincare4D.Freedman.Proper.StandardCappedCylinder

/-!
# CL-Q-CORE frozen target: compatible exhaustion homeomorphisms assemble to a homeomorphism

DET plan (`codex-3/research/git_codex/det_lane_plan/PLAN.md`, node Q, W12) intends a core theorem
`CompatibleProperProductExhaustion U → SameWBareProduct U`. This file freezes its exact
topological content.

`CompatibleExhaustionHomeomorphs X Y` packages:
* a nested sequence `K n` of subsets of `X` whose interiors cover `X`;
* subsets `L n` of `Y` whose interiors cover `Y`;
* homeomorphisms `e n : K n ≃ₜ L n` extending each other (`e (n+1) = e n` on `K n`).

Nestedness of `L` and inverse compatibility are consequences, not fields. Compactness and properness of the stages
(the DET plan's stronger sketch) imply nothing more is needed here, so the target is the weakest honest form. The
consumer is the product binder of `Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`,
`Nonempty (CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ ({p}ᶜ : Set M) × unitInterval)`.

Producing the compatible stage homeomorphisms for the actual `W` is the remaining W11/W12 geometry. It is NOT
provided here.
-/

noncomputable section
set_option autoImplicit false
open Set Topology

namespace Poincare4D.ProperExhaustionProduct

universe u v

/-- Compatible homeomorphisms between nested exhaustions whose interiors cover. -/
structure CompatibleExhaustionHomeomorphs (X : Type u) (Y : Type v)
    [TopologicalSpace X] [TopologicalSpace Y] where
  K : ℕ → Set X
  L : ℕ → Set Y
  e : ∀ n, K n ≃ₜ L n
  K_mono : ∀ n, K n ⊆ K (n+1)
  K_cover : ∀ x : X, ∃ n, x ∈ interior (K n)
  L_cover : ∀ y : Y, ∃ n, y ∈ interior (L n)
  compat : ∀ n (x : X) (hx : x ∈ K n),
    ((e (n+1) ⟨x, K_mono n hx⟩ : L (n+1)) : Y) = (e n ⟨x, hx⟩ : Y)

/-- Frozen CL-Q-CORE target: such data always give a homeomorphism `X ≃ₜ Y`. -/
def properExhaustionProductTarget : Prop :=
  ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y],
    CompatibleExhaustionHomeomorphs X Y → Nonempty (X ≃ₜ Y)

/-- The endpoint form: compatible exhaustions of the actual capped cylinder and the product. -/
def sameWBareProductOfExhaustionTarget : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] (p : M) (U : TopologicalSpace.Opens ({p}ᶜ : Set M)),
    CompatibleExhaustionHomeomorphs (ProperCobordism.CappedCylinder (U : Set ({p}ᶜ : Set M)))
      (({p}ᶜ : Set M) × unitInterval) →
    Nonempty (ProperCobordism.CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ ({p}ᶜ : Set M) × unitInterval)

end Poincare4D.ProperExhaustionProduct

#check @Poincare4D.ProperExhaustionProduct.CompatibleExhaustionHomeomorphs
#print Poincare4D.ProperExhaustionProduct.properExhaustionProductTarget
#print Poincare4D.ProperExhaustionProduct.sameWBareProductOfExhaustionTarget
