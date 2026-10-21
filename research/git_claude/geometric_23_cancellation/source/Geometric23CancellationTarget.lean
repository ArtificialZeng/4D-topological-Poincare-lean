import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# CX-CLAUDE-W11 frozen target, checkpoint 1: dome absorption

W11 (DET-plan node C) is the classical topological Morse cancellation lemma that Freedman uses at the very end of
§10 (1982, p. 451): "Since the Morse cancellation lemma proceeds in the topological category each (Zᵢ; ∂⁻Zᵢ, ∂⁺Zᵢ) is
a topological product". Its proof has three local pieces.

1. **Realization transfer (OPEN).** A pair of actual 2- and 3-handles whose attaching sphere and belt sphere meet in
   exactly one standard transverse point is homeomorphic, rel the lower face and vertical side, to a standard
   cancelling-pair model. The existing on-W API cannot state this: it gives no belt sphere, middle level or incidence
   chart (see REPORT.md).
2. **Model geometry (OPEN).** The standard model slab ∪ h² ∪ h³ is the region under a continuous non-negative profile
   φ with compact support.
3. **Dome absorption (THIS checkpoint).** For any base `B` and any continuous `φ ≥ 0`, the region
   `{(z,t) | -1 ≤ t ≤ φ z}` is homeomorphic to the slab `B × [-1,0]`, with these properties:
   - the homeomorphism preserves the base coordinate (hence the vertical side);
   - it fixes the lower face `t = -1` pointwise;
   - it is the identity wherever `φ z = 0`;
   - it carries the top graph `t = φ z` onto the top face `t = 0`.

No product, cancellation or chart certificate is an input of the frozen Prop: the homeomorphism is an output.
-/

noncomputable section
set_option autoImplicit false
open Set Topology

namespace Poincare4D.Geometric23Cancellation

universe u

variable {B : Type u} [TopologicalSpace B]

/-- The collar slab `B × [-1, 0]` inside `B × ℝ`. -/
def slab (B : Type u) : Set (B × ℝ) := {p | -1 ≤ p.2 ∧ p.2 ≤ 0}

/-- The region under a profile `φ` above the lower face. -/
def domeRegion (φ : B → ℝ) : Set (B × ℝ) := {p | -1 ≤ p.2 ∧ p.2 ≤ φ p.1}

/-- The literal output of dome absorption. -/
structure DomeAbsorption (φ : B → ℝ) where
  h : domeRegion φ ≃ₜ slab B
  base : ∀ p : domeRegion φ, ((h p : B × ℝ)).1 = (p : B × ℝ).1
  lower_fixed : ∀ p : domeRegion φ, (p : B × ℝ).2 = -1 → (h p : B × ℝ) = p
  outside_fixed : ∀ p : domeRegion φ, φ (p : B × ℝ).1 = 0 → (h p : B × ℝ) = p
  top_to_top : ∀ p : domeRegion φ, (p : B × ℝ).2 = φ (p : B × ℝ).1 → ((h p : B × ℝ)).2 = 0

/-- Frozen checkpoint-1 target: every continuous nonnegative profile over every base is absorbed. -/
def domeAbsorptionTarget : Prop :=
  ∀ (B : Type u) [TopologicalSpace B] (φ : B → ℝ), Continuous φ → (∀ z, 0 ≤ φ z) →
    Nonempty (DomeAbsorption φ)

end Poincare4D.Geometric23Cancellation

#check @Poincare4D.Geometric23Cancellation.DomeAbsorption
#print Poincare4D.Geometric23Cancellation.domeAbsorptionTarget
