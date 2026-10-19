import Poincare4D.InfiniteLinearTower

/-! The open-stage construction has exactly the final topology of the
original complete compact plumbing stages. Thus it does not change the
infinite quotient topology to obtain its open finite neighborhoods. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.InfiniteActualTower

open Set Topology

universe u

theorem isOpen_iff_wholeInclusion (sign : ℕ → Bool) (U : Set (Limit sign)) :
    IsOpen U ↔ ∀ n, IsOpen (wholeInclusion sign n ⁻¹' U) := by
  constructor
  · intro h n
    exact h.preimage (wholeInclusion sign n).continuous
  · intro h
    apply (system sign).isOpen_iff_incl.mpr
    intro n
    have he : (system sign).incl n ⁻¹' U =
        (Subtype.val : OpenStage sign n → FiniteActualTower.Linear.Stage sign n) ⁻¹'
          (wholeInclusion sign n ⁻¹' U) := by
      ext x
      change (system sign).incl n x ∈ U ↔ wholeInclusion sign n x.val ∈ U
      rw [wholeInclusion_restrict]
    rw [he]
    exact (h n).preimage continuous_subtype_val

/-- Continuous maps out of the actual infinite space are exactly the
maps whose restrictions to every original complete compact stage are
continuous. No compatibility or final-topology assertion is postulated. -/
theorem continuous_iff_wholeInclusion (sign : ℕ → Bool)
    {X : Type u} [TopologicalSpace X] (f : Limit sign → X) :
    Continuous f ↔ ∀ n, Continuous (f ∘ wholeInclusion sign n) := by
  constructor
  · intro hf n
    exact hf.comp (wholeInclusion sign n).continuous
  · intro h
    apply continuous_def.mpr
    intro U hU
    apply (isOpen_iff_wholeInclusion sign (f ⁻¹' U)).mpr
    intro n
    exact hU.preimage (h n)

end Poincare4D.InfiniteActualTower
