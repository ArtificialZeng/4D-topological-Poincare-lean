import Poincare4D.InfiniteBranchingTower

/-! The open-stage construction has exactly the final topology of the
original complete compact plumbing stages. Thus it does not change the
infinite quotient topology to obtain its open finite neighborhoods. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.InfiniteBranchingPlumbingTower

open Set Topology

universe u

theorem isOpen_iff_wholeInclusion (T:FiniteBranchingPlumbingTower.LevelTree) (U : Set (Limit T)) :
    IsOpen U ↔ ∀ n, IsOpen (wholeInclusion T n ⁻¹' U) := by
  constructor
  · intro h n
    exact h.preimage (wholeInclusion T n).continuous
  · intro h
    apply (system T).isOpen_iff_incl.mpr
    intro n
    have he : (system T).incl n ⁻¹' U =
        (Subtype.val : OpenStage T n → FiniteBranchingPlumbingTower.Stage T n) ⁻¹'
          (wholeInclusion T n ⁻¹' U) := by
      ext x
      change (system T).incl n x ∈ U ↔ wholeInclusion T n x.val ∈ U
      rw [wholeInclusion_restrict]
    rw [he]
    exact (h n).preimage continuous_subtype_val

/-- Continuous maps out of the actual infinite space are exactly the
maps whose restrictions to every original complete compact stage are
continuous. No compatibility or final-topology assertion is postulated. -/
theorem continuous_iff_wholeInclusion (T:FiniteBranchingPlumbingTower.LevelTree)
    {X : Type u} [TopologicalSpace X] (f : Limit T → X) :
    Continuous f ↔ ∀ n, Continuous (f ∘ wholeInclusion T n) := by
  constructor
  · intro hf n
    exact hf.comp (wholeInclusion T n).continuous
  · intro h
    apply continuous_def.mpr
    intro U hU
    apply (isOpen_iff_wholeInclusion T (f ⁻¹' U)).mpr
    intro n
    exact hU.preimage (h n)

end Poincare4D.InfiniteBranchingPlumbingTower
