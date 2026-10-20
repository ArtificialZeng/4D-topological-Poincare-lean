import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Finset.Sort

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Classical

#check ContDiff.differentiable_one
#check HasDerivAt.eventually_ne
#check isCompact_Icc
#check IsCompact.finite
#check IsCompact.of_isClosed_subset
#check isDiscrete_iff_nhdsNE
#check Filter.inf_principal_eq_bot
#check Finset.orderEmbOfFin
#check Finset.range_orderEmbOfFin
#check Set.Finite.coe_toFinset
#check isClosed_Icc
#check isClosed_singleton
#check IsClosed.preimage
#check DifferentiableAt.hasDerivAt

example (S : Set ℝ) (hS : S.Finite) :
    ∃ (N : ℕ) (tau : Fin N → ℝ), StrictMono tau ∧ Set.range tau = S := by
  classical
  let s : Finset ℝ := hS.toFinset
  refine ⟨s.card, s.orderEmbOfFin rfl, (s.orderEmbOfFin rfl).strictMono, ?_⟩
  rw [Finset.range_orderEmbOfFin, hS.coe_toFinset]

end
