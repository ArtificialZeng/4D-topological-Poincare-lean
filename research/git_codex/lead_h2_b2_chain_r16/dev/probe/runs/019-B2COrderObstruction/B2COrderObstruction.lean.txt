import B2COrderSorting
import B2SCollarRebase

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {D : BoundaryData Z}

theorem b2c_height_eq_on_closed_collar (S T : MorseState D) :
    EqOn T.f S.f (closure D.N) :=
  closure_minimal (T.fixed.trans S.fixed.symm) (isClosed_eq T.smooth.continuous S.smooth.continuous)

/-- An inversion or tie of strictly unequal indices fixed by the closed
collar obstructs the exact frozen ordering leaf. -/
theorem not_b2s2_of_fixed_inversion (S : MorseState D) {p q : W U}
    (hp : p ∈ Crit S) (hq : q ∈ Crit S)
    (hpN : p ∈ closure D.N) (hqN : q ∈ closure D.N)
    (hi : Index S p < Index S q) (hf : S.f q ≤ S.f p) : ¬ B2S2 D := by
  intro h
  obtain ⟨T, _, ho, hc, hidx⟩ := h S
  have hp' : p ∈ Crit T := hc.symm ▸ hp
  have hq' : q ∈ Crit T := hc.symm ▸ hq
  have hidx' : Index T p < Index T q := by rwa [hidx p hp', hidx q hq']
  have ht := ho p hp' q hq' hidx'
  rw [b2c_height_eq_on_closed_collar S T hpN, b2c_height_eq_on_closed_collar S T hqN] at ht
  exact (not_lt_of_ge hf) ht

/-- Tied heights of two distinct protected critical centers also obstruct the
tie-separation adapter, irrespective of their indices. -/
theorem not_b2c_split_of_fixed_tie (S : MorseState D) {p q : W U}
    (hp : p ∈ Crit S) (hq : q ∈ Crit S) (hne : p ≠ q)
    (hpN : p ∈ closure D.N) (hqN : q ∈ closure D.N)
    (hf : S.f p = S.f q) : ¬ B2CSplitCriticalHeights D := by
  intro h
  obtain ⟨T, _, hc, _, hinj⟩ := h S
  apply hne
  apply hinj (hc.symm ▸ hp) (hc.symm ▸ hq)
  rwa [b2c_height_eq_on_closed_collar S T hpN, b2c_height_eq_on_closed_collar S T hqN]

variable [T2Space P]

/-- Rebase the original height and field and protect the regular interior.
Any inverted pair approached by regular interior points gives a frozen
ordering counterexample on exactly the same triad. -/
theorem exists_not_b2s2_of_inversion (S : MorseState D) {p q : W U}
    (hp : p ∈ Crit S) (hq : q ∈ Crit S)
    (hpR : p ∈ closure (interior Z.carrier \ Crit S))
    (hqR : q ∈ closure (interior Z.carrier \ Crit S))
    (hi : Index S p < Index S q) (hf : S.f q ≤ S.f p) :
    ∃ D' : BoundaryData Z, ¬ B2S2 D' := by
  let D' := expandedBoundary S ∅ isClosed_empty
  let S' := rebasedMorseState S ∅ isClosed_empty
  refine ⟨D', not_b2s2_of_fixed_inversion S' hp hq ?_ ?_ hi hf⟩
  all_goals
    apply closure_mono _ (by assumption)
    intro x hx
    exact Or.inr ⟨hx.1, by simpa using hx.2⟩

end Poincare4D.B2S
