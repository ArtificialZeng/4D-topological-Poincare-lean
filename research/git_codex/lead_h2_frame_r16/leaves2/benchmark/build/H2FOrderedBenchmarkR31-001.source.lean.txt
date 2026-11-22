import H2FFrameR31
import H2FSidedOrderedR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open B2S Section10Skeleton H2R5

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}
  {A : RoundedInput Z} {S : MorseState A.boundaryData}

/-- Both B3 leaves on the same chosen presentation, with a literal critical
value between a native 2-cell and a native 3-cell. -/
def JointB3ModelR31 (M : ChosenB3PresentationR31 S) : Prop :=
  (∃ p r q : Crit S,
    Index S p = 2 ∧ Index S q = 3 ∧ S.f p < S.f r ∧ S.f r < S.f q) ∧
  B3aTargetR31 M ∧ B3bTargetR31 M

/-- The remaining geometric supplier at a prescribed ordered native state. -/
def ChosenB3PresentationSupplyR31 (S : MorseState A.boundaryData) : Prop :=
  ∃ M : ChosenB3PresentationR31 S,
    NativeCutOnlyFootSupplyR31 M ∧ ChosenAfterMarksSupplyR31 M

/-- The same positive cuts test both leaves on exactly one normalized core. -/
theorem joint_b3_of_ordered_chosen_R31 (hS : OrderedB3StateR3 S)
    (hM : ChosenB3PresentationSupplyR31 S) : ∃ M : ChosenB3PresentationR31 S, JointB3ModelR31 M := by
  obtain ⟨p,r,s,q,_,hp,_,_,hq,hpr,hrs,hsq⟩ := hS
  obtain ⟨M,hf,hm⟩ := hM
  exact ⟨M,⟨p,r,q,hp,hq,hpr,hrs.trans hsq⟩,(b3aTargetR31_iff M).2 ⟨hf,hm⟩,b3bTargetR31_holds M⟩

namespace SidedCarrier

/-- One fixed native state, selected exactly once from the accepted rounded
carrier's 2,2,3,3 theorem. It is independent of any B3 hypothesis. -/
def sidedOrderedStateR31 : MorseState sidedRounded.boundaryData :=
  Classical.choose sided_ordered_state_R3

theorem sided_ordered_state_R31 : OrderedB3StateR3 sidedOrderedStateR31 :=
  Classical.choose_spec sided_ordered_state_R3

/-- This is the outstanding positive benchmark supply for the same state,
with its actual before/after stages, native cuts, and matching labels. -/
def SidedOrderedChosenSupplyR31 : Prop :=
  ChosenB3PresentationSupplyR31 sidedOrderedStateR31

theorem sided_ordered_joint_of_supply_R31 (h : SidedOrderedChosenSupplyR31) :
    ∃ M : ChosenB3PresentationR31 sidedOrderedStateR31, JointB3ModelR31 M :=
  joint_b3_of_ordered_chosen_R31 sided_ordered_state_R31 h

end SidedCarrier
end Poincare4D.H2F
