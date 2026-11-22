import H2FB3OpeningR3
import H2FB3ComponentR3

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {Z : RelTriad U}

def OrderedB3StateR3 {D : BoundaryData Z} (S : MorseState D) : Prop :=
  ∃ p r s q : Crit S,
    Crit S = {p.val,r.val,s.val,q.val} ∧
    Index S p = 2 ∧ Index S r = 2 ∧ Index S s = 3 ∧ Index S q = 3 ∧
    S.f p < S.f r ∧ S.f r < S.f s ∧ S.f s < S.f q

/-- Open state supplier for the genuinely sided replacement benchmark. -/
def SidedOrderedNativeSupplyR3 (Z : RelTriad U) : Prop :=
  ∃ (A : RoundedInput Z) (S : MorseState A.boundaryData), OrderedB3StateR3 S

/-- Open geometric producer on a fixed state. It chooses a presentation
before requesting the geometric comparison with that state's height. -/
def ChosenB3PresentationSupplyR3 {A : RoundedInput Z} (S : MorseState A.boundaryData) : Prop :=
  ∃ M : MorsePresentationR2 S,
    (∀ p : Crit S, NativeCutOnlyFootR3 (M.cut p) ∧ SidedAfterSupplyR3 (M.cut p)) ∧
    B3OpeningR3 M ∧ B3CellMatchingR3 M

theorem jointB3_of_chosen_presentation_R3 {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (hS : OrderedB3StateR3 S) (h : ChosenB3PresentationSupplyR3 S) :
    ∃ M : MorsePresentationR2 S, JointB3ModelR3 M := by
  obtain ⟨p,r,s,q,_,hp,_,_,hq,hpr,hrs,hsq⟩ := hS
  obtain ⟨M,ha,hopen,hmatch⟩ := h
  exact ⟨M,⟨p,r,q,hp,hq,hpr,hrs.trans hsq⟩,
    (b3aTargetR3_iff_sided_after M).2 ha,hopen,hmatch⟩

/-- The unqualified universal B3b is true exactly in the vacuous case. -/
theorem universal_B3b_iff_empty_R3 {A : RoundedInput Z} {S : MorseState A.boundaryData} :
    (∀ M : MorsePresentationR2 S, B3bTargetR3 M) ↔ IsEmpty (MorsePresentationR2 S) := by
  constructor
  · intro h
    exact ⟨fun M => no_universal_B3b_on_inhabited_presentations_R3 ⟨M⟩ h⟩
  · rintro ⟨h⟩ M
    exact (h M).elim

theorem B3a_rejects_index_zero_R3 {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (M : MorsePresentationR2 S) (p : Crit S) (hzero : Index S p = 0) :
    ¬ B3aTargetR3 M := by
  intro h
  obtain ⟨C⟩ := h p
  exact (no_collaredAttachedCut_at_index_zero_R3 hzero (M.cut p)).false C

end Poincare4D.H2F
