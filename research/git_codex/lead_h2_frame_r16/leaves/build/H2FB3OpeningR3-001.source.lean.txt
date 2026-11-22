import H2FB3RegularHeightR3
import H2FB3AfterR3
import TriadR51Instances

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition H2R5 B2S
open DifferentialGeometry.Topology
open CompactTriadInterface (Corner5 triadModel)

def rescaledTriadR3 {A B X L V : Type}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    [TopologicalSpace L] [TopologicalSpace V]
    [ChartedSpace Corner5 X] [ChartedSpace (EuclideanHalfSpace 4) L]
    [ChartedSpace (EuclideanHalfSpace 4) V]
    (T : TriadContractR51.OneTriad51 A B X L V) :
    TriadContractR51.OneTriad51 A B X L V :=
  { T with
    regular := rescaledRegularR3 T.regular
    horizontal := rescaledHorizontalR3 T.horizontal
    two_attach_smooth := T.two_attach_smooth
    three_attach_smooth := T.three_attach_smooth }

section ActualCoreExample
open TriadContractR5.Cylinder (X P resident)
open TriadContractR51.Cylinder (noHandles51)

/-- NON-VACUOUS change of height on the accepted marked sided R5.1 cylinder. -/
theorem rescaled_R51_cylinder_half_R3 :
    ∃ x : X, noHandles51.regular.height x = 1/2 ∧
      (rescaledTriadR3 noHandles51).regular.height x ≠ noHandles51.regular.height x := by
  refine ⟨(resident,⟨1/2,by constructor <;> norm_num⟩),rfl,?_⟩
  exact expHeightMapR3_half_ne

end ActualCoreExample

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

def rescaledCanonicalR3 (C : CanonicalPresentationR5 U) : CanonicalPresentationR5 U :=
  { C with triad := rescaledTriadR3 C.triad }

def rescaledOpeningR3 {C : CanonicalPresentationR5 U} {Z : RelTriad U}
    (e : CollarSlabEquivalence C Z) :
    CollarSlabEquivalence (rescaledCanonicalR3 C) Z where
  push := e.push
  push_zero := e.push_zero
  push_embedding := e.push_embedding
  push_in := e.push_in
  push_fixed := e.push_fixed
  carrier_eq := e.carrier_eq
  lower_eq := e.lower_eq
  upper_eq := e.upper_eq
  side_eq := e.side_eq
  side_chart_eq := e.side_chart_eq

variable {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}

def rescaledMorsePresentationR3 (M : MorsePresentationR2 S) : MorsePresentationR2 S where
  cut := M.cut
  core :=
    { canonical := rescaledCanonicalR3 M.core.canonical
      opening := rescaledOpeningR3 M.core.opening
      middle := M.core.middle }

theorem rescaled_preserves_B3a_R3 (M : MorsePresentationR2 S) :
    B3aTargetR3 (rescaledMorsePresentationR3 M) = B3aTargetR3 M := rfl

theorem rescaled_preserves_B3_matching_R3 (M : MorsePresentationR2 S) :
    B3CellMatchingR3 (rescaledMorsePresentationR3 M) = B3CellMatchingR3 M := rfl

private theorem exists_side_height_half_R3 : ∃ x : Z.side, S.f x.val = 1/2 := by
  obtain ⟨z,hz⟩ := A.side_nonempty
  let c := (Z.side_chart ⟨z,hz⟩).1
  let t : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let x := Z.side_chart.symm (c,t)
  have hxBoundary : x.val ∈ Z.boundary := by
    rw [Z.boundary_eq]
    exact Or.inl (Or.inr x.property)
  have hN := A.boundaryData.faces_in hxBoundary
  have he : Z.side_chart x = (c,t) := Z.side_chart.apply_symm_apply _
  refine ⟨x,?_⟩
  rw [S.fixed hN,A.boundaryData.side,he]

/-- On the same Morse state, cuts, marked cells and opening, the frozen
presentation fields allow a different regular-height normalization.
Thus a good opening cannot be a universally forced property of the
presentation record, even among presentations that meet B3a and matching. -/
theorem rescaled_opening_fails_R3 (M : MorsePresentationR2 S) (h : B3OpeningR3 M) :
    ¬ B3OpeningR3 (rescaledMorsePresentationR3 M) := by
  intro hb
  obtain ⟨x,hx⟩ := exists_side_height_half_R3 (S := S)
  have he : x.val ∈ (fun y => M.core.opening.push (1,y)) '' M.core.canonical.triad.sides.side :=
    M.core.opening.side_eq ▸ x.property
  obtain ⟨y,_,hy⟩ := he
  have hc : S.f (M.core.opening.push (1,y)) = 1/2 := (congrArg S.f hy).trans hx
  have hOld := (h.2 y).symm.trans hc
  have hNew := hb.2 y
  change S.f (M.core.opening.push (1,y)) =
    expHeightMapR3 (M.core.canonical.triad.regular.height y) at hNew
  rw [hOld,hc] at hNew
  exact expHeightMapR3_half_ne hNew.symm

theorem no_universal_B3b_on_inhabited_presentations_R3 (w : Nonempty (MorsePresentationR2 S)) :
    ¬ ∀ M : MorsePresentationR2 S, B3bTargetR3 M := by
  obtain ⟨M⟩ := w
  intro h
  exact rescaled_opening_fails_R3 M (h M).1 (h (rescaledMorsePresentationR3 M)).1

theorem joint_B3_implies_B3a_alone_insufficient_R3 (M : MorsePresentationR2 S)
    (h : JointB3ModelR3 M) :
    ∃ N : MorsePresentationR2 S,
      B3aTargetR3 N ∧ B3CellMatchingR3 N ∧ ¬ B3bTargetR3 N := by
  refine ⟨rescaledMorsePresentationR3 M,h.2.1,h.2.2.2,?_⟩
  exact fun hb => rescaled_opening_fails_R3 M h.2.2.1 hb.1

end Poincare4D.H2F
