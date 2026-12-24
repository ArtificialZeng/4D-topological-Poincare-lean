import Submission.P4D.Port436
import Submission.P4D.PointIntervalGermComparison

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual representatives for the point-parameter comparison. The old data
are retained on one common open spatial neighborhood and one open neighborhood
of its whole original interval-parametrized zero section. -/
noncomputable section
set_option autoImplicit false
open Set CategoryTheory
open scoped Simplicial ContinuousMap
open LashofRegularGermSSet (Parameter)
open LashofFormalSpatialGerms
namespace LashofPointRelativeRepresentatives

variable {E M Q : Type} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace E M] [ChartedSpace E Q]
  {D K : Set M}

/-- Pointwise retention of the original representatives after a legitimate
common spatial shrink. `S` contains the section at every original `t : I`. -/
def WholeOldRepresentativeAgreement
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q D)
    (hOld : FormalRepresentative (E := E) unitInterval M Q D)
    (f : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q K)
    (H : FormalRepresentative (E := E) unitInterval M Q K) : Prop :=
  ∃ (W : TopologicalSpace.Opens M) (_hDW : D ⊆ W)
    (hWf : W ≤ f.domain) (hWfOld : W ≤ fOld.domain)
    (hWH : W ≤ H.domain) (hWhOld : W ≤ hOld.domain)
    (S : Set (FamilyTotal (E := E) unitInterval M W)),
    IsOpen S ∧
    (∀ b : unitInterval × W,
      (FamilyBundle (E := E) unitInterval M W).sectionMap b ∈ S) ∧
    (∀ (p : Parameter ⦋0⦌) (x : W),
      f.family.eval (p,⟨x.val,hWf x.property⟩) =
      fOld.family.eval (p,⟨x.val,hWfOld x.property⟩)) ∧
    ∀ z ∈ S,
      totalInclusion (E := E) hWH z ∈ H.map.source ∧
      totalInclusion (E := E) hWhOld z ∈ hOld.map.source ∧
      H.map.toFun (totalInclusion (E := E) hWH z) =
        hOld.map.toFun (totalInclusion (E := E) hWhOld z)

omit [TopologicalSpace.MetrizableSpace M] in
theorem wholeOldRepresentativeAgreement_of_germ_eq (hDK : D ⊆ K)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q D)
    (hOld : FormalRepresentative (E := E) unitInterval M Q D)
    (f : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q K)
    (H : FormalRepresentative (E := E) unitInterval M Q K)
    (hf : LashofLocalGermRestriction.restrict hDK (LashofRegularGerms.germ f) =
      LashofRegularGerms.germ fOld)
    (hH : restrict hDK (germ H) = germ hOld) :
    WholeOldRepresentativeAgreement fOld hOld f H := by
  change LashofRegularGerms.germ
    (⟨f.domain,hDK.trans f.contains,f.family⟩ :
      LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q D) = _ at hf
  obtain ⟨Wf,hDWf,hWf,hWfOld,heval⟩ :=
    LashofRegularGerms.exists_common_neighborhood_of_eq hf
  obtain ⟨WH,hDWH,hWH,hWhOld,SH,hSH,hsection,he⟩ :=
    (germ_eq_iff (restrictRepresentative hDK H) hOld).mp hH
  let W : TopologicalSpace.Opens M := Wf ⊓ WH
  have h₁ : W ≤ Wf := inf_le_left
  have h₂ : W ≤ WH := inf_le_right
  let J := totalInclusion (E := E) (P := unitInterval) h₂
  let S : Set (FamilyTotal (E := E) unitInterval M W) := J ⁻¹' SH
  refine ⟨W,(fun x hx => ⟨hDWf hx,hDWH hx⟩),
    h₁.trans hWf,h₁.trans hWfOld,h₂.trans hWH,h₂.trans hWhOld,
    S,hSH.preimage J.continuous,?_,?_,?_⟩
  · intro b
    change totalInclusion (E := E) h₂
      ((FamilyBundle (E := E) unitInterval M W).sectionMap b) ∈ SH
    rw [totalInclusion_section]
    exact hsection _
  · intro p x
    exact heval p ⟨x.val,h₁ x.property⟩
  · intro z hz
    have hz' := he (J z) hz
    dsimp only [J] at hz'
    simp only [totalInclusion_comp] at hz'
    exact hz'

/-- This is an output proposition about actual representatives, not an input
realization certificate. Endpoint agreement uses the original constant maps
from the zero-simplex parameter to the original unit interval. -/
def IntervalRepresentativeComparison
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q D)
    (φ : FormalRepresentative (E := E) (Parameter ⦋0⦌) M Q K)
    (hOld : FormalRepresentative (E := E) unitInterval M Q D) : Prop :=
  ∃ (f : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q K)
    (H : FormalRepresentative (E := E) unitInterval M Q K),
    UniformlyAgree (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)))
      (regularDifferentialRepresentative (E := E) f) ∧
    UniformlyAgree (H.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) φ ∧
    WholeOldRepresentativeAgreement fOld hOld f H

/-- The generic comparison consumer: choose original representatives only
after constructing the actual point germ and its complete interval germ.
No representative realization or new extension hypothesis is required. -/
theorem exists_interval_representative_comparison (hDK : D ⊆ K)
    (comparison : LashofRelativeComparisonIsoTransport.StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q) hDK)
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) hDK)
      (LashofFormalGermSSet.differential (E := E) M Q K)
      (LashofFormalGermSSet.differential (E := E) M Q D))
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q D)
    (φ : FormalRepresentative (E := E) (Parameter ⦋0⦌) M Q K)
    (hOld : FormalRepresentative (E := E) unitInterval M Q D)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := E) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative hDK φ)) :
    IntervalRepresentativeComparison fOld φ hOld := by
  obtain ⟨fg,Hg,hf,hH₀,hH₁,hH⟩ := exists_interval_germ_comparison hDK comparison
    (LashofRegularGerms.germ fOld) (germ φ) (germ hOld) h₀ h₁
  obtain ⟨f,rfl⟩ := LashofRegularGerms.exists_representative fg
  obtain ⟨H,rfl⟩ := exists_representative Hg
  refine ⟨f,H,(germ_eq_iff _ _).mp hH₀,(germ_eq_iff _ _).mp hH₁,?_⟩
  exact wholeOldRepresentativeAgreement_of_germ_eq hDK fOld hOld f H hf hH

#print axioms WholeOldRepresentativeAgreement
#print axioms wholeOldRepresentativeAgreement_of_germ_eq
#print axioms IntervalRepresentativeComparison
#print axioms exists_interval_representative_comparison
end LashofPointRelativeRepresentatives
