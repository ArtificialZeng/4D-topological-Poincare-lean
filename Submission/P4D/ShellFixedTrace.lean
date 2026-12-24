import Submission.P4D.Port436
import Submission.P4D.SourceChartDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! A source homeomorphism fixed on an actual open trace neighborhood retains
both the original regular germ and the original formal physical-pair germ. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofFormalSpatialGerms
namespace LashofOriginalShellComparison

variable {E P M Q : Type} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q]
  {A X Y : Set M}

theorem regular_pullback_fixed_trace (e : M ≃ₜ M) (hXY : MapsTo e X Y)
    (hAX : A ⊆ X) (hAY : A ⊆ Y)
    (O : TopologicalSpace.Opens M) (hAO : A ⊆ O)
    (hfix : ∀ x ∈ O, e x = x)
    (F : LashofRegularGerms.Representative P M Q Y) :
    LashofLocalGermRestriction.restrict hAX
      (LashofRegularSourceChart.pullbackTo e.toOpenPartialHomeomorph
        (subset_univ X) hXY (LashofRegularGerms.germ F)) =
      LashofLocalGermRestriction.restrict hAY (LashofRegularGerms.germ F) := by
  apply Quotient.sound
  let W := F.domain ⊓ O
  have hW : W ≤ (LashofRegularSourceChart.pullbackRepresentative
      e.toOpenPartialHomeomorph (subset_univ X) hXY F).domain := by
    intro x hx
    refine ⟨mem_univ x,?_⟩
    change e x ∈ F.domain
    rw [hfix x hx.2]
    exact hx.1
  refine ⟨W,(fun x hx => ⟨F.contains (hAY hx),hAO hx⟩),hW,inf_le_left,?_⟩
  intro p x
  change F.family.eval (p,⟨e x.val,_⟩) = F.family.eval (p,⟨x.val,_⟩)
  congr 1
  exact Prod.ext rfl (Subtype.ext (hfix x.val x.property.2))

theorem formal_pullback_fixed_trace (e : M ≃ₜ M) (hXY : MapsTo e X Y)
    (hAX : A ⊆ X) (hAY : A ⊆ Y)
    (O : TopologicalSpace.Opens M) (hAO : A ⊆ O)
    (hfix : ∀ x ∈ O, e x = x)
    (F : FormalRepresentative (E := E) P M Q Y) :
    restrict hAX
      (LashofFormalSourceChart.pullbackTo e.toOpenPartialHomeomorph
        (subset_univ X) hXY (germ F)) = restrict hAY (germ F) := by
  apply Quotient.sound
  let G := LashofFormalSourceChart.pullbackRepresentativeTo
    e.toOpenPartialHomeomorph (subset_univ X) hXY F
  let W := F.domain ⊓ O
  have hW : W ≤ G.domain := by
    intro x hx
    refine ⟨mem_univ x,?_⟩
    change e x ∈ F.domain
    rw [hfix x hx.2]
    exact hx.1
  let J := totalInclusion (E := E) (P := P) (inf_le_left : W ≤ F.domain)
  let S : Set (FamilyTotal (E := E) P M W) :=
    (J ⁻¹' F.map.source) ∩ {z | z.val.2.2 ∈ O}
  have hS : IsOpen S := (F.map.open_source.preimage J.continuous).inter
    (O.isOpen.preimage (by fun_prop))
  refine ⟨W,(fun x hx => ⟨F.contains (hAY hx),hAO hx⟩),hW,inf_le_left,S,hS,?_,?_⟩
  · intro b
    constructor
    · change totalInclusion (E := E) (inf_le_left : W ≤ F.domain)
        ((FamilyBundle (E := E) P M W).sectionMap b) ∈ F.map.source
      rw [totalInclusion_section]
      exact F.map.section_mem_source _
    · exact b.2.property.2
  · intro z hz
    have ht : LashofFormalSourceChart.sourceTotal e.toOpenPartialHomeomorph F.domain
        (totalInclusion (E := E) hW z) = J z := by
      apply Subtype.ext
      exact Prod.ext
        (Prod.ext rfl (Subtype.ext (hfix z.val.1.2.val z.val.1.2.property.2)))
        (Prod.ext ((hfix z.val.1.2.val z.val.1.2.property.2).trans z.property)
          (hfix z.val.2.2 hz.2))
    refine ⟨?_,hz.1,?_⟩
    · change _ ∈ Set.univ ∧ _ ∈ F.map.source
      exact ⟨mem_univ _,ht ▸ hz.1⟩
    · change F.map.toFun (LashofFormalSourceChart.sourceTotal
        e.toOpenPartialHomeomorph F.domain (totalInclusion (E := E) hW z)) = _
      rw [ht]
      rfl

#print axioms regular_pullback_fixed_trace
#print axioms formal_pullback_fixed_trace
end LashofOriginalShellComparison
