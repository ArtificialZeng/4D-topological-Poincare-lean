import Submission.P4D.Port436
import Submission.P4D.EuclideanChartHandleComparison
import Submission.P4D.DifferentialClosedGluing

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Assemble a proved local relative comparison with the original data on a
closed old domain. The original whole prescribed homotopy is retained on
that domain, using the existing actual uniform-germ closed pasting theorems. -/
noncomputable section
set_option autoImplicit false
open Set CategoryTheory

namespace LashofOriginalHandleUnionExtension
open LashofRelativeComparisonIsoTransport
open LashofRegularGermSSet (regular)
open LashofFormalGermSSet (formal differential)

variable {E M Q : Type} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace M] [TopologicalSpace Q]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace E M] [ChartedSpace E Q]
  {D H : Set M}

/-- Pasting promotes a local strict relative comparison to extension over
the closed old domain. Concrete original handle consumers discharge the
local comparison with the proved chart-handle theorem. -/
theorem closed_union_relative_comparison (hD : IsClosed D) (hH : IsClosed H)
    (localComparison : StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q) (show D ∩ H ⊆ H from inter_subset_right))
      (LashofFormalGermSSet.restriction (E := E) (Q := Q)
        (show D ∩ H ⊆ H from inter_subset_right))
      (differential (E := E) M Q H) (differential (E := E) M Q (D ∩ H))) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q) (show D ⊆ D ∪ H from subset_union_left))
      (LashofFormalGermSSet.restriction (E := E) (Q := Q)
        (show D ⊆ D ∪ H from subset_union_left))
      (differential (E := E) M Q (D ∪ H)) (differential (E := E) M Q D) := by
  intro P fD φ hOld
  let fA := fD ≫ LashofRegularGermSSet.restriction (show D ∩ H ⊆ D from inter_subset_left)
  let φH := φ ≫ LashofFormalGermSSet.restriction (show H ⊆ D ∪ H from subset_union_right)
  let hA : SSet.Homotopy (fA ≫ differential (E := E) M Q (D ∩ H))
      (φH ≫ LashofFormalGermSSet.restriction inter_subset_right) := {
    h := hOld.h ≫ LashofFormalGermSSet.restriction inter_subset_left
    h₀ := by
      rw [← Category.assoc,hOld.h₀]
      change (fD ≫ differential M Q D) ≫ _ = (fD ≫ _) ≫ _
      rw [Category.assoc,← LashofFormalGermSSet.differential_restriction,Category.assoc]
    h₁ := by
      rw [← Category.assoc,hOld.h₁]
      change (φ ≫ LashofFormalGermSSet.restriction subset_union_left) ≫ _ =
        (φ ≫ LashofFormalGermSSet.restriction subset_union_right) ≫ _
      rw [Category.assoc,Category.assoc,
        LashofFormalClosedSSet.restriction_comp,LashofFormalClosedSSet.restriction_comp]
    rel := by ext n x; exact (show False from x.1.property).elim }
  obtain ⟨fH,hfH,hNew,hhNew⟩ := localComparison P fA φH hA
  obtain ⟨f,⟨hfD,hfNew⟩,_⟩ := LashofRegularClosedSSet.exists_unique_union_map hD hH
    fD fH hfH.symm
  let HD : SSet.Homotopy
      ((f ≫ differential (E := E) M Q (D ∪ H)) ≫
        LashofFormalGermSSet.restriction subset_union_left)
      (φ ≫ LashofFormalGermSSet.restriction subset_union_left) := {
    h := hOld.h
    h₀ := by
      rw [hOld.h₀,Category.assoc,← LashofFormalGermSSet.differential_restriction,
        ← Category.assoc,hfD]
      rfl
    h₁ := hOld.h₁
    rel := hOld.rel }
  let HH : SSet.Homotopy
      ((f ≫ differential (E := E) M Q (D ∪ H)) ≫
        LashofFormalGermSSet.restriction subset_union_right)
      (φ ≫ LashofFormalGermSSet.restriction subset_union_right) := {
    h := hNew.h
    h₀ := by
      rw [hNew.h₀,Category.assoc,← LashofFormalGermSSet.differential_restriction,
        ← Category.assoc,hfNew]
      rfl
    h₁ := hNew.h₁
    rel := hNew.rel }
  obtain ⟨h,hrestrict,_⟩ := LashofFormalClosedSSet.exists_union_homotopy hD hH
    (f ≫ differential (E := E) M Q (D ∪ H)) φ HD HH hhNew.symm
  exact ⟨f,hfD,h,hrestrict⟩

/-- Use a literally identified attaching set without dependent rewriting of
the original restriction maps. -/
theorem closed_union_relative_comparison_of_overlap
    (hD : IsClosed D) (hH : IsClosed H) {A : Set M}
    (hAH : A ⊆ H) (hOverlap : D ∩ H = A)
    (localComparison : StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q) hAH)
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) hAH)
      (differential (E := E) M Q H) (differential (E := E) M Q A)) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q) (show D ⊆ D ∪ H from subset_union_left))
      (LashofFormalGermSSet.restriction (E := E) (Q := Q)
        (show D ⊆ D ∪ H from subset_union_left))
      (differential (E := E) M Q (D ∪ H)) (differential (E := E) M Q D) := by
  subst A
  exact closed_union_relative_comparison hD hH localComparison

#print axioms closed_union_relative_comparison
#print axioms closed_union_relative_comparison_of_overlap
end LashofOriginalHandleUnionExtension
