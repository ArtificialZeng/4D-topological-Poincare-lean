import Submission.P4D.Port436
import Submission.P4D.ClosedUnionRelativeComparison

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Original closed-domain extension across actual index-two and index-three
chart handles, with standard Euclidean4 target and formal model. The exact
old-domain/handle intersection is the entire original attaching image. -/
noncomputable section
set_option autoImplicit false
open Set CategoryTheory Poincare4D
namespace LashofOriginalHandleUnionExtension
open LashofRelativeComparisonIsoTransport

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
  {D : Set M}

/-- Adding the actual chart-image two-handle core preserves the complete
chosen comparison homotopy on the original closed old domain. -/
theorem two_union_relative_comparison (hD : IsClosed D)
    (e : OpenPartialHomeomorph LashofTwoHandleGeometry.Space M)
    (hCore : LashofTwoHandleGeometry.core ⊆ e.source)
    (hOverlap : D ∩ e '' LashofTwoHandleGeometry.core =
      e '' LashofTwoHandleGeometry.attaching) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Euclidean4)
        (show D ⊆ D ∪ e '' LashofTwoHandleGeometry.core from subset_union_left))
      (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (show D ⊆ D ∪ e '' LashofTwoHandleGeometry.core from subset_union_left))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4
        (D ∪ e '' LashofTwoHandleGeometry.core))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 D) := by
  have hH : IsClosed (e '' LashofTwoHandleGeometry.core) :=
    (LashofTwoHandleGeometry.isCompact_core.image_of_continuousOn
      (e.continuousOn.mono hCore)).isClosed
  exact closed_union_relative_comparison_of_overlap hD hH
    (image_mono LashofOriginalTwoHandleComparison.attaching_subset_core) hOverlap
    (LashofChartHandleComparison.two_euclidean_chart_relative_comparison e hCore)

/-- Adding the actual chart-image three-handle core preserves the complete
chosen comparison homotopy on the original closed old domain. -/
theorem three_union_relative_comparison (hD : IsClosed D)
    (e : OpenPartialHomeomorph LashofThreeHandleGeometry.Space M)
    (hCore : LashofThreeHandleGeometry.core ⊆ e.source)
    (hOverlap : D ∩ e '' LashofThreeHandleGeometry.core =
      e '' LashofThreeHandleGeometry.attaching) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Euclidean4)
        (show D ⊆ D ∪ e '' LashofThreeHandleGeometry.core from subset_union_left))
      (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (show D ⊆ D ∪ e '' LashofThreeHandleGeometry.core from subset_union_left))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4
        (D ∪ e '' LashofThreeHandleGeometry.core))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 D) := by
  have hH : IsClosed (e '' LashofThreeHandleGeometry.core) :=
    (LashofThreeHandleGeometry.isCompact_core.image_of_continuousOn
      (e.continuousOn.mono hCore)).isClosed
  exact closed_union_relative_comparison_of_overlap hD hH
    (image_mono LashofOriginalThreeHandleComparison.attaching_subset_core) hOverlap
    (LashofChartHandleComparison.three_euclidean_chart_relative_comparison e hCore)

/-- Expanded index-two terminal: both the old regular map and its whole
prescribed formal homotopy are retained by literal restriction equalities. -/
theorem exists_two_union_extension (hD : IsClosed D)
    (e : OpenPartialHomeomorph LashofTwoHandleGeometry.Space M)
    (hCore : LashofTwoHandleGeometry.core ⊆ e.source)
    (hOverlap : D ∩ e '' LashofTwoHandleGeometry.core =
      e '' LashofTwoHandleGeometry.attaching)
    (P : SSet)
    (fD : P ⟶ LashofRegularGermSSet.regular M Euclidean4 D)
    (φ : P ⟶ LashofFormalGermSSet.formal (E := Euclidean4) M Euclidean4
      (D ∪ e '' LashofTwoHandleGeometry.core))
    (hOld : SSet.Homotopy
      (fD ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 D)
      (φ ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (show D ⊆ D ∪ e '' LashofTwoHandleGeometry.core from subset_union_left))) :
    ∃ f : P ⟶ LashofRegularGermSSet.regular M Euclidean4
        (D ∪ e '' LashofTwoHandleGeometry.core),
      f ≫ LashofRegularGermSSet.restriction (Q := Euclidean4) subset_union_left = fD ∧
      ∃ h : SSet.Homotopy
        (f ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4
          (D ∪ e '' LashofTwoHandleGeometry.core)) φ,
        h.h ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
          subset_union_left = hOld.h :=
  two_union_relative_comparison hD e hCore hOverlap P fD φ hOld

/-- Expanded index-three terminal, with the same whole-homotopy guarantee. -/
theorem exists_three_union_extension (hD : IsClosed D)
    (e : OpenPartialHomeomorph LashofThreeHandleGeometry.Space M)
    (hCore : LashofThreeHandleGeometry.core ⊆ e.source)
    (hOverlap : D ∩ e '' LashofThreeHandleGeometry.core =
      e '' LashofThreeHandleGeometry.attaching)
    (P : SSet)
    (fD : P ⟶ LashofRegularGermSSet.regular M Euclidean4 D)
    (φ : P ⟶ LashofFormalGermSSet.formal (E := Euclidean4) M Euclidean4
      (D ∪ e '' LashofThreeHandleGeometry.core))
    (hOld : SSet.Homotopy
      (fD ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 D)
      (φ ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (show D ⊆ D ∪ e '' LashofThreeHandleGeometry.core from subset_union_left))) :
    ∃ f : P ⟶ LashofRegularGermSSet.regular M Euclidean4
        (D ∪ e '' LashofThreeHandleGeometry.core),
      f ≫ LashofRegularGermSSet.restriction (Q := Euclidean4) subset_union_left = fD ∧
      ∃ h : SSet.Homotopy
        (f ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4
          (D ∪ e '' LashofThreeHandleGeometry.core)) φ,
        h.h ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
          subset_union_left = hOld.h :=
  three_union_relative_comparison hD e hCore hOverlap P fD φ hOld

#print axioms two_union_relative_comparison
#print axioms three_union_relative_comparison
#print axioms exists_two_union_extension
#print axioms exists_three_union_extension
end LashofOriginalHandleUnionExtension
