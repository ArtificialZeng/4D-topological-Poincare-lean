import Submission.P4D.Port436
import Submission.P4D.OriginalHandleUnionExtension
import Submission.P4D.OriginalOneHandleComparison

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The already-proved original index-one comparison on an actual M-chart,
then across an actual closed old domain. No model geometry is reproved. -/
noncomputable section
set_option autoImplicit false
open Set CategoryTheory Poincare4D
open LashofHandleContract

namespace LashofOriginalLowHandleUnionExtension
open LashofRelativeComparisonIsoTransport LashofOriginalHandleUnionExtension
variable {M : Type} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace Euclidean4 M] {D : Set M}

/-- Actual original one-handle chart comparison with standard target/model. -/
theorem one_chart_relative_comparison (e : OpenPartialHomeomorph Euclidean4 M)
    (hCore : handleCore ⊆ e.source) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Euclidean4)
        (image_mono LashofOriginalOneHandleComparison.attaching_subset_core :
          e '' attaching ⊆ e '' handleCore))
      (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (image_mono LashofOriginalOneHandleComparison.attaching_subset_core :
          e '' attaching ⊆ e '' handleCore))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 (e '' handleCore))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 (e '' attaching)) :=
  LashofChartHandleComparison.source_chart_relative_comparison e
    LashofOriginalOneHandleComparison.attaching_subset_core hCore
    LashofOriginalOneHandleComparison.exists_original_relative_comparison

/-- The actual chart-image core is added to D, retaining all old data. -/
theorem one_union_relative_comparison [T2Space M] (hD : IsClosed D)
    (e : OpenPartialHomeomorph Euclidean4 M) (hCore : handleCore ⊆ e.source)
    (hOverlap : D ∩ e '' handleCore = e '' attaching) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Euclidean4)
        (show D ⊆ D ∪ e '' handleCore from subset_union_left))
      (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (show D ⊆ D ∪ e '' handleCore from subset_union_left))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 (D ∪ e '' handleCore))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 D) := by
  have hH : IsClosed (e '' handleCore) :=
    (DS043OneHandleConvex.core_compact.image_of_continuousOn
      (e.continuousOn.mono hCore)).isClosed
  exact closed_union_relative_comparison_of_overlap hD hH
    (image_mono LashofOriginalOneHandleComparison.attaching_subset_core) hOverlap
    (one_chart_relative_comparison e hCore)

/-- The original map on D and its entire prescribed homotopy are preserved. -/
theorem exists_one_union_extension [T2Space M] (hD : IsClosed D)
    (e : OpenPartialHomeomorph Euclidean4 M) (hCore : handleCore ⊆ e.source)
    (hOverlap : D ∩ e '' handleCore = e '' attaching)
    (P : SSet) (fD : P ⟶ LashofRegularGermSSet.regular M Euclidean4 D)
    (φ : P ⟶ LashofFormalGermSSet.formal (E := Euclidean4) M Euclidean4
      (D ∪ e '' handleCore))
    (hOld : SSet.Homotopy
      (fD ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 D)
      (φ ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (show D ⊆ D ∪ e '' handleCore from subset_union_left))) :
    ∃ f : P ⟶ LashofRegularGermSSet.regular M Euclidean4 (D ∪ e '' handleCore),
      f ≫ LashofRegularGermSSet.restriction (Q := Euclidean4) subset_union_left = fD ∧
      ∃ h : SSet.Homotopy
        (f ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4
          (D ∪ e '' handleCore)) φ,
        h.h ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
          subset_union_left = hOld.h :=
  one_union_relative_comparison hD e hCore hOverlap P fD φ hOld

end LashofOriginalLowHandleUnionExtension
#print axioms LashofOriginalLowHandleUnionExtension.one_chart_relative_comparison
#print axioms LashofOriginalLowHandleUnionExtension.one_union_relative_comparison
#print axioms LashofOriginalLowHandleUnionExtension.exists_one_union_extension
