import Submission.P4D.Port436
import Submission.P4D.OriginalHandleUnionExtension
import Submission.P4D.OriginalZeroHandleComparison
import Submission.P4D.OriginalModelChartInstances

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The original zero-handle model on an actual M-chart, then across an actual
closed old domain. The source norm, core and attaching set remain unchanged. -/
noncomputable section
set_option autoImplicit false
open Set CategoryTheory Poincare4D
open LashofZeroHandle

namespace LashofOriginalLowHandleUnionExtension
open LashofRelativeComparisonIsoTransport LashofOriginalHandleUnionExtension
/-- A real linear homeomorphism of the original product model to Euclidean4. -/
def zeroToEuclidean4 : Space ≃L[ℝ] Euclidean4 :=
  ContinuousLinearEquiv.ofFinrankEq (by
    simpa only [Euclidean4, finrank_euclideanSpace_fin] using finrank_space)

variable {M : Type} [TopologicalSpace M] [TopologicalSpace.MetrizableSpace M]
  [ChartedSpace Euclidean4 M] {D : Set M}

/-- Actual original zero-handle chart comparison with standard target/model. -/
theorem zero_chart_relative_comparison (e : OpenPartialHomeomorph Space M)
    (hCore : core ⊆ e.source) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Euclidean4)
        (image_mono LashofOriginalZeroHandleComparison.attaching_subset_core :
          e '' attaching ⊆ e '' core))
      (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (image_mono LashofOriginalZeroHandleComparison.attaching_subset_core :
          e '' attaching ⊆ e '' core))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 (e '' core))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 (e '' attaching)) := by
  let : ChartedSpace Space M :=
    LashofOriginalModelChartInstances.chartedSpaceOfModelHomeomorph
      zeroToEuclidean4.toHomeomorph M
  let : ChartedSpace Euclidean4 Space :=
    zeroToEuclidean4.symm.toHomeomorph.chartedSpace (H := Euclidean4)
  exact LashofChartHandleComparison.target_relative_comparison (E := Euclidean4)
    zeroToEuclidean4.toHomeomorph
    (image_mono LashofOriginalZeroHandleComparison.attaching_subset_core)
    (LashofChartHandleComparison.model_relative_comparison (E := Space) (E' := Euclidean4)
      (image_mono LashofOriginalZeroHandleComparison.attaching_subset_core)
      (LashofChartHandleComparison.source_chart_relative_comparison e
        LashofOriginalZeroHandleComparison.attaching_subset_core hCore
        LashofOriginalZeroHandleComparison.zero_model_relative_comparison))

/-- The actual chart-image core is added to D, retaining all old data. -/
theorem zero_union_relative_comparison [T2Space M] (hD : IsClosed D)
    (e : OpenPartialHomeomorph Space M) (hCore : core ⊆ e.source)
    (hOverlap : D ∩ e '' core = e '' attaching) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Euclidean4)
        (show D ⊆ D ∪ e '' core from subset_union_left))
      (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (show D ⊆ D ∪ e '' core from subset_union_left))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 (D ∪ e '' core))
      (LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 D) := by
  have hH : IsClosed (e '' core) :=
    (LashofOriginalZeroHandleComparison.core_compact.image_of_continuousOn
      (e.continuousOn.mono hCore)).isClosed
  exact closed_union_relative_comparison_of_overlap hD hH
    (image_mono LashofOriginalZeroHandleComparison.attaching_subset_core) hOverlap
    (zero_chart_relative_comparison e hCore)

/-- The original map on D and its entire prescribed homotopy are preserved. -/
theorem exists_zero_union_extension [T2Space M] (hD : IsClosed D)
    (e : OpenPartialHomeomorph Space M) (hCore : core ⊆ e.source)
    (hOverlap : D ∩ e '' core = e '' attaching)
    (P : SSet) (fD : P ⟶ LashofRegularGermSSet.regular M Euclidean4 D)
    (φ : P ⟶ LashofFormalGermSSet.formal (E := Euclidean4) M Euclidean4
      (D ∪ e '' core))
    (hOld : SSet.Homotopy
      (fD ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4 D)
      (φ ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (show D ⊆ D ∪ e '' core from subset_union_left))) :
    ∃ f : P ⟶ LashofRegularGermSSet.regular M Euclidean4 (D ∪ e '' core),
      f ≫ LashofRegularGermSSet.restriction (Q := Euclidean4) subset_union_left = fD ∧
      ∃ h : SSet.Homotopy
        (f ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4
          (D ∪ e '' core)) φ,
        h.h ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
          subset_union_left = hOld.h :=
  zero_union_relative_comparison hD e hCore hOverlap P fD φ hOld

end LashofOriginalLowHandleUnionExtension
#print axioms LashofOriginalLowHandleUnionExtension.zero_chart_relative_comparison
#print axioms LashofOriginalLowHandleUnionExtension.zero_union_relative_comparison
#print axioms LashofOriginalLowHandleUnionExtension.exists_zero_union_extension

#print axioms LashofOriginalLowHandleUnionExtension.zeroToEuclidean4
