import Submission.P4D.Port436
import Submission.P4D.TargetComparisonTransport
import Submission.P4D.OriginalModelChartInstances

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual index-two and index-three chart-handle comparison on the original
four-manifold source, with the original Euclidean4 target and formal model.
The auxiliary model atlases are locally constructed from real model
homeomorphisms. The stated source topology, original chart images and entire
chosen attaching homotopy are unchanged. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory Poincare4D
namespace LashofChartHandleComparison
open LashofRelativeComparisonIsoTransport LashofOriginalModelChartInstances
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [TopologicalSpace.MetrizableSpace M]

/-- The full original chart-image relative comparison, with standard target/model. -/
theorem two_euclidean_chart_relative_comparison
    (e : OpenPartialHomeomorph LashofTwoHandleGeometry.Space M)
    (hK : LashofTwoHandleGeometry.core ⊆ e.source) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Euclidean4)
        (image_mono LashofOriginalTwoHandleComparison.attaching_subset_core :
          e '' LashofTwoHandleGeometry.attaching ⊆ e '' LashofTwoHandleGeometry.core))
      (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (image_mono LashofOriginalTwoHandleComparison.attaching_subset_core :
          e '' LashofTwoHandleGeometry.attaching ⊆ e '' LashofTwoHandleGeometry.core))
      (LashofFormalGermSSet.differential (E := Euclidean4)
        M Euclidean4 (e '' LashofTwoHandleGeometry.core))
      (LashofFormalGermSSet.differential (E := Euclidean4)
        M Euclidean4 (e '' LashofTwoHandleGeometry.attaching)) := by
  let : ChartedSpace LashofTwoHandleGeometry.Space M := twoChartedSpace M
  let : ChartedSpace Euclidean4 LashofTwoHandleGeometry.Space := euclideanChartedSpaceOnTwo
  exact target_relative_comparison (E := Euclidean4) twoToEuclidean4.toHomeomorph
    (image_mono LashofOriginalTwoHandleComparison.attaching_subset_core)
    (model_relative_comparison (E := LashofTwoHandleGeometry.Space) (E' := Euclidean4)
      (image_mono LashofOriginalTwoHandleComparison.attaching_subset_core)
      (two_chart_relative_comparison e hK))

/-- Expanded terminal: actual regular extension and the entire prescribed
attaching homotopy, as strict equalities of the original germ maps. -/
theorem exists_two_euclidean_chart_relative_comparison
    (e : OpenPartialHomeomorph LashofTwoHandleGeometry.Space M)
    (hK : LashofTwoHandleGeometry.core ⊆ e.source)
    (P : SSet)
    (f₂ : P ⟶ LashofRegularGermSSet.regular M Euclidean4
      (e '' LashofTwoHandleGeometry.attaching))
    (φ₁ : P ⟶ LashofFormalGermSSet.formal (E := Euclidean4) M Euclidean4
      (e '' LashofTwoHandleGeometry.core))
    (h₂ : SSet.Homotopy
      (f₂ ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4
        (e '' LashofTwoHandleGeometry.attaching))
      (φ₁ ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (image_mono LashofOriginalTwoHandleComparison.attaching_subset_core :
          e '' LashofTwoHandleGeometry.attaching ⊆ e '' LashofTwoHandleGeometry.core))) :
    ∃ f₁ : P ⟶ LashofRegularGermSSet.regular M Euclidean4
        (e '' LashofTwoHandleGeometry.core),
      f₁ ≫ LashofRegularGermSSet.restriction (Q := Euclidean4)
        (image_mono LashofOriginalTwoHandleComparison.attaching_subset_core) = f₂ ∧
      ∃ h₁ : SSet.Homotopy
        (f₁ ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4
          (e '' LashofTwoHandleGeometry.core)) φ₁,
        h₁.h ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
          (image_mono LashofOriginalTwoHandleComparison.attaching_subset_core) = h₂.h :=
  two_euclidean_chart_relative_comparison e hK P f₂ φ₁ h₂

#print axioms two_euclidean_chart_relative_comparison
#print axioms exists_two_euclidean_chart_relative_comparison

/-- The full original chart-image relative comparison, with standard target/model. -/
theorem three_euclidean_chart_relative_comparison
    (e : OpenPartialHomeomorph LashofThreeHandleGeometry.Space M)
    (hK : LashofThreeHandleGeometry.core ⊆ e.source) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Euclidean4)
        (image_mono LashofOriginalThreeHandleComparison.attaching_subset_core :
          e '' LashofThreeHandleGeometry.attaching ⊆ e '' LashofThreeHandleGeometry.core))
      (LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (image_mono LashofOriginalThreeHandleComparison.attaching_subset_core :
          e '' LashofThreeHandleGeometry.attaching ⊆ e '' LashofThreeHandleGeometry.core))
      (LashofFormalGermSSet.differential (E := Euclidean4)
        M Euclidean4 (e '' LashofThreeHandleGeometry.core))
      (LashofFormalGermSSet.differential (E := Euclidean4)
        M Euclidean4 (e '' LashofThreeHandleGeometry.attaching)) := by
  let : ChartedSpace LashofThreeHandleGeometry.Space M := threeChartedSpace M
  let : ChartedSpace Euclidean4 LashofThreeHandleGeometry.Space := euclideanChartedSpaceOnThree
  exact target_relative_comparison (E := Euclidean4) threeToEuclidean4.toHomeomorph
    (image_mono LashofOriginalThreeHandleComparison.attaching_subset_core)
    (model_relative_comparison (E := LashofThreeHandleGeometry.Space) (E' := Euclidean4)
      (image_mono LashofOriginalThreeHandleComparison.attaching_subset_core)
      (three_chart_relative_comparison e hK))

/-- Expanded terminal: actual regular extension and the entire prescribed
attaching homotopy, as strict equalities of the original germ maps. -/
theorem exists_three_euclidean_chart_relative_comparison
    (e : OpenPartialHomeomorph LashofThreeHandleGeometry.Space M)
    (hK : LashofThreeHandleGeometry.core ⊆ e.source)
    (P : SSet)
    (f₂ : P ⟶ LashofRegularGermSSet.regular M Euclidean4
      (e '' LashofThreeHandleGeometry.attaching))
    (φ₁ : P ⟶ LashofFormalGermSSet.formal (E := Euclidean4) M Euclidean4
      (e '' LashofThreeHandleGeometry.core))
    (h₂ : SSet.Homotopy
      (f₂ ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4
        (e '' LashofThreeHandleGeometry.attaching))
      (φ₁ ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
        (image_mono LashofOriginalThreeHandleComparison.attaching_subset_core :
          e '' LashofThreeHandleGeometry.attaching ⊆ e '' LashofThreeHandleGeometry.core))) :
    ∃ f₁ : P ⟶ LashofRegularGermSSet.regular M Euclidean4
        (e '' LashofThreeHandleGeometry.core),
      f₁ ≫ LashofRegularGermSSet.restriction (Q := Euclidean4)
        (image_mono LashofOriginalThreeHandleComparison.attaching_subset_core) = f₂ ∧
      ∃ h₁ : SSet.Homotopy
        (f₁ ≫ LashofFormalGermSSet.differential (E := Euclidean4) M Euclidean4
          (e '' LashofThreeHandleGeometry.core)) φ₁,
        h₁.h ≫ LashofFormalGermSSet.restriction (E := Euclidean4) (Q := Euclidean4)
          (image_mono LashofOriginalThreeHandleComparison.attaching_subset_core) = h₂.h :=
  three_euclidean_chart_relative_comparison e hK P f₂ φ₁ h₂

#print axioms three_euclidean_chart_relative_comparison
#print axioms exists_three_euclidean_chart_relative_comparison

end LashofChartHandleComparison
