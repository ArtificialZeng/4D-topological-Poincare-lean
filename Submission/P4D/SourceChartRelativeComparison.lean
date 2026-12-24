import Submission.P4D.Port436
import Submission.P4D.ChartRestrictionNaturality
import Submission.P4D.RelativeComparisonIsoTransport
import Submission.P4D.OriginalTwoHandleComparison
import Submission.P4D.OriginalThreeHandleComparison

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Strict local relative comparison on the original images of the core and
entire attaching trace under a genuine source chart. No model comparison or
fibration is added as a premise of the concrete index-two/three terminals. -/
noncomputable section
set_option autoImplicit false
universe u
open Set Topology CategoryTheory
namespace LashofChartHandleComparison
open LashofRelativeComparisonIsoTransport
variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {N M Q : Type u} [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E N] [ChartedSpace E M] [ChartedSpace E Q]
  [TopologicalSpace.MetrizableSpace N] [TopologicalSpace.MetrizableSpace M]
  {X K : Set N}

def regularImageIso (e : OpenPartialHomeomorph N M) (hK : K ⊆ e.source) :
    LashofRegularGermSSet.regular M Q (e '' K) ≅
      LashofRegularGermSSet.regular N Q K :=
  LashofRegularSourceChart.chartIso e hK
    (by rintro _ ⟨x,hx,rfl⟩; exact e.map_source (hK hx))
    (fun _ hx => mem_image_of_mem e hx)
    (by rintro _ ⟨x,hx,rfl⟩; simpa only [e.left_inv (hK hx)] using hx)

theorem source_chart_relative_comparison
    (e : OpenPartialHomeomorph N M) (hXK : X ⊆ K) (hK : K ⊆ e.source)
    (comparison : StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q) hXK)
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) hXK)
      (LashofFormalGermSSet.differential (E := E) N Q K)
      (LashofFormalGermSSet.differential (E := E) N Q X)) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := Q) (image_mono hXK : e '' X ⊆ e '' K))
      (LashofFormalGermSSet.restriction (E := E) (Q := Q) (image_mono hXK : e '' X ⊆ e '' K))
      (LashofFormalGermSSet.differential (E := E) M Q (e '' K))
      (LashofFormalGermSSet.differential (E := E) M Q (e '' X)) := by
  exact transport _ _ _ _ _ _ _ _
    (regularImageIso e hK) (regularImageIso e (hXK.trans hK))
    (LashofFormalSourceChart.sourceIso (E := E) e hK)
    (LashofFormalSourceChart.sourceIso (E := E) e (hXK.trans hK))
    (regular_chart_restriction e hXK (image_mono hXK) hK
      (fun _ hx => mem_image_of_mem e hx) (fun _ hx => mem_image_of_mem e hx))
    (formal_chart_restriction (E := E) e hXK (image_mono hXK) hK
      (fun _ hx => mem_image_of_mem e hx) (fun _ hx => mem_image_of_mem e hx))
    (LashofSourceChartDifferential.differential_square e hK
      (fun _ hx => mem_image_of_mem e hx))
    (LashofSourceChartDifferential.differential_square e (hXK.trans hK)
      (fun _ hx => mem_image_of_mem e hx)) comparison

section Two
variable {M : Type} [TopologicalSpace M]
  [ChartedSpace LashofTwoHandleGeometry.Space M]
  [TopologicalSpace.MetrizableSpace M]

theorem two_chart_relative_comparison
    (e : OpenPartialHomeomorph LashofTwoHandleGeometry.Space M)
    (hK : LashofTwoHandleGeometry.core ⊆ e.source) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := LashofTwoHandleGeometry.Space)
        (image_mono LashofOriginalTwoHandleComparison.attaching_subset_core :
          e '' LashofTwoHandleGeometry.attaching ⊆ e '' LashofTwoHandleGeometry.core))
      (LashofFormalGermSSet.restriction (E := LashofTwoHandleGeometry.Space)
        (Q := LashofTwoHandleGeometry.Space)
        (image_mono LashofOriginalTwoHandleComparison.attaching_subset_core :
          e '' LashofTwoHandleGeometry.attaching ⊆ e '' LashofTwoHandleGeometry.core))
      (LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
        M LashofTwoHandleGeometry.Space (e '' LashofTwoHandleGeometry.core))
      (LashofFormalGermSSet.differential (E := LashofTwoHandleGeometry.Space)
        M LashofTwoHandleGeometry.Space (e '' LashofTwoHandleGeometry.attaching)) :=
  source_chart_relative_comparison e
    LashofOriginalTwoHandleComparison.attaching_subset_core hK
    LashofOriginalTwoHandleComparison.exists_original_relative_comparison
end Two

section Three
variable {M : Type} [TopologicalSpace M]
  [ChartedSpace LashofThreeHandleGeometry.Space M]
  [TopologicalSpace.MetrizableSpace M]

theorem three_chart_relative_comparison
    (e : OpenPartialHomeomorph LashofThreeHandleGeometry.Space M)
    (hK : LashofThreeHandleGeometry.core ⊆ e.source) :
    StrictRelativeComparison
      (LashofRegularGermSSet.restriction (Q := LashofThreeHandleGeometry.Space)
        (image_mono LashofOriginalThreeHandleComparison.attaching_subset_core :
          e '' LashofThreeHandleGeometry.attaching ⊆ e '' LashofThreeHandleGeometry.core))
      (LashofFormalGermSSet.restriction (E := LashofThreeHandleGeometry.Space)
        (Q := LashofThreeHandleGeometry.Space)
        (image_mono LashofOriginalThreeHandleComparison.attaching_subset_core :
          e '' LashofThreeHandleGeometry.attaching ⊆ e '' LashofThreeHandleGeometry.core))
      (LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
        M LashofThreeHandleGeometry.Space (e '' LashofThreeHandleGeometry.core))
      (LashofFormalGermSSet.differential (E := LashofThreeHandleGeometry.Space)
        M LashofThreeHandleGeometry.Space (e '' LashofThreeHandleGeometry.attaching)) :=
  source_chart_relative_comparison e
    LashofOriginalThreeHandleComparison.attaching_subset_core hK
    LashofOriginalThreeHandleComparison.exists_original_relative_comparison
end Three

#print axioms source_chart_relative_comparison
#print axioms two_chart_relative_comparison
#print axioms three_chart_relative_comparison
end LashofChartHandleComparison
