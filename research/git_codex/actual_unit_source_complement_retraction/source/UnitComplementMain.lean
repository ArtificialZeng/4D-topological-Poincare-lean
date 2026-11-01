import UnitComplementExtension
import UnitComplementCompact
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitSourceComplementRetraction
/-- Entire real unit source, fixed on the actual unchanged region. -/
theorem actual_unit_source_complement_retraction : unitSourceComplementRetractionTarget :=
  unitSourceComplementRetractionTarget_holds
/-- Actual comparison extension, retaining its original image on the unchanged source. -/
theorem actual_unit_source_comparison_extension : unitSourceComparisonExtensionTarget :=
  unitSourceComparisonExtensionTarget_holds
/-- Closedness needed by the actual smooth relative matrix extension is supplied. -/
theorem actual_unit_source_unchanged_compact (P : OpenPartialHomeomorph Plane ℂ)
    (hrect : rectangle⊆P.source)
    (hside : ∀ q∈P.source,P q∈UnitDisk ↔ 0≤q.2) : IsCompact (unchanged P) :=
  unchanged_compact P hrect hside
end Poincare4D.ActualUnitSourceComplementRetraction
#print axioms Poincare4D.ActualUnitSourceComplementRetraction.actual_unit_source_complement_retraction
#print axioms Poincare4D.ActualUnitSourceComplementRetraction.actual_unit_source_comparison_extension
#print axioms Poincare4D.ActualUnitSourceComplementRetraction.actual_unit_source_unchanged_compact
