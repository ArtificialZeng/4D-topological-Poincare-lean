import PointRepresentativeComparison

/-! Actual representative terminals for the original index-two and index-three
chart handle attachments. The comparison input is discharged by the proved
original closed-union theorem, not left to the caller. -/
noncomputable section
set_option autoImplicit false
open Set Poincare4D
open scoped Simplicial ContinuousMap
open LashofRegularGermSSet (Parameter)
open LashofFormalSpatialGerms
namespace LashofPointRelativeRepresentatives

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
  {D : Set M}

/-- Original two-handle representative extension, keeping the complete old
interval homotopy and the old regular representative on one common spatial
neighborhood of `D`. The output is the actual microbundle differential. -/
theorem exists_two_union_representatives (hD : IsClosed D)
    (e : OpenPartialHomeomorph LashofTwoHandleGeometry.Space M)
    (hCore : LashofTwoHandleGeometry.core ⊆ e.source)
    (hOverlap : D ∩ e '' LashofTwoHandleGeometry.core =
      e '' LashofTwoHandleGeometry.attaching)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 D)
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4
      (D ∪ e '' LashofTwoHandleGeometry.core))
    (hOld : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 D)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := Euclidean4) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative subset_union_left φ)) :
    IntervalRepresentativeComparison fOld φ hOld :=
  exists_interval_representative_comparison subset_union_left
    (LashofOriginalHandleUnionExtension.two_union_relative_comparison hD e hCore hOverlap)
    fOld φ hOld h₀ h₁

/-- The corresponding original three-handle terminal, with the original
standard Euclidean4 formal model and target throughout. -/
theorem exists_three_union_representatives (hD : IsClosed D)
    (e : OpenPartialHomeomorph LashofThreeHandleGeometry.Space M)
    (hCore : LashofThreeHandleGeometry.core ⊆ e.source)
    (hOverlap : D ∩ e '' LashofThreeHandleGeometry.core =
      e '' LashofThreeHandleGeometry.attaching)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 D)
    (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4
      (D ∪ e '' LashofThreeHandleGeometry.core))
    (hOld : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 D)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := Euclidean4) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative subset_union_left φ)) :
    IntervalRepresentativeComparison fOld φ hOld :=
  exists_interval_representative_comparison subset_union_left
    (LashofOriginalHandleUnionExtension.three_union_relative_comparison hD e hCore hOverlap)
    fOld φ hOld h₀ h₁

#print axioms exists_two_union_representatives
#print axioms exists_three_union_representatives
end LashofPointRelativeRepresentatives
