import AllPasting
import NativeEndBoundaryPreservation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.AllStrataPairBoundaryPreservation
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualNativeRegionContainment
open ActualNativeInteriorPair ActualFiniteEndPairPasting ActualAllStrataPairPasting
open NativeEndPairBoundaryPreservation

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

/-- The entire ORIGINAL interior region meets neither original end.
This follows from the existing genuine native interior producer and exact
original W-boundary, without declaring W boundaryless. -/
theorem interior_region_not_original_ends
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (x : CappedCylinder (U : Set P)) (hx : x ∈ nativeInteriorRegion A p) :
    x ∉ range (bottom (U : Set P)) ∧ x ∉ range (top (U : Set P)) := by
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  have hi : I.IsInteriorPoint x := nativeInteriorRegion_in_nativeInterior A p x hx
  have hbdy : I.boundary (CappedCylinder (U : Set P)) =
      range (bottom (U : Set P)) ∪ range (top (U : Set P)) := CappedBoundary.boundary_eq_ends U
  have hn : x ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P)) := by
    intro h
    have hb : I.IsBoundaryPoint x := by
      change x ∈ I.boundary (CappedCylinder (U : Set P))
      rw [hbdy]
      exact h
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi hb
  exact ⟨fun h => hn (Or.inl h),fun h => hn (Or.inr h)⟩

variable [T2Space P]

/-- Every actual local three-stratum pair preserves both ORIGINAL ends.
The interior pair stays in its proved native interior region; each end
branch is the SAME actual global end pair, and reuses its already proved
end-boundary consumer by an original-source restriction cast. -/
theorem allRegionPair_ends_iff (i : Index F c)
    (x : (allAttachmentSource A ∩ allRegion A i : Set _)) :
    (((allRegionPair A i x).val ∈ range (bottom (U : Set P))) ↔
      x.val ∈ range (bottom (U : Set P))) ∧
    (((allRegionPair A i x).val ∈ range (top (U : Set P))) ↔
      x.val ∈ range (top (U : Set P))) := by
  rcases i with p|i
  · have hsource := interior_region_not_original_ends A p x.val x.property.2
    have htarget := interior_region_not_original_ends A p (allRegionPair A (.inl p) x).val
      (allRegionPair A (.inl p) x).property.2
    exact ⟨iff_of_false htarget.1 hsource.1,iff_of_false htarget.2 hsource.2⟩
  · have hxlocal : x.val ∈ allLocalSource A (.inr i) :=
      allSource_inter_region_eq_local A (.inr i) ▸ x.property
    have hcast : allLocalSource A (.inr i) = endLocalSource A i := by
      rcases i with p|p <;> rfl
    have hy : x.val ∈ endAttachmentSource A ∩ nativeEndRegion A i :=
      (source_inter_region_eq_local A i).symm ▸ (hcast ▸ hxlocal)
    let y : (endAttachmentSource A ∩ nativeEndRegion A i : Set _) := ⟨x.val,hy⟩
    have hvalue : (allRegionPair A (.inr i) x).val = (endRegionPair A i y).val := by
      rcases i with p|p <;> rfl
    rw [hvalue]
    exact endRegionPair_ends_iff A i y

/-- Both original end predicates are preserved by the TRUE inverse local
three-stratum pair, by its inverse law rather than an assumed inverse. -/
theorem allRegionPair_symm_ends_iff (i : Index F c)
    (y : (allAttachmentTarget A ∩ allRegion A i : Set _)) :
    ((((allRegionPair A i).symm y).val ∈ range (bottom (U : Set P))) ↔
      y.val ∈ range (bottom (U : Set P))) ∧
    ((((allRegionPair A i).symm y).val ∈ range (top (U : Set P))) ↔
      y.val ∈ range (top (U : Set P))) := by
  have h := allRegionPair_ends_iff A i ((allRegionPair A i).symm y)
  simpa only [Homeomorph.apply_symm_apply] using And.intro h.1.symm h.2.symm

/-- The complete actual simultaneous attachment homeomorphism, from the
original A.cut.lowerSet UNION ALL original cells to actual normalized H₀'s
sublevel, preserves membership in each original end. The entire interior
stratum remains present. -/
theorem allStrataPastingHomeomorph_ends_iff (x : allAttachmentSource A) :
    (((allStrataPastingHomeomorph A x).val ∈ range (bottom (U : Set P))) ↔
      x.val ∈ range (bottom (U : Set P))) ∧
    (((allStrataPastingHomeomorph A x).val ∈ range (top (U : Set P))) ↔
      x.val ∈ range (top (U : Set P))) := by
  by_cases hx : ∃ i : Index F c, x.val ∈ allRegion A i
  · obtain ⟨i,hi⟩ := hx
    rw [allStrataPastingHomeomorph_on_region A i x hi]
    exact allRegionPair_ends_iff A i ⟨x.val,x.property,hi⟩
  · have hout : x.val ∉ ⋃ i : Index F c, interior (allRegion A i) := by
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hx ⟨i,interior_subset hi⟩
    rw [allStrataPastingHomeomorph_outside_interiors A x hout]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem allStrataPastingHomeomorph_symm_ends_iff (y : allAttachmentTarget A) :
    ((((allStrataPastingHomeomorph A).symm y).val ∈ range (bottom (U : Set P))) ↔
      y.val ∈ range (bottom (U : Set P))) ∧
    ((((allStrataPastingHomeomorph A).symm y).val ∈ range (top (U : Set P))) ↔
      y.val ∈ range (top (U : Set P))) := by
  have h := allStrataPastingHomeomorph_ends_iff A ((allStrataPastingHomeomorph A).symm y)
  have hvalue : (allStrataPastingHomeomorph A ((allStrataPastingHomeomorph A).symm y)).val =
      y.val := congrArg Subtype.val ((allStrataPastingHomeomorph A).apply_symm_apply y)
  rw [hvalue] at h
  exact ⟨h.1.symm,h.2.symm⟩

end Poincare4D.AllStrataPairBoundaryPreservation
