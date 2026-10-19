import NativeEndSeamFixing
import NativeRegionInteriorConsumer

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFiniteEndPairPasting
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualNativeRegionContainment
open ActualThreeStratumJointPatch ActualJointGlobalRegularFamily
open ActualNativeRegionInteriorConsumer FiniteClosedRegionPairPasting

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

/-- Every actual end correction support lies strictly inside its own original
closed region, a consequence of the explicit source geometry. -/
theorem endKernel_subset_interior
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    kernel A (.inr i) ⊆ interior (nativeEndRegion A i) := by
  rcases i with p|p
  · exact bottomKernel_subset_interior_range p
  · exact topKernel_subset_interior_range p

theorem endCell_subset_interior
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)) :
    endCell A i ⊆ interior (nativeEndRegion A i) := by
  rcases i with p|p
  · rintro x ⟨z,rfl⟩
    exact bottom_original_cap_subset_interior_range p z
  · rintro x ⟨z,rfl⟩
    exact top_original_cap_subset_interior_range p z

/-- Outside every original end-region interior, the two literal global sets
coincide. All interior corrections remain on both sides of the calculation. -/
theorem endSourceTarget_outside_interiors
    (x : CappedCylinder (U : Set P))
    (hx : ∀ i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c),
      x ∉ interior (nativeEndRegion A i)) :
    x ∈ endAttachmentSource A ↔ x ∈ endAttachmentTarget A := by
  have hkernel : ∀ i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c),
      x ∉ kernel A (.inr i) := fun i hi => hx i (endKernel_subset_interior A i hi)
  have hcell : x ∉ ⋃ i, endCell A i := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hx i (endCell_subset_interior A i hi)
  have heq : normalizedFamily A (x,0) = interiorBaseline A x-c+A.b/4 := by
    unfold normalizedFamily
    rw [jointFunction_eq_interiorBaseline A x hkernel]
    ring
  change (interiorBaseline A x ≤ c-A.b/4 ∨ x ∈ ⋃ i, endCell A i) ↔
    normalizedFamily A (x,0) ≤ 0
  rw [heq]
  constructor
  · rintro (h|h)
    · linarith
    · exact (hcell h).elim
  · intro h
    exact Or.inl (by linarith)

variable [T2Space P]

/-- The genuine simultaneous end-cell attachment homeomorphism on original W.
It uses the complete original bottom/top cells and their original regions,
with no caller-supplied gluing/identity/region assumptions. -/
def endCellPastingHomeomorph : endAttachmentSource A ≃ₜ endAttachmentTarget A := by
  let := endIndexFintype (F:=F) (c:=c)
  exact finiteClosedRegionPairHomeomorph (nativeEndRegion_isClosed A)
    (nativeEndRegions_pairwise_disjoint A) (endRegionPair A)
    (endSourceTarget_outside_interiors A) (endRegionPair_fixes_seam A)

theorem endCellPastingHomeomorph_on_region
    (i : EndIndex (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c))
    (x : endAttachmentSource A) (hx : x.val ∈ nativeEndRegion A i) :
    (endCellPastingHomeomorph A x).val = (endRegionPair A i ⟨x,x.property,hx⟩).val := by
  let := endIndexFintype (F:=F) (c:=c)
  exact finiteClosedRegionPairHomeomorph_on_region (nativeEndRegion_isClosed A)
    (nativeEndRegions_pairwise_disjoint A) (endRegionPair A)
    (endSourceTarget_outside_interiors A) (endRegionPair_fixes_seam A) i x hx

theorem endCellPastingHomeomorph_outside_interiors
    (x : endAttachmentSource A)
    (hx : x.val ∉ ⋃ i, interior (nativeEndRegion A i)) :
    (endCellPastingHomeomorph A x).val = x.val := by
  let := endIndexFintype (F:=F) (c:=c)
  exact finiteClosedRegionPairHomeomorph_outside_interiors (nativeEndRegion_isClosed A)
    (nativeEndRegions_pairwise_disjoint A) (endRegionPair A)
    (endSourceTarget_outside_interiors A) (endRegionPair_fixes_seam A) x hx

end Poincare4D.ActualFiniteEndPairPasting

#print axioms Poincare4D.ActualFiniteEndPairPasting.endCellPastingHomeomorph
