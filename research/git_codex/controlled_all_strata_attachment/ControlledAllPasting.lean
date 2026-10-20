import ControlledAllLocalPairs

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ControlledAllStrataAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch ActualJointGlobalRegularFamily
open FiniteClosedRegionPairPasting

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

open ActualAllStrataPairPasting

variable [T2Space P]

/-- Simultaneous actual attachment across the entire original finite
critical-value cluster, including every interior and both endpoint strata.
The source uses the full original `A.cut` cell union, with no desired global
homeomorphism or absent-interior-stratum premise. -/
def controlledAllStrataPastingHomeomorph :
    allAttachmentSource A ≃ₜ allAttachmentTarget A := by
  let := indexFintype F c
  exact finiteClosedRegionPairHomeomorph (allRegion_isClosed A)
    (allRegions_pairwise_disjoint A) (controlledAllRegionPair A)
    (allSourceTarget_outside_interiors A) (controlledAllRegionPair_fixes_seam A)

theorem controlledAllStrataPastingHomeomorph_on_region (i : Index F c)
    (x : allAttachmentSource A) (hx : x.val∈allRegion A i) :
    (controlledAllStrataPastingHomeomorph A x).val=(controlledAllRegionPair A i ⟨x,x.property,hx⟩).val := by
  let := indexFintype F c
  exact finiteClosedRegionPairHomeomorph_on_region (allRegion_isClosed A)
    (allRegions_pairwise_disjoint A) (controlledAllRegionPair A)
    (allSourceTarget_outside_interiors A) (controlledAllRegionPair_fixes_seam A) i x hx

theorem controlledAllStrataPastingHomeomorph_outside_interiors
    (x : allAttachmentSource A) (hx : x.val∉⋃i : Index F c, interior (allRegion A i)) :
    (controlledAllStrataPastingHomeomorph A x).val=x.val := by
  let := indexFintype F c
  exact finiteClosedRegionPairHomeomorph_outside_interiors (allRegion_isClosed A)
    (allRegions_pairwise_disjoint A) (controlledAllRegionPair A)
    (allSourceTarget_outside_interiors A) (controlledAllRegionPair_fixes_seam A) x hx

theorem controlledAllStrataPastingHomeomorph_deep_fixed
    (x : allAttachmentSource A) (hx : g x.1≤c-A.b) :
    (controlledAllStrataPastingHomeomorph A x).1=x.1 := by
  by_cases hi : ∃i : Index F c, x.1∈allRegion A i
  · obtain ⟨i,hi⟩ := hi
    rw [controlledAllStrataPastingHomeomorph_on_region A i x hi]
    exact controlledAllRegionPair_deep_fixed A i ⟨x.1,x.2,hi⟩ hx
  · apply controlledAllStrataPastingHomeomorph_outside_interiors A x
    intro h
    obtain ⟨i,hm⟩ := mem_iUnion.mp h
    exact hi ⟨i,interior_subset hm⟩

theorem controlledAllStrataPastingHomeomorph_symm_deep_fixed
    (y : allAttachmentTarget A) (hy : g y.1≤c-A.b) :
    ((controlledAllStrataPastingHomeomorph A).symm y).1=y.1 := by
  let x : allAttachmentSource A := ⟨y.1,Or.inl (by
    change g y.1≤c-A.cut.δ
    rw [A.cut_eq]
    linarith [A.positive])⟩
  have he : controlledAllStrataPastingHomeomorph A x=y :=
    Subtype.ext (controlledAllStrataPastingHomeomorph_deep_fixed A x hy)
  rw [←he,Homeomorph.symm_apply_apply]
  exact (controlledAllStrataPastingHomeomorph_deep_fixed A x hy).symm

theorem controlledAllStrataPastingHomeomorph_ends_iff
    (x : allAttachmentSource A) :
    ((controlledAllStrataPastingHomeomorph A x).1∈range (bottom (U:Set P)) ↔ x.1∈range (bottom (U:Set P))) ∧
    ((controlledAllStrataPastingHomeomorph A x).1∈range (top (U:Set P)) ↔ x.1∈range (top (U:Set P))) := by
  by_cases hi : ∃i : Index F c, x.1∈allRegion A i
  · obtain ⟨i,hi⟩ := hi
    rw [controlledAllStrataPastingHomeomorph_on_region A i x hi]
    exact controlledAllRegionPair_ends_iff A i ⟨x.1,x.2,hi⟩
  · have hout : x.1∉⋃i : Index F c, interior (allRegion A i) := by
      intro h
      obtain ⟨i,hm⟩ := mem_iUnion.mp h
      exact hi ⟨i,interior_subset hm⟩
    rw [controlledAllStrataPastingHomeomorph_outside_interiors A x hout]
    exact ⟨Iff.rfl,Iff.rfl⟩

theorem controlledAllStrataPastingHomeomorph_symm_ends_iff
    (y : allAttachmentTarget A) :
    (((controlledAllStrataPastingHomeomorph A).symm y).1∈range (bottom (U:Set P)) ↔ y.1∈range (bottom (U:Set P))) ∧
    (((controlledAllStrataPastingHomeomorph A).symm y).1∈range (top (U:Set P)) ↔ y.1∈range (top (U:Set P))) := by
  have h := controlledAllStrataPastingHomeomorph_ends_iff A ((controlledAllStrataPastingHomeomorph A).symm y)
  simpa only [Homeomorph.apply_symm_apply] using And.intro h.1.symm h.2.symm

end Poincare4D.ControlledAllStrataAttachment
