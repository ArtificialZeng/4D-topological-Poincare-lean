import AllLocalPairs

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ActualThreeStratumJointPatch ActualJointGlobalRegularFamily
open FiniteClosedRegionPairPasting

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

theorem allSourceTarget_outside_interiors
    (x : CappedCylinder (U:Set P)) (hx : ∀i : Index F c, x∉interior (allRegion A i)) :
    x∈allAttachmentSource A ↔ x∈allAttachmentTarget A := by
  have hkernel : x∉allKernels A := by
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hx i (allKernel_subset_interiorRegion A i hi)
  have hcell : x∉range A.cut.allCellMap := by
    intro h
    obtain ⟨i,hi⟩ := (mem_allCellMap_iff A x).mp h
    exact hx i (allCell_subset_interiorRegion A i hi)
  have heq : normalizedFamily A (x,0)=g x-c+A.b/4 := by
    unfold normalizedFamily
    rw [jointFunction_off_allKernels A x hkernel 0]
    ring
  change (g x≤c-A.cut.δ ∨ x∈range A.cut.allCellMap) ↔ normalizedFamily A (x,0)≤0
  rw [A.cut_eq,heq]
  constructor
  · rintro (h|h)
    · linarith
    · exact (hcell h).elim
  · intro h
    exact Or.inl (by linarith)

variable [T2Space P]

/-- Simultaneous actual attachment across the entire original finite
critical-value cluster, including every interior and both endpoint strata.
The source uses the full original `A.cut` cell union, with no desired global
homeomorphism or absent-interior-stratum premise. -/
def allStrataPastingHomeomorph :
    (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | normalizedFamily A (x,0)≤0} : Set _) := by
  let := indexFintype F c
  exact finiteClosedRegionPairHomeomorph (allRegion_isClosed A)
    (allRegions_pairwise_disjoint A) (allRegionPair A)
    (allSourceTarget_outside_interiors A) (allRegionPair_fixes_seam A)

theorem allStrataPastingHomeomorph_on_region (i : Index F c)
    (x : allAttachmentSource A) (hx : x.val∈allRegion A i) :
    (allStrataPastingHomeomorph A x).val=(allRegionPair A i ⟨x,x.property,hx⟩).val := by
  let := indexFintype F c
  exact finiteClosedRegionPairHomeomorph_on_region (allRegion_isClosed A)
    (allRegions_pairwise_disjoint A) (allRegionPair A)
    (allSourceTarget_outside_interiors A) (allRegionPair_fixes_seam A) i x hx

theorem allStrataPastingHomeomorph_outside_interiors
    (x : allAttachmentSource A) (hx : x.val∉⋃i : Index F c, interior (allRegion A i)) :
    (allStrataPastingHomeomorph A x).val=x.val := by
  let := indexFintype F c
  exact finiteClosedRegionPairHomeomorph_outside_interiors (allRegion_isClosed A)
    (allRegions_pairwise_disjoint A) (allRegionPair A)
    (allSourceTarget_outside_interiors A) (allRegionPair_fixes_seam A) x hx

end Poincare4D.ActualAllStrataPairPasting
