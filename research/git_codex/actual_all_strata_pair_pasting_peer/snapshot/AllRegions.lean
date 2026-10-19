import ActualFiniteEndPasting
import InteriorPairGeometry
import AllStrataAdjunction

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualNativeRegionContainment
open ActualThreeStratumJointPatch ActualJointGlobalRegularFamily
open ActualFiniteEndPairPasting ActualNativeInteriorPair FiniteClosedRegionPairPasting

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

def allRegion : Index F c→Set (CappedCylinder (U:Set P))
  | .inl p => nativeInteriorRegion A p
  | .inr i => nativeEndRegion A i

theorem allRegion_subset_originalMap (i : Index F c) :
    allRegion A i⊆range (oldMap F c i) := by
  rcases i with p|i
  · exact nativeInteriorRegion_subset_originalMap A p
  · exact nativeEndRegion_subset_originalMap A i

theorem allRegions_pairwise_disjoint :
    Pairwise (fun i j : Index F c => Disjoint (allRegion A i) (allRegion A j)) := by
  intro i j hij
  exact (oldMaps_separated F c hij).mono
    (allRegion_subset_originalMap A i) (allRegion_subset_originalMap A j)

theorem allRegion_isCompact (i : Index F c) : IsCompact (allRegion A i) := by
  rcases i with p|i
  · exact nativeInteriorRegion_isCompact A p
  · exact nativeEndRegion_isCompact A i

theorem allRegion_isClosed [T2Space P] (i : Index F c) : IsClosed (allRegion A i) :=
  (allRegion_isCompact A i).isClosed

theorem allKernel_subset_interiorRegion (i : Index F c) :
    kernel A i⊆interior (allRegion A i) := by
  rcases i with p|i
  · exact interiorKernel_subset_interiorRegion A p
  · exact endKernel_subset_interior A i

theorem allCell_subset_interiorRegion (i : Index F c) :
    range (A.cut.cellMap i)⊆interior (allRegion A i) := by
  rcases i with p|(p|p)
  · exact whole_original_interior_cell_subset_interiorRegion A p
  · exact endCell_subset_interior A (.inl p)
  · exact endCell_subset_interior A (.inr p)

theorem allCell_subset_region (i : Index F c) : range (A.cut.cellMap i)⊆allRegion A i :=
  fun _ hx => interior_subset (allCell_subset_interiorRegion A i hx)

def allAttachmentSource : Set (CappedCylinder (U:Set P)) :=
  A.cut.lowerSet∪range A.cut.allCellMap
def allAttachmentTarget : Set (CappedCylinder (U:Set P)) :=
  {x | normalizedFamily A (x,0)≤0}
def allLocalSource (i : Index F c) : Set (CappedCylinder (U:Set P)) :=
  (allRegion A i∩{x | g x≤c-A.b/4})∪range (A.cut.cellMap i)

theorem mem_allCellMap_iff (x : CappedCylinder (U:Set P)) :
    x∈range A.cut.allCellMap ↔ ∃i : Index F c, x∈range (A.cut.cellMap i) := by
  constructor
  · rintro ⟨⟨i,z⟩,rfl⟩
    exact ⟨i,z,rfl⟩
  · rintro ⟨i,z,rfl⟩
    exact ⟨⟨i,z⟩,rfl⟩

theorem allSource_inter_region_eq_local (i : Index F c) :
    allAttachmentSource A∩allRegion A i=allLocalSource A i := by
  ext x
  constructor
  · rintro ⟨hx,hxi⟩
    rcases hx with hx|hx
    · exact Or.inl ⟨hxi,by simpa only [CutFamily.lowerSet,A.cut_eq] using hx⟩
    · obtain ⟨j,hj⟩ := (mem_allCellMap_iff A x).mp hx
      have hji : j=i := region_index_unique (allRegions_pairwise_disjoint A)
        (allCell_subset_region A j hj) hxi
      subst j
      exact Or.inr hj
  · rintro (⟨hxi,hx⟩|hx)
    · exact ⟨Or.inl (by simpa only [CutFamily.lowerSet,A.cut_eq] using hx),hxi⟩
    · exact ⟨Or.inr ((mem_allCellMap_iff A x).mpr ⟨i,hx⟩),allCell_subset_region A i hx⟩

end Poincare4D.ActualAllStrataPairPasting
