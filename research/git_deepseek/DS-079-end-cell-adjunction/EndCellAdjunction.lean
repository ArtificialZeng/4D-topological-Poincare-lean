import ActualEndCellUpperTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualEndCellAdjunction

open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open CommonEndCutProducer AllStrataCommonCut HCCommonEndCutContract ActualJointRoundingContract
open ActualBoundedEndPair ActualNativeJointEndPair ActualEndRoundingPatch EndLocalRounding
open ActualNativeRegionContainment ActualFiniteEndPairPasting

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}
variable (A : JointRoundings F c η)

abbrev EIdx := EndIndex (P := P) (U := U) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v) (c:=c)

abbrev endIndex (i : EIdx) : Index F c := Sum.inr i

abbrev endCells := (i : EIdx) × cellSpace F c (endIndex i)

def endCellMap (q : endCells) : CappedCylinder (U : Set P) := A.cut.cellMap (endIndex q.1) q.2

abbrev endFace := {q : endCells // onFace F c (endIndex q.1) q.2}

def endLower : Set (CappedCylinder (U : Set P)) :=
  {w | interiorBaseline A w ≤ c - A.b/4}

def endInclusion : endFace → endCells := fun q => q.val

theorem endCellMap_mem_endCell (q : endCells) : endCellMap q ∈ endCell A (endIndex q.1) := by
  rcases q with ⟨i, p⟩
  rcases i with i | i
  · exact ⟨p, rfl⟩
  · exact ⟨p, rfl⟩

theorem endCellMap_mem_nativeRegion (q : endCells) :
    endCellMap q ∈ nativeEndRegion A (endIndex q.1) :=
  endCell_subset_region A (endIndex q.1) (endCellMap_mem_endCell A q)

theorem endCellMap_lower_iff (q : endCells) :
    endCellMap q ∈ endLower ↔ onFace F c (endIndex q.1) q.2 := by
  have hbase : endCellMap q ∈ endLower ↔ g (endCellMap q) ≤ c - A.b/4 := by
    have h := interiorBaseline_on_region A (endIndex q.1) (endCellMap q) (endCellMap_mem_nativeRegion A q)
    constructor
    · intro hle
      rwa [h] at hle
    · intro hle
      rwa [h]
  rw [hbase]
  conv_lhs => rw [show c - A.b/4 = c - A.cut.δ from by rw [A.cut_eq]]
  exact A.cut.cellMap_lower_iff (endIndex q.1) q.2

def endAttaching : endFace → endLower :=
  fun q => ⟨endCellMap q.val, (endCellMap_lower_iff A q.val).mpr q.property⟩

def endAdjunction := AdjunctionSpace (endInclusion) (endAttaching)

end Poincare4D.ActualEndCellAdjunction
