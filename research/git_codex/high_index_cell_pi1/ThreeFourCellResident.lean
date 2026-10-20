import FiniteHighCellSequence

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContinuousMap

namespace Poincare4D.HighIndexCellPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.CellAttachment

/-- A concrete nonempty, non-nil model: first a real 3-cell, then a real
4-cell, both attached by actual continuous constant boundary maps. -/
def pointThreeAttaching : CellBoundary 3→PUnit := fun _=>PUnit.unit

abbrev PointThreeCellSpace := CellAdjunctionSpace 3 pointThreeAttaching

def pointFourAttaching : CellBoundary 4→PointThreeCellSpace :=
  fun _=>adjunctionLower pointThreeAttaching PUnit.unit

abbrev PointThreeFourCellSpace := CellAdjunctionSpace 4 pointFourAttaching

def pointThreeFourLowerMap : C(PUnit,PointThreeFourCellSpace) :=
  (cellAdjunctionLowerContinuousMap 4 pointFourAttaching).comp
    ((cellAdjunctionLowerContinuousMap 3 pointThreeAttaching).comp (ContinuousMap.id PUnit))

def pointThreeFourSequence :
    HighCellSequence PUnit PointThreeFourCellSpace pointThreeFourLowerMap :=
  .attach (.attach .nil 3 (by omega) pointThreeAttaching continuous_const)
    4 (by omega) pointFourAttaching continuous_const

@[simp] theorem pointThreeFourLowerMap_apply (x : PUnit) :
    pointThreeFourLowerMap x=
      adjunctionLower pointFourAttaching (adjunctionLower pointThreeAttaching x) := rfl

theorem pointThreeFour_pi1_bijective :
    Bijective (FundamentalGroup.map pointThreeFourLowerMap PUnit.unit) :=
  pointThreeFourSequence.map_bijective PUnit.unit

theorem pointThreeFour_simplyConnected : SimplyConnectedSpace PointThreeFourCellSpace :=
  pointThreeFourSequence.simplyConnected_iff.mp inferInstance

/-- A literal cell-center point lies outside the old lower copy: this model
really adds cells and is not an identity-map-only witness. -/
theorem threeCell_center_not_in_lower :
    cellInteriorMap 3 pointThreeAttaching (⟨0,by simp⟩ : CellInterior 3)∉
      range (adjunctionLower pointThreeAttaching) := by
  rintro ⟨x,hx⟩
  have h := congrArg (interiorCode 3 pointThreeAttaching) hx
  change none=interiorCode 3 pointThreeAttaching
    (adjunctionCell (cellBoundaryInclusion 3) pointThreeAttaching
      (cellInteriorInclusion 3 (⟨0,by simp⟩ : CellInterior 3))) at h
  rw [interiorCode_cellInterior] at h
  cases h

end Poincare4D.HighIndexCellPi1
