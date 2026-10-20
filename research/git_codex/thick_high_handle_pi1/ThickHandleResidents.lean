import FiniteHighHandleSequence

noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContinuousMap

namespace Poincare4D.ThickHighHandlePi1
open DifferentialGeometry.Topology

/-- A genuinely normal-coordinate-dependent map for an actual5D3-handle. -/
def fiberSensitiveAttaching : Handle.AttachingRegion 3 2→ℝ :=
  fun a=>(a.2 : EuclideanSpace ℝ (Fin 2)) 0

theorem fiberSensitiveAttaching_continuous : Continuous fiberSensitiveAttaching := by
  unfold fiberSensitiveAttaching
  fun_prop

def fiberOne : ClosedCell 2 := ⟨EuclideanSpace.single 0 1,by simp⟩

theorem fiberSensitive_different_same_core :
    ∃a b : Handle.AttachingRegion 3 2,a.1=b.1 ∧ fiberSensitiveAttaching a≠fiberSensitiveAttaching b := by
  let n:=HighIndexCellPi1.cellBoundaryNorth 3 (by omega)
  refine ⟨(n,closedCellCenter 2),(n,fiberOne),rfl,?_⟩
  norm_num [fiberSensitiveAttaching,closedCellCenter,fiberOne]

theorem fiberSensitive_lower_pi1_bijective :
    Bijective (FundamentalGroup.map (lowerContinuousMap 3 2 fiberSensitiveAttaching) 0) :=
  threeTwoHandleLower_bijective fiberSensitiveAttaching fiberSensitiveAttaching_continuous 0

/-- Two real5Dhandle attachments, with indices3 then4. -/
def pointThreeAttaching : Handle.AttachingRegion 3 2→PUnit := fun _=>PUnit.unit
abbrev PointThreeSpace:=Handle.AdjunctionSpace 3 2 pointThreeAttaching

def pointFourAttaching : Handle.AttachingRegion 4 1→PointThreeSpace :=
  fun _=>Handle.lower pointThreeAttaching PUnit.unit
abbrev PointThreeFourSpace:=Handle.AdjunctionSpace 4 1 pointFourAttaching

def pointThreeFourLower : C(PUnit,PointThreeFourSpace) :=
  (lowerContinuousMap 4 1 pointFourAttaching).comp
    ((lowerContinuousMap 3 2 pointThreeAttaching).comp (ContinuousMap.id PUnit))

def pointThreeFourSequence : HighHandleSequence PUnit PointThreeFourSpace pointThreeFourLower :=
  .attach (.attach .nil 3 2 (by omega) pointThreeAttaching continuous_const)
    4 1 (by omega) pointFourAttaching continuous_const

@[simp] theorem pointThreeFourLower_apply (x : PUnit) :
    pointThreeFourLower x=Handle.lower pointFourAttaching (Handle.lower pointThreeAttaching x) := rfl

theorem pointThreeFour_pi1_bijective :
    Bijective (FundamentalGroup.map pointThreeFourLower PUnit.unit) :=
  pointThreeFourSequence.map_bijective PUnit.unit

theorem pointThreeFour_simplyConnected : SimplyConnectedSpace PointThreeFourSpace :=
  pointThreeFourSequence.simplyConnected_iff.mp inferInstance

/-- A literal thick-handle interior point is not in the original lower copy. -/
theorem threeHandle_center_not_in_lower :
    interiorMap 3 2 pointThreeAttaching (⟨0,by simp⟩,closedCellCenter 2)∉
      range (Handle.lower pointThreeAttaching) := by
  rintro ⟨x,hx⟩
  have hc:=congrArg (interiorCode 3 2 pointThreeAttaching) hx
  change none=interiorCode 3 2 pointThreeAttaching
    (interiorMap 3 2 pointThreeAttaching (⟨0,by simp⟩,closedCellCenter 2)) at hc
  rw [interiorCode_interiorMap] at hc
  cases hc

end Poincare4D.ThickHighHandlePi1
