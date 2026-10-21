import TargetOuterCutSquare
import TargetCentralEdgeMarkings

/-! All four corner equations for the actual outer-cut perimeter, with the
original floor and rho-ceiling still used on the opposite sides. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.UnitSquareBoundaryExtension
open Poincare4D.BingShrinking.Whitehead

def centralSource : leftLiftEdge := ⟨⟨-(1/2:ℂ)*I,by norm_num [quarterLift]⟩,by change (-(1/2:ℂ)*I).re=0; norm_num⟩

theorem leftSourceParameter_zero (s : Bool) : leftSourceParameter s 0=centralSource := by
  apply (leftFloorHeightHomeomorph s).injective
  apply Subtype.ext
  change (leftFloorHeight s (leftSourceParameter s 0)).val=(leftFloorHeight s centralSource).val
  rw [leftSourceParameter_height]
  change 8*(0:ℝ)=((floorSurfHomeo (xor s true)).symm (quarterMap centralSource.val) : ℝ × ℂ).2.im
  rw [Poincare4D.ActualQuarterCornerMarkings.floor_corner_left s centralSource.val rfl]
  norm_num

def centralPoint : Square := (⟨centralFraction,centralFraction_between.1.le,centralFraction_between.2.le⟩,0)

theorem normalizedCeiling_zero (s : Bool) : normalizedCeiling s 0=centralPoint := by
  apply (outerCutSquare s).injective
  change outerCutSquare s ((outerCutSquare s).symm (leftCeilingArc s (leftSourceParameter s 0)))=outerCutSquare s centralPoint
  rw [Homeomorph.apply_symm_apply,leftSourceParameter_zero]
  apply Subtype.ext
  apply Subtype.ext
  rw [leftCeilingArc_val,ceiling_corner_axisFinish s 0 centralSource.val rfl,outerCutSquare_val]
  have hθ : thF'+centralFraction/2=axisBOuter := by unfold centralFraction; ring
  change (axisBOuter,0)=(thF'+centralFraction/2,(graphHeight (thF'+centralFraction/2) 0 : ℂ)*I)
  rw [hθ]
  have hg : outerCutClearance axisBOuter=0 := (outerCutClearance_eq_zero_iff _).mpr le_rfl
  simp [graphHeight,hg]

theorem normalizedCeiling_one (s : Bool) : normalizedCeiling s 1=(1,1) := by
  have hw := left_floor_value s (leftSourceParameter s 1)
  rw [leftSourceParameter_height] at hw
  have hw' : ((floorSurfHomeo (xor s true)).symm
      (quarterMap (leftSourceParameter s 1).val) : ℝ × ℂ)=(thF',(8:ℂ)*I) := by simpa using hw
  have hn : ‖((floorSurfHomeo (xor s true)).symm
      (quarterMap (leftSourceParameter s 1).val) : ℝ × ℂ).2‖=8 := by rw [hw']; norm_num
  apply (outerCutSquare s).injective
  change outerCutSquare s ((outerCutSquare s).symm (leftCeilingArc s (leftSourceParameter s 1)))=outerCutSquare s (1,1)
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  rw [leftCeilingArc_val,prescribed_ceiling_outer s _ hn,hw',outerCutSquare_val]
  apply Prod.ext
  · dsimp
    unfold thF'
    ring
  · simp [graphHeight]

def normalizedFloor : C(unitInterval,Square) where
  toFun u := (0,u)
  continuous_toFun := continuous_const.prodMk continuous_id

def normalizedOuter : C(unitInterval,Square) where
  toFun t := (t,1)
  continuous_toFun := continuous_id.prodMk continuous_const

def normalizedCentral : C(unitInterval,Square) where
  toFun t := (⟨centralFraction*t.val,by
    constructor
    · exact mul_nonneg centralFraction_between.1.le t.property.1
    · nlinarith [centralFraction_between.2,t.property.2,t.property.1,centralFraction_between.1]⟩,0)
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk; fun_prop
    · exact continuous_const

def outerPerimeterMap (s : Bool) : C(boundary,Square) :=
  fourEdgesMap normalizedFloor normalizedOuter (normalizedCeiling s) normalizedCentral
    (by apply Prod.ext <;> apply Subtype.ext <;> simp [normalizedFloor,normalizedCentral])
    rfl
    (by rw [normalizedCeiling_zero]; apply Prod.ext <;> apply Subtype.ext <;> simp [centralPoint,normalizedCentral])
    (normalizedCeiling_one s)

theorem outerPerimeterMap_mem_boundary (s : Bool) (p : boundary) : outerPerimeterMap s p ∈ boundary := by
  change fourEdges normalizedFloor normalizedOuter (normalizedCeiling s) normalizedCentral p ∈ boundary
  unfold fourEdges
  split_ifs with ht0 ht1 hu0
  · exact Or.inl rfl
  · have hc : normalizedCeiling s p.val.1 ∈ ceilingLShape := (range_normalizedCeiling s) ▸ ⟨p.val.1,rfl⟩
    rcases hc with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Actual continuous four-edge map into the actual normalized boundary.
Bijectivity is the remaining obligation before extending across the disk. -/
def outerBoundaryMap (s : Bool) : C(boundary,boundary) :=
  ⟨fun p => ⟨outerPerimeterMap s p,outerPerimeterMap_mem_boundary s p⟩,
    (outerPerimeterMap s).continuous.subtype_mk _⟩

end Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
