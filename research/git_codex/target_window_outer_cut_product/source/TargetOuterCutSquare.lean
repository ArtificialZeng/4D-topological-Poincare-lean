import TargetOuterCutGraphBoundary
import UnitSquareFourEdges

/-! Explicit normalized rectangle coordinates for the original outer cut. -/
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
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.UnitSquareBoundaryExtension

def heightUnitHomeomorph : unitInterval ≃ₜ Icc (0:ℝ) 8 where
  toFun t := ⟨8*t.val,by constructor <;> nlinarith [t.property.1,t.property.2]⟩
  invFun y := ⟨y.val/8,by constructor <;> nlinarith [y.property.1,y.property.2]⟩
  left_inv t := by apply Subtype.ext; dsimp; ring
  right_inv y := by apply Subtype.ext; dsimp; ring
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

def windowUnitHomeomorph : unitInterval ≃ₜ windowInterval where
  toFun t := ⟨thF'+t.val/2,by
    constructor
    · linarith [t.property.1]
    · unfold thF'; linarith [t.property.2]⟩
  invFun θ := ⟨2*(θ.val-thF'),by
    constructor
    · linarith [θ.property.1]
    · have h := θ.property.2
      unfold thF'
      linarith⟩
  left_inv t := by apply Subtype.ext; dsimp; ring
  right_inv θ := by apply Subtype.ext; dsimp; ring
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

def outerCutSquare (s : Bool) : Square ≃ₜ realOuterCut s :=
  (windowUnitHomeomorph.prodCongr (Homeomorph.refl unitInterval)).trans (realOuterCutRectangle s)

def leftSourceParameter (s : Bool) : unitInterval ≃ₜ leftLiftEdge :=
  heightUnitHomeomorph.trans (leftFloorHeightHomeomorph s).symm

theorem outerCutSquare_val (s : Bool) (p : Square) :
    (outerCutSquare s p).val.val =
      (thF'+p.1.val/2,(graphHeight (thF'+p.1.val/2) p.2.val : ℂ)*I) := rfl

theorem leftSourceParameter_height (s : Bool) (u : unitInterval) :
    (leftFloorHeight s (leftSourceParameter s u)).val=8*u.val := by
  change ((leftFloorHeightHomeomorph s) ((leftFloorHeightHomeomorph s).symm (heightUnitHomeomorph u))).val=_
  rw [Homeomorph.apply_symm_apply]
  rfl

def centralFraction : ℝ := 2*(axisBOuter-thF')

theorem centralFraction_between : 0 < centralFraction ∧ centralFraction < 1 := by
  have ho := axis_endpoint_order
  unfold centralFraction
  constructor
  · linarith [ho.1]
  · unfold axisBOuter thF' θB grooveRadius
    linarith

def ceilingLShape : Set Square := {p | p.1.val=1 ∨ p.2.val=0 ∧ centralFraction ≤ p.1.val}

theorem outerCutSquare_ceiling_iff (s : Bool) (p : Square) :
    outerCutSquare s p ∈ outerCeilingBoundary s ↔ p ∈ ceilingLShape := by
  let θ := thF'+p.1.val/2
  let y := graphHeight θ p.2.val
  have hy : 0 ≤ y := (outerCutClearance_nonneg θ).trans (graphHeight_mem θ p.2).1
  have hb : 1+grooveRadius ≤ archBRadius (θ,(y:ℂ)*I) := (outerCutSquare s p).property.2
  have hbR := outer_bRim_iff θ y hy hb
  have hθ : θ=2*Real.pi+1/4 ↔ p.1.val=1 := by
    dsimp [θ]
    unfold thF'
    constructor <;> intro h <;> linarith
  have hy0 : y=outerCutClearance θ ↔ p.2.val=0 := by
    have hd := outerCutClearance_lt_eight θ
    dsimp [y,graphHeight]
    constructor
    · intro h; nlinarith [p.2.property.1]
    · intro h; rw [h]; ring
  have hθa : axisBOuter ≤ θ ↔ centralFraction ≤ p.1.val := by
    dsimp [θ,centralFraction]
    constructor <;> intro h <;> linarith
  change (θ=2*Real.pi+1/4 ∨ bRim (θ,(y:ℂ)*I)) ↔ _
  rw [hθ,hbR,hy0,hθa]
  rfl

/-- The original ceiling arc, in actual rectangle coordinates, with unchanged source parameter. -/
def normalizedCeiling (s : Bool) : C(unitInterval,Square) :=
  ⟨fun u => (outerCutSquare s).symm (leftCeilingArc s (leftSourceParameter s u)),
    (outerCutSquare s).symm.continuous.comp ((leftCeilingArc s).continuous.comp
      (leftSourceParameter s).continuous)⟩

theorem normalizedCeiling_injective (s : Bool) : Function.Injective (normalizedCeiling s) := by
  intro u v h
  exact (leftSourceParameter s).injective (leftCeilingArc_injective s ((outerCutSquare s).symm.injective h))

theorem range_normalizedCeiling (s : Bool) : Set.range (normalizedCeiling s) = ceilingLShape := by
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    apply (outerCutSquare_ceiling_iff s _).mp
    change outerCutSquare s ((outerCutSquare s).symm (leftCeilingArc s (leftSourceParameter s u))) ∈ outerCeilingBoundary s
    rw [Homeomorph.apply_symm_apply]
    exact leftCeilingArc_mem_boundary s _
  · intro hp
    have hz := (outerCutSquare_ceiling_iff s p).mpr hp
    obtain ⟨w,hw⟩ := (range_leftCeilingArc s).symm ▸ hz
    refine ⟨(leftSourceParameter s).symm w,?_⟩
    change (outerCutSquare s).symm (leftCeilingArc s (leftSourceParameter s ((leftSourceParameter s).symm w)))=p
    rw [Homeomorph.apply_symm_apply,hw,Homeomorph.symm_apply_apply]

end Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
