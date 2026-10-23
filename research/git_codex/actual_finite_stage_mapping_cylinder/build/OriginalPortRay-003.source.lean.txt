import PortRaySquareHomeomorph
import BlockPortCollapseTarget

/-! The square change is now applied to the ORIGINAL block ray and ORIGINAL
wide attaching chart. All normal parameters and both time endpoints remain
literal; this is a local supplier for the all-height Stage MC, not its proof. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPortRay
open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology
open GlobalSelfPlumbing FiniteKinkGeneratorTubes
open ActualReembeddingContract ActualKinkyBlockMappingCylinder
open ActualStageSpineRelativeCollapse ActualAttachingCoreNDR
open ActualPortRaySquare (Square)
variable {n : ℕ}

abbrev NormalDirection := sphere (0 : Plane) 1
abbrev Coordinates := loopCircle × (NormalDirection × Square)

theorem norm_direction (q : NormalDirection) : ‖(q : Plane)‖ = 1 := by
  simpa only [mem_sphere,dist_zero_right] using q.property

def normalPoint (W R : ℝ) (hR : 0<R) (hRW : R<W)
    (q : NormalDirection) (x : unitInterval) : ball (0 : Plane) W :=
  ⟨(R*(x:ℝ)) • (q:Plane), by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hR.le x.property.1),norm_direction,mul_one]
    exact (mul_le_of_le_one_right hR.le x.property.2).trans_lt hRW⟩

theorem continuous_normalPoint (W R : ℝ) (hR : 0<R) (hRW : R<W) :
    Continuous (fun p : NormalDirection × unitInterval => normalPoint W R hR hRW p.1 p.2) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).smul
    (continuous_subtype_val.comp continuous_fst)

variable (sign : Fin n → Bool) (k : Fin n) (W R : ℝ)
variable (hscope : univ ×ˢ closedBall (0 : Plane) W ⊆ originalOpenCoordinates sign k)
variable (hR : 0<R) (hRW : R<W)

def coordinateRay : C(Coordinates,Block sign) where
  toFun p := blockRay sign
    (widePositiveChart sign k W hscope (p.1,normalPoint W R hR hRW p.2.1 p.2.2.1),p.2.2.2)
  continuous_toFun := by
    apply (blockRay sign).continuous.comp
    apply Continuous.prodMk
    · apply (widePositiveChart sign k W hscope).continuous.comp
      apply continuous_fst.prodMk
      exact (continuous_normalPoint W R hR hRW).comp
        ((continuous_fst.comp continuous_snd).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_snd)))
    · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

def expandedRay (a : ℝ) (ha : 0<a) (ha1 : a<1) : C(Coordinates,Block sign) where
  toFun p := coordinateRay sign k W R hscope hR hRW
    (p.1,(p.2.1,ActualPortRaySquare.toSquare a ha ha1 p.2.2))
  continuous_toFun := (coordinateRay sign k W R hscope hR hRW).continuous.comp
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((ActualPortRaySquare.continuous_toSquare a ha ha1).comp
        (continuous_snd.comp continuous_snd))))

theorem coordinateRay_zero (z : loopCircle) (q : NormalDirection) (x : unitInterval) :
    coordinateRay sign k W R hscope hR hRW (z,(q,(x,0))) ∈
      range (FiniteKinkCore.coreDisk sign) := by
  change blockRay sign (widePositiveChart sign k W hscope
    (z,normalPoint W R hR hRW q x),0) ∈ _
  rw [blockRay_zero]
  exact (blockProjection sign (widePositiveChart sign k W hscope
    (z,normalPoint W R hR hRW q x))).property

theorem coordinateRay_one (z : loopCircle) (q : NormalDirection) (x : unitInterval) :
    coordinateRay sign k W R hscope hR hRW (z,(q,(x,1))) =
      (widePositiveChart sign k W hscope (z,normalPoint W R hR hRW q x)).val :=
  blockRay_one _ _

theorem expandedRay_outer (a : ℝ) (ha : 0<a) (ha1 : a<1)
    (z : loopCircle) (q : NormalDirection) (t : unitInterval) :
    expandedRay sign k W R hscope hR hRW a ha ha1 (z,(q,(1,t))) =
      coordinateRay sign k W R hscope hR hRW (z,(q,(1,t))) := by
  have he : ActualPortRaySquare.toSquare a ha ha1 (1,t) = (1,t) := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (ActualPortRaySquare.outer_edge a (t:ℝ))
    · exact congrArg Prod.snd (ActualPortRaySquare.outer_edge a (t:ℝ))
  dsimp only [expandedRay,ContinuousMap.coe_mk]
  rw [he]

#print axioms expandedRay_outer
end Poincare4D.ActualOriginalPortRay
