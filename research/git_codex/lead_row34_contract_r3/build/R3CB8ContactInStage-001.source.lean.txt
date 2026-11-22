import R3CB8RadialContact
import R3CB8ShadowRays
import Poincare4D.FiniteTubeCoreCoordinates

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open PlacementContractR3 Thm51Rows34
open Thm51Rows34.R2 (AnnulusCircle)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (normalRadius portRadius)
open Row34R3 (radialTorusTrack)

/-- An actual terminal cylinder meets the literal pushed torus in the local
plumbing face for either sign and every inward radial time. -/
theorem shadowRay_meets_pushedTorus (Q : LevelTree) (a : PortIndex Q 3)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) (τ : unitInterval) (hτ : 0 < τ.val) :
    ∃ (z : AnnulusCircle Q a) (u : unitInterval) (p : S1 × S1),
      (u : ℝ) = 1-ε*τ.val ∧ (0 : ℝ) < u.val ∧ u.val < 1 ∧
      shadowRay Q a (z,u) = radialTorusTrack Q 3 3 le_rfl a he he' (τ,p) := by
  let s := Q.sign 3 a.1
  let n := childCount Q 3 a
  let b := s a.2
  have hτe : 0 < ε*τ.val := mul_pos he hτ
  have hτle : ε*τ.val ≤ ε := mul_le_of_le_one_right he.le τ.property.2
  let u : unitInterval := ⟨1-ε*τ.val,by constructor <;> linarith⟩
  have hu : 0 < u.val := by dsimp [u]; linarith
  have hlt : u.val < 1 := by dsimp [u]; linarith
  let x := inwardContactOffset u.val
  have hx : x ∈ Ioo 0 BoundaryPeriodicLocal.gap := inwardContactOffset_bounds hu u.property.2
  have hc : x ∈ Icc 0 BoundaryPeriodicLocal.gap := Ioo_subset_Icc_self hx
  let t := rightArmTime b x hc
  let ph : loopCircle := (((t : ℝ)/2 : ℝ) : loopCircle)
  let z := (FiniteOuterCoordinates.circleCoordinate n).symm ph
  let p : S1 := Circle.exp (rightArmAngle b)
  let l := TwoKinkGeneratorTubes.oldLocalCore b t
  have hgen : generatorCircle Q 3 a z = FiniteKinkPlumbing.localInclusion s a.2 l := by
    change ExplicitFiniteGeneratorTubes.tube s a.2 (FiniteOuterCoordinates.torusCoordinates n
      (ExplicitFiniteGeneratorTubes.radius s a.2) (ExplicitFiniteGeneratorTubes.radius_pos s a.2)
      (z,GlobalPlumbingCore.normalZero)) = _
    rw [FiniteOuterCoordinates.torusCoordinates_core]
    change ExplicitFiniteGeneratorTubes.coreCircle s a.2 (FiniteOuterCoordinates.circleCoordinate n z) = _
    rw [ExplicitFiniteGeneratorTubes.coreCircle_eq_original]
    rw [show FiniteOuterCoordinates.circleCoordinate n z = ph from
      (FiniteOuterCoordinates.circleCoordinate n).apply_symm_apply _, FiniteKinkGeneratorTubes.coreCircle_first_half]
  have tl : KinkyPlumbing.closedRealization b (by norm_num : normalRadius ≤ portRadius) l =
      topGeneratorCoordinates b t :=
    congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph b _).apply_symm_apply _)
  have hrad : u.val*normalRadius+(2-u.val)*x = ThreeStageMeridian.faceRadius :=
    (radialContact_iff u.property.2).2 rfl
  have hxy : KinkyPlumbing.closedRealization b (by norm_num : normalRadius ≤ portRadius)
      (GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm u,l)) =
      ((normalRadius*(1-ε*τ.val)) • (p : ℂ),ThreeStageMeridian.faceRadius • (p : ℂ)) := by
    have H := BlockSpineConstruction.localCoordinates_homotopy b l u
    change KinkyPlumbing.closedRealization b (by norm_num : normalRadius ≤ portRadius)
        (GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm u,l)) =
      BlockSpineConstruction.localCylinder u
      (KinkyPlumbing.closedRealization b (by norm_num : normalRadius ≤ portRadius) l) at H
    rw [H,tl]
    refine (rightArmFlow b x hc u).trans ?_
    rw [hrad]
    have hfirst : u.val*normalRadius = normalRadius*(1-ε*τ.val) := by
      change (1-ε*τ.val)*normalRadius = normalRadius*(1-ε*τ.val)
      ring
    rw [hfirst]
  let e := KinkyPlumbing.closedPlumbingHomeomorph b (by norm_num : normalRadius ≤ portRadius)
  let M : KinkyPlumbing.closedCrossSet normalRadius portRadius := by
    refine ⟨((normalRadius*(1-ε*τ.val)) • (p : ℂ),
      ThreeStageMeridian.faceRadius • (p : ℂ)),Or.inr ⟨?_,?_⟩⟩
    · change ‖(normalRadius*(1-ε*τ.val)) • (p : ℂ)‖ ≤ _
      have hN : 0 < normalRadius := by norm_num [normalRadius]
      have hr : 0 ≤ normalRadius*(1-ε*τ.val) := mul_nonneg hN.le (by linarith)
      rw [norm_smul,Real.norm_of_nonneg hr,mem_sphere_zero_iff_norm.mp p.property,mul_one]
      nlinarith [mul_nonneg hN.le hτe.le]
    · change ‖ThreeStageMeridian.faceRadius • (p : ℂ)‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg (by norm_num [ThreeStageMeridian.faceRadius,
        BoundaryPeriodicLocal.gap,normalRadius,portRadius]),mem_sphere_zero_iff_norm.mp p.property,mul_one]
      norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius]
  have localEq : GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm u,l) = e.symm M := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext hxy
  refine ⟨z,u,(p,p),rfl,hu,hlt,?_⟩
  rw [shadowRay_read,hgen,FiniteKinkRetraction.homotopyFun_local]
  change blockIn Q 3 3 le_rfl a.1
    (FiniteKinkPlumbing.localInclusion s a.2 (GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm u,l))) =
    blockIn Q 3 3 le_rfl a.1 (FiniteKinkPlumbing.localInclusion s a.2 (e.symm M))
  rw [localEq]

end Poincare4D.Row34R31
