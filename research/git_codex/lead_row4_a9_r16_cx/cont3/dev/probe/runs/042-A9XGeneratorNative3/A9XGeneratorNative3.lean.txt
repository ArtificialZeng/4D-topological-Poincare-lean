import A9XGeneratorArms3
import A9XNativeStage
import A9XActualCore3

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3

def unscaleGenerator (v : FourSpace) : FourSpace :=
  ((8 : ℝ) • v.1,(16 / 3 : ℝ) • v.2)

theorem unscaleGenerator_strict (v : FourSpace) (h₁ : ‖v.1‖ < normalRadius)
    (h₂ : ‖v.2‖ < portRadius) (hn₁ : v.1 ≠ 0) (hn₂ : v.2 ≠ 0) :
    unscaleGenerator v ∈ strictStrip := by
  change ‖(8 : ℝ) • v.1‖ < 1 ∧ ‖(16 / 3 : ℝ) • v.2‖ < 4 / 3 ∧
    (8 : ℝ) • v.1 ≠ 0 ∧ (16 / 3 : ℝ) • v.2 ≠ 0
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 16 / 3)]
  norm_num [normalRadius,portRadius] at h₁ h₂
  exact ⟨by linarith,by linarith,smul_ne_zero (by norm_num) hn₁,smul_ne_zero (by norm_num) hn₂⟩

theorem stripScaling_unscaleGenerator (v : FourSpace) : stripScaling (unscaleGenerator v) = v := by
  apply Prod.ext
  · change normalRadius • ((8 : ℝ) • v.1) = v.1
    rw [smul_smul,show normalRadius * 8 = 1 by norm_num [normalRadius],one_smul]
  · change ThreeStageMeridian.faceRadius • ((16 / 3 : ℝ) • v.2) = v.2
    rw [smul_smul,show ThreeStageMeridian.faceRadius * (16 / 3) = 1 by
      norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius],one_smul]

private theorem strict_scaledCross (x : strictStrip) :
    stripScaling x.val ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  apply Or.inr
  change ‖normalRadius • x.val.1‖ ≤ normalRadius ∧
    ‖ThreeStageMeridian.faceRadius • x.val.2‖ ≤ portRadius
  have h₁ := x.property.1
  have h₂ := x.property.2.1
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num [normalRadius]),
    Real.norm_of_nonneg (by norm_num
      [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius])]
  norm_num [normalRadius,portRadius,ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap]
    at *
  constructor <;> linarith

theorem generator_stage_native {Q : LevelTree} (a : PortIndex Q 1) (t u : unitInterval)
    (x : strictStrip)
    (hx : stripScaling x.val = generatorLocalFlowCoords (Q.sign 1 a.1 a.2) t u) :
    extendedCoreCylinderStage Q a
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase t),u) =
      strictStageRead a x := by
  let b := Q.sign 1 a.1 a.2
  let P := BlockSpineConstruction.localCoordinates b
  let v := GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm u,generatorLocalPatch b t)
  have hev : v = P.symm ⟨stripScaling x.val,strict_scaledCross x⟩ := by
    apply P.injective
    rw [P.apply_symm_apply]
    apply Subtype.ext
    exact (generatorLocalFlowCoords_read b t u).trans hx.symm
  change blockIn Q 2 1 one_le_two a.1 (connecting (SpinesR3Assembly.finiteSpines Q 2)
      (1 : Fin 2) a ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm
        (generatorLocalPhase t),u)) = _
  rw [connecting_localGenerator]
  change blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion _ a.2 v) =
    blockIn Q 2 1 one_le_two a.1
      (FiniteKinkPlumbing.localInclusion _ a.2 (P.symm ⟨stripScaling x.val,strict_scaledCross x⟩))
  rw [hev]

end Poincare4D.A9X
