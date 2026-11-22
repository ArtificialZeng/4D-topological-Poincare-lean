import A9XNegativePin4
import A9XNegativeTorusPreserved4
import R3CInwardWitness

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3

theorem negativeInwardTorus_literal_incidence {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) :
    ∃ z : Plane,
      A9A.inwardTorus Q Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds a
          (Circle.exp (3*Real.pi/2),Circle.exp (3*Real.pi/2)) =
        actualExtendedCore Q a z := by
  let e : S1 := Circle.exp (3*Real.pi/2)
  let x : strictStrip := ⟨((3 / 4 : ℝ) • (e : ℂ),(e : ℂ)),by
    change ‖(3 / 4 : ℝ) • (e : ℂ)‖ < 1 ∧ ‖(e : ℂ)‖ < 4 / 3 ∧
      (3 / 4 : ℝ) • (e : ℂ) ≠ 0 ∧ (e : ℂ) ≠ 0
    rw [norm_smul,Circle.norm_coe]
    exact ⟨by norm_num,by norm_num,smul_ne_zero (by norm_num) (Circle.coe_ne_zero e),
      Circle.coe_ne_zero e⟩⟩
  let l := 3*Real.pi/2+3/40
  have hs : 3*Real.pi/2 ≤ l := by dsimp [l]; linarith
  have hl : l ∈ Icc (leftParameter true) (rightParameter true) := by
    change Real.pi/2-gap ≤ l ∧ l ≤ 3*Real.pi/2+gap
    constructor <;> dsimp [l] <;> norm_num [gap,normalRadius,portRadius] <;> linarith [Real.pi_pos]
  let t := generatorTimeAt true l hl
  let u : unitInterval := ⟨3/4,by norm_num,by norm_num⟩
  have hx : stripScaling x.val = generatorLocalFlowCoords (Q.sign 1 a.1 a.2) t u := by
    rw [hb]
    change stripScaling x.val = generatorLocalFlowCoords true (generatorTimeAt true l hl) u
    rw [negativeRight_flow l hs hl]
    apply Prod.ext
    · change normalRadius • ((3/4 : ℝ) • (e : ℂ)) = ((3/4 : ℝ)*normalRadius) • (e : ℂ)
      rw [smul_smul,mul_comm normalRadius]
    · change ThreeStageMeridian.faceRadius • (e : ℂ) =
        ((3/4 : ℝ) * normalRadius + (2 - 3/4)*(l-3*Real.pi/2)) • (e : ℂ)
      congr 1
      norm_num [l,ThreeStageMeridian.faceRadius,gap,normalRadius,portRadius]
  let q := (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase t)
  obtain ⟨z,hz⟩ := actualExtendedCore_contains_cylinder Q a q u (by change (0:ℝ)<3/4; norm_num)
  refine ⟨z,Subtype.ext ?_⟩
  change strictStageRead a x = _
  rw [hz]
  exact (generator_stage_native a t u x hx).symm

theorem negativePinnedInwardTorus_incidence :
    ∃ z : Plane,
      A9A.inwardTorus negativeUnaryTower Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds
        negativeUnaryPort (Circle.exp (3*Real.pi/2),Circle.exp (3*Real.pi/2)) =
      negativePinnedCoreR32 negativeUnaryPort z := by
  obtain ⟨z,hz⟩ := negativeInwardTorus_literal_incidence negativeUnaryPort rfl
  exact ⟨z,((negativeCoreTrack_torus_incidence_iff negativeUnaryPort rfl
    Row34R3.witnessedRadius Row34R3.witnessedRadius_bounds 1 z _).mpr hz.symm).symm⟩

end Poincare4D.A9X
