import A9XPositiveGerm4
import A9XRightBend4
import A9XGeneratorNative3
import A9XNegativeModel3

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric Topology
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap)

private theorem circleExp_threeHalfPi : (Circle.exp (3*Real.pi/2) : ℂ) = -Complex.I := by
  rw [Circle.coe_exp]
  have he : ((3*Real.pi/2 : ℝ) : ℂ) * Complex.I =
      ((Real.pi/2 : ℝ) : ℂ)*Complex.I + (Real.pi : ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_add,Complex.exp_pi_mul_I,← Circle.coe_exp,circleExp_halfPi,mul_neg,mul_one]

theorem negativeRightPort_chart_read {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = true) (l : ℝ) (hl : 3*Real.pi/2 ≤ l)
    (hm : l ∈ Icc (leftParameter true) (rightParameter true)) (u : unitInterval)
    (hsr : rightPortLocalRaw a (l-3*Real.pi/2) u ∈ ThreeStageSmoothAtlas.blockSrc (some (rightPort a))) :
    extendedCoreCylinderStage Q a (localCylinderPortParam a (generatorTimeAt true l hm) u) =
      blockIn Q 2 1 one_le_two a.1
        (ThreeStageSmoothAtlas.blockMap (Q.sign 1 a.1) (some (rightPort a))
          ⟨rightPortLocalRaw a (l-3*Real.pi/2) u,hsr⟩).val := by
  let t := generatorTimeAt true l hm
  let b := Q.sign 1 a.1 a.2
  let p := GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm u,generatorLocalPatch b t)
  have hp := generatorLocalFlowCoords_read b t u
  have hf : generatorLocalFlowCoords b t u =
      (((u : ℝ)*normalRadius) • (-Complex.I),
        ((u : ℝ)*normalRadius + (2-(u : ℝ))*(l-3*Real.pi/2)) • (-Complex.I)) := by
    have hb : b = true := hs
    rw [hb]
    change generatorLocalFlowCoords true (generatorTimeAt true l hm) u = _
    rw [negativeRight_flow _ hl hm,circleExp_threeHalfPi]
  have he : ThreeStageSmoothAtlas.diskPoint (Q.sign 1 a.1) (rightPort a) p =
      rightPortLocalRaw a (l-3*Real.pi/2) u := by
    change ThreeStageSmoothAtlas.portMap (Q.sign 1 a.1) (rightPort a)
      (KinkyPlumbing.closedRealization b (by norm_num : normalRadius ≤ portRadius) p) +
        (FiniteKinkPorts.center (rightPort a),0) = _
    rw [hp,hf]
    simp only [rightPort,ThreeStageSmoothAtlas.portMap,ite_true,hs,
      KinkyPlumbing.signedSwap_apply,map_smul]
    have hI : KinkyPlumbing.planeTwist true (-Complex.I) = Complex.I := by
      change Complex.conjCLE (-Complex.I) = _
      rw [Complex.conjCLE_apply,map_neg,Complex.conj_I,neg_neg]
    change (KinkyPlumbing.planeTwist true
        ((u.val*normalRadius+(2-u.val)*(l-3*Real.pi/2)) • (-Complex.I)),
      KinkyPlumbing.planeTwist true ((u.val*normalRadius) • (-Complex.I))) +
        (FiniteKinkPorts.center (rightPort a),0) = _
    rw [map_smul,map_smul,hI]
    change ((u.val * normalRadius + (2-u.val)*(l-3*Real.pi/2)) • Complex.I +
      FiniteKinkPorts.center (rightPort a),
      (u.val * normalRadius) • Complex.I + 0) = rightPortLocalRaw a (l-3*Real.pi/2) u
    unfold rightPortLocalRaw
    exact Prod.ext (add_comm _ _) (add_zero _)
  change blockIn Q 2 1 one_le_two a.1
      (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a (localCylinderPortParam a t u)) = _
  rw [connecting_localGenerator]
  change blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion _ _ p) =
    blockIn Q 2 1 one_le_two a.1 (ThreeStageSmoothAtlas.diskChart _ (rightPort a) ⟨_,hsr⟩)
  exact congrArg _ ((ThreeStageSmoothAtlas.diskChart_diskPoint _ (rightPort a) p (he.symm ▸ hsr)).symm.trans
    (congrArg _ (Subtype.ext he)))

end Poincare4D.A9X
