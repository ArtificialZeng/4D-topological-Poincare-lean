import A9XOutsideGenerator4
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

def rightPortLocalRaw {Q : LevelTree} (a : PortIndex Q 1) (l : ℝ) (u : unitInterval) : FourSpace :=
  (FiniteKinkPorts.center (rightPort a) +
      (u.val * normalRadius + (2-u.val)*l) • Complex.I,
   (u.val * normalRadius) • Complex.I)

abbrev localCylinderPortParam {Q : LevelTree} (a : PortIndex Q 1) (t u : unitInterval) :
    coreCylinderDomain Q a :=
  ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase t),u)

theorem positiveRightPort_chart_read {Q : LevelTree} (a : PortIndex Q 1)
    (hs : Q.sign 1 a.1 a.2 = false) (l : ℝ) (hl : 0 ≤ l)
    (hm : l ∈ Icc (leftParameter false) (rightParameter false)) (u : unitInterval)
    (hsr : rightPortLocalRaw a l u ∈ ThreeStageSmoothAtlas.blockSrc (some (rightPort a))) :
    extendedCoreCylinderStage Q a (localCylinderPortParam a (generatorTimeAt false l hm) u) =
      blockIn Q 2 1 one_le_two a.1
        (ThreeStageSmoothAtlas.blockMap (Q.sign 1 a.1) (some (rightPort a))
          ⟨rightPortLocalRaw a l u,hsr⟩).val := by
  let t := generatorTimeAt false l hm
  let b := Q.sign 1 a.1 a.2
  let p := GlobalPlumbingRetraction.localHomotopy b (unitInterval.symm u,generatorLocalPatch b t)
  have hp := generatorLocalFlowCoords_read b t u
  have hf : generatorLocalFlowCoords b t u =
      (((u : ℝ)*normalRadius) • Complex.I,
        ((u : ℝ)*normalRadius + (2-(u : ℝ))*l) • Complex.I) := by
    have hb : b = false := hs
    rw [hb]
    change generatorLocalFlowCoords false (generatorTimeAt false l hm) u = _
    rw [positiveSecondArm_flow _ hl hm,circleExp_halfPi]
  have he : ThreeStageSmoothAtlas.diskPoint (Q.sign 1 a.1) (rightPort a) p =
      rightPortLocalRaw a l u := by
    change ThreeStageSmoothAtlas.portMap (Q.sign 1 a.1) (rightPort a)
      (KinkyPlumbing.closedRealization b (by norm_num : normalRadius ≤ portRadius) p) +
        (FiniteKinkPorts.center (rightPort a),0) = _
    rw [hp,hf]
    simp only [rightPort,ThreeStageSmoothAtlas.portMap,ite_true,hs]
    change ((u.val * normalRadius + (2-u.val)*l) • Complex.I + FiniteKinkPorts.center (rightPort a),
      (u.val * normalRadius) • Complex.I + 0) = rightPortLocalRaw a l u
    unfold rightPortLocalRaw
    exact Prod.ext (add_comm _ _) (add_zero _)
  change blockIn Q 2 1 one_le_two a.1
      (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a (localCylinderPortParam a t u)) = _
  rw [connecting_localGenerator]
  change blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion _ _ p) =
    blockIn Q 2 1 one_le_two a.1 (ThreeStageSmoothAtlas.diskChart _ (rightPort a) ⟨_,hsr⟩)
  exact congrArg _ ((ThreeStageSmoothAtlas.diskChart_diskPoint _ (rightPort a) p (he.symm ▸ hsr)).symm.trans
    (congrArg _ (Subtype.ext he)))

def generatorOutsideRunPoint {Q : LevelTree} (a : PortIndex Q 1) (t u : unitInterval) :
    FiniteKinkPorts.Outside (Q.kinkCount 1 a.1) :=
  BlockSpineConstruction.outsideRun u (CassonDesignRealization.ArbitraryFinite.blockOutside a.2
    (BoundaryPeriodicFamily.outsidePoint (Q.sign 1 a.1 a.2) t BoundaryPeriodicFamily.zeroTransverse))

def generatorOutsideRaw {Q : LevelTree} (a : PortIndex Q 1) (t u : unitInterval) : FourSpace :=
  ((generatorOutsideRunPoint a t u).1.val,(generatorOutsideRunPoint a t u).2.val)

theorem generatorOutsideRaw_read {Q : LevelTree} (a : PortIndex Q 1) (t u : unitInterval)
    (ht : ‖BoundaryPeriodicOutside.gamma t.val 0‖ ≤ 3/2) :
    generatorOutsideRaw a t u =
      (FiniteKinkGeneratorTubes.blockCenter a.2 + BoundaryPeriodicOutside.gamma t.val 0,
        (u.val * normalRadius) • Complex.I) := by
  change (FiniteKinkGeneratorTubes.blockCenter a.2 +
    CassonDesignRealization.ArbitraryFinite.smallRadial (BoundaryPeriodicOutside.gamma t.val 0),
    u.val • (normalRadius • (Circle.exp
      (BoundaryPeriodicFamily.normalAngle (Q.sign 1 a.1 a.2) t.val 0 0) : ℂ))) = _
  rw [CassonDesignRealization.ArbitraryFinite.smallRadial_fixed ht]
  have hθ : BoundaryPeriodicFamily.normalAngle (Q.sign 1 a.1 a.2) t.val 0 0 = Real.pi/2 := by
    unfold BoundaryPeriodicFamily.normalAngle
    ring
  rw [hθ,circleExp_halfPi,smul_smul]

theorem generatorOutside_chart_read {Q : LevelTree} (a : PortIndex Q 1) (t u : unitInterval)
    (ht : t.val < 1)
    (hsr : generatorOutsideRaw a t u ∈ ThreeStageSmoothAtlas.blockSrc (some (rightPort a)))
    (hd : portRadius ≤ dist (generatorOutsideRaw a t u).1 (FiniteKinkPorts.center (rightPort a))) :
    extendedCoreCylinderStage Q a
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorOutsidePhase t),u) =
    blockIn Q 2 1 one_le_two a.1 (ThreeStageSmoothAtlas.blockMap (Q.sign 1 a.1) (some (rightPort a))
      ⟨generatorOutsideRaw a t u,hsr⟩).val := by
  change blockIn Q 2 1 one_le_two a.1 (connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorOutsidePhase t),u)) = _
  rw [connecting_outsideGenerator Q a t u ht,CassonDesignRealization.ArbitraryFinite.block_outside,
    BlockSpineConstruction.homotopy_outsideRun]
  change blockIn Q 2 1 one_le_two a.1
    (FiniteKinkPlumbing.outsideInclusion _ (generatorOutsideRunPoint a t u)) =
    blockIn Q 2 1 one_le_two a.1 (ThreeStageSmoothAtlas.diskChart _ (rightPort a) ⟨_,hsr⟩)
  rw [ThreeStageSmoothAtlas.diskChart_out _ _ _ hd]
  apply congrArg (blockIn Q 2 1 one_le_two a.1)
  apply congrArg (FiniteKinkPlumbing.outsideInclusion (Q.sign 1 a.1))
  apply Prod.ext <;> apply Subtype.ext <;> rfl

theorem outsideRightSeam_polynomial (d : ℝ) :
    (BoundaryPeriodicOutside.gamma (1-d) 0).re = -1 + 6*d^2 - 4*d^3 ∧
    (BoundaryPeriodicOutside.gamma (1-d) 0).im = portRadius + 3*portRadius*d*(1-d) := by
  constructor
  · rw [BoundaryPeriodicOutside.gamma_core_re]
    unfold BoundaryPeriodicOutside.smoothstep
    ring
  · rw [BoundaryPeriodicOutside.gamma_core_im]
    ring

end Poincare4D.A9X
