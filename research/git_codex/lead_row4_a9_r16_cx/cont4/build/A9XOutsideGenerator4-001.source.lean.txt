import A9XGeneratorRead3
import A9XCylinderContact3

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Metric Topology

namespace Poincare4D.A9X
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3

def generatorOutsidePhase (t : unitInterval) : loopCircle := ((1 - t.val / 2 : ℝ) : loopCircle)

private theorem generator_periodic_outside (b : Bool) (t : unitInterval) (ht : t.val < 1) :
    BoundaryPeriodicFamily.coreCircle b (generatorOutsidePhase t) =
      BoundaryPeriodicFamily.outsideFamily b (t,BoundaryPeriodicFamily.zeroTransverse) := by
  let q : unitInterval := ⟨1 - t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  have hq : ¬ q.val ≤ 1 / 2 := by
    change ¬ 1 - t.val/2 ≤ 1/2
    linarith
  rw [BoundaryPeriodicFamily.coreCircle_apply,show generatorOutsidePhase t = ((q.val : ℝ) : loopCircle) from rfl,
    BoundaryPeriodicFamily.periodicFamily_interval]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply,dite_eq_right hq]
  let w : unitInterval := ⟨2 * q.val - 1, by constructor <;> dsimp [q] <;> linarith [t.property.1,t.property.2]⟩
  change BoundaryPeriodicCore.returnPath b w = _
  have he : unitInterval.symm w = t := by
    apply Subtype.ext
    change 1 - (2*(1-t.val/2)-1) = t.val
    ring
  change BoundaryPeriodicFamily.outsideFamily b (unitInterval.symm w,BoundaryPeriodicFamily.zeroTransverse) = _
  rw [he]

theorem explicitAttach_outsideGenerator {n : ℕ} (sign : Fin n → Bool)
    (count : Fin n → ℕ) (k : Fin n) (t : unitInterval) (ht : t.val < 1) :
    CoreFramedTubeBridge.explicitAttachMap sign count k
      ((FiniteOuterCoordinates.circleCoordinate (count k)).symm (generatorOutsidePhase t),
        GlobalPlumbingCore.normalZero) =
      CassonDesignRealization.ArbitraryFinite.block sign k
        (GlobalSelfPlumbing.outsideInclusion (sign k)
          (BoundaryPeriodicFamily.outsidePoint (sign k) t BoundaryPeriodicFamily.zeroTransverse)) := by
  change ExplicitFiniteGeneratorTubes.tube sign k
    (FiniteOuterCoordinates.torusCoordinates (count k)
      (ExplicitFiniteGeneratorTubes.radius sign k) (ExplicitFiniteGeneratorTubes.radius_pos sign k)
      ((FiniteOuterCoordinates.circleCoordinate (count k)).symm (generatorOutsidePhase t),
        GlobalPlumbingCore.normalZero)) = _
  rw [FiniteOuterCoordinates.torusCoordinates_core,Homeomorph.apply_symm_apply]
  rw [← CassonDesignRealization.ArbitraryFinite.block_tube]
  change CassonDesignRealization.ArbitraryFinite.block sign k
    (ExplicitProtectedTube.tube (sign k) (generatorOutsidePhase t,ExplicitProtectedTube.center (sign k)) :
      GlobalSelfPlumbing.Space (sign k)) = _
  rw [ExplicitProtectedTube.tube_center,generator_periodic_outside _ _ ht]
  rfl

theorem connecting_outsideGenerator (Q : LevelTree) (a : PortIndex Q 1)
    (t u : unitInterval) (ht : t.val < 1) :
    connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorOutsidePhase t),u) =
    FiniteKinkRetraction.homotopyFun (Q.sign 1 a.1) (unitInterval.symm u,
      CassonDesignRealization.ArbitraryFinite.block (Q.sign 1 a.1) a.2
        (GlobalSelfPlumbing.outsideInclusion (Q.sign 1 a.1 a.2)
          (BoundaryPeriodicFamily.outsidePoint (Q.sign 1 a.1 a.2) t BoundaryPeriodicFamily.zeroTransverse))) := by
  let z := (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorOutsidePhase t)
  have htrack : connecting (carriedSpines Q 2) (1 : Fin 2) a (z,u) =
      FiniteKinkRetraction.homotopyFun (Q.sign 1 a.1)
        (unitInterval.symm u,generatorCircle Q 1 a z) :=
    connecting_track Q 2 (1 : Fin 2) a z u
  rw [← r2_spines_eq,htrack]
  have hgen := explicitAttach_outsideGenerator (Q.sign 1 a.1)
    (fun k => childCount Q 1 ⟨a.1,k⟩) a.2 t ht
  change generatorCircle Q 1 a z = _ at hgen
  rw [hgen]

end Poincare4D.A9X
