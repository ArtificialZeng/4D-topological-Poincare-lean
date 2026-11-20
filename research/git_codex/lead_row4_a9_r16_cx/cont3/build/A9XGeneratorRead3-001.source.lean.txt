import A9XCoreSupport3

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Set Metric Topology
namespace Poincare4D.A9X
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (longitudinal localCoordinates polarMap gap)
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2

def generatorLocalPhase (t : unitInterval) : loopCircle := ((t.val / 2 : ℝ) : loopCircle)

def generatorLocalCoordinates (negative : Bool) (t : unitInterval) : FourSpace :=
  polarMap (localCoordinates negative (longitudinal negative t,0,0))

theorem generatorLocalCoordinates_mem (negative : Bool) (t : unitInterval) :
    generatorLocalCoordinates negative t ∈ GlobalPlumbingBoundaryLoop.PhysicalBoundary :=
  BoundaryPeriodicLocal.polarMap_mem _
    (BoundaryPeriodicLocal.sigma_mem_of_between negative _ _ _
      (BoundaryPeriodicLocal.longitudinal_mem negative t) (by simpa using BoundaryPeriodicLocal.gap_pos))

def generatorLocalPatch (negative : Bool) (t : unitInterval) : GlobalSelfPlumbing.LocalPatch negative :=
  (KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)).symm
    ⟨generatorLocalCoordinates negative t,(generatorLocalCoordinates_mem negative t).1⟩

theorem generatorLocalPatch_read (negative : Bool) (t : unitInterval) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
      (generatorLocalPatch negative t) = generatorLocalCoordinates negative t :=
  congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative _).apply_symm_apply _)

private theorem generator_periodic_read (negative : Bool) (t : unitInterval) :
    BoundaryPeriodicFamily.coreCircle negative (generatorLocalPhase t) =
      BoundaryPeriodicFamily.localFamily negative (t,BoundaryPeriodicFamily.zeroTransverse) := by
  let q : unitInterval := ⟨t.val / 2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  have hq : (q : ℝ) ≤ 1 / 2 := by
    change t.val / 2 ≤ 1 / 2
    linarith [t.property.2]
  rw [BoundaryPeriodicFamily.coreCircle_apply,show generatorLocalPhase t = ((q.val : ℝ) : loopCircle) from rfl,
    BoundaryPeriodicFamily.periodicFamily_interval]
  unfold ParametricCirclePasting.closedPath
  rw [Path.trans_apply,dite_eq_left hq]
  have h : (⟨2 * q.val,by constructor <;> dsimp [q] <;>
      linarith [t.property.1,t.property.2]⟩ : unitInterval) = t := by
    apply Subtype.ext
    change 2 * (t.val / 2) = t.val
    ring
  change BoundaryPeriodicFamily.localFamily negative (⟨2 * q.val,_⟩,_) = _
  rw [h]

/-- Read the literal center of the attached generator at each local-arc
parameter in the closed plumbing cross. -/
theorem explicitAttach_localGenerator {n : ℕ} (sign : Fin n → Bool)
    (count : Fin n → ℕ) (k : Fin n) (t : unitInterval) :
    CoreFramedTubeBridge.explicitAttachMap sign count k
      ((FiniteOuterCoordinates.circleCoordinate (count k)).symm (generatorLocalPhase t),
        GlobalPlumbingCore.normalZero) =
      FiniteKinkPlumbing.localInclusion sign k (generatorLocalPatch (sign k) t) := by
  change ExplicitFiniteGeneratorTubes.tube sign k
    (FiniteOuterCoordinates.torusCoordinates (count k)
      (ExplicitFiniteGeneratorTubes.radius sign k)
      (ExplicitFiniteGeneratorTubes.radius_pos sign k)
      ((FiniteOuterCoordinates.circleCoordinate (count k)).symm (generatorLocalPhase t),
        GlobalPlumbingCore.normalZero)) = _
  rw [FiniteOuterCoordinates.torusCoordinates_core,Homeomorph.apply_symm_apply]
  rw [← CassonDesignRealization.ArbitraryFinite.block_tube]
  change CassonDesignRealization.ArbitraryFinite.block sign k
    (ExplicitProtectedTube.tube (sign k) (generatorLocalPhase t,ExplicitProtectedTube.center (sign k)) :
      GlobalSelfPlumbing.Space (sign k)) = _
  rw [ExplicitProtectedTube.tube_center,generator_periodic_read]
  rfl

theorem connecting_localGenerator (Q : LevelTree) (a : PortIndex Q 1) (t u : unitInterval) :
    connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a
      ((FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase t),u) =
      FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
        (GlobalPlumbingRetraction.localHomotopy (Q.sign 1 a.1 a.2)
          (unitInterval.symm u,generatorLocalPatch (Q.sign 1 a.1 a.2) t)) := by
  let z := (FiniteOuterCoordinates.circleCoordinate (childCount Q 1 a)).symm (generatorLocalPhase t)
  have htrack : connecting (carriedSpines Q 2) (1 : Fin 2) a (z,u) =
      FiniteKinkRetraction.homotopyFun (Q.sign 1 a.1)
        (unitInterval.symm u,generatorCircle Q 1 a z) :=
    connecting_track Q 2 (1 : Fin 2) a z u
  rw [← r2_spines_eq,htrack]
  have hgen : generatorCircle Q 1 a z =
      FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2
        (generatorLocalPatch (Q.sign 1 a.1 a.2) t) :=
    explicitAttach_localGenerator (Q.sign 1 a.1) (fun k => childCount Q 1 ⟨a.1,k⟩) a.2 t
  rw [hgen]
  exact FiniteKinkRetraction.homotopyFun_local _ _ _ _

end Poincare4D.A9X
