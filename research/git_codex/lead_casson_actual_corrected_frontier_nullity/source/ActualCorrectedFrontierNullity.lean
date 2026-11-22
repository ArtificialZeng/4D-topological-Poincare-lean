import CorrectedStageR3
import Poincare4D.FiniteKinkChildrenNullhomotopy
import Poincare4D.LoopMapTriviality

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualCorrectedFrontier
open Set Metric Topology ContinuousMap AdjunctionGroupGeneration
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open PlacementContractR3 (Stage stageMap blockIn)
open CassonDesignRealization.ArbitraryTree (nodeBlock node_trace nodeEmbedding block_outer)
open CoreFramedTubeBridge (explicitAttachMap)
open FiniteKinkFundamentalGroup (pinchedCircle actual_circle_factorization)

variable (T : LevelTree) (d : ℕ)

/-- The native child core, embedded in the literal next corrected stage. -/
def childDisk (w : Vertex T (d+1)) : C(ClosedCell 2,Stage T (d+1)) :=
  (blockIn T (d+1) (d+1) le_rfl w).comp (FiniteOuterCoordinates.coreDisk (T.sign (d+1) w))

private theorem explicitAttach_center {n q : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius q)) :
    explicitAttachMap sign (fun _ => q) k (z,GlobalPlumbingCore.normalZero) =
      FiniteKinkGeneratorTubes.coreCircle sign k (FiniteOuterCoordinates.circleCoordinate q z) := by
  rw [← ExplicitFiniteGeneratorTubes.coreCircle_eq_original]
  change ExplicitFiniteGeneratorTubes.tube sign k
    (FiniteOuterCoordinates.torusCoordinates q (ExplicitFiniteGeneratorTubes.radius sign k)
      (ExplicitFiniteGeneratorTubes.radius_pos sign k) (z,GlobalPlumbingCore.normalZero)) = _
  rw [FiniteOuterCoordinates.torusCoordinates_core]
  rfl

theorem childDisk_boundary (w : Vertex T (d+1)) (s : CellBoundary 2) :
    childDisk T d w (cellBoundaryInclusion 2 s) =
      stageMap T (Nat.le_succ d) (blockIn T d d le_rfl (T.children d w).1
        (FiniteKinkGeneratorTubes.coreCircle (T.sign d (T.children d w).1) (T.children d w).2
          (BoundaryTubeMarking.boundaryCircleHomeomorph s))) := by
  let q := T.kinkCount (d+1) w
  let z := FiniteOuterCoordinates.boundaryParameter q s
  let a : FiniteKinkPorts.OuterTorus q := (z,GlobalPlumbingCore.normalZero)
  apply Subtype.ext
  change nodeBlock T (d+1) w (FiniteOuterCoordinates.coreDisk (T.sign (d+1) w)
    (cellBoundaryInclusion 2 s)) = nodeBlock T d (T.children d w).1 _
  rw [FiniteOuterCoordinates.coreDisk_boundary]
  change nodeBlock T (d+1) w (FiniteKinkPlumbing.outerMark (T.sign (d+1) w) a) = _
  rw [← FiniteCorrectedOuterMark.correctedMark_center (T.sign (d+1) w) z]
  change nodeEmbedding T (d+1) w
    (CassonDesignRealization.ArbitraryTree.block (T.sign (d+1) w)
      (FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a)) = _
  rw [block_outer, node_trace, show a = (z,GlobalPlumbingCore.normalZero) from rfl,
    explicitAttach_center, FiniteOuterCoordinates.boundaryCircleHomeomorph_apply]

/-- Boundary read indexed by the parent's original port. -/
theorem childDisk_at_port_boundary (a : PortIndex T d) (s : CellBoundary 2) :
    childDisk T d ((T.children d).symm a) (cellBoundaryInclusion 2 s) =
      stageMap T (Nat.le_succ d) (blockIn T d d le_rfl a.1
        (FiniteKinkGeneratorTubes.coreCircle (T.sign d a.1) a.2
          (BoundaryTubeMarking.boundaryCircleHomeomorph s))) := by
  let read (b : PortIndex T d) : Stage T (d+1) :=
    stageMap T (Nat.le_succ d) (blockIn T d d le_rfl b.1
      (FiniteKinkGeneratorTubes.coreCircle (T.sign d b.1) b.2
        (BoundaryTubeMarking.boundaryCircleHomeomorph s)))
  exact (childDisk_boundary T d ((T.children d).symm a) s).trans
    (congrArg read ((T.children d).apply_symm_apply a))

theorem centerCircle_nullhomotopic (v : Vertex T d) (k : Fin (T.kinkCount d v)) :
    (((stageMap T (Nat.le_succ d)).comp (blockIn T d d le_rfl v)).comp
      (FiniteKinkGeneratorTubes.coreCircle (T.sign d v) k)).Nullhomotopic := by
  let F := ((stageMap T (Nat.le_succ d)).comp (blockIn T d d le_rfl v)).comp
    (FiniteKinkGeneratorTubes.coreCircle (T.sign d v) k)
  let G := childDisk T d ((T.children d).symm ⟨v,k⟩)
  let e := BoundaryTubeMarking.boundaryCircleHomeomorph
  let inc : C(CellBoundary 2,ClosedCell 2) := ⟨cellBoundaryInclusion 2,continuous_cellBoundaryInclusion 2⟩
  have he : G.comp inc = F.comp (e : C(CellBoundary 2,loopCircle)) :=
    ContinuousMap.ext (childDisk_at_port_boundary T d ⟨v,k⟩)
  have h : (G.comp inc).Nullhomotopic :=
    ⟨_, ⟨KinkyGeneratorFilling.radialBoundaryHomotopy G⟩⟩
  rw [he] at h
  have h' := h.comp_left (e.symm : C(loopCircle,CellBoundary 2))
  have he' : (F.comp (e : C(CellBoundary 2,loopCircle))).comp
      (e.symm : C(loopCircle,CellBoundary 2)) = F :=
    ContinuousMap.ext fun z => congrArg F (e.apply_symm_apply z)
  rwa [he'] at h'

theorem canonicalCircle_nullhomotopic (v : Vertex T d) (k : Fin (T.kinkCount d v)) :
    (((stageMap T (Nat.le_succ d)).comp (blockIn T d d le_rfl v)).comp
      (FiniteKinkCoreCircles.circleMap (T.sign d v) k)).Nullhomotopic := by
  obtain ⟨y,hy⟩ := centerCircle_nullhomotopic T d v k
  have h := (Homotopic.refl ((stageMap T (Nat.le_succ d)).comp (blockIn T d d le_rfl v))).comp
    (FiniteKinkTubeGenerators.centerCircle_homotopic_canonicalCircle (T.sign d v) k)
  exact ⟨y,h.symm.trans hy⟩

/-- Nullhomotopy of the entire original frontier block in the next corrected stage. -/
theorem frontierBlock_nullhomotopic (v : Vertex T d) :
    ((stageMap T (Nat.le_succ d)).comp (blockIn T d d le_rfl v)).Nullhomotopic := by
  let F := (stageMap T (Nat.le_succ d)).comp (blockIn T d d le_rfl v)
  let e := FiniteKinkHomotopyType.homotopyEquivPinchedInterval (T.sign d v)
  let f := F.comp e.invFun
  have hf : f.Nullhomotopic := by
    apply FinitePinchedNullity.nullhomotopic_of_circle_nullhomotopic
    intro k
    change (F.comp (e.invFun.comp (pinchedCircle _ k))).Nullhomotopic
    rw [actual_circle_factorization]
    exact canonicalCircle_nullhomotopic T d v k
  obtain ⟨y,hy⟩ := hf.comp_left e.toFun
  have h : (f.comp e.toFun).Homotopic F := (Homotopic.refl F).comp e.left_inv
  exact ⟨y,h.symm.trans hy⟩

theorem frontierBlock_killsPi1 (v : Vertex T d) :
    KillsPi1 ((stageMap T (Nat.le_succ d)).comp (blockIn T d d le_rfl v)) :=
  killsPi1_of_nullhomotopic (frontierBlock_nullhomotopic T d v)

end Poincare4D.ActualCorrectedFrontier
