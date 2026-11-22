import ActualUpperBranchAdjunction
import ActualCorrectedFrontierNullity

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteKinkMarkedAttachment (parentInclusion childInclusion)
open FiniteKinkFundamentalGroup (pinchedCircle actual_circle_factorization)
open AdjunctionGroupGeneration

variable (T : LevelTree) (v : Vertex T 6)

/-- The actual child core with target the selected original descendant union. -/
def branchDisk {k : ℕ} (w : BranchVertex T v k) (i : Fin (T.kinkCount (6+k) w.val)) :
    C(ClosedCell 2,Branch T v (k+1)) :=
  (branchBlock T v (le_refl (k+1)) (branchChild T v w i)).comp
    (FiniteOuterCoordinates.coreDisk (T.sign (6+(k+1)) (branchChild T v w i).val))

theorem branchDisk_val {k : ℕ} (w : BranchVertex T v k) (i : Fin (T.kinkCount (6+k) w.val))
    (p : ClosedCell 2) :
    (branchDisk T v w i p).val = ActualCorrectedFrontier.childDisk T (6+k)
      ((T.children (6+k)).symm ⟨w.val,i⟩) p := rfl

theorem branchDisk_boundary {k : ℕ} (w : BranchVertex T v k) (i : Fin (T.kinkCount (6+k) w.val))
    (s : CellBoundary 2) :
    branchDisk T v w i (cellBoundaryInclusion 2 s) =
      branchStep T v k (branchBlock T v (le_refl k) w
        (FiniteKinkGeneratorTubes.coreCircle (T.sign (6+k) w.val) i
          (BoundaryTubeMarking.boundaryCircleHomeomorph s))) := by
  apply Subtype.ext
  rw [branchDisk_val, branchStep_val, branchBlock_val]
  exact ActualCorrectedFrontier.childDisk_at_port_boundary T (6+k) ⟨w.val,i⟩ s

private theorem center_nullhomotopic_of_disk {Y : Type} [TopologicalSpace Y]
    (F : C(loopCircle,Y)) (G : C(ClosedCell 2,Y))
    (hboundary : ∀ s, G (cellBoundaryInclusion 2 s) = F (BoundaryTubeMarking.boundaryCircleHomeomorph s)) :
    F.Nullhomotopic := by
  let e := BoundaryTubeMarking.boundaryCircleHomeomorph
  let inc : C(CellBoundary 2,ClosedCell 2) := ⟨cellBoundaryInclusion 2,continuous_cellBoundaryInclusion 2⟩
  have he : G.comp inc = F.comp (e : C(CellBoundary 2,loopCircle)) :=
    ContinuousMap.ext hboundary
  have h : (G.comp inc).Nullhomotopic :=
    ⟨_, ⟨KinkyGeneratorFilling.radialBoundaryHomotopy G⟩⟩
  rw [he] at h
  have h' := h.comp_left (e.symm : C(loopCircle,CellBoundary 2))
  have he' : (F.comp (e : C(CellBoundary 2,loopCircle))).comp
      (e.symm : C(loopCircle,CellBoundary 2)) = F :=
    ContinuousMap.ext fun z => congrArg F (e.apply_symm_apply z)
  rwa [he'] at h'

private theorem block_nullhomotopic_of_centers {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (sign : Fin n → Bool) (F : C(FiniteKinkPlumbing.Space sign,Y))
    (hcenter : ∀ i, (F.comp (FiniteKinkGeneratorTubes.coreCircle sign i)).Nullhomotopic) :
    F.Nullhomotopic := by
  let e := FiniteKinkHomotopyType.homotopyEquivPinchedInterval sign
  let f := F.comp e.invFun
  have hf : f.Nullhomotopic := by
    apply FinitePinchedNullity.nullhomotopic_of_circle_nullhomotopic
    intro i
    change (F.comp (e.invFun.comp (pinchedCircle n i))).Nullhomotopic
    have he : e.invFun.comp (pinchedCircle n i) = FiniteKinkCoreCircles.circleMap sign i :=
      actual_circle_factorization sign i
    rw [he]
    obtain ⟨y,hy⟩ := hcenter i
    have h := (Homotopic.refl F).comp
      (FiniteKinkTubeGenerators.centerCircle_homotopic_canonicalCircle sign i)
    exact ⟨y,h.symm.trans hy⟩
  obtain ⟨y,hy⟩ := hf.comp_left e.toFun
  have h : (f.comp e.toFun).Homotopic F := (Homotopic.refl F).comp e.left_inv
  exact ⟨y,h.symm.trans hy⟩

/-- The original frontier block contracts inside the chosen branch successor. -/
theorem branchFrontier_nullhomotopic {k : ℕ} (w : BranchVertex T v k) :
    ((branchStep T v k).comp (branchBlock T v (le_refl k) w)).Nullhomotopic := by
  apply block_nullhomotopic_of_centers
  intro i
  exact center_nullhomotopic_of_disk _ (branchDisk T v w i) (branchDisk_boundary T v w i)

theorem branchPathConnected (k : ℕ) : PathConnectedSpace (Branch T v k) := by
  induction k with
  | zero => exact (branchRootHomeomorph T v).pathConnectedSpace
  | succ k ih =>
    let : PathConnectedSpace (Branch T v k) := ih
    exact (branchSuccessorHomeomorph T v k).pathConnectedSpace

theorem branchStep_zero_nullhomotopic : (branchStep T v 0).Nullhomotopic := by
  let e := branchRootHomeomorph T v
  let F := branchStep T v 0
  have h := (branchFrontier_nullhomotopic T v (k := 0) ⟨v,rfl⟩).comp_left
    (e.symm : C(Branch T v 0,FiniteKinkPlumbing.Space (T.sign 6 v)))
  have he : (F.comp (branchBlock T v (le_refl 0) ⟨v,rfl⟩)).comp
      (e.symm : C(Branch T v 0,FiniteKinkPlumbing.Space (T.sign 6 v))) = F :=
    ContinuousMap.ext fun x => congrArg F (e.apply_symm_apply x)
  rwa [he] at h

/-- Whole-branch Van Kampen, in the actual descendant union at each depth. -/
theorem branchStep_killsPi1 (k : ℕ) : KillsPi1 (branchStep T v k) := by
  induction k with
  | zero => exact killsPi1_of_nullhomotopic (branchStep_zero_nullhomotopic T v)
  | succ k ih =>
    let : PathConnectedSpace (Branch T v k) := branchPathConnected T v k
    let e := branchSuccessorHomeomorph T v k
    let g := branchStep T v (k+1)
    let F := g.comp (e : C(BranchAdjunction T v k,Branch T v (k+1)))
    have hP : KillsPi1 (F.comp (parentInclusion (branchSign T v k) (branchReparamAttach T v k))) := by
      have he : F.comp (parentInclusion (branchSign T v k) (branchReparamAttach T v k)) =
          g.comp (branchStep T v k) :=
        ContinuousMap.ext fun x => congrArg g (branchSuccessorHomeomorph_parent T v k x)
      rw [he]
      exact ih.postcomp g
    have hC (w : BranchVertex T v (k+1)) :
        KillsPi1 (F.comp (childInclusion (branchSign T v k) (branchReparamAttach T v k) w)) := by
      have he : F.comp (childInclusion (branchSign T v k) (branchReparamAttach T v k) w) =
          g.comp (branchBlock T v (le_refl (k+1)) w) :=
        ContinuousMap.ext fun p => congrArg g (branchSuccessorHomeomorph_child T v k w p)
      rw [he]
      exact killsPi1_of_nullhomotopic (branchFrontier_nullhomotopic T v w)
    exact killsPi1_of_precomp_homeomorph e g
      (killsPi1_finiteMarkedAttachment (branchSign T v k) (branchReparamAttach T v k) F hP hC)

end Poincare4D.ActualMitosis
