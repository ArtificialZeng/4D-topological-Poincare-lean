import B7RimSupport
import B7GraftTower

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
namespace Poincare4D.B7RimGerm
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex childCount)
open PlacementContractR3 (GeometricTower RootTorus rootMark blockIn)
open B7GraftSource
open SmoothStageLead
open Thm51Rows34 (castTorus)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (Reembedding)

theorem graftPortSeam_count (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ)
    (a : PortIndex Q 0) :
    (graftPortSeam Q T n a).count = CoreCassonTarget.rootKinks (T a) :=
  kinkCount_vertex Q T a 0 (rootVertex (T a))

private theorem correctedMark_cast {s t : Signature} (h : s = t) (x : FiniteKinkPorts.OuterTorus s.1) :
    blockCast h (FiniteCorrectedOuterMark.correctedMark s.2 x) =
      FiniteCorrectedOuterMark.correctedMark t.2 (castTorus (congrArg Sigma.fst h) x) := by
  cases h
  rfl

/-- The selected rounded seam is the original child mark of the actual graft source. -/
theorem graftPortSeam_childMark (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ)
    (a : PortIndex Q 0) (x : RootTorus (T a)) :
    (graftPortSeam Q T n a).childMark (castTorus (graftPortSeam_count Q T n a).symm x) =
      into Q T a n (rootMark (T a) n x) := by
  let v := rootVertex (T a)
  change blockIn (tree Q T) (n+1) 1 (Nat.succ_le_succ (Nat.zero_le _)) (vertex Q T a 0 v)
      (FiniteCorrectedOuterMark.correctedMark _ (castTorus (graftPortSeam_count Q T n a).symm x)) =
    into Q T a n (blockIn (T a) n 0 (Nat.zero_le _) v (FiniteCorrectedOuterMark.correctedMark _ x))
  refine Eq.trans ?_ (into_block Q T a n 0 (Nat.zero_le _) v
    (FiniteCorrectedOuterMark.correctedMark ((T a).sign 0 v) x)).symm
  exact congrArg (blockIn (tree Q T) (n+1) 1 (Nat.succ_le_succ (Nat.zero_le _)) (vertex Q T a 0 v))
    (correctedMark_cast (signature_vertex Q T a 0 v).symm x).symm

theorem graftPortSeam_count_original {Q : LevelTree} {m n : ℕ} (G : GeometricTower Q (m+1))
    (pin : BlockPin G)
    (J : ∀ a : PortIndex Q 0, Reembedding (B7A.topologicalSubTower Q m G pin a).tower n)
    (a : PortIndex Q 0) :
    (graftPortSeam Q (fun b => (J b).tree) n a).count = (originalPortSeam Q m a).count := by
  rw [graftPortSeam_count]
  exact (J a).into.rootKinks_eq.trans (B7A.branchRootKinks_eq Q a)

end Poincare4D.B7RimGerm
