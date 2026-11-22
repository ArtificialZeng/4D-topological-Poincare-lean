import B7GraftTree
import B7TopologicalSubTower

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex childCount)
open PlacementContractR3 Row4Design
open Thm51Rows34 (castTorus upperPart)
open Thm51Rows34.R2 (BlockPin)

variable (Q : LevelTree) (T : PortIndex Q 0 → LevelTree)

/-- The original signed root block, in the graft source. -/
def rootBlock (n : ℕ) (v : Vertex Q 0) : C(Block (Q.sign 0 v), Stage (tree Q T) (n+1)) :=
  blockIn (tree Q T) (n+1) 0 (Nat.zero_le _) v

/-- The full marked attaching torus for a child, on the original root block's coordinates. -/
def rootAttach (n : ℕ) (a : PortIndex Q 0) (x : RootTorus (T a)) :
    Stage (tree Q T) (n+1) :=
  rootBlock Q T n a.1 (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
    (fun k => childCount (tree Q T) 0 (rootPortEquiv Q T ⟨a.1,k⟩)) a.2
    (castTorus (entrance_childCount Q T a).symm x))

/-- Keep the entire child block, with its kink signs and count transported together. -/
def blockCast {s t : Signature} (h : s = t) (p : Block s.2) : Block t.2 :=
  h ▸ p

def vertexBlock (a : PortIndex Q 0) (d : ℕ) (v : Vertex (T a) d)
    (p : Block ((T a).sign d v)) : Block ((tree Q T).sign (d+1) (vertex Q T a d v)) :=
  blockCast (signature_vertex Q T a d v).symm p

/-- The finite source tower for the graft, at any common child height. -/
def sourceTowerTarget : Prop :=
  ∀ (Q : LevelTree) (m n : ℕ) (G : GeometricTower Q (m+1))
    (P : ∀ a : PortIndex Q 0, TopologicalSubTower G a)
    (J : ∀ a : PortIndex Q 0, Reembedding (P a).tower n),
    ∃ S : GeometricTower (tree Q (fun a => (J a).tree)) (n+1),
      S.calibration = G.calibration ∧ BlockPin S

/-- Literal child-stage inclusions with all blocks, full root parameters and exact coverage. -/
def childStagesTarget : Prop :=
  ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (n : ℕ),
    ∃ f : ∀ a : PortIndex Q 0, C(Stage (T a) n, Stage (tree Q T) (n+1)),
      (∀ a, IsEmbedding (f a)) ∧
      (∀ a d (hd : d ≤ n) v p, f a (blockIn (T a) n d hd v p) =
        blockIn (tree Q T) (n+1) (d+1) (Nat.succ_le_succ hd)
          (vertex Q T a d v) (vertexBlock Q T a d v p)) ∧
      (∀ a x, f a (rootMark (T a) n x) = rootAttach Q T n a x) ∧
      upperPart (tree Q T) (n+1) = ⋃ a, range (f a)

end Poincare4D.B7GraftSource
