import CorrectedNativeBoundaryTarget
import Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions

/-!
# CL-CORRECTED-NATIVE-BOUNDARY, checkpoint 2 frozen target: the signed node-block boundary law

Freedman (1982), pp. 393–395. In a Casson stage, the physical boundary of each kinky handle is its
literal boundary minus two families of open regions:
- the open attaching regions of its successors (outgoing);
- for a non-root handle, its own open attaching region (incoming).

The entire root attaching torus is retained.

On the EXISTING corrected signed tree realization `ArbitraryTree.nodeBlock T d v`, i.e.
`nodeEmbedding T d v ∘ ArbitraryTree.block`, the kept physical boundary of the original block at
`(d, v)` is `nodeKeptBoundary T d v`, which consists of:
- the literal finite-kink `boundarySet`;
- minus the open outgoing traces `outgoingOpen` of checkpoint 1;
- minus, only when `d ≠ 0`, the open incoming trace: the corrected outer marking of the node's own
  outer solid torus at normal norm `< normalRadius`.

It is defined from the ORIGINAL block data, not as a preimage. The frozen statement says that this is
exactly where `nodeBlock` meets the literal boundary of the root compact handle. It covers every
LevelTree, depth, vertex and original parent point. Codex-desk `casson_next_consumer/REPORT.md` §5,
dispatch `1c5c9ffcc`.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CorrectedNativeBoundary

open Set Metric
open GlobalSelfPlumbing (Plane normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)

/-- The open incoming trace of a node: its own corrected outer marking at normal norm `< normalRadius`. -/
def incomingOpen {n : ℕ} (sign : Fin n → Bool) : Set (FiniteKinkPlumbing.Space sign) :=
  FiniteCorrectedOuterMark.correctedMark sign ''
    {a : FiniteKinkPorts.OuterTorus n | ‖(a.2 : Plane)‖ < normalRadius}

/-- The kept physical boundary of the original block at `(d, v)`. -/
def nodeKeptBoundary (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    Set (FiniteKinkPlumbing.Space (T.sign d v)) :=
  {p | p ∈ FiniteKinkBoundary.boundarySet (T.sign d v) ∧ p ∉ outgoingOpen (T.sign d v) ∧
    (d ≠ 0 → p ∉ incomingOpen (T.sign d v))}

/-- Frozen target of checkpoint 2: the signed node-block boundary law. -/
def nodeBoundaryTarget : Prop :=
  ∀ (T : LevelTree) (d : ℕ) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v)),
    CassonDesignRealization.ArbitraryTree.nodeBlock T d v p ∈
        compactBoundary (T.kinkCount 0 (rootVertex T)) ↔
      p ∈ nodeKeptBoundary T d v

end Poincare4D.CorrectedNativeBoundary

#print Poincare4D.CorrectedNativeBoundary.nodeBoundaryTarget
#print Poincare4D.CorrectedNativeBoundary.nodeKeptBoundary
#print Poincare4D.CorrectedNativeBoundary.incomingOpen
#print Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
