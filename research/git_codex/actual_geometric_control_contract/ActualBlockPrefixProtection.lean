import ActualSubtreeRelativeExtension
import Poincare4D.FiniteKinkCore

/-! Actual consumer: the original finite-address ambient producer preserves
every strictly earlier whole original kinky block, not merely its core. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualGeometricControlContract
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree
open ActualCapRelativeExtension (FixesOuter extendCap_block)
open ActualSubtreeRelativeExtension

theorem extendSubtree_shallower_block (T : LevelTree) : ∀ (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (e : ℕ), e < d → ∀ (w : Vertex T e) (p : FiniteKinkPlumbing.Space (T.sign e w)),
    extendSubtree T d v h hh (nodeBlock T e w p) = nodeBlock T e w p
  | 0, _, _, _, e, he, _, _ => (Nat.not_lt_zero e he).elim
  | d+1, v, h, hh, e, he, w, p => by
    by_cases hed : e < d
    · exact extendSubtree_shallower_block T d (T.children d v).1
        (liftParent T d v h hh) (liftParent_outer T d v h hh) e hed w p
    · have heq : e = d := Nat.le_antisymm (Nat.le_of_lt_succ he) (Nat.le_of_not_gt hed)
      subst e
      by_cases hw : w = (T.children d v).1
      · subst w
        change extendSubtree T d (T.children d v).1 (liftParent T d v h hh)
          (liftParent_outer T d v h hh)
          (nodeEmbedding T d (T.children d v).1 (block (T.sign d (T.children d v).1) p)) = _
        rw [extendSubtree_node]
        exact congrArg (nodeEmbedding T d (T.children d v).1) (extendCap_block _ _ _ h hh p)
      · exact extendSubtree_same_level T d (T.children d v).1 w (Ne.symm hw)
          (liftParent T d v h hh) (liftParent_outer T d v h hh) (block (T.sign d w) p)

/-- Block level zero is the root/first block layer; e<N means N layers. -/
def FixesBlockPrefix (T : LevelTree) (N : ℕ) (G : RootHandle T ≃ₜ RootHandle T) : Prop :=
  ∀ e, e < N → ∀ (w : Vertex T e) (p : FiniteKinkPlumbing.Space (T.sign e w)),
    G (nodeBlock T e w p) = nodeBlock T e w p

theorem extendSubtree_prefix (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (N : ℕ) (hN : N ≤ d) : FixesBlockPrefix T N (extendSubtree T d v h hh) := by
  intro e he w p
  exact extendSubtree_shallower_block T d v h hh e (lt_of_lt_of_le he hN) w p

/-- Exactly levels 0,1,2,3 of the ORIGINAL cap-block model. -/
theorem extendSubtree_firstFour (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h) (hd : 4 ≤ d) :
    FixesBlockPrefix T 4 (extendSubtree T d v h hh) :=
  extendSubtree_prefix T d v h hh 4 hd

/-- Depth>=5 protects five whole layers, not a shifted definition of first four. -/
theorem extendSubtree_firstFive (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h) (hd : 5 ≤ d) :
    FixesBlockPrefix T 5 (extendSubtree T d v h hh) :=
  extendSubtree_prefix T d v h hh 5 hd

theorem extendSubtree_shallower_coreDisk (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (e : ℕ) (he : e < d) (w : Vertex T e) (z : FiniteKinkCore.SourceDisk (T.kinkCount e w)) :
    extendSubtree T d v h hh (nodeBlock T e w (FiniteKinkCore.coreDisk (T.sign e w) z)) =
      nodeBlock T e w (FiniteKinkCore.coreDisk (T.sign e w) z) :=
  extendSubtree_shallower_block T d v h hh e he w _

theorem extendSubtree_deeper_incomparable_block (T : LevelTree) (d r : ℕ)
    (v : Vertex T d) (w : Vertex T (d+r)) (hvw : v ≠ ancestorAt T d r w)
    (h : NodeHandle T d v ≃ₜ NodeHandle T d v) (hh : FixesOuter h)
    (p : FiniteKinkPlumbing.Space (T.sign (d+r) w)) :
    extendSubtree T d v h hh (nodeBlock T (d+r) w p) = nodeBlock T (d+r) w p :=
  extendSubtree_deeper_incomparable T d r v w hvw h hh (block (T.sign (d+r) w) p)

theorem extendSubtree_shallower_incomparable_block (T : LevelTree) (d r : ℕ)
    (v : Vertex T (d+r)) (w : Vertex T d) (hvw : ancestorAt T d r v ≠ w)
    (h : NodeHandle T (d+r) v ≃ₜ NodeHandle T (d+r) v) (hh : FixesOuter h)
    (p : FiniteKinkPlumbing.Space (T.sign d w)) :
    extendSubtree T (d+r) v h hh (nodeBlock T d w p) = nodeBlock T d w p :=
  extendSubtree_shallower_incomparable T d r v w hvw h hh (block (T.sign d w) p)

end Poincare4D.ActualGeometricControlContract
