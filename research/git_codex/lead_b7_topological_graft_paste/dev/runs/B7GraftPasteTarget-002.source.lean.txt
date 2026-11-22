import B7GraftSeams

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.B7GraftPaste
open B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex rootVertex rootVertex_unique childCount)
open PlacementContractR3
open Thm51Rows34 (InternalTower castTorus upperPart)

/-- The original parent block, in its unique root-vertex coordinates. -/
abbrev RootBlock (Q : LevelTree) := Block (Q.sign 0 (rootVertex Q))

/-- The graft's actual entrance parameter in the common parent block coordinates. -/
def attachInRoot (Q : LevelTree) (T : PortIndex Q 0 → LevelTree)
    (a : PortIndex Q 0) (x : RootTorus (T a)) : RootBlock Q :=
  cast (congrArg (fun v => Block (Q.sign 0 v)) (rootVertex_unique Q a.1))
    (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
      (fun k => childCount (tree Q T) 0 (rootPortEquiv Q T ⟨a.1,k⟩)) a.2
      (castTorus (entrance_childCount Q T a).symm x))

/-- The original internal-tower contract supplied by the actual topological pieces. -/
def topologicalGraftTarget : Prop :=
  ∀ (Q : LevelTree) (T : PortIndex Q 0 → LevelTree) (m n : ℕ)
    (R : C(RootBlock Q, Stage Q (m+1)))
    (J : ∀ a : PortIndex Q 0, C(Stage (T a) n, Stage Q (m+1))),
    IsEmbedding R →
    (∀ a, IsEmbedding (J a)) →
    (∀ x : RootTorus Q, R (FiniteCorrectedOuterMark.correctedMark (Q.sign 0 (rootVertex Q)) x) =
      rootMark Q (m+1) x) →
    range R ∩ physicalBoundary Q (m+1) = range (rootMark Q (m+1)) →
    (∀ a, Disjoint (range (J a)) (physicalBoundary Q (m+1))) →
    Pairwise (fun a b => Disjoint (range (J a)) (range (J b))) →
    (∀ a, range R ∩ range (J a) = range (fun x : RootTorus (T a) => J a (rootMark (T a) n x))) →
    (∀ a x, R (attachInRoot Q T a x) = J a (rootMark (T a) n x)) →
    ∃ I : InternalTower Q (m+1) (tree Q T) (n+1),
      I.rootKinks_eq = rootKinks_eq Q T ∧
      (∀ p, I.into (rootBlock Q T n (rootVertex Q) p) = R p) ∧
      (∀ a x, I.into (into Q T a n x) = J a x) ∧
      range I.into = range R ∪ (⋃ a, range (J a)) ∧
      I.into '' upperPart (tree Q T) (n+1) = ⋃ a, range (J a)

end Poincare4D.B7GraftPaste
