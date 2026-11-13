import PlacementGeometryR3
import Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions
import FiniteSpinesInstances

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.CorrectedPresentation
open Set Metric Topology
open FiniteBranchingPlumbingTower
open CassonDesignRealization

abbrev Handle (T : LevelTree) := PlacementContractR3.FullHandle T

def definingRegion (T : LevelTree) (n : ℕ) (v : Vertex T (n+1)) : Set (Handle T) :=
  ArbitraryTree.region T (n+1) v

def limitSet (T : LevelTree) : Set (Handle T) := ⋂ n, ⋃ v, definingRegion T n v

def relation (T : LevelTree) (x y : Handle T) : Prop :=
  x = y ∨ ∀ n, ∃ v, x ∈ definingRegion T n v ∧ y ∈ definingRegion T n v

abbrev Compactification (T : LevelTree) := Quot (relation T)

def quotientMap (T : LevelTree) : C(Handle T,Compactification T) :=
  ⟨Quot.mk _,continuous_quot_mk⟩

def endSet (T : LevelTree) : Set (Compactification T) := quotientMap T '' limitSet T

/-- The subset-nesting topological projection of the corrected defining data. -/
structure TopologicalDefiningData (T : LevelTree) where
  region : ∀ n, Vertex T (n+1) → Set (Handle T)
  compact : ∀ n v, IsCompact (region n v)
  nonempty : ∀ n v, (region n v).Nonempty
  nested : ∀ n v, region (n+1) v ⊆ region n (T.children (n+1) v).1
  disjoint : ∀ n, Pairwise (fun v w => Disjoint (region n v) (region n w))
  layer : ∀ n v, region n v = range (ArbitraryTree.nodeBlock T (n+1) v) ∪
    ⋃ k : Fin (T.kinkCount (n+1) v), region (n+1) ((T.children (n+1)).symm ⟨v,k⟩)

def topologicalDataTarget : Prop :=
  ∀ T : LevelTree, ∃ D : TopologicalDefiningData T, D.region = definingRegion T

/-- Every end is compared on the same original regions and whole branch fibre. -/
structure QuotientEndsData (T : LevelTree) where
  comparison : (ArbitraryTree.actualRegions T).Space ≃ₜ Compactification T
  comparison_eq : ∀ x, comparison ((ArbitraryTree.actualRegions T).quotientMap x) = quotientMap T x
  ends : CassonGeometricControl.End T ≃ₜ endSet T
  ends_eq : ∀ b, (ends b).val = comparison ((ArbitraryTree.actualRegions T).endPoint b)
  fibre : ∀ b, quotientMap T ⁻¹' {(ends b).val} = (ArbitraryTree.actualRegions T).branchFiber b
  component : ∀ b, (ArbitraryTree.actualRegions T).branchFiber b =
    connectedComponentIn (limitSet T) ((ArbitraryTree.actualRegions T).branchPoint b)
  basis : ∀ b (U : Set (Compactification T)), IsOpen U → (ends b).val ∈ U →
    ∃ n, quotientMap T '' definingRegion T n (b.val (n+1)) ⊆ U

def quotientEndsTarget : Prop := ∀ T : LevelTree, Nonempty (QuotientEndsData T)

def correctedUnionTarget : Prop :=
  ∀ T : LevelTree, ∃ e : ArbitraryTree.InfiniteCorrected.BlockUnion T ≃ₜ
      ArbitraryTree.InfiniteCorrected.Complement T,
    e = ArbitraryTree.InfiniteCorrected.homeomorph T ∧
    (∀ d v p, (e (ArbitraryTree.InfiniteCorrected.blockIn T d v p)).val =
      ArbitraryTree.nodeBlock T d v p) ∧
    (∀ a : PlacementContractR3.RootTorus T,
      (e (ArbitraryTree.InfiniteCorrected.blockIn T 0 (rootVertex T)
        (FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)) a))).val =
        ArbitraryTree.rootOuter T a) ∧
    Function.Injective (fun x => quotientMap T (e x).val)

def rootMarkTarget : Prop :=
  ∀ T : LevelTree,
    (∀ a : PlacementContractR3.RootTorus T, ArbitraryTree.rootOuter T a ∉ limitSet T) ∧
    Function.Injective (fun a : PlacementContractR3.RootTorus T => quotientMap T (ArbitraryTree.rootOuter T a)) ∧
    (∀ m (a : PlacementContractR3.RootTorus T),
      (PlacementContractR3.rootMark T m a).val = ArbitraryTree.rootOuter T a)

end Poincare4D.CorrectedPresentation
