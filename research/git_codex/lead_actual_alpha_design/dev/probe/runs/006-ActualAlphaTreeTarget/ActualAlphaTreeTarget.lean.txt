import ActualIdealRootComparison
import IdealTheorem81
import IdealDiskSep

/-! Chosen Cantor-word tree codes and the unproved code-to-disk-family target.
The geometric third condition of Freedman's associated S(T) is a separate
realization obligation, not an arbitrary Prop field in these definitions. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAlphaDesign
open Set
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.IdealAdapter (vertexPath)
open Poincare4D.IdealDesign
open Poincare4D.IdealHandleModel (AdmissibleDesign)
open DS045CantorGapIntervals (leftEndpoint rightEndpoint)

/-- Same formula as the terminal overlay's no-terminal-vertices predicate. -/
def NoTerminalVertices (T : LevelTree) : Prop := ∀ d (v : Vertex T d), 0 < T.kinkCount d v

/-- One complete tree extending each finite Cantor-edge package; only finite
prefixes are read. This is data, not a quotient-recognition certificate. -/
structure CantorTreeCode where
  tree : List Bool → LevelTree

def blockDepth (e : List Bool) : ℕ := 6 * (e.length + 1)

/-- Agreement of every finite signed port-path set, allowing vertex reindexing. -/
def PrefixMatches (U V : LevelTree) (m : ℕ) : Prop :=
  ∀ d, d ≤ m → range (vertexPath U d) = range (vertexPath V d)

/-- The combinatorial part of an associated dyadic labelling. It deliberately
does not assert the geometric ordered sibling reembedding of Theorem5.1. -/
def IsCantorTreeCode (T : LevelTree) (S : CantorTreeCode) : Prop :=
  (∀ e, NoTerminalVertices (S.tree e)) ∧
  (∀ e b, PrefixMatches (S.tree (e ++ [b])) (S.tree e) (blockDepth e)) ∧
  (∀ n, PrefixMatches (S.tree (List.replicate n true)) T
    (blockDepth (List.replicate n true)))

/-- The tree at e, not a tree chosen merely from e.length. -/
def pathDesignOf (S : CantorTreeCode) (e : List Bool) : Set (List Step) :=
  range (vertexPath (S.tree e) (blockDepth e))

/-- Existence of candidate codes plus a UNIVERSAL branch-dependent construction.
The repeated-code witness alone does not prove the universal clause. Geometric
selection of the actual S(T) is not claimed by combinatorial code existence. -/
def treePathDesignOfTarget : Prop :=
  ∀ T : LevelTree, NoTerminalVertices T →
    (∃ S : CantorTreeCode, IsCantorTreeCode T S) ∧
    ∀ S : CantorTreeCode, IsCantorTreeCode T S →
      IsPathDesign (pathDesignOf S) ∧ (∀ e, ([] : List Step) ∉ pathDesignOf S e) ∧
      (∀ e, (pathDesignOf S e).Nonempty) ∧
      ∀ ρ : List Bool → ℝ, (∀ e, 0 < ρ e ∧ ρ e < rightEndpoint e - leftEndpoint e) →
        ∃ (eps κ : List Bool → ℝ) (W : List Bool → List Step → ℝ)
          (θ : List Bool → List Step → ℝ × ℝ → ℝ),
          IsDiskFamily (pathDesignOf S) ρ eps κ W θ ∧
          (∀ e, ∀ p ∈ pathDesignOf S e,
            IsDiskSep e (lastSign p) (relBelow (pathDesignOf S) e p) (θ e p)) ∧
          AdmissibleDesign (pathDesignOf S) θ

end Poincare4D.ActualAlphaDesign
