import ActualAlphaDesignQuotientTarget
import ActualBetaCommonQuotientTarget
import ControlledSBPlacementTargetR2
import ActualAlphaSanity

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.JointAssociation
open FiniteBranchingPlumbingTower IdealAdapter IdealDesign

abbrev Word := List Bool
def startDepth (e : Word) := 6 * e.length

/-- Ordered finite six-stage readout. Local paths bind every package to the
complete tree at that word. The geometric extension is a separate record. -/
structure OrderedAssociation (T : LevelTree) where
  base_infinite : ActualAlphaDesign.NoTerminalVertices T
  trees : Word → LevelTree
  infinite : ∀ e, ActualAlphaDesign.NoTerminalVertices (trees e)
  prefix_coherent : ∀ e b, ActualAlphaDesign.PrefixMatches (trees (e ++ [b])) (trees e) (ActualAlphaDesign.blockDepth e)
  top : ∀ n, ActualAlphaDesign.PrefixMatches (trees (List.replicate n true)) T
    (ActualAlphaDesign.blockDepth (List.replicate n true))
  count : Word → ℕ
  rootOrder : ∀ e, Fin (count e) ≃ Vertex (trees e) (startDepth e)
  packageTree : ∀ e, Fin (count e) → LevelTree
  package_infinite : ∀ e i, ActualAlphaDesign.NoTerminalVertices (packageTree e i)
  generatorCount : Word → ℕ
  generatorOrder : ∀ e, Fin (generatorCount e) ≃ Σ i : Fin (count e), PortIndex (packageTree e i) 5
  terminalOrder : ∀ e, Fin (generatorCount e) ≃ Vertex (trees e) (ActualAlphaDesign.blockDepth e)
  childOrder : ∀ e b, Fin (count (e ++ [b])) ≃ Fin (generatorCount e)
  local_paths : ∀ e d, d ≤ 6 → range (vertexPath (trees e) (startDepth e + d)) =
    ⋃ i : Fin (count e),
      (fun p => vertexPath (trees e) (startDepth e) (rootOrder e i) ++ p) ''
        range (vertexPath (packageTree e i) d)
  terminal_path : ∀ e j,
    vertexPath (trees e) (ActualAlphaDesign.blockDepth e) (terminalOrder e j) =
      vertexPath (trees e) (startDepth e) (rootOrder e (generatorOrder e j).1) ++
        vertexPath (packageTree e (generatorOrder e j).1) 6
          (((packageTree e (generatorOrder e j).1).children 5).symm (generatorOrder e j).2)
  child_path : ∀ e b i,
    vertexPath (trees (e ++ [b])) (startDepth (e ++ [b])) (rootOrder (e ++ [b]) i) =
      vertexPath (trees e) (ActualAlphaDesign.blockDepth e) (terminalOrder e (childOrder e b i))

namespace OrderedAssociation
variable {T : LevelTree} (O : OrderedAssociation T)
def readout : ActualAlphaDesign.CantorTreeCode := ⟨O.trees⟩
theorem readout_valid : ActualAlphaDesign.IsCantorTreeCode T O.readout := ⟨O.infinite,O.prefix_coherent,O.top⟩
theorem readout_paths (e : Word) : ActualAlphaDesign.pathDesignOf O.readout e =
    range (vertexPath (O.trees e) (ActualAlphaDesign.blockDepth e)) := rfl

def lowerIndex (e : Word) (i : Fin (O.count (e ++ [true]))) : Fin (O.count (e ++ [false])) :=
  (O.childOrder e false).symm (O.childOrder e true i)
end OrderedAssociation

def branchWord (c : ℕ → Bool) (n : ℕ) : Word := List.ofFn (fun i : Fin n => c i.val)
def eventuallyTrue (e : Word) (n : ℕ) : Bool := (e[n]?).getD true

def CantorLE (c d : ℕ → Bool) : Prop := c = d ∨
  ∃ n, (∀ k, k < n → c k = d k) ∧ c n = false ∧ d n = true

def finiteInK {T : LevelTree} (D : PlacementContractR2.SBDefiningData T) (m : ℕ) : C(Stage T m,D.K) :=
  D.q.comp ⟨fun x => (D.finiteModel m x).val,
    continuous_subtype_val.comp (D.finiteModel m).continuous⟩

/-- Actual sibling placements and continuous compact branch maps. The printed
exact frontier identity additionally needs the open next-attaching-face model. -/
structure GeometricAssociation {T : LevelTree} (O : OrderedAssociation T) (D : PlacementContractR2.SBDefiningData T) where
  tower : ∀ e i, PlacementContractR2.GeometricTower (O.packageTree e i) 5
  sibling : ∀ e i, PlacementContractR2.SourcePlacement (tower (e ++ [true]) i)
  siblingRoot : ∀ e i, PlacementContract.RootCoordinates (O.packageTree (e ++ [true]) i) (sibling e i).tree
  sibling_marking : ∀ e i a,
    (sibling e i).intoTower ((sibling e i).defining.closedAttaching ((siblingRoot e i).full a)) =
      Consumers.rootAttaching (O.packageTree (e ++ [true]) i) 5 a
  sibling_tail : ∀ e i k,
    range (vertexPath (sibling e i).tree (6 * (k+1))) =
      {p | vertexPath (O.trees (e ++ [false])) (startDepth (e ++ [false]))
        (O.rootOrder (e ++ [false]) (O.lowerIndex e i)) ++ p ∈
          ActualAlphaDesign.pathDesignOf O.readout (e ++ [false] ++ List.replicate k true)}
  branchTree : (ℕ → Bool) → LevelTree
  branchData : ∀ c, PlacementContractR2.SBDefiningData (branchTree c)
  branch_prefix : ∀ c n, ActualAlphaDesign.PrefixMatches (branchTree c)
    (O.trees (branchWord c n)) (ActualAlphaDesign.blockDepth (branchWord c n))
  branchRoot : ∀ c, PlacementContract.RootCoordinates T (branchTree c)
  intoK : ∀ c, C((branchData c).K,D.K)
  embedding : ∀ c, IsEmbedding (intoK c)
  packageInto : ∀ e i, C(Stage (O.packageTree e i) 5,D.K)
  package_embedding : ∀ e i, IsEmbedding (packageInto e i)
  tailIntoBranch : ∀ e i, C((sibling e i).defining.K,
    (branchData (eventuallyTrue (e ++ [false]))).K)
  tail_embedding : ∀ e i, IsEmbedding (tailIntoBranch e i)
  sibling_commutes : ∀ e i x,
    packageInto (e ++ [true]) i ((sibling e i).intoTower x) =
      intoK (eventuallyTrue (e ++ [false])) (tailIntoBranch e i x)
  packageInStage : ∀ c n i, C(Stage (O.packageTree (branchWord c n) i) 5,
    Stage (branchTree c) (6*(n+1)-1))
  packageInStage_embedding : ∀ c n i, IsEmbedding (packageInStage c n i)
  package_commutes : ∀ c n i x,
    packageInto (branchWord c n) i x =
      intoK c (finiteInK (branchData c) (6*(n+1)-1) (packageInStage c n i x))
  negative : ∀ c a, intoK c ((branchData c).closedAttaching ((branchRoot c).full a)) = D.closedAttaching a
  nesting : ∀ c d, CantorLE c d → range (intoK c) ⊆ range (intoK d)
  top_onto : range (intoK (fun _ => true)) = univ
  stageCompare : ∀ c d n, branchWord c n = branchWord d n →
    Stage (branchTree c) (6*(n+1)-1) ≃ₜ Stage (branchTree d) (6*(n+1)-1)
  common_stage : ∀ c d n h x,
    intoK c (finiteInK (branchData c) (6*(n+1)-1) x) =
      intoK d (finiteInK (branchData d) (6*(n+1)-1) (stageCompare c d n h x))
  frontier_overlap_control : ∀ c d n, c n ≠ d n → branchWord c n = branchWord d n →
    (intoK c '' (branchData c).positiveFrontier) ∩ (intoK d '' (branchData d).positiveFrontier) ⊆
      range ((intoK c).comp (finiteInK (branchData c) (6*(n+1)-1)))

/-- OPEN geometric producer from a supplied genuine source placement. -/
def geometricAssociationProducerTarget {Q : LevelTree} {G : PlacementContractR2.GeometricTower Q 5}
    (P : PlacementContractR2.SourcePlacement G) : Prop :=
  ∃ O : OrderedAssociation P.tree, Nonempty (GeometricAssociation O P.defining)

end Poincare4D.JointAssociation
