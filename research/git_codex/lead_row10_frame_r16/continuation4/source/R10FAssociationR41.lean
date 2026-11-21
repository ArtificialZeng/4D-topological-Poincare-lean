import R10FStatementsR41

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.R10F.R41
open FiniteBranchingPlumbingTower IdealAdapter IdealDesign ActualAlphaDesign
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4

structure GeometricAssociation {T : LevelTree} (O : OrderedAssociation T) (D : SBDefiningData T) where
  tower : ∀ e i, GeometricTower (O.packageTree e i) 5
  sibling : ∀ e i, SourcePlacement (tower (e ++ [true]) i)
  siblingRoot : ∀ e i, PlacementContract.RootCoordinates (O.packageTree (e ++ [true]) i) (sibling e i).tree
  sibling_marking : ∀ e i a,
    (sibling e i).intoTower ((sibling e i).defining.closedAttaching ((siblingRoot e i).full a)) =
      rootMark (O.packageTree (e ++ [true]) i) 5 a
  sibling_tail : ∀ e i k,
    range (vertexPath (sibling e i).tree (6 * (k + 1))) =
      {p | vertexPath (O.trees (e ++ [false])) (startDepth (e ++ [false]))
        (O.rootOrder (e ++ [false]) (O.lowerIndex e i)) ++ p ∈
          pathDesignOf O.readout (e ++ [false] ++ List.replicate k true)}
  branchTree : (ℕ → Bool) → LevelTree
  branchData : ∀ c, SBDefiningData (branchTree c)
  branch_prefix : ∀ c n, PrefixMatches (branchTree c)
    (O.trees (JointAssociation.branchWord c n)) (blockDepth (JointAssociation.branchWord c n))
  branchRoot : ∀ c, PlacementContract.RootCoordinates T (branchTree c)
  intoK : ∀ c, C((branchData c).K, D.K)
  embedding : ∀ c, IsEmbedding (intoK c)
  packageInto : ∀ e i, C(PlacementContractR3.Stage (O.packageTree e i) 5, D.K)
  package_embedding : ∀ e i, IsEmbedding (packageInto e i)
  tailIntoBranch : ∀ e i, C((sibling e i).defining.K,
    (branchData (eventuallyTrue (e ++ [false]))).K)
  tail_embedding : ∀ e i, IsEmbedding (tailIntoBranch e i)
  sibling_commutes : ∀ e i x,
    packageInto (e ++ [true]) i ((sibling e i).intoTower x) =
      intoK (eventuallyTrue (e ++ [false])) (tailIntoBranch e i x)
  packageInStage : ∀ c n i, C(PlacementContractR3.Stage (O.packageTree (JointAssociation.branchWord c n) i) 5,
    PlacementContractR3.Stage (branchTree c) (6 * (n + 1) - 1))
  packageInStage_embedding : ∀ c n i, IsEmbedding (packageInStage c n i)
  package_commutes : ∀ c n i x,
    packageInto (JointAssociation.branchWord c n) i x =
      intoK c (finiteInKR4 (branchData c) (6 * (n + 1) - 1) (packageInStage c n i x))
  negative : ∀ c a, intoK c ((branchData c).closedAttaching ((branchRoot c).full a)) = D.closedAttaching a
  nesting : ∀ c d, CantorLE c d → range (intoK c) ⊆ range (intoK d)
  top_onto : range (intoK (fun _ => true)) = univ
  stageCompare : ∀ c d n, JointAssociation.branchWord c n = JointAssociation.branchWord d n →
    PlacementContractR3.Stage (branchTree c) (6 * (n + 1) - 1) ≃ₜ
      PlacementContractR3.Stage (branchTree d) (6 * (n + 1) - 1)
  common_stage : ∀ c d n h x,
    intoK c (finiteInKR4 (branchData c) (6 * (n + 1) - 1) x) =
      intoK d (finiteInKR4 (branchData d) (6 * (n + 1) - 1) (stageCompare c d n h x))
  frontier_overlap_control : ∀ c d n, c n ≠ d n →
    JointAssociation.branchWord c n = JointAssociation.branchWord d n →
    (intoK c '' (branchData c).positiveFrontier) ∩ (intoK d '' (branchData d).positiveFrontier) ⊆
      range ((intoK c).comp (finiteInKR4 (branchData c) (6 * (n + 1) - 1)))

structure BranchBinding {T : LevelTree} {O : OrderedAssociation T}
    {D : SBDefiningData T} (G : GeometricAssociation O D)
    {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) where
  sliceDomain : ∀ c, Set (G.branchData c).K
  slice_positive : ∀ c, sliceDomain c ⊆ (G.branchData c).positiveFrontier
  slice_retained : ∀ c x, x ∈ sliceDomain c → G.intoK c x ∈ D.positiveFrontierᶜ
  slice : ∀ c, C(sliceDomain c, DesignSpace O.readout)
  slice_embedding : ∀ c, IsEmbedding (slice c)
  slice_range : ∀ c, range (slice c) = frontierSlice O.readout c
  slice_agrees : ∀ c x, (M.g (slice c x)).val = G.intoK c x.val

structure AssociationChoice {Q : LevelTree} {G : GeometricTower Q 5}
    (S : SourcePlacement G) where
  order : OrderedAssociation S.tree
  geometry : GeometricAssociation order S.defining
  branch_actual : ∀ c, R10F.DefinesActual (geometry.branchData c)
  sibling_actual : ∀ e i, R10F.DefinesActual (geometry.sibling e i).defining

end Poincare4D.R10F.R41
