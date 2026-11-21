import R10FAssociationR41

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree)
open IdealAdapter IdealDesign ActualAlphaDesign
open PlacementContractR3 JointAssociation JointAssociationR4

abbrev word := JointAssociation.branchWord
abbrev branchDepth (n : ℕ) := 6 * (n+1) - 1

/-- Geometric sibling outputs, indexed by the actual upper package. -/
structure MarkedSiblingFamily {T : LevelTree} (O : OrderedAssociation T) where
  tower : ∀ e i, GeometricTower (O.packageTree e i) 5
  placement : ∀ e i, SourcePlacement (tower (e ++ [true]) i)
  actual : ∀ e i, R10F.DefinesActual (placement e i).defining
  root : ∀ e i, PlacementContract.RootCoordinates (O.packageTree (e ++ [true]) i) (placement e i).tree
  marked : ∀ e i a,
    (placement e i).intoTower ((placement e i).defining.closedAttaching ((root e i).full a)) =
      rootMark (O.packageTree (e ++ [true]) i) 5 a
  tail : ∀ e i k,
    range (vertexPath (placement e i).tree (6 * (k+1))) =
      {p | vertexPath (O.trees (e ++ [false])) (startDepth (e ++ [false]))
        (O.rootOrder (e ++ [false]) (O.lowerIndex e i)) ++ p ∈
          pathDesignOf O.readout (e ++ [false] ++ List.replicate k true)}

/-- Each compact branch uses its literal canonical defining sequence. -/
structure BranchChartFamily {T : LevelTree} (O : OrderedAssociation T) (D : SBDefiningData T) where
  tree : (ℕ → Bool) → LevelTree
  infinite : ∀ c, CoreCassonTarget.NoTerminalVertices (tree c)
  branch_prefix : ∀ c n, PrefixMatches (tree c) (O.trees (word c n)) (blockDepth (word c n))
  root : ∀ c, PlacementContract.RootCoordinates T (tree c)
  into : ∀ c, C((ActualStableStage.definingData (tree c) (infinite c)).K, D.K)
  embedding : ∀ c, IsEmbedding (into c)
  negative : ∀ c a,
    into c ((ActualStableStage.definingData (tree c) (infinite c)).closedAttaching ((root c).full a)) =
      D.closedAttaching a
  top_onto : range (into (fun _ => true)) = univ
  package : ∀ e i, C(Stage (O.packageTree e i) 5, D.K)
  package_embedding : ∀ e i, IsEmbedding (package e i)

namespace BranchChartFamily

variable {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T} (B : BranchChartFamily O D)

abbrev defining (c : ℕ → Bool) := ActualStableStage.definingData (B.tree c) (B.infinite c)

def stage (c : ℕ → Bool) (n : ℕ) : C(Stage (B.tree c) (branchDepth n), D.K) :=
  (B.into c).comp (finiteInKR4 (B.defining c) (branchDepth n))

theorem stage_embedding (c : ℕ → Bool) (n : ℕ) : IsEmbedding (B.stage c n) :=
  (B.embedding c).comp (R4NonVacuity.explicit_finiteInKR4_embedding (B.tree c) (B.infinite c) _)

end BranchChartFamily

/-- At an ordered fork, a literal extension into its upper chart, with a
frontier preimage test at the original common stage. -/
structure ForkChart {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
    (B : BranchChartFamily O D) (c d : ℕ → Bool) (n : ℕ) where
  into : C((B.defining c).K, (B.defining d).K)
  reads : ∀ x, B.into d (into x) = B.into c x
  frontier_cut : ∀ x ∈ (B.defining c).positiveFrontier,
    into x ∈ (B.defining d).positiveFrontier →
      x ∈ range (finiteInKR4 (B.defining c) (branchDepth n))

/-- All geometric extension inputs. The comparisons and the two lifts into
branches are constructed from range equality and inclusion. -/
structure ForkExtensionFamily {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
    (S : MarkedSiblingFamily O) (B : BranchChartFamily O D) where
  ordered : ∀ c d n, word c n = word d n → c n = false → d n = true → ForkChart B c d n
  common_range : ∀ c d n, word c n = word d n → range (B.stage c n) = range (B.stage d n)
  package_lands : ∀ c n i, range (B.package (word c n) i) ⊆ range (B.stage c n)
  sibling_lands : ∀ e i, range ((B.package (e ++ [true]) i).comp (S.placement e i).intoTower) ⊆
    range (B.into (eventuallyTrue (e ++ [false])))

section EmbeddingReads

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def liftInto {g : C(Y,Z)} (hg : IsEmbedding g) (f : C(X,Z))
    (h : range f ⊆ range g) : C(X,Y) := by
  let g' := hg.toHomeomorph
  exact ⟨fun x => g'.symm ⟨f x, h (mem_range_self x)⟩,
    g'.symm.continuous.comp (f.continuous.subtype_mk _)⟩

theorem liftInto_reads {g : C(Y,Z)} (hg : IsEmbedding g) (f : C(X,Z))
    (h : range f ⊆ range g) (x : X) : g (liftInto hg f h x) = f x :=
  congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ⟨f x, h (mem_range_self x)⟩)

theorem liftInto_embedding {g : C(Y,Z)} (hg : IsEmbedding g) {f : C(X,Z)} (hf : IsEmbedding f)
    (h : range f ⊆ range g) : IsEmbedding (liftInto hg f h) := by
  apply IsEmbedding.of_comp (liftInto hg f h).continuous g.continuous
  have hm : g ∘ liftInto hg f h = f := funext (liftInto_reads hg f h)
  rwa [hm]

def compareEmbeddings {f : C(X,Z)} {g : C(Y,Z)} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (h : range f = range g) : X ≃ₜ Y :=
  hf.toHomeomorph.trans ((Homeomorph.setCongr h).trans hg.toHomeomorph.symm)

theorem comparison_reads {f : C(X,Z)} {g : C(Y,Z)} (hf : IsEmbedding f) (hg : IsEmbedding g)
    (h : range f = range g) (x : X) : f x = g (compareEmbeddings hf hg h x) :=
  (congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr h) (hf.toHomeomorph x)))).symm

end EmbeddingReads
end Poincare4D.R10F.R41
