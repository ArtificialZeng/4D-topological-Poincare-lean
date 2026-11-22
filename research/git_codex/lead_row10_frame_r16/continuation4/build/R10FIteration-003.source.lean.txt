import R10FPlacementFamily
import R10FShrinkingRead

/-! Finite relative iteration in the actual corrected host. Domains are the
canonical exterior and cap sets at depths 5, 11, 17, and so on. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 PlacementContractR4
open JointAssociationR4 (finiteInKR4)
open Thm51Rows34 (InternalTower castTorus)

abbrev chunkDepth (n : ℕ) := 6*n+5
abbrev sourceHost (Q : LevelTree) (hQ : CoreCassonTarget.NoTerminalVertices Q) :=
  R4NonVacuity.actualGeometricTower5 Q hQ

theorem sourceHostPin (Q : LevelTree) (hQ : CoreCassonTarget.NoTerminalVertices Q) :
    Thm51Rows34.R2.BlockPin (sourceHost Q hQ) :=
  SpinesR3Assembly.finiteSpines_block Q 5

variable {Q : LevelTree} {hQ : CoreCassonTarget.NoTerminalVertices Q}

structure IterationData (P : PlacementFamilyLeaf) (E : RelativeEngulfingLeaf P)
    (Q : LevelTree) (hQ : CoreCassonTarget.NoTerminalVertices Q) where
  tree : LevelTree
  infinite : CoreCassonTarget.NoTerminalVertices tree
  finite : ∀ n, C(Stage tree (chunkDepth n), Stage Q 5)
  finite_embedding : ∀ n, IsEmbedding (finite n)
  firstChart : Stage tree 5 ≃ₜ Stage (placed P (sourceHost Q hQ) (sourceHostPin Q hQ)).tree 5
  initial : ∀ x, finite 0 x = (engulf P E (sourceHost Q hQ) (sourceHostPin Q hQ) 1 (by norm_num)).move
    ((placed P (sourceHost Q hQ) (sourceHostPin Q hQ)).into.into
      (stageMap (placed P (sourceHost Q hQ) (sourceHostPin Q hQ)).tree (by decide : 5 ≤ 12) (firstChart x)))
  initial_spines : ∀ j : Fin 3,
    (fun x => stageMap (placed P (sourceHost Q hQ) (sourceHostPin Q hQ)).tree (by decide : 5 ≤ 12) (firstChart x)) ''
        lowerSpine (ActualStableStage.definingData tree infinite).spines ⟨j.val, by omega⟩ =
      lowerSpine (placed P (sourceHost Q hQ) (sourceHostPin Q hQ)).tower.spines ⟨j.val, by omega⟩
  root : PlacementContract.RootCoordinates Q tree
  root_read : ∀ a, finite 0 (rootMark tree 5 (root.full a)) = rootMark Q 5 a
  occurrence : ∀ n, Vertex tree (chunkDepth n + 1) → BallOccurrence P E Q
  coherent : ∀ n m (h : n ≤ m) x,
    finite m (stageMap tree (by dsimp [chunkDepth]; omega : chunkDepth n ≤ chunkDepth m) x) = finite n x

namespace IterationData

variable {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P} (I : IterationData P E Q hQ)

abbrev defining := ActualStableStage.definingData I.tree I.infinite
abbrev cell (n : ℕ) (v : Vertex I.tree (chunkDepth n + 1)) :=
  I.defining.q '' I.defining.region (chunkDepth n) v

def graph (n : ℕ) : Set (I.defining.K × Stage Q 5) :=
  range (fun x : Stage I.tree (chunkDepth n) => (finiteInKR4 I.defining (chunkDepth n) x, I.finite n x)) ∪
    ⋃ v, I.cell n v ×ˢ (I.occurrence n v).ballImage

theorem cell_compact (n : ℕ) (v : Vertex I.tree (chunkDepth n + 1)) :
    IsCompact (I.cell n v) :=
  (I.defining.compact (chunkDepth n) v).image I.defining.q.continuous

theorem graph_closed (n : ℕ) : IsClosed (I.graph n) := by
  let : T2Space I.defining.K := (retainedGeometryR4_explicit I.infinite).some.hausdorff
  apply IsCompact.isClosed
  apply IsCompact.union
  · exact isCompact_range ((finiteInKR4 I.defining (chunkDepth n)).continuous.prodMk (I.finite n).continuous)
  · exact isCompact_iUnion fun v => (I.cell_compact n v).prod (I.occurrence n v).ballImage_compact

theorem graph_total (n : ℕ) (x : I.defining.K) : ∃ y, (x,y) ∈ I.graph n := by
  induction x using Quot.ind with
  | _ a =>
    change ∃ y, (I.defining.q a,y) ∈ I.graph n
    by_cases h : a ∈ ⋃ v, interior (I.defining.region (chunkDepth n) v)
    · obtain ⟨v, hv⟩ := mem_iUnion.mp h
      obtain ⟨y, hy⟩ := (I.occurrence n v).ballImage_nonempty
      exact ⟨y, Or.inr (mem_iUnion.mpr ⟨v, ⟨⟨a, interior_subset hv, rfl⟩, hy⟩⟩)⟩
    · let k := (I.defining.finiteModel (chunkDepth n)).symm ⟨a,h⟩
      have hk : finiteInKR4 I.defining (chunkDepth n) k = I.defining.q a :=
        congrArg (fun p => I.defining.q p.val) ((I.defining.finiteModel (chunkDepth n)).apply_symm_apply ⟨a,h⟩)
      exact ⟨I.finite n k, Or.inl ⟨k, Prod.ext hk rfl⟩⟩

end IterationData

/-- The successive finite charts and actual transported engulfing balls.
The tests are on finitely indexed carriers, before taking the intersection. -/
structure IterationControl {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P}
    (I : IterationData P E Q hQ) : Prop where
  upper_read : ∀ n v,
    I.finite (n+1) '' {x | finiteInKR4 I.defining (chunkDepth (n+1)) x ∈ I.cell n v} =
      (I.occurrence n v).upperImage
  graph_step : ∀ n, I.graph (n+1) ⊆ I.graph n
  shrinking : ∀ x ε, 0 < ε → ∃ n, ∀ y z,
    (x,y) ∈ I.graph n → (x,z) ∈ I.graph n → dist y z < ε
  separation : ∀ x x' : I.defining.K, x ≠ x' → ∃ n, ∀ y,
    (x,y) ∈ I.graph n → (x',y) ∉ I.graph n

def IterationData.reads {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P}
    (I : IterationData P E Q hQ) (C : IterationControl I) : FiniteReads I.defining.K (Stage Q 5) where
  graph := I.graph
  closed := I.graph_closed
  nested := antitone_nat_of_succ_le C.graph_step
  total := I.graph_total
  small := C.shrinking
  separates := C.separation

theorem IterationData.finite_read {P : PlacementFamilyLeaf} {E : RelativeEngulfingLeaf P}
    (I : IterationData P E Q hQ) (C : IterationControl I) (n : ℕ) (x : Stage I.tree (chunkDepth n)) :
    (I.reads C).read (finiteInKR4 I.defining (chunkDepth n) x) = I.finite n x := by
  apply (I.reads C).read_of_cofinal _ _ n
  intro m hm
  have h : chunkDepth n ≤ chunkDepth m := by dsimp [chunkDepth]; omega
  let k := stageMap I.tree h x
  have hk : finiteInKR4 I.defining (chunkDepth m) k = finiteInKR4 I.defining (chunkDepth n) x :=
    ActualStableStage.finitePoint_stageMap I.infinite h x
  exact Or.inl ⟨k, Prod.ext hk (I.coherent n m hm x)⟩

end Poincare4D.R10F.R41
