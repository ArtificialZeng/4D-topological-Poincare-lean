import CorrectedPresentationTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CorrectedPresentation
open Set Metric Topology
open FiniteBranchingPlumbingTower
open CassonDesignRealization

 def topologicalData (T : LevelTree) : TopologicalDefiningData T where
  region := definingRegion T
  compact n v := (ArbitraryTree.actualRegions T).compact (n+1) v
  nonempty n v := (ArbitraryTree.actualRegions T).nonempty (n+1) v
  nested n v := ArbitraryTree.region_nested T (n+1) v
  disjoint n := (ArbitraryTree.actualRegions T).disjoint (n+1)
  layer n v := ArbitraryTree.region_layer_cover T (n+1) v

 theorem topologicalDataTarget_holds : topologicalDataTarget := fun T => ⟨topologicalData T,rfl⟩

 theorem root_region (T : LevelTree) : ArbitraryTree.region T 0 (rootVertex T) = univ := by
  apply eq_univ_of_forall
  intro x
  exact ⟨x,rfl⟩

 theorem mem_root_region (T : LevelTree) (x : Handle T) :
    x ∈ (ArbitraryTree.actualRegions T).region 0 (rootVertex T) := by
  change x ∈ ArbitraryTree.region T 0 (rootVertex T)
  rw [root_region]
  trivial

 theorem limitSet_eq (T : LevelTree) : limitSet T = (ArbitraryTree.actualRegions T).limitSet := by
  ext x
  constructor
  · intro hx
    apply mem_iInter.mpr
    intro n
    cases n with
    | zero => exact mem_iUnion.mpr ⟨rootVertex T,mem_root_region T x⟩
    | succ n => exact mem_iInter.mp hx n
  · intro hx
    exact mem_iInter.mpr fun n => mem_iInter.mp hx (n+1)

 theorem relation_iff (T : LevelTree) (x y : Handle T) :
    (ArbitraryTree.actualRegions T).Related x y ↔ relation T x y := by
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr fun n => h (n+1)
  · rintro (h | h)
    · exact Or.inl h
    · right
      intro n
      cases n with
      | zero => exact ⟨rootVertex T,mem_root_region T x,mem_root_region T y⟩
      | succ n => exact h n

/-- The region formula of a future full defining datum identifies its relation. -/
 theorem definingData_relation_eq {T : LevelTree} (D : PlacementContractR3.SBDefiningData T)
    (hregion : D.region = definingRegion T) : D.relation = relation T := by
  funext x y
  unfold PlacementContractR3.SBDefiningData.relation relation
  rw [hregion]

 theorem definingData_limitSet_eq {T : LevelTree} (D : PlacementContractR3.SBDefiningData T)
    (hregion : D.region = definingRegion T) : D.limitSet = limitSet T := by
  unfold PlacementContractR3.SBDefiningData.limitSet limitSet
  rw [hregion]

/-- The accepted block witnesses at the same original node index. -/
 theorem accepted_block_witness (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    (FiniteSpinesAssembly.allNodeSpines T).block d v = BlockSpineInstances.blockSpine (T.sign d v) :=
  FiniteSpinesAssembly.allNodeSpines_block T d v

end Poincare4D.CorrectedPresentation
