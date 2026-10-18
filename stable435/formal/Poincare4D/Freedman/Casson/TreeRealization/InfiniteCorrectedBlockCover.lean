import Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions
import Poincare4D.Freedman.Casson.TreeRealization.FiniteCorrectedWindows

/-! The actual original blocks form a locally finite closed cover away from
the whole cap limit. No continuum is replaced by a singleton in the handle. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected
open Set Metric Topology Function
open FiniteBranchingPlumbingTower
open ArbitraryFinite (CompactHandle)
open CoreFramedTubeBridge

/-- Two successive cap layers cannot meet the entire original parent block. -/
theorem block_ne_two_caps {n q : ℕ} (sign : Fin n → Bool) (k : Fin n)
    (childSign : Fin q → Bool) (l : Fin q) (r : ℕ)
    (p : FiniteKinkPlumbing.Space sign) (x : CompactHandle r) :
    block sign p ≠ cap sign k q (cap childSign l r x) := by
  intro h
  obtain ⟨a,ha⟩ := (block_mem_cap_iff sign k q p).mp ⟨cap childSign l r x,h.symm⟩
  have ht : cap sign k q (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) = block sign p :=
    (cap_trace sign k q a).trans (congrArg (block sign) ha)
  have he := (isClosedEmbedding_cap sign k q).injective (h.symm.trans ht.symm)
  exact outer_not_mem_cap childSign l r a ⟨x,he⟩

def levelSet (T : LevelTree) (d : ℕ) : Set (RootHandle T) := ⋃ v,region T d v

theorem isClosed_levelSet (T : LevelTree) (d : ℕ) : IsClosed (levelSet T d) :=
  (isCompact_iUnion fun v => (actualRegions T).compact d v).isClosed

theorem antitone_levelSet (T : LevelTree) : Antitone (levelSet T) := by
  apply antitone_nat_of_succ_le
  intro d x hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨CassonGeometricControl.parent T d v,region_nested T d v hv⟩

/-- A whole depth-d original block misses every depth-(d+2) cap. -/
theorem block_not_mem_two_levels (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    nodeBlock T d v p ∉ levelSet T (d+2) := by
  intro h
  obtain ⟨w,x,hx⟩ := mem_iUnion.mp h
  change nodeEmbedding T d (T.children d (T.children (d+1) w).1).1
    (cap (T.sign d (T.children d (T.children (d+1) w).1).1)
      (T.children d (T.children (d+1) w).1).2
      (T.kinkCount (d+1) (T.children (d+1) w).1)
      (cap (T.sign (d+1) (T.children (d+1) w).1) (T.children (d+1) w).2
        (T.kinkCount (d+2) w) x)) = nodeEmbedding T d v (block (T.sign d v) p) at hx
  generalize hew : T.children (d+1) w = ew at hx
  rcases ew with ⟨u,l⟩
  generalize heu : T.children d u = eu at hx
  rcases eu with ⟨v',k⟩
  by_cases hv : v'=v
  · subst v'
    exact block_ne_two_caps (T.sign d v) k (T.sign (d+1) u) l
      (T.kinkCount (d+2) w) p x
      ((isClosedEmbedding_nodeEmbedding T d v).injective hx).symm
  · exact disjoint_left.mp (disjoint_regions T d hv)
      ⟨cap (T.sign d v') k (T.kinkCount (d+1) u)
        (cap (T.sign (d+1) u) l (T.kinkCount (d+2) w) x),hx⟩
      ⟨block (T.sign d v) p,rfl⟩

theorem block_not_mem_limit (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    nodeBlock T d v p ∉ (actualRegions T).limitSet := by
  intro h
  exact block_not_mem_two_levels T d v p (mem_iInter.mp h (d+2))

theorem exists_block_of_not_mem_level (T : LevelTree) {x : RootHandle T} (n : ℕ)
    (hx : x ∉ levelSet T n) : ∃ d, ∃ v : Vertex T d, ∃ p : FiniteKinkPlumbing.Space (T.sign d v), nodeBlock T d v p=x := by
  induction n with
  | zero =>
    exact False.elim (hx (mem_iUnion.mpr ⟨rootVertex T,⟨x,rfl⟩⟩))
  | succ n ih =>
    by_cases hn : x ∈ levelSet T n
    · obtain ⟨v,hv⟩ := mem_iUnion.mp hn
      rw [region_layer_cover] at hv
      rcases hv with ⟨p,hp⟩ | hv
      · exact ⟨n,v,p,hp⟩
      · obtain ⟨k,hk⟩ := mem_iUnion.mp hv
        exact False.elim (hx (mem_iUnion.mpr ⟨(T.children n).symm ⟨v,k⟩,hk⟩))
    · exact ih hn

abbrev Complement (T : LevelTree) := ((actualRegions T).limitSetᶜ : Set (RootHandle T))
abbrev Index (T : LevelTree) := Σ d,Vertex T d
abbrev BlockSum (T : LevelTree) := Σ a : Index T,FiniteKinkPlumbing.Space (T.sign a.1 a.2)

def blockMap (T : LevelTree) (a : Index T) :
    C(FiniteKinkPlumbing.Space (T.sign a.1 a.2),Complement T) :=
  ⟨fun p => ⟨nodeBlock T a.1 a.2 p,block_not_mem_limit T a.1 a.2 p⟩,
    (nodeBlock T a.1 a.2).continuous.subtype_mk _⟩

theorem isClosedEmbedding_blockMap (T : LevelTree) (a : Index T) :
    IsClosedEmbedding (blockMap T a) :=
  (blockMap T a).continuous.isClosedEmbedding (fun _ _ h =>
    (isClosedEmbedding_nodeBlock T a.1 a.2).injective (congrArg Subtype.val h))

def evaluation (T : LevelTree) : C(BlockSum T,Complement T) :=
  ⟨fun x => blockMap T x.1 x.2,continuous_sigma fun a => (blockMap T a).continuous⟩

theorem surjective_evaluation (T : LevelTree) : Surjective (evaluation T) := by
  intro x
  have hn : ∃ n,x.val ∉ levelSet T n := by
    by_contra h
    exact x.property (mem_iInter.mpr (fun n => not_not.mp (not_exists.mp h n)))
  obtain ⟨n,hn⟩ := hn
  obtain ⟨d,v,p,hp⟩ := exists_block_of_not_mem_level T n hn
  exact ⟨⟨⟨d,v⟩,p⟩,Subtype.ext hp⟩

theorem blocks_cover (T : LevelTree) : ⋃ a : Index T,range (blockMap T a)=univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨⟨a,p⟩,hp⟩ := surjective_evaluation T x
  exact mem_iUnion.mpr ⟨a,⟨p,hp⟩⟩

/-- Off the residual, a real open neighbourhood sees only finitely many levels. -/
theorem locallyFinite_blocks (T : LevelTree) :
    LocallyFinite (fun a : Index T => range (blockMap T a)) := by
  intro x
  have hn : ∃ n,x.val ∉ levelSet T n := by
    by_contra h
    exact x.property (mem_iInter.mpr (fun n => not_not.mp (not_exists.mp h n)))
  obtain ⟨n,hn⟩ := hn
  let V : Set (Complement T) := Subtype.val ⁻¹' (levelSet T n)ᶜ
  have ho : IsOpen V := (isClosed_levelSet T n).isOpen_compl.preimage continuous_subtype_val
  refine ⟨V,ho.mem_nhds hn,?_⟩
  have hf := Set.finite_range (fun a : Σ d : Fin n,Vertex T d => (⟨a.1.val,a.2⟩ : Index T))
  apply hf.subset
  rintro ⟨d,v⟩ ⟨y,⟨p,hp⟩,hy⟩
  have hd : d<n := by
    by_contra hd
    apply hy
    rw [←hp]
    exact antitone_levelSet T (Nat.le_of_not_gt hd)
      (mem_iUnion.mpr ⟨v,⟨block (T.sign d v) p,rfl⟩⟩)
  exact ⟨⟨⟨d,hd⟩,v⟩,rfl⟩

end Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected
