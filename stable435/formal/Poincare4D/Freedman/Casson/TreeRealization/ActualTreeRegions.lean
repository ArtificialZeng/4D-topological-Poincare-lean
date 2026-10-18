import Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps
import Poincare4D.Freedman.Casson.TreeRealization.ComponentFibers
import Poincare4D.Freedman.Casson.TreeRealization.ActualTreeEnds

/-! Arbitrary finite branching is realized by actual signed filling caps.
The regions are literal ranges of compositions of the proved cap embeddings;
there is no shrinking, point-fibre, framing or recognition assumption. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonDesignRealization.ArbitraryTree
open Set Metric Topology Function
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower
open ArbitraryFinite (CompactHandle)
open CoreFramedTubeBridge (explicitAttachMap)

abbrev RootHandle (T : LevelTree) := CompactHandle (T.kinkCount 0 (rootVertex T))
abbrev NodeHandle (T : LevelTree) (d : ℕ) (v : Vertex T d) := CompactHandle (T.kinkCount d v)

/-- The map at each vertex is recursively the actual edge cap followed by
its already embedded parent. It never chooses a geometric region. -/
def nodeEmbedding (T : LevelTree) :
    (d : ℕ) → (v : Vertex T d) → C(NodeHandle T d v,RootHandle T)
  | 0,v => by
    have hv := rootVertex_unique T v
    subst v
    exact ContinuousMap.id _
  | d+1,v => (nodeEmbedding T d (T.children d v).1).comp
    (cap (T.sign d (T.children d v).1) (T.children d v).2 (T.kinkCount (d+1) v))

theorem isClosedEmbedding_nodeEmbedding (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    IsClosedEmbedding (nodeEmbedding T d v) := by
  induction d with
  | zero =>
    have hv := rootVertex_unique T v
    subst v
    exact (Homeomorph.refl _).isClosedEmbedding
  | succ d ih =>
    exact (ih _).comp (isClosedEmbedding_cap _ _ _)

/-- Each defining region is the complete actual node handle image. -/
def region (T : LevelTree) (d : ℕ) (v : Vertex T d) : Set (RootHandle T) :=
  range (nodeEmbedding T d v)

theorem region_nested (T : LevelTree) (d : ℕ) (v : Vertex T (d+1)) :
    region T (d+1) v ⊆ region T d (CassonGeometricControl.parent T d v) := by
  rintro x ⟨p,rfl⟩
  exact ⟨cap (T.sign d (T.children d v).1) (T.children d v).2 (T.kinkCount (d+1) v) p,rfl⟩

theorem disjoint_regions (T : LevelTree) (d : ℕ) :
    Pairwise (fun v w : Vertex T d => Disjoint (region T d v) (region T d w)) := by
  induction d with
  | zero =>
    intro v w hvw
    exact False.elim (hvw ((rootVertex_unique T v).trans (rootVertex_unique T w).symm))
  | succ d ih =>
    intro v w hvw
    by_cases hp : (T.children d v).1 = (T.children d w).1
    · rw [disjoint_left]
      rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
      change nodeEmbedding T d (T.children d w).1
        (cap (T.sign d (T.children d w).1) (T.children d w).2 (T.kinkCount (d+1) w) y) =
        nodeEmbedding T d (T.children d v).1
        (cap (T.sign d (T.children d v).1) (T.children d v).2 (T.kinkCount (d+1) v) x) at hy
      generalize hev : T.children d v = ev at hp hy
      generalize hew : T.children d w = ew at hp hy
      rcases ev with ⟨p,k⟩
      rcases ew with ⟨q,l⟩
      dsimp only at hp hy
      subst q
      have hkl : k ≠ l := by
        intro hkl
        subst l
        exact hvw ((T.children d).injective (hev.trans hew.symm))
      exact disjoint_left.mp (disjoint_caps (T.sign d p) hkl
        (T.kinkCount (d+1) v) (T.kinkCount (d+1) w)) ⟨x,rfl⟩
          ⟨y,(isClosedEmbedding_nodeEmbedding T d p).injective hy⟩
    · exact (ih hp).mono (region_nested T d v) (region_nested T d w)

private theorem connected_nodeHandle (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    ConnectedSpace (NodeHandle T d v) := by
  let : ConnectedSpace (closedBall (0:ℂ) (FiniteKinkPorts.outerRadius (T.kinkCount d v))) :=
    Subtype.connectedSpace (Metric.isConnected_closedBall
      (x := (0:ℂ)) (FiniteKinkPorts.outerRadius_pos _).le)
  let : ConnectedSpace (closedBall (0:ℂ) normalRadius) :=
    Subtype.connectedSpace (Metric.isConnected_closedBall
      (x := (0:ℂ)) (show 0≤normalRadius by norm_num [normalRadius]))
  infer_instance

theorem isConnected_region (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    IsConnected (region T d v) := by
  let := connected_nodeHandle T d v
  exact isConnected_range (nodeEmbedding T d v).continuous

/-- All five decomposition axioms are produced from the original arbitrary
LevelTree's actual signed caps. Branch intersections remain whole continua. -/
def actualRegions (T : LevelTree) :
    CassonDecompositionEnds.Regions (CassonGeometricControl.parent T) (RootHandle T) where
  region := region T
  compact := fun d v => isCompact_range (nodeEmbedding T d v).continuous
  nonempty := fun d v => (isConnected_region T d v).nonempty
  nested := region_nested T
  disjoint := disjoint_regions T

def nodeBlock (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    C(FiniteKinkPlumbing.Space (T.sign d v),RootHandle T) :=
  (nodeEmbedding T d v).comp (block (T.sign d v))

theorem isClosedEmbedding_nodeBlock (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    IsClosedEmbedding (nodeBlock T d v) :=
  (isClosedEmbedding_nodeEmbedding T d v).comp (isClosedEmbedding_block (T.sign d v))

/-- Exact complete attaching trace at every edge and depth, with all complex
normal parameters and the child's original base radius. -/
theorem node_trace (T : LevelTree) (d : ℕ) (v : Vertex T (d+1))
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) v)) :
    nodeEmbedding T (d+1) v (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2) =
      nodeBlock T d (T.children d v).1
        (explicitAttachMap (T.sign d (T.children d v).1)
          (fun _ => T.kinkCount (d+1) v) (T.children d v).2 a) :=
  congrArg (nodeEmbedding T d (T.children d v).1) (cap_trace _ _ _ a)

/-- The whole parent block meets its actual child exactly on the entire
prescribed solid torus, not merely on the generator circle. -/
theorem node_overlap (T : LevelTree) (d : ℕ) (v : Vertex T (d+1))
    (p : FiniteKinkPlumbing.Space (T.sign d (T.children d v).1)) :
    nodeBlock T d (T.children d v).1 p ∈ region T (d+1) v ↔
      p ∈ range (explicitAttachMap (T.sign d (T.children d v).1)
        (fun _ => T.kinkCount (d+1) v) (T.children d v).2) := by
  rw [←block_mem_cap_iff]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,(isClosedEmbedding_nodeEmbedding T d (T.children d v).1).injective hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,congrArg (nodeEmbedding T d (T.children d v).1) hx⟩

/-- Each region is its literal signed parent block together with all actual
successor caps; the successor incidence is the original tree bijection. -/
theorem region_layer_cover (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    region T d v = range (nodeBlock T d v) ∪
      ⋃ k : Fin (T.kinkCount d v), region T (d+1) ((T.children d).symm ⟨v,k⟩) := by
  apply Subset.antisymm
  · rintro x ⟨p,rfl⟩
    let count : Fin (T.kinkCount d v) → ℕ :=
      fun k => T.kinkCount (d+1) ((T.children d).symm ⟨v,k⟩)
    have hp : p ∈ range (block (T.sign d v)) ∪ ⋃ k,range (cap (T.sign d v) k (count k)) := by
      rw [block_caps_cover]; trivial
    rcases hp with ⟨q,rfl⟩ | hp
    · exact Or.inl ⟨q,rfl⟩
    · right
      obtain ⟨k,q,hq⟩ := mem_iUnion.mp hp
      refine mem_iUnion.mpr ⟨k,q,?_⟩
      change nodeEmbedding T d ((T.children d) ((T.children d).symm ⟨v,k⟩)).1
        (cap (T.sign d ((T.children d) ((T.children d).symm ⟨v,k⟩)).1)
          ((T.children d) ((T.children d).symm ⟨v,k⟩)).2 (count k) q) = _
      have he : T.children d ((T.children d).symm ⟨v,k⟩) = ⟨v,k⟩ :=
        (T.children d).apply_symm_apply ⟨v,k⟩
      rw [he]
      exact congrArg (nodeEmbedding T d v) hq
  · intro x hx
    rcases hx with ⟨p,rfl⟩ | hx
    · exact ⟨block (T.sign d v) p,rfl⟩
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      simpa only [CassonGeometricControl.parent,Equiv.apply_symm_apply] using
        region_nested T d ((T.children d).symm ⟨v,k⟩) hk

/-- The entire branch component is compact and connected; no point-fibre
condition is introduced when the actual regions enter the quotient theory. -/
theorem isConnected_branchFiber (T : LevelTree) (b : CassonGeometricControl.End T) :
    IsConnected ((actualRegions T).branchFiber b) :=
  (actualRegions T).isConnected_branchFiber (isConnected_region T) b


/-- The original root torus, with its complete closed normal disk. -/
def rootOuter (T : LevelTree)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T))) : RootHandle T :=
  (⟨a.1,sphere_subset_closedBall a.1.property⟩,a.2)

/-- No point of the retained original root marking is in the end continuum. -/
theorem rootOuter_not_mem_limit (T : LevelTree)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T))) :
    rootOuter T a ∉ (actualRegions T).limitSet := by
  intro h
  obtain ⟨v,x,hx⟩ := mem_iUnion.mp (mem_iInter.mp h 1)
  change nodeEmbedding T 0 (T.children 0 v).1
    (cap (T.sign 0 (T.children 0 v).1) (T.children 0 v).2 (T.kinkCount 1 v) x) =
      rootOuter T a at hx
  generalize hev : T.children 0 v = ev at hx
  rcases ev with ⟨p,k⟩
  have hp := rootVertex_unique T p
  subst p
  change cap (T.sign 0 (rootVertex T)) k (T.kinkCount 1 v) x = rootOuter T a at hx
  exact outer_not_mem_cap (T.sign 0 (rootVertex T)) k (T.kinkCount 1 v) a ⟨x,hx⟩

/-- The actual quotient retains every original root normal parameter injectively. -/
theorem quotient_rootOuter_injective (T : LevelTree) :
    Injective (fun a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T)) =>
      (actualRegions T).quotientMap (rootOuter T a)) := by
  intro a b hab
  have he : rootOuter T a = rootOuter T b :=
    ((actualRegions T).singleton_off_limit (rootOuter_not_mem_limit T b) _).mp hab
  exact Prod.ext (Subtype.ext (congrArg (fun p : RootHandle T => (p.1:ℂ)) he))
    (congrArg (fun p : RootHandle T => p.2) he)

end Poincare4D.CassonDesignRealization.ArbitraryTree
