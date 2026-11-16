import B7AMap

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7A
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex childCount)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree
open Row4Design

theorem range_attach {n : ℕ} (s : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n) :
    range (CoreFramedTubeBridge.explicitAttachMap s count k) =
      range (ExplicitFiniteGeneratorTubes.tube s k) := by
  change range ((ExplicitFiniteGeneratorTubes.tube s k) ∘
    FiniteOuterCoordinates.torusCoordinates (count k)
      (ExplicitFiniteGeneratorTubes.radius s k) (ExplicitFiniteGeneratorTubes.radius_pos s k)) = _
  rw [range_comp, Homeomorph.range_coe, image_univ]

/-- The subtree outer marking is the original parent attaching solid torus. -/
theorem root_eq (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) :
    into Q a m '' range (rootMark (tree Q a) m) =
    range ((blockIn Q (m+1) 0 (Nat.zero_le _) a.1).comp
      (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
        (fun k => childCount Q 0 ⟨a.1,k⟩) a.2)) := by
  rw [← range_comp]
  let w := vertex Q a 0 (rootVertex (tree Q a))
  have hw : Q.children 0 w = a := vertex_mem Q a 0 _
  have he : ∀ p : RootTorus (tree Q a),
      into Q a m (rootMark (tree Q a) m p) =
        blockIn Q (m+1) 0 (by omega) (Q.children 0 w).1
          (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 w).1)
            (fun _ => Q.kinkCount 1 w) (Q.children 0 w).2 p) := by
    intro p
    change into Q a m (blockIn (tree Q a) m 0 (by omega) _ _) = _
    rw [into_block]
    apply Subtype.ext
    change nodeEmbedding Q 1 w
      (block ((tree Q a).sign 0 (rootVertex (tree Q a)))
        (FiniteCorrectedOuterMark.correctedMark ((tree Q a).sign 0 (rootVertex (tree Q a))) p)) = _
    rw [block_outer]
    exact node_trace Q 0 w p
  have hr : range (fun p => into Q a m (rootMark (tree Q a) m p)) =
      range (fun p : FiniteKinkPorts.OuterTorus (Q.kinkCount 1 w) =>
        blockIn Q (m+1) 0 (by omega) (Q.children 0 w).1
          (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 w).1)
            (fun _ => Q.kinkCount 1 w) (Q.children 0 w).2 p)) := by
    congr 1
    exact funext he
  change range (fun p => into Q a m (rootMark (tree Q a) m p)) = _
  rw [hr]
  change _ = range (fun p => blockIn Q (m+1) 0 (by omega) a.1
    (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
      (fun k => childCount Q 0 ⟨a.1,k⟩) a.2 p))
  rw [← hw]
  change range ((blockIn Q (m+1) 0 (by omega) (Q.children 0 w).1) ∘
      CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 w).1)
        (fun _ => Q.kinkCount 1 w) (Q.children 0 w).2) =
    range ((blockIn Q (m+1) 0 (by omega) (Q.children 0 w).1) ∘
      CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 w).1)
        (fun k => childCount Q 0 ⟨(Q.children 0 w).1,k⟩) (Q.children 0 w).2)
  rw [range_comp,range_comp,range_attach,range_attach]

section Height
open PlacementContract BlockSpineConstruction DifferentialGeometry.Topology
variable {n : ℕ} (s : Fin n → Bool)
theorem positive_height (a : PositiveBoundary s) : height s a.val = 1 := by
  rw [← (BlockSpineInstances.blockSpine s).boundary_eq a]
  exact height_product s a 1

theorem explicit_positive (count : Fin n → ℕ) (k : Fin n)
    (p : FiniteKinkPorts.OuterTorus (count k)) :
    CoreFramedTubeBridge.explicitAttachMap s count k p ∈ positiveFace s := by
  apply subset_closure
  constructor
  · exact ExplicitFiniteGeneratorTubes.tube_mem_boundary s k _
  · exact FiniteSpinesAssembly.actualMap_not_negative s _

theorem core_not_attach (count : Fin n → ℕ) (k : Fin n)
    (p : ActualCore s) : p.val ∉ range (CoreFramedTubeBridge.explicitAttachMap s count k) := by
  rintro ⟨q,hq⟩
  have h0 := height_core s p
  have h1 := positive_height s ⟨_,explicit_positive s count k q⟩
  change height s (CoreFramedTubeBridge.explicitAttachMap s count k q) = 1 at h1
  rw [hq] at h1
  linarith

theorem connecting_attach_normal_zero (q r : ℕ) (k l : Fin n)
    (hcount : k = l → q = r)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius r))
    (e : PositiveBoundary s)
    (he : e.val = CoreFramedTubeBridge.explicitAttachMap s (fun _ => r) l (z,GlobalPlumbingCore.normalZero))
    (t : unitInterval) (p : FiniteKinkPorts.OuterTorus q)
    (hp : (BlockSpineInstances.blockSpine s).cylinder
      (mappingCylinderProduct (BlockSpineInstances.blockSpine s).collapse (e,t)) =
      CoreFramedTubeBridge.explicitAttachMap s (fun _ => q) k p) :
    p.2 = GlobalPlumbingCore.normalZero := by
  have ht := height_product s e t
  have h1 := positive_height s ⟨_,explicit_positive s (fun _ => q) k p⟩
  change height s (CoreFramedTubeBridge.explicitAttachMap s (fun _ => q) k p) = 1 at h1
  change height s ((BlockSpineInstances.blockSpine s).cylinder
    (mappingCylinderProduct (BlockSpineInstances.blockSpine s).collapse (e,t))) = t.val at ht
  rw [hp,h1] at ht
  have ht1 : t = 1 := Subtype.ext ht.symm
  subst t
  have hb : (BlockSpineInstances.blockSpine s).cylinder
      (mappingCylinderProduct (BlockSpineInstances.blockSpine s).collapse (e,1)) = e.val :=
    (BlockSpineInstances.blockSpine s).boundary_eq e
  rw [hb,he] at hp
  have hkl : k = l := by
    by_contra h
    exact disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tubes s h)
      ⟨_,hp.symm⟩ ⟨_,rfl⟩
  have hqr := hcount hkl
  subst l
  subst r
  exact (congrArg Prod.snd ((CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap s (fun _ => q) k).injective hp)).symm

end Height

/-- Local connecting cylinder with its child-circle parametrization kept abstract. -/
def localConnecting {n : ℕ} (s : Fin n → Bool) (k : Fin n) (q : ℕ) :
    C(Metric.sphere (0 : ℂ) (FiniteKinkPorts.outerRadius q) × unitInterval,Block s) :=
  ⟨fun p => (BlockSpineInstances.blockSpine s).cylinder
    (DifferentialGeometry.Topology.mappingCylinderProduct
      (BlockSpineInstances.blockSpine s).collapse
      (⟨CoreFramedTubeBridge.explicitAttachMap s (fun _ => q) k
          (p.1,GlobalPlumbingCore.normalZero),
        explicit_positive s (fun _ => q) k (p.1,GlobalPlumbingCore.normalZero)⟩,p.2)),
    by fun_prop⟩

theorem connecting_local {T : LevelTree} {m : ℕ} (D : Spines T m)
    (hp : ∀ d v, D.block d v = BlockSpineInstances.blockSpine (T.sign d.val v))
    (d : Fin m) (a : PortIndex T d.val) :
    connecting D d a = localConnecting (T.sign d.val a.1) a.2 (childCount T d.val a) := by
  ext z
  change (D.block ⟨d.val,by omega⟩ a.1).cylinder
    (DifferentialGeometry.Topology.mappingCylinderProduct _ (D.edge d a z.1,z.2)) = _
  rw [hp]
  change (BlockSpineInstances.blockSpine _).cylinder
    (DifferentialGeometry.Topology.mappingCylinderProduct _ (D.edge d a z.1,z.2)) =
    (BlockSpineInstances.blockSpine _).cylinder
    (DifferentialGeometry.Topology.mappingCylinderProduct _ (_,z.2))
  apply congrArg (BlockSpineInstances.blockSpine _).cylinder
  apply congrArg (DifferentialGeometry.Topology.mappingCylinderProduct _)
  apply Prod.ext
  · apply Subtype.ext
    exact D.edge_eq d a z.1
  · rfl

/-- Every upper block stays in the first-level region selected by its root port. -/
theorem node_above_mem (Q : LevelTree) (d : ℕ) (v : Vertex Q (d+1))
    (x : NodeHandle Q (d+1) v) :
    nodeEmbedding Q (d+1) v x ∈ region Q 1 ((Q.children 0).symm (rootPortOf Q d v)) := by
  induction d with
  | zero =>
    change nodeEmbedding Q 1 v x ∈ range (nodeEmbedding Q 1 ((Q.children 0).symm (Q.children 0 v)))
    rw [(Q.children 0).symm_apply_apply]
    exact mem_range_self x
  | succ d ih =>
    exact ih (Q.children (d+1) v).1
      (cap (Q.sign (d+1) (Q.children (d+1) v).1) (Q.children (d+1) v).2 _ x)

theorem into_mem_region (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ)
    (x : Stage (tree Q a) m) :
    (into Q a m x).val ∈ region Q 1 ((Q.children 0).symm a) := by
  change handleIn Q a x.val ∈ range (nodeEmbedding Q 1 ((Q.children 0).symm a))
  rw [← root_vertex Q a]
  exact mem_range_self x.val

theorem block_port_of_mem_region (Q : LevelTree) (a : PortIndex Q 0) (d : ℕ)
    (v : Vertex Q (d+1)) (p : Block (Q.sign (d+1) v))
    (h : nodeBlock Q (d+1) v p ∈ region Q 1 ((Q.children 0).symm a)) :
    rootPortOf Q d v = a := by
  have hv := node_above_mem Q d v (block _ p)
  have he : (Q.children 0).symm (rootPortOf Q d v) = (Q.children 0).symm a := by
    by_contra hn
    exact disjoint_left.mp (disjoint_regions Q 1 hn) hv h
  exact (Q.children 0).symm.injective he

def coreRange (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (v : Vertex T d) : Set (Stage T m) :=
  range ((blockIn T m d hd v).comp (FiniteKinkCore.coreDisk (T.sign d v)))

def cylinderRange (T : LevelTree) (m d : ℕ) (hd : d ≤ m) (a : PortIndex T d) : Set (Stage T m) :=
  range ((blockIn T m d hd a.1).comp (localConnecting (T.sign d a.1) a.2 (childCount T d a)))

def modelSpine (T : LevelTree) (m : ℕ) (j : Fin (m+1)) : Set (Stage T m) :=
  (⋃ d : Fin (j.val+1), ⋃ v : Vertex T d.val, coreRange T m d.val (by omega) v) ∪
  (⋃ d : Fin j.val, ⋃ a : PortIndex T d.val, cylinderRange T m d.val (by omega) a)

theorem lowerSpine_model {T : LevelTree} {m : ℕ} (D : Spines T m)
    (hp : ∀ d v, D.block d v = BlockSpineInstances.blockSpine (T.sign d.val v))
    (j : Fin (m+1)) : lowerSpine D j = modelSpine T m j := by
  unfold lowerSpine modelSpine
  congr 1
  apply iUnion_congr; intro d
  apply iUnion_congr; intro a
  rw [connecting_local D hp]
  rfl

theorem image_coreRange (Q : LevelTree) (a : PortIndex Q 0) (m d : ℕ) (hd : d ≤ m)
    (v : Vertex (tree Q a) d) :
    into Q a m '' coreRange (tree Q a) m d hd v =
      coreRange Q (m+1) (d+1) (by omega) (vertex Q a d v) := by
  change into Q a m '' range (fun p => blockIn (tree Q a) m d hd v (FiniteKinkCore.coreDisk _ p)) =
    range (fun p => blockIn Q (m+1) (d+1) (by omega) _ (FiniteKinkCore.coreDisk _ p))
  rw [← range_comp]
  congr 1
  funext p
  exact into_block Q a m d hd v _

theorem image_cylinderRange (Q : LevelTree) (a : PortIndex Q 0) (m d : ℕ) (hd : d ≤ m)
    (p : PortIndex (tree Q a) d) :
    into Q a m '' cylinderRange (tree Q a) m d hd p =
      cylinderRange Q (m+1) (d+1) (by omega) (port Q a d p) := by
  change into Q a m '' range (fun z => blockIn (tree Q a) m d hd p.1
    (localConnecting _ p.2 (childCount (tree Q a) d p) z)) = _
  rw [← range_comp]
  have he : (fun z => into Q a m (blockIn (tree Q a) m d hd p.1
      (localConnecting _ p.2 (childCount (tree Q a) d p) z))) =
      (fun z => blockIn Q (m+1) (d+1) (by omega) (vertex Q a d p.1)
        (localConnecting _ p.2 (childCount (tree Q a) d p) z)) := by
    funext z; exact into_block Q a m d hd p.1 _
  change range (fun z => into Q a m (blockIn (tree Q a) m d hd p.1
      (localConnecting _ p.2 (childCount (tree Q a) d p) z))) = _
  rw [he]
  exact congrArg (fun q => range (fun z => blockIn Q (m+1) (d+1) (by omega) (vertex Q a d p.1)
    (localConnecting _ p.2 q z))) (childCount_eq Q a d p)

theorem root_core_not_region (Q : LevelTree) (w : Vertex Q 1)
    (p : PlacementContract.ActualCore (Q.sign 0 (Q.children 0 w).1)) :
    nodeBlock Q 0 (Q.children 0 w).1 p.val ∉ region Q 1 w := by
  intro h
  exact core_not_attach (Q.sign 0 (Q.children 0 w).1) (fun _ => Q.kinkCount 1 w)
    (Q.children 0 w).2 p ((node_overlap Q 0 w p.val).mp h)

/-- The portion of any root connecting cylinder inside a child belongs to that child's core. -/
theorem root_cylinder_in_core (Q : LevelTree) (m : ℕ) (w : Vertex Q 1)
    (k : Fin (Q.kinkCount 0 (Q.children 0 w).1))
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 0 ⟨(Q.children 0 w).1,k⟩)) × unitInterval)
    (h : nodeBlock Q 0 (Q.children 0 w).1
      (localConnecting (Q.sign 0 (Q.children 0 w).1) k _ z) ∈ region Q 1 w) :
    blockIn Q (m+1) 0 (by omega) (Q.children 0 w).1
      (localConnecting (Q.sign 0 (Q.children 0 w).1) k _ z) ∈ coreRange Q (m+1) 1 (by omega) w := by
  obtain ⟨p,hp⟩ := (node_overlap Q 0 w _).mp h
  have hn : p.2 = GlobalPlumbingCore.normalZero :=
    connecting_attach_normal_zero (Q.sign 0 (Q.children 0 w).1) (Q.kinkCount 1 w)
      (childCount Q 0 ⟨(Q.children 0 w).1,k⟩) (Q.children 0 w).2 k
      (by intro hk; rw [← hk]; unfold childCount; rw [(Q.children 0).symm_apply_apply])
      z.1 _ rfl z.2 p hp.symm
  have hc : FiniteCorrectedOuterMark.correctedMark (Q.sign 1 w) p ∈
      PlacementContract.ActualCore (Q.sign 1 w) := by
    rw [show p = (p.1,GlobalPlumbingCore.normalZero) from Prod.ext rfl hn]
    rw [FiniteCorrectedOuterMark.correctedMark_center]
    exact ⟨⟨p.1.val,Metric.sphere_subset_closedBall p.1.property⟩,
      FiniteKinkCore.core_outerCircle (Q.sign 1 w) p.1⟩
  obtain ⟨u,hu⟩ := hc
  refine ⟨u,?_⟩
  apply Subtype.ext
  change nodeBlock Q 1 w (FiniteKinkCore.coreDisk _ u) = _
  rw [hu]
  change nodeEmbedding Q 1 w (block _ (FiniteCorrectedOuterMark.correctedMark _ p)) = _
  rw [block_outer,node_trace,hp]
  rfl

set_option maxHeartbeats 300000 in
theorem coreRange_lift (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) (j : Fin (m+1))
    (d : ℕ) (hd : d ≤ j.val) (v : Vertex Q (d+1)) (hv : rootPortOf Q d v = a) :
    coreRange Q (m+1) (d+1) (by omega) v ⊆ into Q a m '' modelSpine (tree Q a) m j := by
  have hf : ∀ z : Fiber Q a d, coreRange Q (m+1) (d+1) (by omega) z.val ⊆
      into Q a m '' modelSpine (tree Q a) m j := by
    intro z
    obtain ⟨w,rfl⟩ := (vertexEquiv Q a d).surjective z
    rw [← image_coreRange Q a m d (by omega) w]
    apply image_mono
    intro x hx
    unfold modelSpine
    apply Or.inl
    apply mem_iUnion.mpr
    refine ⟨(⟨d,by omega⟩ : Fin (j.val+1)),?_⟩
    apply mem_iUnion.mpr
    change ∃ v : Vertex (tree Q a) d, x ∈ coreRange (tree Q a) m d (by omega) v
    exact ⟨w,hx⟩
  exact hf ⟨v,hv⟩

set_option maxHeartbeats 300000 in
theorem cylinderRange_lift (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) (j : Fin (m+1))
    (d : ℕ) (hd : d < j.val) (p : PortIndex Q (d+1)) (hv : rootPortOf Q d p.1 = a) :
    cylinderRange Q (m+1) (d+1) (by omega) p ⊆ into Q a m '' modelSpine (tree Q a) m j := by
  have hf : ∀ z : FiberPorts Q a d, cylinderRange Q (m+1) (d+1) (by omega) ⟨z.1.val,z.2⟩ ⊆
      into Q a m '' modelSpine (tree Q a) m j := by
    intro z
    obtain ⟨w,rfl⟩ := (portEquiv Q a d).surjective z
    change cylinderRange Q (m+1) (d+1) (by omega) (port Q a d w) ⊆ _
    rw [← image_cylinderRange Q a m d (by omega) w]
    apply image_mono
    intro x hx
    unfold modelSpine
    exact Or.inr (mem_iUnion.mpr ⟨(⟨d,hd⟩ : Fin j.val),mem_iUnion.mpr ⟨w,hx⟩⟩)
  exact hf ⟨⟨p.1,hv⟩,p.2⟩

set_option maxHeartbeats 300000 in
theorem image_modelSpine_subset (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) (j : Fin (m+1)) :
    into Q a m '' modelSpine (tree Q a) m j ⊆ modelSpine Q (m+1) ⟨j.val+1,by omega⟩ := by
  rintro x ⟨y,hy,rfl⟩
  unfold modelSpine at hy ⊢
  rcases hy with h | h
  · obtain ⟨d,hd⟩ := mem_iUnion.mp h
    obtain ⟨v,hv⟩ := mem_iUnion.mp hd
    have hx : into Q a m y ∈ into Q a m '' coreRange (tree Q a) m d.val (by omega) v := ⟨y,hv,rfl⟩
    rw [image_coreRange] at hx
    exact Or.inl (mem_iUnion.mpr ⟨(⟨d.val+1,by omega⟩ : Fin (j.val+2)),mem_iUnion.mpr ⟨vertex Q a d.val v,hx⟩⟩)
  · obtain ⟨d,hd⟩ := mem_iUnion.mp h
    obtain ⟨p,hp⟩ := mem_iUnion.mp hd
    have hx : into Q a m y ∈ into Q a m '' cylinderRange (tree Q a) m d.val (by omega) p := ⟨y,hp,rfl⟩
    rw [image_cylinderRange] at hx
    exact Or.inr (mem_iUnion.mpr ⟨(⟨d.val+1,by omega⟩ : Fin (j.val+1)),mem_iUnion.mpr ⟨port Q a d.val p,hx⟩⟩)

set_option maxHeartbeats 600000 in
theorem image_modelSpine_eq (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ) (j : Fin (m+1)) :
    into Q a m '' modelSpine (tree Q a) m j =
      range (into Q a m) ∩ modelSpine Q (m+1) ⟨j.val+1,by omega⟩ := by
  apply Subset.antisymm
  · rintro x ⟨y,hy,rfl⟩
    exact ⟨mem_range_self y,image_modelSpine_subset Q a m j ⟨y,hy,rfl⟩⟩
  · rintro x ⟨⟨y,rfl⟩,hx⟩
    have hreg := into_mem_region Q a m y
    unfold modelSpine at hx
    rcases hx with hc | hc
    · obtain ⟨⟨d,hd⟩,hc⟩ := mem_iUnion.mp hc
      change d < j.val+2 at hd
      cases d with
      | zero =>
        obtain ⟨v,p,hp⟩ := mem_iUnion.mp hc
        have hv : v = (Q.children 0 ((Q.children 0).symm a)).1 :=
          (FiniteBranchingPlumbingTower.rootVertex_unique Q v).trans
            (FiniteBranchingPlumbingTower.rootVertex_unique Q _).symm
        subst v
        have hm : nodeBlock Q 0 (Q.children 0 ((Q.children 0).symm a)).1
            (FiniteKinkCore.coreDisk _ p) ∈ region Q 1 ((Q.children 0).symm a) := by
          rw [show nodeBlock Q 0 (Q.children 0 ((Q.children 0).symm a)).1
            (FiniteKinkCore.coreDisk _ p) = (into Q a m y).val from congrArg Subtype.val hp]
          exact hreg
        exact False.elim (root_core_not_region Q ((Q.children 0).symm a)
          ⟨FiniteKinkCore.coreDisk _ p,mem_range_self p⟩ hm)
      | succ d =>
        obtain ⟨v,p,hp⟩ := mem_iUnion.mp hc
        have hm : nodeBlock Q (d+1) v (FiniteKinkCore.coreDisk _ p) ∈
            region Q 1 ((Q.children 0).symm a) := by
          rw [show nodeBlock Q (d+1) v (FiniteKinkCore.coreDisk _ p) =
            (into Q a m y).val from congrArg Subtype.val hp]
          exact hreg
        exact coreRange_lift Q a m j d (by omega) v
          (block_port_of_mem_region Q a d v _ hm) ⟨p,hp⟩
    · obtain ⟨⟨d,hd⟩,hc⟩ := mem_iUnion.mp hc
      change d < j.val+1 at hd
      cases d with
      | zero =>
        obtain ⟨⟨v,k⟩,z,hp⟩ := mem_iUnion.mp hc
        have hv : v = (Q.children 0 ((Q.children 0).symm a)).1 :=
          (FiniteBranchingPlumbingTower.rootVertex_unique Q v).trans
            (FiniteBranchingPlumbingTower.rootVertex_unique Q _).symm
        subst v
        have hm : nodeBlock Q 0 (Q.children 0 ((Q.children 0).symm a)).1
            (localConnecting _ k _ z) ∈ region Q 1 ((Q.children 0).symm a) := by
          rw [show nodeBlock Q 0 (Q.children 0 ((Q.children 0).symm a)).1
            (localConnecting _ k _ z) = (into Q a m y).val from congrArg Subtype.val hp]
          exact hreg
        have hh := root_cylinder_in_core Q m ((Q.children 0).symm a) k z hm
        have hh' := coreRange_lift Q a m j 0 (by omega) ((Q.children 0).symm a)
          ((Q.children 0).apply_symm_apply a) hh
        change blockIn Q (m+1) 0 (by omega) _ (localConnecting _ k _ z) = into Q a m y at hp
        rw [hp] at hh'
        exact hh'
      | succ d =>
        obtain ⟨p,z,hp⟩ := mem_iUnion.mp hc
        have hm : nodeBlock Q (d+1) p.1 (localConnecting _ p.2 _ z) ∈
            region Q 1 ((Q.children 0).symm a) := by
          rw [show nodeBlock Q (d+1) p.1 (localConnecting _ p.2 _ z) =
            (into Q a m y).val from congrArg Subtype.val hp]
          exact hreg
        exact cylinderRange_lift Q a m j d (by omega) p
          (block_port_of_mem_region Q a d p.1 _ hm) ⟨z,hp⟩

theorem spine_eq {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m+1))
    (hp : Poincare4D.Thm51Rows34.R2.BlockPin G) (a : PortIndex Q 0) (j : Fin (m+1)) :
    into Q a m '' lowerSpine (SpinesR3Assembly.finiteSpines (tree Q a) m) j =
      range (into Q a m) ∩ lowerSpine G.spines ⟨j.val+1,by omega⟩ := by
  rw [lowerSpine_model _ (by intros; rfl),lowerSpine_model G.spines hp]
  exact image_modelSpine_eq Q a m j

end Poincare4D.B7A
