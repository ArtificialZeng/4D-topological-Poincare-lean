import B7RootThinning

/-! Exact matching sets for the original root block and the adjusted children. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.B7Thinning
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex)
open PlacementContractR3 (Stage blockIn GeometricTower rootMark physicalBoundary blockBoundary)
open PlacementContract (negativeFace positiveFace Block)
open SmoothStageLead SeamCompression B7BBranch Row4Design
open Thm51Rows34 (castTorus)
open Thm51Rows34.R2 (BlockPin)
open CassonDesignRealization.ArbitraryTree (nodeBlock region node_overlap)
open GlobalSelfPlumbing (normalRadius)

variable {Q : LevelTree}

def oldAttach (Q : LevelTree) (k : RootPort Q) : Set (Stage Q 3) :=
  range (fun p => rootIn Q (rootAttach Q k p).val)

def newAttach (Q : LevelTree) (lam : PortIndex Q 0 → ℝ)
    (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1) (k : RootPort Q) : Set (Stage Q 3) :=
  range (fun p => rootIn Q (rootAttach Q k (compressMark (lam (rootPort Q k)) (hp _) (hl _) p)).val)

private theorem rootAttach_not_negative (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
    (rootAttach Q k p).val ∉ negativeFace (RootSign Q) :=
  FiniteSpinesAssembly.actualMap_not_negative _ _

private theorem root_attach_eq_same_port {k j : RootPort Q}
    {p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))}
    {q : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q j))}
    (he : (rootAttach Q k p).val = (rootAttach Q j q).val) : k = j := by
  by_contra hn
  exact disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tubes (RootSign Q) hn)
    ⟨_,rfl⟩ ⟨_,he.symm⟩

private theorem port_overlap {w : FiniteBranchingPlumbingTower.Vertex Q 1}
    (a : PortIndex Q 0) (ha : Q.children 0 w = a) (p : Block (Q.sign 0 a.1)) :
    nodeBlock Q 0 a.1 p ∈ region Q 1 w ↔
      p ∈ range (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
        (fun _ => Q.kinkCount 1 w) a.2) := by
  subst a
  exact node_overlap Q 0 w p

/-- The entire original branch meets the original root in its actual full attaching disk. -/
theorem original_root_branch_overlap (k : RootPort Q) :
    range (rootIn Q) ∩ branchSet Q 2 (rootPort Q k) = oldAttach Q k := by
  ext y
  constructor
  · rintro ⟨⟨p,rfl⟩,hy⟩
    have hy' : rootIn Q p ∈ range (B7A.into Q (rootPort Q k) 2) := by
      rwa [B7A.into_range]
    obtain ⟨b,hb⟩ := hy'
    let w := (Q.children 0).symm (rootPort Q k)
    have hr : nodeBlock Q 0 (rootVertex Q) p ∈ region Q 1 w := by
      change (rootIn Q p).val ∈ _
      exact congrArg Subtype.val hb ▸ B7A.into_mem_region Q (rootPort Q k) 2 b
    obtain ⟨z,hz⟩ := (port_overlap (rootPort Q k) ((Q.children 0).apply_symm_apply _) p).1 hr
    exact ⟨z,congrArg (rootIn Q) hz⟩
  · rintro ⟨z,rfl⟩
    refine ⟨mem_range_self _,?_⟩
    change rootIn Q (rootAttach Q k z).val ∈ branchSet Q 2 (rootPort Q k)
    rw [rootAttach_stage]
    exact mem_iUnion.mpr ⟨(0 : Fin 3), mem_iUnion.mpr ⟨_,mem_iUnion.mpr
      ⟨seamPort_theorem42RootSeam Q (rootPort Q k),_,rfl⟩⟩⟩

private theorem childMark_mem_branch (s : SeamIndex Q 3) (p : FiniteKinkPorts.OuterTorus s.count) :
    s.childMark p ∈ branchSet Q 2 (seamPort s) :=
  mem_iUnion.mpr ⟨⟨s.d,s.hd⟩,mem_iUnion.mpr ⟨s.w,mem_iUnion.mpr ⟨rfl,_,rfl⟩⟩⟩

theorem original_rootMark_physical (p : PlacementContractR3.RootTorus Q) :
    rootMark Q 3 p ∈ physicalBoundary Q 3 := by
  constructor
  · exact mem_iUnion.mpr ⟨(0 : Fin 4), mem_iUnion.mpr ⟨rootVertex Q,
      FiniteCorrectedOuterMark.correctedMark (RootSign Q) p,
      correctedMark_mem_boundary _ p,rfl⟩⟩
  · intro ho
    obtain ⟨s,z,_,he⟩ := (SBA5.R2.openSeams_iff _).1 ho
    obtain ⟨k,hk⟩ := rootPort_surjective Q (seamPort s)
    have hh : rootMark Q 3 p ∈ branchSet Q 2 (rootPort Q k) := by
      rw [hk,he]
      exact childMark_mem_branch s z
    have hx : rootMark Q 3 p ∈ range (rootIn Q) ∩ branchSet Q 2 (rootPort Q k) :=
      ⟨⟨_,rfl⟩,hh⟩
    rw [original_root_branch_overlap k] at hx
    obtain ⟨v,hv⟩ := hx
    have h := (isEmbedding_blockIn Q 3 0 (Nat.zero_le 3) (rootVertex Q)).injective hv
    exact rootAttach_not_negative k v ⟨p,h.symm⟩

variable (lam : PortIndex Q 0 → ℝ) (hp : ∀ a, 0 < lam a) (hl : ∀ a, lam a < 1)

private theorem compressed_avoids_physical (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
    rootIn Q (rootAttach Q k (compressMark (lam (rootPort Q k)) (hp _) (hl _) p)).val ∉
      physicalBoundary Q 3 := by
  rw [rootAttach_stage]
  intro hb
  have he := (SBA5.R2.childMark_boundary_iff (rootSeam Q k) _).1 hb
  change ‖lam (rootPort Q k) • (p.2 : ℂ)‖ = normalRadius at he
  have hn := mem_closedBall_zero_iff.mp p.2.property
  have hR : 0 < normalRadius := by norm_num [normalRadius]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hp _)] at he
  exact (ne_of_lt ((mul_le_mul_of_nonneg_left hn (hp _).le).trans_lt
    (mul_lt_of_lt_one_left hR (hl _)))) he

variable {G : GeometricTower Q 3}

/-- Exact overlap of the thinned root with the full original attaching disk. -/
theorem RootThinning.old_overlap (T : RootThinning lam hp hl G) (k : RootPort Q) :
    range (T.into lam hp hl) ∩ oldAttach Q k = newAttach Q lam hp hl k := by
  ext y
  constructor
  · rintro ⟨⟨a,ha⟩,p,rfl⟩
    have h : T.map a = (rootAttach Q k p).val :=
      (isEmbedding_blockIn Q 3 0 (Nat.zero_le 3) (rootVertex Q)).injective ha
    rcases (T.positive_range (rootAttach Q k p)).1 ⟨a,h⟩ with hm | hn
    · obtain ⟨j,z,hz⟩ := mem_iUnion.mp hm
      have hkj : j = k := root_attach_eq_same_port (congrArg Subtype.val hz)
      subst j
      exact ⟨z,congrArg (fun b : RootPositive Q => rootIn Q b.val) hz⟩
    · exact (rootAttach_not_negative k p hn).elim
  · rintro ⟨p,rfl⟩
    exact ⟨⟨(rootAttach Q k p).val,congrArg (rootIn Q) (T.mark k p)⟩,⟨_,rfl⟩⟩

theorem RootThinning.into_attach (T : RootThinning lam hp hl G) (k : RootPort Q)
    (p : FiniteKinkPorts.OuterTorus (childCount Q 0 (rootPort Q k))) :
    T.into lam hp hl (rootAttach Q k p).val =
      rootIn Q (rootAttach Q k (compressMark (lam (rootPort Q k)) (hp _) (hl _) p)).val :=
  congrArg (rootIn Q) (T.mark k p)

theorem RootThinning.into_core (T : RootThinning lam hp hl G)
    (c : PlacementContract.ActualCore (RootSign Q)) :
    T.into lam hp hl c.val = rootIn Q c.val :=
  congrArg (rootIn Q) (T.core c)

theorem RootThinning.into_connecting (T : RootThinning lam hp hl G) (k : RootPort Q)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 0 (rootPort Q k))))
    (t : unitInterval) :
    T.into lam hp hl (PlacementContractR3.connecting G.spines 0 (rootPort Q k) (z,t)) =
      rootIn Q (PlacementContractR3.connecting G.spines 0 (rootPort Q k) (z,t)) :=
  congrArg (rootIn Q) (T.connecting_fixed k z t)

theorem RootThinning.negative_mark (T : RootThinning lam hp hl G) (p : PlacementContractR3.RootTorus Q) :
    T.into lam hp hl (FiniteCorrectedOuterMark.correctedMark (RootSign Q) p) = rootMark Q 3 p :=
  congrArg (rootIn Q) (T.negative _ (mem_range_self p))

/-- The thinned root meets the host physical boundary exactly along the unchanged root mark. -/
theorem RootThinning.boundary_overlap (T : RootThinning lam hp hl G) :
    range (T.into lam hp hl) ∩ physicalBoundary Q 3 = range (rootMark Q 3) := by
  ext y
  constructor
  · rintro ⟨⟨x,rfl⟩,hy⟩
    let b := T.map x
    have hb : b ∈ RootBoundary Q := by
      by_contra hn
      exact interiorImage_not_physicalBoundary Q 3 0 (Nat.zero_le 3) (rootVertex Q) ⟨b,hn,rfl⟩ hy
    by_cases hneg : b ∈ negativeFace (RootSign Q)
    · obtain ⟨a,ha⟩ := hneg
      exact ⟨a,congrArg (rootIn Q) ha⟩
    · let a : RootPositive Q := ⟨b,subset_closure ⟨hb,hneg⟩⟩
      rcases (T.positive_range a).1 ⟨x,rfl⟩ with ha | ha
      · obtain ⟨k,p,hp'⟩ := mem_iUnion.mp ha
        have heq := congrArg (fun z : RootPositive Q => rootIn Q z.val) hp'
        exfalso
        apply compressed_avoids_physical lam hp hl k p
        rw [heq]
        exact hy
      · exact (hneg ha).elim
  · rintro ⟨p,rfl⟩
    exact ⟨⟨_, T.negative_mark lam hp hl p⟩,original_rootMark_physical p⟩

private theorem adjusted_root_image (pin : BlockPin G) {B : StageBase Q 3}
    (C : ∀ s : SeamIndex Q 3, SeamCollar B s)
    (D : Theorem42ChildReembeddings (theorem42Branches G pin))
    (F : Theorem42AdjustedChildFamily C D lam hp hl) (k : RootPort Q) :
    (F.child (rootPort Q k)).map '' range (rootMark (D.J (rootPort Q k)).tree 2) =
      newAttach Q lam hp hl k := by
  let a := rootPort Q k
  let e := (D.J a).into.rootKinks_eq.trans (B7A.branchRootKinks_eq Q a)
  have hmark := (F.child a).root_eq
  rw [← range_comp]
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨castTorus e p,hmark p |>.symm⟩
  · rintro ⟨p,rfl⟩
    refine ⟨castTorus e.symm p,?_⟩
    have he : castTorus e (castTorus e.symm p) = p := Row4Design.castTorus_symm e p
    exact (hmark (castTorus e.symm p)).trans
      (congrArg (fun z => rootIn Q (rootAttach Q k
        (compressMark (lam (rootPort Q k)) (hp _) (hl _) z)).val) he)

/-- Literal matched overlap of the actual thinned root and the adjusted child piece. -/
theorem RootThinning.adjusted_overlap (T : RootThinning lam hp hl G) (pin : BlockPin G)
    {B : StageBase Q 3} (C : ∀ s : SeamIndex Q 3, SeamCollar B s)
    (D : Theorem42ChildReembeddings (theorem42Branches G pin))
    (F : Theorem42AdjustedChildFamily C D lam hp hl) (k : RootPort Q) :
    range (T.into lam hp hl) ∩ range (F.child (rootPort Q k)).map = newAttach Q lam hp hl k := by
  ext y
  constructor
  · rintro ⟨hy,hw⟩
    have hb : y ∈ range (rootIn Q) := by
      obtain ⟨x,rfl⟩ := hy
      exact mem_range_self _
    have h1 : y ∈ range (rootIn Q) ∩ branchSet Q 2 (rootPort Q k) :=
      ⟨hb,(F.child (rootPort Q k)).range_subset hw⟩
    rw [original_root_branch_overlap k] at h1
    rw [← T.old_overlap lam hp hl k]
    exact ⟨hy,h1⟩
  · intro hy
    have h1 := hy
    rw [← T.old_overlap lam hp hl k] at h1
    rw [← adjusted_root_image lam hp hl pin C D F k] at hy
    exact ⟨h1.1,image_subset_range _ _ hy⟩

/-- The source preimage of the matched overlap is exactly the original full root mark. -/
theorem RootThinning.adjusted_preimage (T : RootThinning lam hp hl G) (pin : BlockPin G)
    {B : StageBase Q 3} (C : ∀ s : SeamIndex Q 3, SeamCollar B s)
    (D : Theorem42ChildReembeddings (theorem42Branches G pin))
    (F : Theorem42AdjustedChildFamily C D lam hp hl) (k : RootPort Q) :
    (F.child (rootPort Q k)).map ⁻¹' range (T.into lam hp hl) =
      range (rootMark (D.J (rootPort Q k)).tree 2) := by
  ext x
  let K := (F.child (rootPort Q k)).map
  constructor
  · intro hx
    have hy : K x ∈ range (T.into lam hp hl) ∩ range K := ⟨hx,mem_range_self x⟩
    rw [T.adjusted_overlap lam hp hl pin C D F k,
      ← adjusted_root_image lam hp hl pin C D F k] at hy
    obtain ⟨z,hz,he⟩ := hy
    have e := (F.child (rootPort Q k)).embedding.injective he
    exact e ▸ hz
  · intro hx
    have hy := mem_image_of_mem K hx
    rw [adjusted_root_image lam hp hl pin C D F k, ← T.old_overlap lam hp hl k] at hy
    exact hy.1

/-- The literal target intersection at every original port, for the actual selected family. -/
theorem theorem42_root_matches_children (h41 : theorem41Strong) (G : GeometricTower Q 3) (pin : BlockPin G)
    {B : StageBase Q 3} (C : ∀ s : SeamIndex Q 3, SeamCollar B s) :
    let T := rootThinning lam hp hl G (fun i => C i.val)
    let D := theorem42ChildReembeddings h41 G pin
    let F := theorem42AdjustedChildFamily h41 G pin C lam hp hl
    ∀ a : PortIndex Q 0,
      range (T.into lam hp hl) ∩ range (F.child a).map =
        range (fun p : FiniteKinkPorts.OuterTorus (childCount Q 0 a) =>
          blockIn Q 3 0 (Nat.zero_le 3) a.1
            (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
              (fun k => childCount Q 0 ⟨a.1,k⟩) a.2
              (compressMark (lam a) (hp a) (hl a) p))) ∧
      (F.child a).map ⁻¹' range (T.into lam hp hl) = range (rootMark (D.J a).tree 2) := by
  dsimp only
  intro a
  obtain ⟨k,rfl⟩ := rootPort_surjective Q a
  let T := rootThinning lam hp hl G (fun i => C i.val)
  let D := theorem42ChildReembeddings h41 G pin
  let F := theorem42AdjustedChildFamily h41 G pin C lam hp hl
  exact ⟨T.adjusted_overlap lam hp hl pin C D F k, T.adjusted_preimage lam hp hl pin C D F k⟩

end Poincare4D.B7Thinning
