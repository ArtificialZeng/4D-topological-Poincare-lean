import ActualWholeChildInterior

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CassonDesignRealization.ArbitraryTree
open Set Metric Topology FiniteBranchingPlumbingTower
open ActualSignedRamifiedDesignBridge (unglued)
open ArbitraryFinite (CompactHandle)
open FiniteKinkPorts (OuterTorus)
open CoreFramedTubeBridge (explicitAttachMap)
open PlacementContractR3 (FullHandle stageSet stageMap RootTorus rootMark standardMark)

private theorem disjoint_cap_unglued_block {n : ℕ} (s : Fin n → Bool) (k : Fin n) (q : ℕ) :
    Disjoint (cap s k q '' unglued q) (range (block s)) := by
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨p,hp⟩
  obtain ⟨a,ha⟩ := (block_mem_cap_iff s k q p).mp ⟨x,hp.symm⟩
  have he := hp.symm.trans ((congrArg (block s) ha.symm).trans (cap_trace s k q a).symm)
  have he' := (isClosedEmbedding_cap s k q).injective he
  rw [he'] at hx
  exact (not_lt_of_ge (mem_sphere_zero_iff_norm.mp a.1.property).ge) hx

private theorem compl_range_block {n : ℕ} (s : Fin n → Bool) (q : Fin n → ℕ) :
    (range (block s))ᶜ = ⋃ k, cap s k (q k) '' unglued (q k) := by
  apply Subset.antisymm
  · intro x hx
    have hc : x ∈ range (block s) ∪ ⋃ k, range (cap s k (q k)) := by
      rw [block_caps_cover]
      trivial
    rcases hc with hb | h
    · exact False.elim (hx hb)
    · obtain ⟨k,y,rfl⟩ := mem_iUnion.mp h
      refine mem_iUnion.mpr ⟨k,y,?_,rfl⟩
      by_contra hnot
      have hnorm := le_antisymm (mem_closedBall_zero_iff.mp y.1.property) (le_of_not_gt hnot)
      let a : OuterTorus (q k) := (⟨y.1.val,mem_sphere_zero_iff_norm.mpr hnorm⟩,y.2)
      exact hx ⟨explicitAttachMap s (fun _ => q k) k a, (cap_trace s k (q k) a).symm⟩
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (disjoint_cap_unglued_block s k (q k)) hk

private theorem openBase_child_eq (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (k : Fin (T.kinkCount d v)) :
    openBase T (d+1) ((T.children d).symm ⟨v,k⟩) =
      nodeEmbedding T d v ''
        (cap (T.sign d v) k (T.kinkCount (d+1) ((T.children d).symm ⟨v,k⟩)) ''
          unglued (T.kinkCount (d+1) ((T.children d).symm ⟨v,k⟩))) := by
  let w := (T.children d).symm ⟨v,k⟩
  have he : T.children d w = ⟨v,k⟩ := (T.children d).apply_symm_apply ⟨v,k⟩
  change (nodeEmbedding T d (T.children d w).1 ∘
    cap (T.sign d (T.children d w).1) (T.children d w).2 (T.kinkCount (d+1) w)) ''
      unglued (T.kinkCount (d+1) w) = _
  rw [he, image_comp]

private theorem range_nodeBlock_subset_region (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    range (nodeBlock T d v) ⊆ region T d v := by
  rintro _ ⟨x,rfl⟩
  exact ⟨block (T.sign d v) x,rfl⟩

private theorem region_sdiff_nodeBlock (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    region T d v \ range (nodeBlock T d v) =
      ⋃ k : Fin (T.kinkCount d v), openBase T (d+1) ((T.children d).symm ⟨v,k⟩) := by
  change range (nodeEmbedding T d v) \ range (nodeEmbedding T d v ∘ block (T.sign d v)) = _
  rw [range_comp, ← image_compl_eq_range_sdiff_image (isClosedEmbedding_nodeEmbedding T d v).injective]
  let q : Fin (T.kinkCount d v) → ℕ := fun k => T.kinkCount (d+1) ((T.children d).symm ⟨v,k⟩)
  rw [compl_range_block (T.sign d v) q, image_iUnion]
  simp only [openBase_child_eq, q]

private theorem openBase_sdiff_nodeBlock (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    openBase T d v \ range (nodeBlock T d v) =
      ⋃ k : Fin (T.kinkCount d v), openBase T (d+1) ((T.children d).symm ⟨v,k⟩) := by
  apply Subset.antisymm
  · rw [← region_sdiff_nodeBlock]
    exact sdiff_subset_sdiff_left (openBase_subset_region T d v)
  · intro x hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    have hr : openBase T (d+1) ((T.children d).symm ⟨v,k⟩) ⊆ openBase T d v := by
      have h := (openBase_subset_region T (d+1) ((T.children d).symm ⟨v,k⟩)).trans
        (region_child_subset_openBase T d ((T.children d).symm ⟨v,k⟩))
      simpa only [CassonGeometricControl.parent, Equiv.apply_symm_apply] using h
    have hn : x ∈ region T d v \ range (nodeBlock T d v) := by
      rw [region_sdiff_nodeBlock]
      exact hx
    exact ⟨hr hk,hn.2⟩

private theorem union_children_openBase (T : LevelTree) (d : ℕ) :
    (⋃ v : Vertex T d, ⋃ k : Fin (T.kinkCount d v),
      openBase T (d+1) ((T.children d).symm ⟨v,k⟩)) = ⋃ w, openBase T (d+1) w := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨v,k,h⟩
    exact ⟨(T.children d).symm ⟨v,k⟩,h⟩
  · rintro ⟨w,h⟩
    refine ⟨(T.children d w).1,(T.children d w).2,?_⟩
    simpa only [Sigma.eta, Equiv.symm_apply_apply] using h

private theorem union_openBase_sdiff_blocks (T : LevelTree) (d : ℕ) :
    (⋃ v, openBase T d v) \ (⋃ v, range (nodeBlock T d v)) =
      ⋃ v, (openBase T d v \ range (nodeBlock T d v)) := by
  ext x
  constructor
  · rintro ⟨hx,hn⟩
    obtain ⟨v,hv⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨v,hv,fun h => hn (mem_iUnion.mpr ⟨v,h⟩)⟩
  · intro hx
    obtain ⟨v,hv,hn⟩ := mem_iUnion.mp hx
    refine ⟨mem_iUnion.mpr ⟨v,hv⟩,?_⟩
    intro hb
    obtain ⟨w,hw⟩ := mem_iUnion.mp hb
    by_cases he : v = w
    · subst w
      exact hn hw
    · exact disjoint_left.mp (disjoint_regions T d he) (openBase_subset_region T d v hv)
        (range_nodeBlock_subset_region T d w hw)

private theorem mem_stageSet_iff (T : LevelTree) (n : ℕ) (x : RootHandle T) :
    x ∈ stageSet T n ↔ ∃ d, d ≤ n ∧ ∃ v : Vertex T d, x ∈ range (nodeBlock T d v) := by
  unfold stageSet
  simp only [mem_iUnion]
  constructor
  · rintro ⟨d,v,h⟩
    exact ⟨d.val,Nat.le_of_lt_succ d.isLt,v,h⟩
  · rintro ⟨d,hd,v,h⟩
    exact ⟨⟨d,Nat.lt_succ_of_le hd⟩,v,h⟩

private theorem stageSet_zero_eq (T : LevelTree) :
    stageSet T 0 = range (nodeBlock T 0 (rootVertex T)) := by
  ext x
  rw [mem_stageSet_iff]
  constructor
  · rintro ⟨d,hd,v,h⟩
    have he : d = 0 := by omega
    subst d
    have hv := rootVertex_unique T v
    subst v
    exact h
  · intro hx
    exact ⟨0,le_rfl,rootVertex T,hx⟩

private theorem stageSet_succ_eq (T : LevelTree) (n : ℕ) :
    stageSet T (n+1) = stageSet T n ∪ ⋃ v, range (nodeBlock T (n+1) v) := by
  ext x
  simp only [mem_stageSet_iff, mem_union, mem_iUnion]
  constructor
  · rintro ⟨d,hd,v,h⟩
    by_cases hdn : d ≤ n
    · exact Or.inl ⟨d,hdn,v,h⟩
    · have he : d = n+1 := by omega
      subst d
      exact Or.inr ⟨v,h⟩
  · rintro (⟨d,hd,v,h⟩ | ⟨v,h⟩)
    · exact ⟨d,hd.trans (Nat.le_succ n),v,h⟩
    · exact ⟨n+1,le_rfl,v,h⟩

theorem stageSet_compl_eq_openBase (T : LevelTree) (n : ℕ) :
    (stageSet T n)ᶜ = ⋃ v, openBase T (n+1) v := by
  induction n with
  | zero =>
    rw [stageSet_zero_eq, compl_eq_univ_sdiff, ← CorrectedPresentation.root_region T,
      region_sdiff_nodeBlock]
    have h := union_children_openBase T 0
    rw [← h]
    ext x
    simp only [mem_iUnion]
    constructor
    · intro hx
      exact ⟨rootVertex T,hx⟩
    · rintro ⟨v,hv⟩
      have he := rootVertex_unique T v
      subst v
      exact hv
  | succ n ih =>
    rw [stageSet_succ_eq, compl_union, ih]
    change (⋃ v, openBase T (n+1) v) \ (⋃ v, range (nodeBlock T (n+1) v)) = _
    rw [union_openBase_sdiff_blocks]
    simp only [openBase_sdiff_nodeBlock]
    exact union_children_openBase T (n+1)

/-- The exact finite stage is the complement of the interiors of the
next defining regions, all in the original root handle. -/
theorem stageSet_eq_definingComplement (T : LevelTree) (n : ℕ) :
    stageSet T n = {x : FullHandle T | x ∉ ⋃ v, interior (CorrectedPresentation.definingRegion T n v)} := by
  have h := stageSet_compl_eq_openBase T n
  simp_rw [← definingRegion_interior_eq] at h
  change stageSet T n = (⋃ v, interior (CorrectedPresentation.definingRegion T n v))ᶜ
  exact (compl_compl (stageSet T n)).symm.trans
    (congrArg (fun V : Set (RootHandle T) => Vᶜ) h)

/-- Supplies the exact topological finite-model field on these same regions. -/
def actualFiniteModel (T : LevelTree) (n : ℕ) :
    PlacementContractR3.Stage T n ≃ₜ {x : FullHandle T | x ∉ ⋃ v, interior (CorrectedPresentation.definingRegion T n v)} :=
  Homeomorph.setCongr (stageSet_eq_definingComplement T n)

theorem actualFiniteModel_coherent (T : LevelTree) (n : ℕ) (x : PlacementContractR3.Stage T n) :
    (actualFiniteModel T (n+1) (stageMap T (Nat.le_succ n) x)).val = (actualFiniteModel T n x).val :=
  rfl

theorem actualFiniteModel_root (T : LevelTree) (n : ℕ) (a : RootTorus T) :
    (actualFiniteModel T n (rootMark T n a)).val = standardMark _ a := by
  let b : OuterTorus (T.kinkCount 0 (rootVertex T)) := a
  exact congrArg (nodeEmbedding T 0 (rootVertex T)) (block_outer (T.sign 0 (rootVertex T)) b)

end Poincare4D.CassonDesignRealization.ArbitraryTree
