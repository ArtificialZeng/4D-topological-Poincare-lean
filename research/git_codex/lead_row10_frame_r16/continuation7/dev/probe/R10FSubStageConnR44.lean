import R10FHalfspaceBoundaryR43
import R10FPortFrontierR42
import ActualFrontierDenseRim
import ActualMitosisUpperPaths

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContinuousMap

namespace Poincare4D.R10F.R44

open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 ActualFrontier
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (levelSet antitone_levelSet block_not_mem_two_levels adjacent_block_equal_iff)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ParentCollarLead.PCE (Half3 halfCoordinates)
open R42 R43

/-- Deleting a subset `S` from a preconnected set `B` preserves preconnectedness whenever
every point of `B` has an open neighborhood `W` such that `(W ∩ B) \ S` is preconnected
and dense in `W ∩ B`. -/
theorem isPreconnected_sdiff_of_local {X : Type*} [TopologicalSpace X] {B S : Set X}
    (hB : IsPreconnected B)
    (hloc : ∀ x ∈ B, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
      IsPreconnected ((W ∩ B) \ S) ∧ W ∩ B ⊆ closure ((W ∩ B) \ S)) :
    IsPreconnected (B \ S) := by
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hcov hdisj
  let GU : Set X := ⋃ (W : Set X) (_ : IsOpen W ∧ (W ∩ B) \ S ⊆ U), W
  let GV : Set X := ⋃ (W : Set X) (_ : IsOpen W ∧ (W ∩ B) \ S ⊆ V), W
  have hGU : IsOpen GU := isOpen_iUnion fun _ => isOpen_iUnion fun h => h.1
  have hGV : IsOpen GV := isOpen_iUnion fun _ => isOpen_iUnion fun h => h.1
  have hBcov : B ⊆ GU ∪ GV := by
    intro x hx
    obtain ⟨W, hW, hxW, hpre, _⟩ := hloc x hx
    have hWcov : (W ∩ B) \ S ⊆ U ∪ V := fun y hy => hcov ⟨hy.1.2, hy.2⟩
    have hWdisj : ((W ∩ B) \ S) ∩ (U ∩ V) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro y ⟨hy, hyUV⟩
      exact (eq_empty_iff_forall_notMem.mp hdisj) y ⟨⟨hy.1.2, hy.2⟩, hyUV⟩
    rcases (isPreconnected_iff_subset_of_disjoint.mp hpre) U V hU hV hWcov hWdisj with h1 | h2
    · exact Or.inl (mem_iUnion₂.mpr ⟨W, ⟨hW, h1⟩, hxW⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨W, ⟨hW, h2⟩, hxW⟩)
  have hBdisj : B ∩ (GU ∩ GV) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxB, hxGU, hxGV⟩
    obtain ⟨Wu, ⟨hWu, hWuU⟩, hxWu⟩ := mem_iUnion₂.mp hxGU
    obtain ⟨Wv, ⟨hWv, hWvV⟩, hxWv⟩ := mem_iUnion₂.mp hxGV
    obtain ⟨W, hW, hxW, _, hdense⟩ := hloc x hxB
    have hxcl : x ∈ closure ((W ∩ B) \ S) := hdense ⟨hxW, hxB⟩
    obtain ⟨y, ⟨hyWu, hyWv⟩, ⟨⟨_, hyB⟩, hyS⟩⟩ :=
      mem_closure_iff.mp hxcl (Wu ∩ Wv) (hWu.inter hWv) ⟨hxWu, hxWv⟩
    exact (eq_empty_iff_forall_notMem.mp hdisj) y
      ⟨⟨hyB, hyS⟩, hWuU ⟨⟨hyWu, hyB⟩, hyS⟩, hWvV ⟨⟨hyWv, hyB⟩, hyS⟩⟩
  rcases (isPreconnected_iff_subset_of_disjoint.mp hB) GU GV hGU hGV hBcov hBdisj with h1 | h2
  · left
    intro x hx
    obtain ⟨W, ⟨_, hWU⟩, hxW⟩ := mem_iUnion₂.mp (h1 hx.1)
    exact hWU ⟨⟨hxW, hx.1⟩, hx.2⟩
  · right
    intro x hx
    obtain ⟨W, ⟨_, hWV⟩, hxW⟩ := mem_iUnion₂.mp (h2 hx.1)
    exact hWV ⟨⟨hxW, hx.1⟩, hx.2⟩

/-- The open normal shell `r₁ < ‖x.2‖ < normalRadius` in `FullHandle T` is preconnected. -/
theorem isPreconnected_open_annulus (T : LevelTree) {r₁ : ℝ} (hr₁ : 0 ≤ r₁)
    (_hr₁_lt : r₁ < normalRadius) :
    IsPreconnected ({z : FullHandle T | r₁ < ‖z.2.val‖ ∧ ‖z.2.val‖ < normalRadius}) := by
  let R := outerRadius (rootKinks T)
  haveI : PreconnectedSpace (closedBall (0 : ℂ) R) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall (0 : ℂ) R).isPreconnected
  let dom : Set (closedBall (0 : ℂ) R × (ℝ × ℝ)) :=
    univ ×ˢ (Ioo r₁ normalRadius ×ˢ univ)
  have hdom : IsPreconnected dom :=
    isPreconnected_univ.prod ((convex_Ioo r₁ normalRadius).isPreconnected.prod isPreconnected_univ)
  let f : closedBall (0 : ℂ) R × (ℝ × ℝ) → ℂ × ℂ :=
    fun p => (p.1.val, (p.2.1 : ℂ) * Complex.exp ((p.2.2 : ℂ) * Complex.I))
  have hf : Continuous f :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      ((Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)).mul
        (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_snd.comp continuous_snd)).mul continuous_const)))
  have hnorm (p : closedBall (0 : ℂ) R × (ℝ × ℝ)) (hp : p ∈ dom) :
      ‖(f p).2‖ = p.2.1 := by
    have hpos : 0 < p.2.1 := hr₁.trans_lt hp.2.1.1
    change ‖(p.2.1 : ℂ) * Complex.exp ((p.2.2 : ℂ) * Complex.I)‖ = p.2.1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  let g : FullHandle T → ℂ × ℂ := fun z => (z.1.val, z.2.val)
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have heq : g '' {z : FullHandle T | r₁ < ‖z.2.val‖ ∧ ‖z.2.val‖ < normalRadius} = f '' dom := by
    ext q
    constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      refine ⟨(z.1, (‖z.2.val‖, Complex.arg z.2.val)), ⟨trivial, ⟨hz1, hz2⟩, trivial⟩, ?_⟩
      exact Prod.ext rfl (Complex.norm_mul_exp_arg_mul_I z.2.val)
    · rintro ⟨p, hp, rfl⟩
      have hn : ‖(f p).2‖ = p.2.1 := hnorm p hp
      have hlt : ‖(f p).2‖ < normalRadius := hn ▸ hp.2.1.2
      refine ⟨(p.1, ⟨(f p).2, mem_closedBall_zero_iff.mpr hlt.le⟩), ⟨hn ▸ hp.2.1.1, hlt⟩, rfl⟩
  rw [← hg.isInducing.isPreconnected_image, heq]
  exact hdom.image f hf.continuousOn

/-- Ancestor map from depth `d + k` back to depth `d` (via `Nat.rec`, no WF recursion). -/
def depthAncestor (T : LevelTree) (d : ℕ) (k : ℕ) : Vertex T (d + k) → Vertex T d :=
  Nat.rec (motive := fun j => Vertex T (d + j) → Vertex T d) id
    (fun j prev w => prev (T.children (d + j) w).1) k

theorem region_subset_depthAncestor (T : LevelTree) (d : ℕ) (k : ℕ) (w : Vertex T (d + k)) :
    region T (d + k) w ⊆ region T d (depthAncestor T d k w) := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (region_nested T (d + k) w).trans (ih (T.children (d + k) w).1)

/-- Finite sub-tower rooted at `(d, v)` truncated at depth `d + K`, in `FullHandle T`. -/
def subStage (T : LevelTree) (d : ℕ) (v : Vertex T d) (K : ℕ) : Set (FullHandle T) :=
  ⋃ j : Fin (K + 1), ⋃ w : {w : Vertex T (d + j.val) // depthAncestor T d j.val w = v},
    range (nodeBlock T (d + j.val) w.val)

theorem subStage_subset_region (T : LevelTree) (d : ℕ) (v : Vertex T d) (K : ℕ) :
    subStage T d v K ⊆ region T d v := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨⟨w, hw⟩, p, rfl⟩ := mem_iUnion.mp hj
  have h := region_subset_depthAncestor T d j.val w ⟨block (T.sign (d + j.val) w) p, rfl⟩
  rwa [hw] at h

theorem subStage_subset_stageSet (T : LevelTree) (d : ℕ) (v : Vertex T d) (K : ℕ) :
    subStage T d v K ⊆ PlacementContractR3.stageSet T (d + K) := by
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨⟨w, _⟩, p, rfl⟩ := mem_iUnion.mp hj
  exact (blockIn T (d + K) (d + j.val) (by omega) w p).property

theorem subStage_eq_region_inter_stageSet (T : LevelTree) (d : ℕ) (v : Vertex T d) (K : ℕ) :
    subStage T d v K = region T d v ∩ PlacementContractR3.stageSet T (d + K) := by
  apply Subset.antisymm (subset_inter (subStage_subset_region T d v K) (subStage_subset_stageSet T d v K))
  rintro x ⟨hxr, hxs⟩
  obtain ⟨⟨m, hm'⟩, hj⟩ := mem_iUnion.mp hxs
  obtain ⟨w, hw⟩ := mem_iUnion.mp hj
  have hm : m ≤ d + K := Nat.le_of_lt_succ hm'
  by_cases hmd : d ≤ m
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmd
    have hanc : depthAncestor T d k w = v := by
      by_contra hne
      obtain ⟨p, hp⟩ := hw
      have h1 : x ∈ region T d (depthAncestor T d k w) :=
        region_subset_depthAncestor T d k w (hp ▸ ⟨block _ p, rfl⟩)
      exact disjoint_left.mp (disjoint_regions T d hne) h1 hxr
    exact mem_iUnion.mpr ⟨⟨k, by omega⟩, mem_iUnion.mpr ⟨⟨w, hanc⟩, hw⟩⟩
  · by_cases hstep : m + 1 = d
    · subst hstep
      obtain ⟨p, rfl⟩ := hw
      have hpar : (T.children m v).1 = w := by
        by_contra hne
        exact disjoint_left.mp (disjoint_regions T m hne) (region_nested T m v hxr) ⟨block _ p, rfl⟩
      subst hpar
      let a := (T.children m v).1
      let k := (T.children m v).2
      obtain ⟨z, hz⟩ := hxr
      have hcap : block (T.sign m a) p ∈ range (cap (T.sign m a) k (T.kinkCount (m + 1) v)) :=
        ⟨z, (isClosedEmbedding_nodeEmbedding T m a).injective hz⟩
      obtain ⟨u, hu⟩ := (block_mem_cap_iff (T.sign m a) k (T.kinkCount (m + 1) v) p).mp hcap
      let q := FiniteCorrectedOuterMark.correctedMark (T.sign (m + 1) v) u
      have hsame : nodeBlock T m a p = nodeBlock T (m + 1) v q :=
        (adjacent_block_equal_iff T m v p q).mpr ⟨u, hu.symm, rfl⟩
      rw [hsame]
      exact mem_iUnion.mpr ⟨⟨0, Nat.zero_lt_succ K⟩, mem_iUnion.mpr ⟨⟨v, rfl⟩, ⟨q, rfl⟩⟩⟩
    · exfalso
      obtain ⟨p, rfl⟩ := hw
      have hlt2 : m + 2 ≤ d := by omega
      have hlev : nodeBlock T m w p ∈ levelSet T (m + 2) :=
        antitone_levelSet T hlt2 (mem_iUnion.mpr ⟨v, hxr⟩)
      exact block_not_mem_two_levels T m w p hlev

/-- Every finite sub-tower `subStage T d v K` is path-connected. -/
theorem isPathConnected_subStage (T : LevelTree) (d : ℕ) (v : Vertex T d) (K : ℕ) :
    IsPathConnected (subStage T d v K) := by
  have hsub (k : ℕ) (hk : k ≤ K) (w : Vertex T (d + k)) (hw : depthAncestor T d k w = v) :
      range (nodeBlock T (d + k) w) ⊆ subStage T d v K := fun _ hx =>
    mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, mem_iUnion.mpr ⟨⟨w, hw⟩, hx⟩⟩
  let p₀ := FiniteKinkFundamentalGroup.actualBasepoint (T.sign d v)
  let b := nodeBlock T d v p₀
  have hb : b ∈ range (nodeBlock T d v) := mem_range_self p₀
  have hjoin : ∀ k (hk : k ≤ K) (w : Vertex T (d + k)) (hw : depthAncestor T d k w = v)
      (x : FullHandle T) (hx : x ∈ range (nodeBlock T (d + k) w)), JoinedIn (subStage T d v K) b x := by
    intro k
    induction k with
    | zero =>
      intro hk w hw x hx
      change w = v at hw
      subst w
      exact ((isPathConnected_range (nodeBlock T d v).continuous).joinedIn b hb x hx).mono
        (hsub 0 hk v rfl)
    | succ k ih =>
      intro hk w hw x hx
      let a := (T.children (d + k) w).1
      let s := FiniteKinkAttachmentPaths.markingPoint (T.kinkCount (d + (k + 1)) w)
      let p := CoreFramedTubeBridge.explicitAttachMap (T.sign (d + k) a)
        (fun _ => T.kinkCount (d + (k + 1)) w) (T.children (d + k) w).2 s
      let q := FiniteCorrectedOuterMark.correctedMark (T.sign (d + (k + 1)) w) s
      let y := nodeBlock T (d + k) a p
      have hy : y = nodeBlock T (d + (k + 1)) w q :=
        (adjacent_block_equal_iff T (d + k) w p q).mpr ⟨s, rfl, rfl⟩
      have h1 := ih (Nat.le_of_succ_le hk) a hw y (mem_range_self p)
      have h2 := (isPathConnected_range (nodeBlock T (d + (k + 1)) w).continuous).joinedIn
        y ⟨q, hy.symm⟩ x hx
      exact h1.trans (h2.mono (hsub (k + 1) hk w hw))
  refine ⟨b, hsub 0 (Nat.zero_le K) v rfl hb, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨⟨w, hw⟩, hxw⟩ := mem_iUnion.mp hj
  exact hjoin j.val (Nat.le_of_lt_succ j.isLt) w hw x hxw

/-- Every child region at depth `d + 1` stays strictly away from the outer base boundary of
`NodeHandle T d v` (`‖z.1‖ = outerRadius q`). -/
theorem region_child_base_bound (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧ c₀ < outerRadius (T.kinkCount d v) ∧
      ∀ z : NodeHandle T d v, c₀ < ‖z.1.val‖ →
        nodeEmbedding T d v z ∉ ⋃ u : Vertex T (d + 1), region T (d + 1) u := by
  let q := T.kinkCount d v
  let C : Set (NodeHandle T d v) := (nodeEmbedding T d v) ⁻¹' (⋃ u : Vertex T (d + 1), region T (d + 1) u)
  have hC_closed : IsClosed C :=
    (isClosed_iUnion_of_finite fun u => (isClosedEmbedding_nodeEmbedding T (d + 1) u).isClosed_range).preimage
      (nodeEmbedding T d v).continuous
  have hC_sub : ∀ z ∈ C, ‖z.1.val‖ < outerRadius q := by
    intro z hz
    obtain ⟨u, hu⟩ := mem_iUnion.mp hz
    have hpar : CassonGeometricControl.parent T d u = v := by
      by_contra hne
      exact disjoint_left.mp (disjoint_regions T d hne) (region_nested T d u hu) (mem_range_self z)
    have hopen := region_child_subset_openBase T d u hu
    rw [hpar] at hopen
    obtain ⟨y, hy, hyz⟩ := hopen
    exact ((isClosedEmbedding_nodeEmbedding T d v).injective hyz) ▸ hy
  by_cases hne : C.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hC_closed.isCompact.exists_isMaxOn hne
      (continuous_subtype_val.comp continuous_fst).norm.continuousOn
    refine ⟨‖z₀.1.val‖, norm_nonneg _, hC_sub z₀ hz₀, fun z hz hmem => ?_⟩
    exact hz.not_ge (hmax hmem)
  · rw [not_nonempty_iff_eq_empty] at hne
    refine ⟨0, le_rfl, outerRadius_pos q, fun z _ hmem => ?_⟩
    have : z ∈ C := hmem
    rw [hne] at this
    exact this

end Poincare4D.R10F.R44
