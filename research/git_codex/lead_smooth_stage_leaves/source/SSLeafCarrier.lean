import SmoothStageTargets
import Poincare4D.ExplicitFiniteTubeProtection
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.SSLeafCarrier
open SmoothStageLead
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
open PlacementContractR3 (Stage blockIn Block)
variable (T : LevelTree) (m : ℕ)

def seamIndexEquiv : SeamIndex T m ≃ (Σ d : Fin m, Vertex T (d.val + 1)) where
  toFun s := ⟨⟨s.d, s.hd⟩, s.w⟩
  invFun s := ⟨s.1.val, s.1.isLt, s.2⟩
  left_inv s := by cases s; rfl
  right_inv s := by cases s; rfl
instance finite_seamIndex : Finite (SeamIndex T m) := Finite.of_equiv _ (seamIndexEquiv T m).symm

theorem childMark_eq_parentMark (s : SeamIndex T m) (a : FiniteKinkPorts.OuterTorus s.count) :
    s.childMark a = s.parentMark a := by
  apply Subtype.ext
  exact ((adjacent_block_equal_iff T s.d s.w _ _).mpr ⟨a, rfl, rfl⟩).symm

theorem isClosed_closedSeam (s : SeamIndex T m) : IsClosed (closedSeam T m s) := by
  apply IsCompact.isClosed
  apply isCompact_range
  exact (blockIn T m (s.d + 1) s.hd s.w).continuous.comp
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark (T.sign (s.d + 1) s.w)).continuous

theorem isClosed_seamLocus : IsClosed (seamLocus T m) :=
  isClosed_iUnion_of_finite (isClosed_closedSeam T m)

theorem same_level_vertex {d : ℕ} {v w : Vertex T d}
    {p : Block (T.sign d v)} {q : Block (T.sign d w)}
    (h : nodeBlock T d v p = nodeBlock T d w q) : v = w := by
  by_contra hv
  exact disjoint_left.mp (disjoint_regions T d hv)
    ⟨_, rfl⟩ ⟨_, h.symm⟩

theorem correctedMark_ne_attach {n : ℕ} (sign : Fin n → Bool)
    (count : Fin n → ℕ) (k : Fin n) (a : FiniteKinkPorts.OuterTorus n)
    (b : FiniteKinkPorts.OuterTorus (count k)) :
    FiniteCorrectedOuterMark.correctedMark sign a ≠ CoreFramedTubeBridge.explicitAttachMap sign count k b := by
  intro h
  have ht : CoreFramedTubeBridge.explicitAttachMap sign count k b ∈
      range (ExplicitFiniteGeneratorTubes.tube sign k) := ⟨_,rfl⟩
  have hc : CoreFramedTubeBridge.explicitAttachMap sign count k b ∈
      range (FiniteChildOuterCollar.collar sign) := by
    rw [← h]
    exact ⟨(FiniteCorrectedOuterMark.markingTwist sign a, 0), FiniteChildOuterCollar.collar_zero sign _⟩
  exact Set.disjoint_left.mp (ExplicitFiniteGeneratorTubes.disjoint_tube_outerCollar sign k) ht hc

theorem disjoint_closedSeam (s t : SeamIndex T m) (hne : s ≠ t) :
    Disjoint (closedSeam T m s) (closedSeam T m t) := by
  suffices ordered : ∀ (s t : SeamIndex T m), s.d ≤ t.d → s ≠ t →
      Disjoint (closedSeam T m s) (closedSeam T m t) by
    rcases le_total s.d t.d with h | h
    · exact ordered s t h hne
    · exact (ordered t s h (Ne.symm hne)).symm
  intro s t hst hne
  rw [disjoint_left]
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  have h : nodeBlock T (s.d + 1) s.w (FiniteCorrectedOuterMark.correctedMark _ a) =
      nodeBlock T (t.d + 1) t.w (FiniteCorrectedOuterMark.correctedMark _ b) :=
    (congrArg Subtype.val hb).symm
  by_cases hd : s.d = t.d
  · cases s with
    | mk d hdS w =>
      cases t with
      | mk e hdT v =>
        dsimp at hd
        subst e
        have hw : w = v := same_level_vertex T h
        subst v
        exact hne rfl
  · have hlt : s.d < t.d := lt_of_le_of_ne hst hd
    by_cases ha : t.d = s.d + 1
    · have ht : nodeBlock T (t.d + 1) t.w (FiniteCorrectedOuterMark.correctedMark _ b) =
          nodeBlock T t.d t.parent (CoreFramedTubeBridge.explicitAttachMap _ (fun _ => t.count) t.port b) :=
        congrArg Subtype.val (childMark_eq_parentMark T m t b)
      cases s with
      | mk d hds w =>
        cases t with
        | mk e hdt v =>
          dsimp at ha
          subst e
          have hw : w = (T.children (d+1) v).1 := same_level_vertex T (h.trans ht)
          subst w
          exact correctedMark_ne_attach (T.sign (d+1) (T.children (d+1) v).1)
            (fun _ => T.kinkCount (d+1+1) v) (T.children (d+1) v).2 a b
            ((isClosedEmbedding_nodeBlock T (d+1) (T.children (d+1) v).1).injective (h.trans ht))
    · have hm : nodeBlock T (t.d + 1) t.w (FiniteCorrectedOuterMark.correctedMark _ b) ∈ levelSet T (t.d+1) :=
        mem_iUnion.mpr ⟨t.w, ⟨_, rfl⟩⟩
      have hh : s.d + 1 + 2 ≤ t.d + 1 := by omega
      exact block_not_mem_two_levels T (s.d+1) s.w _ (h ▸ antitone_levelSet T hh hm)

theorem ordered_block_meet {d e : ℕ} (hd : d ≤ m) (he : e ≤ m)
    (v : Vertex T d) (w : Vertex T e) (p : Block (T.sign d v)) (q : Block (T.sign e w))
    (hde : d ≤ e) (hne : (⟨d,v⟩ : Index T) ≠ ⟨e,w⟩)
    (h : blockIn T m d hd v p = blockIn T m e he w q) :
    blockIn T m d hd v p ∈ seamLocus T m := by
  have hh : nodeBlock T d v p = nodeBlock T e w q := congrArg Subtype.val h
  by_cases hed : d = e
  · subst e
    have hv := same_level_vertex T hh
    subst w
    exact False.elim (hne rfl)
  · have hlt : d < e := lt_of_le_of_ne hde hed
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hea | hea
    · subst e
      have hv : v = (T.children d w).1 := by
        by_contra hv
        exact disjoint_left.mp (disjoint_regions T d hv) ⟨_,rfl⟩
          (region_nested T d w ⟨_,hh.symm⟩)
      subst v
      obtain ⟨a, _, hq⟩ := (adjacent_block_equal_iff T d w p q).mp hh
      refine mem_iUnion.mpr ⟨⟨d, by omega, w⟩, a, ?_⟩
      apply Subtype.ext
      change nodeBlock T (d+1) w (FiniteCorrectedOuterMark.correctedMark _ a) = _
      rw [← hq]
      exact hh.symm
    · have hm : nodeBlock T e w q ∈ levelSet T e := mem_iUnion.mpr ⟨w, ⟨_,rfl⟩⟩
      exact False.elim (block_not_mem_two_levels T d v p (hh ▸ antitone_levelSet T (by omega) hm))

theorem block_meet_seam {d e : ℕ} (hd : d ≤ m) (he : e ≤ m)
    (v : Vertex T d) (w : Vertex T e) (p : Block (T.sign d v)) (q : Block (T.sign e w))
    (hne : (⟨d,v⟩ : Index T) ≠ ⟨e,w⟩)
    (h : blockIn T m d hd v p = blockIn T m e he w q) :
    blockIn T m d hd v p ∈ seamLocus T m := by
  rcases le_total d e with hde | hed
  · exact ordered_block_meet T m hd he v w p q hde hne h
  · rw [h]
    exact ordered_block_meet T m he hd w v q p hed (Ne.symm hne) h.symm

def otherBlocks (d : ℕ) (v : Vertex T d) : Set (Stage T m) :=
  ⋃ e : Fin (m+1), ⋃ w : Vertex T e.val, ⋃ _ : (⟨e.val,w⟩ : Index T) ≠ ⟨d,v⟩,
    range (blockIn T m e.val (by omega) w)

theorem isClosed_range_blockIn (d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
    IsClosed (range (blockIn T m d hd v)) := by
  have he : range (blockIn T m d hd v) = Subtype.val ⁻¹' range (nodeBlock T d v) := by
    ext x
    exact ⟨fun ⟨p,hp⟩ => ⟨p,congrArg Subtype.val hp⟩,
      fun ⟨p,hp⟩ => ⟨p,Subtype.ext hp⟩⟩
  rw [he]
  exact (isClosedEmbedding_nodeBlock T d v).isClosed_range.preimage continuous_subtype_val

theorem isClosed_otherBlocks (d : ℕ) (v : Vertex T d) : IsClosed (otherBlocks T m d v) :=
  isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun w =>
    isClosed_iUnion_of_finite fun _ => isClosed_range_blockIn T m e.val (by omega) w

def offSeamImage (d : ℕ) (hd : d ≤ m) (v : Vertex T d) : Set (Stage T m) :=
  range (blockIn T m d hd v) ∩ (seamLocus T m)ᶜ

theorem seam_mem_otherBlocks (d : ℕ) (v : Vertex T d) : seamLocus T m ⊆ otherBlocks T m d v := by
  intro x hx
  obtain ⟨s,a,rfl⟩ := mem_iUnion.mp hx
  have hs := s.hd
  by_cases hn : (⟨s.d+1,s.w⟩ : Index T) ≠ ⟨d,v⟩
  · exact mem_iUnion.mpr ⟨⟨s.d+1, by omega⟩, mem_iUnion.mpr ⟨s.w,
      mem_iUnion.mpr ⟨hn, _, rfl⟩⟩⟩
  · have hn' : (⟨s.d,s.parent⟩ : Index T) ≠ ⟨d,v⟩ := by
      intro he
      have hchild := not_ne_iff.mp hn
      have hdepth := congrArg (fun i : Index T => i.1) (he.trans hchild.symm)
      dsimp at hdepth
      omega
    rw [childMark_eq_parentMark T m s a]
    exact mem_iUnion.mpr ⟨⟨s.d, by omega⟩, mem_iUnion.mpr ⟨s.parent,
      mem_iUnion.mpr ⟨hn', _, rfl⟩⟩⟩

theorem offSeamImage_eq (d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
    offSeamImage T m d hd v = (otherBlocks T m d v)ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨p,rfl⟩, hp⟩ hx
    obtain ⟨e,hx⟩ := mem_iUnion.mp hx
    obtain ⟨w,hx⟩ := mem_iUnion.mp hx
    obtain ⟨hne,q,hq⟩ := mem_iUnion.mp hx
    exact hp (block_meet_seam T m hd (by omega) v w p q (Ne.symm hne) hq.symm)
  · intro hx
    have hs : x ∉ seamLocus T m := fun h => hx (seam_mem_otherBlocks T m d v h)
    obtain ⟨y,hy⟩ := x
    obtain ⟨⟨e,he⟩,hy'⟩ := mem_iUnion.mp hy
    obtain ⟨w,q,hq⟩ := mem_iUnion.mp hy'
    have hstage : blockIn T m e (by omega) w q = (⟨y,hy⟩ : Stage T m) := Subtype.ext hq
    by_cases hi : (⟨e,w⟩ : Index T) = ⟨d,v⟩
    · cases hi
      exact ⟨⟨q,hstage⟩,hs⟩
    · exact False.elim (hx (mem_iUnion.mpr ⟨⟨e,he⟩,mem_iUnion.mpr ⟨w,
        mem_iUnion.mpr ⟨hi,q,hstage⟩⟩⟩))

theorem isOpen_offSeamImage (d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
    IsOpen (offSeamImage T m d hd v) := by
  rw [offSeamImage_eq]
  exact (isClosed_otherBlocks T m d v).isOpen_compl

def offSeamMap (d : ℕ) (hd : d ≤ m) (v : Vertex T d)
    (p : (blockIn T m d hd v) ⁻¹' (seamLocus T m)ᶜ) : Stage T m :=
  blockIn T m d hd v p.val

theorem range_offSeamMap (d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
    range (offSeamMap T m d hd v) = offSeamImage T m d hd v := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨⟨p.val,rfl⟩,p.property⟩
  · rintro ⟨⟨p,rfl⟩,hp⟩
    exact ⟨⟨p,hp⟩,rfl⟩

theorem isOpenEmbedding_offSeamMap (d : ℕ) (hd : d ≤ m) (v : Vertex T d) :
    IsOpenEmbedding (offSeamMap T m d hd v) :=
  ⟨(isEmbedding_blockIn T m d hd v).comp IsEmbedding.subtypeVal, by
    rw [range_offSeamMap]; exact isOpen_offSeamImage T m d hd v⟩

end Poincare4D.SSLeafCarrier
