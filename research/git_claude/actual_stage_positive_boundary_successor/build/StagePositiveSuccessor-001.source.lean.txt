import StagePositiveSuccessorTarget
import StageNegativeCorner
import StageSuccessorGeometry

/-!
# CL-ACTUAL-STAGE-POSITIVE-BOUNDARY-SUCCESSOR: proof

- `positiveBoundary_eq`: at every height, root's `positiveBoundary T m` is `retainedStageBoundary T m` minus the root
  face's OPEN normal interior. It comes from `closure_sdiff_range_eq`, the closedness of the retained boundary, and my
  all-height corner rim iff (`1c05fca8c`). `blockPositive_eq`: the single-block analogue, `positiveBoundary sign =
  incomingKept sign`, from my `block_rim_iff`, i.e. root's block corner.
- Clause 1 (`old_preimage`) is checked per prefix representative `(d,v,p)`:
  - below level `n`, `keptBlock` is unchanged, and no lower block point lies on the open new-mark interior
    (`lower_not_mem_open`: an explicit port is never a corrected point);
  - at level `n`, the only new removal is `keptParent`. By root's other-count law it removes EXACTLY
    `nextAttach '' newOpenMarks` (`top_mem_open_iff`, with the literal port transport `nextAttach_childVertex`).
- Clause 2 (`new_preimage`): `keptBlock (n+1) (n+1) w = incomingKept`, and the root face never meets a level `n+1`
  block (my open off-seam root patch).
- Clause 3 (`cover`): root's `surjective_fold`.
- Clause 4: preimage of a closure; `isClosedEmbedding_mapsTo_restrict` for both families.

The rim is retained and only the open interior is removed. `n = 0` and zero kinks are not special cases.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStagePositiveSuccessorProof
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge
open ActualFiniteStageMappingCylinder ActualStageSuccessorAdjunction ActualFiniteStageOffSeam
open ActualStagePositiveSuccessorNext

/-- `closure (B \ range c) = B \ c '' I` from a closed `B` and an exact rim law on `range c`. -/
theorem closure_sdiff_range_eq {X A : Type*} [TopologicalSpace X] {B : Set X} (hB : IsClosed B) {c : A → X}
    {I : Set A} (hrim : ∀ a, c a ∈ closure (B \ range c) ↔ a ∉ I) :
    closure (B \ range c) = B \ c '' I := by
  ext x
  constructor
  · intro hx
    refine ⟨closure_minimal sdiff_subset hB hx,?_⟩
    rintro ⟨a,ha,rfl⟩
    exact (hrim a).mp hx ha
  · rintro ⟨hxB,hxI⟩
    by_cases hxF : x ∈ range c
    · obtain ⟨a,rfl⟩ := hxF
      exact (hrim a).mpr (fun ha => hxI ⟨a,ha,rfl⟩)
    · exact subset_closure ⟨hxB,hxF⟩

theorem not_lt_iff_eq_normalRadius {w : Plane} (hw : ‖w‖ ≤ normalRadius) :
    ‖w‖ = normalRadius ↔ ¬ ‖w‖ < normalRadius :=
  ⟨fun h => by rw [h]; exact lt_irrefl _,fun h => le_antisymm hw (le_of_not_gt h)⟩

/-- The root face's open normal interior. -/
def rootOpen (T : LevelTree) : Set (FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T))) :=
  {a | ‖(a.2 : Plane)‖ < normalRadius}

/-- **Stage positive boundary = retained boundary minus the root face's open normal interior** (all heights). -/
theorem positiveBoundary_eq (T : LevelTree) (m : ℕ) :
    positiveBoundary T m = retainedStageBoundary T m \ stageRootMark T m '' rootOpen T := by
  apply closure_sdiff_range_eq (isClosed_retainedStageBoundary T m)
  intro a
  exact (ActualStageNegativeCornerProof.rootMark_mem_positiveBoundary_iff T m a).trans
    (not_lt_iff_eq_normalRadius (mem_closedBall_zero_iff.mp a.2.2))

/-- **Block positive boundary = the block's incoming-kept boundary** (open normal interior of the mark removed). -/
theorem blockPositive_eq {m : ℕ} (sign : Fin m → Bool) :
    ActualReembeddingContract.positiveBoundary sign = incomingKept sign := by
  apply closure_sdiff_range_eq (FiniteKinkBoundary.isClosed_boundarySet sign)
  intro a
  exact (ActualStageNegativeCornerProof.block_rim_iff sign a).trans
    (not_lt_iff_eq_normalRadius (mem_closedBall_zero_iff.mp a.2.2))

variable (T : LevelTree) (n : ℕ)

/-! ## Old pieces: `keptBlock` at heights `n` and `n+1` -/

theorem keptBlock_succ_of_lt {d : ℕ} (hd : d < n) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    p ∈ keptBlock T (n+1) d v ↔ p ∈ keptBlock T n d v := by
  change (_ ∧ _ ∧ (d < n+1 → _)) ↔ (_ ∧ _ ∧ (d < n → _))
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,fun _ => c (by omega)⟩,fun ⟨a,b,c⟩ => ⟨a,b,fun _ => c hd⟩⟩

theorem keptBlock_succ_top (v : Vertex T n) (p : FiniteKinkPlumbing.Space (T.sign n v)) :
    p ∈ keptBlock T (n+1) n v ↔
      p ∈ keptBlock T n n v ∧ p ∈ ActualCorrectedAttachmentBoundary.keptParent (T.sign n v) (childCounts T n v) := by
  change (_ ∧ _ ∧ (n < n+1 → _)) ↔ (_ ∧ _ ∧ (n < n → _)) ∧ _
  exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,b,fun h => absurd h (lt_irrefl n)⟩,c (Nat.lt_succ_self n)⟩,
    fun ⟨⟨a,b,_⟩,c⟩ => ⟨a,b,fun _ => c⟩⟩

/-- `nextAttach` at a port, with the literal count transported (`T.children n (childVertex k) = ⟨v,k⟩`). -/
theorem nextAttach_childVertex (v : Vertex T n) (k : Fin (T.kinkCount n v))
    (a : FiniteKinkPorts.OuterTorus (childCounts T n v k)) :
    nextAttach T n ⟨ActualStageStarNeighborhood.childVertex T n v k,a⟩ =
      stageBlock T n n le_rfl v (explicitAttachMap (T.sign n v) (childCounts T n v) k a) := by
  have key : ∀ (w : Vertex T (n+1)) (c : Σ u : Vertex T n,Fin (T.kinkCount n u)) (_ : T.children n w = c)
      (a : FiniteKinkPorts.OuterTorus (T.kinkCount (n+1) w)),
      nextAttach T n ⟨w,a⟩ =
        stageBlock T n n le_rfl c.1 (explicitAttachMap (T.sign n c.1) (fun _ => T.kinkCount (n+1) w) c.2 a) := by
    intro w c hc a
    subst hc
    rfl
  exact key (ActualStageStarNeighborhood.childVertex T n v k) ⟨v,k⟩ ((T.children n).apply_symm_apply _) a

/-- At the top level, the removed open new-mark interior is exactly the removed open outgoing-port interior. -/
theorem top_mem_open_iff (v : Vertex T n) (p : FiniteKinkPlumbing.Space (T.sign n v))
    (hp : p ∈ FiniteKinkBoundary.boundarySet (T.sign n v)) :
    stageBlock T n n le_rfl v p ∈ nextAttach T n '' newOpenMarks T n ↔
      p ∉ ActualCorrectedAttachmentBoundary.keptParent (T.sign n v) (childCounts T n v) := by
  constructor
  · rintro ⟨⟨w,a⟩,ha,he⟩
    change stageBlock T n n le_rfl (T.children n w).1
      (explicitAttachMap (T.sign n (T.children n w).1) (fun _ => T.kinkCount (n+1) w) (T.children n w).2 a) =
        stageBlock T n n le_rfl v p at he
    have hv := same_level T n he
    subst hv
    obtain rfl := injective_stageBlock T n n le_rfl _ he
    rw [explicit_mem_keptParent_other_count_iff]
    intro h
    have ha' : ‖(a.2 : Plane)‖ < normalRadius := ha
    rw [h] at ha'
    exact lt_irrefl _ ha'
  · intro hk
    have hm : p ∈ ActualCorrectedAttachmentBoundary.keptParent (T.sign n v) (childCounts T n v) ∨
        p ∈ FiniteKinkMarkedAttachment.parentMark (explicitAttachMap (T.sign n v) (childCounts T n v)) ''
          ActualCorrectedAttachmentBoundary.traceInterior (childCounts T n v) := by
      by_cases h : p ∈ FiniteKinkMarkedAttachment.parentMark (explicitAttachMap (T.sign n v) (childCounts T n v)) ''
          ActualCorrectedAttachmentBoundary.traceInterior (childCounts T n v)
      · exact Or.inr h
      · exact Or.inl ⟨hp,h⟩
    rcases hm with h|⟨⟨k,a⟩,ha,rfl⟩
    · exact absurd h hk
    · exact ⟨⟨ActualStageStarNeighborhood.childVertex T n v k,a⟩,ha,nextAttach_childVertex T n v k a⟩

/-- Below the top level, an old block point is never on the open new-mark interior. -/
theorem lower_not_mem_open {d : ℕ} (hd : d < n) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    stageBlock T n d hd.le v p ∉ nextAttach T n '' newOpenMarks T n := by
  rintro ⟨⟨w,a⟩,_,he⟩
  change stageBlock T n n le_rfl (T.children n w).1
    (explicitAttachMap (T.sign n (T.children n w).1) (fun _ => T.kinkCount (n+1) w) (T.children n w).2 a) =
      stageBlock T n d hd.le v p at he
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hd) with h1|h1
  · subst h1
    have hn := nodeBlock_eq_of_stage T (d+1) he.symm
    have hu := adjacent_level T (d+1) he.symm
    subst hu
    obtain ⟨b,-,hb⟩ := (InfiniteCorrected.adjacent_block_equal_iff T d (T.children (d+1) w).1 p _).mp hn
    exact explicit_ne_corrected (T.sign (d+1) (T.children (d+1) w).1) (fun _ => T.kinkCount (d+1+1) w)
      (T.children (d+1) w).2 a b hb
  · exact far_levels T n (by omega) p _ he.symm

/-! ## Clause 1: the old preimage -/

theorem stageMap_mem_rootOpen_iff (x : Stage T n) :
    stageMap T (Nat.le_succ n) x ∈ stageRootMark T (n+1) '' rootOpen T ↔ x ∈ stageRootMark T n '' rootOpen T := by
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨a,ha,(isClosedEmbedding_stageMap T (Nat.le_succ n)).injective
      ((stageMap_rootMark T (Nat.le_succ n) a).trans he)⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,ha,(stageMap_rootMark T (Nat.le_succ n) a).symm⟩

theorem stageMap_mem_retained_iff (x : Stage T n) :
    stageMap T (Nat.le_succ n) x ∈ retainedStageBoundary T (n+1) ↔
      x ∈ retainedStageBoundary T n ∧ x ∉ nextAttach T n '' newOpenMarks T n := by
  induction x using Quotient.inductionOn with
  | h y =>
    rcases y with ⟨⟨⟨d,v⟩,p⟩,hd⟩
    change stageBlock T (n+1) d (le_trans hd (Nat.le_succ n)) v p ∈ _ ↔
      stageBlock T n d hd v p ∈ _ ∧ stageBlock T n d hd v p ∉ _
    rw [stageBlock_mem_iff,stageBlock_mem_iff]
    rcases Nat.lt_or_eq_of_le hd with hlt|rfl
    · rw [keptBlock_succ_of_lt T n hlt]
      exact ⟨fun h => ⟨h,lower_not_mem_open T n hlt v p⟩,fun h => h.1⟩
    · rw [keptBlock_succ_top T d]
      constructor
      · rintro ⟨hk,hkp⟩
        exact ⟨hk,fun hm => (top_mem_open_iff T d v p hk.1).mp hm hkp⟩
      · rintro ⟨hk,hno⟩
        exact ⟨hk,by_contra fun hkp => hno ((top_mem_open_iff T d v p hk.1).mpr hkp)⟩

/-- **Clause 1.** -/
theorem old_preimage : stageMap T (Nat.le_succ n) ⁻¹' positiveBoundary T (n+1) = oldPositiveCut T n := by
  ext x
  change stageMap T (Nat.le_succ n) x ∈ positiveBoundary T (n+1) ↔
    x ∈ positiveBoundary T n \ nextAttach T n '' newOpenMarks T n
  rw [positiveBoundary_eq,positiveBoundary_eq,mem_sdiff,mem_sdiff,mem_sdiff,stageMap_mem_retained_iff,
    stageMap_mem_rootOpen_iff]
  tauto

/-! ## Clause 2: every new top block -/

theorem rootOpen_not_new (w : Vertex T (n+1)) (p : FiniteKinkPlumbing.Space (T.sign (n+1) w)) :
    stageBlock T (n+1) (n+1) le_rfl w p ∉ stageRootMark T (n+1) '' rootOpen T := by
  rintro ⟨a,_,he⟩
  apply ActualStageNegativeCornerProof.rootMark_mem_offSeamSet T (n+1) (rootVertex T) a
  have hm := mem_otherBlocks T (n+1) le_rfl
    (index_ne_of_level_ne T (v := rootVertex T) (w := w) (Nat.succ_ne_zero n)) p
  rw [← he] at hm
  exact hm

/-- **Clause 2.** -/
theorem new_preimage (w : Vertex T (n+1)) :
    stageBlock T (n+1) (n+1) le_rfl w ⁻¹' positiveBoundary T (n+1) =
      ActualReembeddingContract.positiveBoundary (T.sign (n+1) w) := by
  rw [blockPositive_eq]
  ext p
  change stageBlock T (n+1) (n+1) le_rfl w p ∈ positiveBoundary T (n+1) ↔ _
  rw [positiveBoundary_eq,mem_sdiff,stageBlock_mem_iff]
  change ((p ∈ FiniteKinkBoundary.boundarySet (T.sign (n+1) w) ∧ ((n+1) ≠ 0 → p ∈ incomingKept (T.sign (n+1) w)) ∧
    (n+1 < n+1 → p ∈ ActualCorrectedAttachmentBoundary.keptParent (T.sign (n+1) w) (childCounts T (n+1) w))) ∧ _) ↔ _
  exact ⟨fun ⟨⟨_,hi,_⟩,_⟩ => hi (Nat.succ_ne_zero n),
    fun hi => ⟨⟨hi.1,fun _ => hi,fun h => absurd h (lt_irrefl _)⟩,rootOpen_not_new T n w p⟩⟩

/-! ## Clause 3: the exact cover -/

theorem cover : positiveBoundary T (n+1) = stageMap T (Nat.le_succ n) '' oldPositiveCut T n ∪
    ⋃ w : Vertex T (n+1), stageBlock T (n+1) (n+1) le_rfl w ''
      ActualReembeddingContract.positiveBoundary (T.sign (n+1) w) := by
  apply Subset.antisymm
  · intro y hy
    obtain ⟨s,rfl⟩ := surjective_fold T n y
    rcases s with ⟨w,p⟩|x
    · refine Or.inr (mem_iUnion.mpr ⟨w,p,?_,rfl⟩)
      rw [← new_preimage]
      exact hy
    · refine Or.inl ⟨x,?_,rfl⟩
      rw [← old_preimage]
      exact hy
  · rintro y (⟨x,hx,rfl⟩|hy)
    · rw [← old_preimage] at hx
      exact hx
    · obtain ⟨w,hw⟩ := mem_iUnion.mp hy
      obtain ⟨p,hp,rfl⟩ := hw
      rw [← new_preimage] at hp
      exact hp

/-! ## Clause 4: closed pieces and closed restricted embeddings -/

theorem isClosedEmbedding_mapsTo_restrict {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsClosedEmbedding f) {s : Set X} (hs : IsClosed s) {t : Set Y} (h : MapsTo f s t) :
    IsClosedEmbedding (MapsTo.restrict f s t h) := by
  have hc : IsClosedEmbedding (f ∘ (Subtype.val : s → X)) := hf.comp hs.isClosedEmbedding_subtypeVal
  have hcont : Continuous (MapsTo.restrict f s t h) := hc.continuous.subtype_mk _
  refine ⟨IsEmbedding.of_comp hcont continuous_subtype_val hc.isEmbedding,?_⟩
  have hr : range (MapsTo.restrict f s t h) = (Subtype.val : t → Y) ⁻¹' range (f ∘ (Subtype.val : s → X)) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,Subtype.ext hx⟩
  rw [hr]
  exact hc.isClosed_range.preimage continuous_subtype_val

theorem old_closed : IsClosed (oldPositiveCut T n) := by
  rw [← old_preimage]
  exact isClosed_closure.preimage (stageMap T (Nat.le_succ n)).continuous

theorem old_mapsTo : MapsTo (stageMap T (Nat.le_succ n)) (oldPositiveCut T n) (positiveBoundary T (n+1)) := by
  intro x hx
  rw [← old_preimage] at hx
  exact hx

theorem new_mapsTo (w : Vertex T (n+1)) :
    MapsTo (stageBlock T (n+1) (n+1) le_rfl w) (ActualReembeddingContract.positiveBoundary (T.sign (n+1) w))
      (positiveBoundary T (n+1)) := by
  intro p hp
  rw [← new_preimage] at hp
  exact hp

end Poincare4D.ActualStagePositiveSuccessorProof

namespace Poincare4D.ActualStagePositiveSuccessorProof
open ActualCorrectedInfiniteCasson ActualStagePositiveSuccessorNext

/-- **The frozen target.** -/
theorem stagePositiveSuccessorTarget_holds : stagePositiveSuccessorTarget := fun T n =>
  ⟨old_preimage T n,new_preimage T n,cover T n,old_closed T n,
    ⟨old_mapsTo T n,isClosedEmbedding_mapsTo_restrict (isClosedEmbedding_stageMap T (Nat.le_succ n))
      (old_closed T n) _⟩,
    fun w => ⟨isClosed_closure,new_mapsTo T n w,
      isClosedEmbedding_mapsTo_restrict (isClosedEmbedding_stageBlock T (n+1) (n+1) le_rfl w) isClosed_closure _⟩⟩

end Poincare4D.ActualStagePositiveSuccessorProof

#print axioms Poincare4D.ActualStagePositiveSuccessorProof.stagePositiveSuccessorTarget_holds
