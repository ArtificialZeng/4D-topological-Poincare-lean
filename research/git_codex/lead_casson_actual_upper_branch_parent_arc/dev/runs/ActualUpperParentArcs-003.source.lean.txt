import ActualUpperParentEntry

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Function Metric Topology ContinuousMap unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage stageMap blockIn)
open SmoothStageLead
open ActualExplicitSeam (collar)
open CassonDesignRealization.ArbitraryTree (nodeBlock isClosedEmbedding_nodeBlock)

variable (T : LevelTree) (v : Vertex T 6)

private theorem firstSeam_injective : Injective (firstSeam T v) := by
  intro w u h
  exact Subtype.ext (eq_of_heq (SeamIndex.mk.inj h).2)

private theorem entryTip_injective :
    Injective (fun w => firstEntryStage T v w 0) := by
  intro w u h
  by_contra hwu
  exact (collar (firstSeam T v w)).off_others _
    (SSLeafCrossing.crossingSrc_model _ _ (firstEntryCoord_mem T v w 0)).1
    (firstSeam T v u) (fun he => hwu ((firstSeam_injective T v) he.symm))
    ⟨axisMark (FirstCount T v u), (firstEntryStage_zero_mark T v u).symm.trans h.symm⟩

private theorem disjoint_entry_neighborhoods :
    ∃ O : BranchVertex T v 1 → Set (Stage T 7),
      (∀ w, IsOpen (O w) ∧ firstEntryStage T v w 0 ∈ O w) ∧
      Pairwise (fun w u => Disjoint (O w) (O u)) := by
  classical
  let f := fun w => firstEntryStage T v w 0
  have h (w u : BranchVertex T v 1) : ∃ U W : Set (Stage T 7),
      IsOpen U ∧ IsOpen W ∧ f w ∈ U ∧ f u ∈ W ∧ (w ≠ u → Disjoint U W) := by
    by_cases he : w = u
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, mem_univ _, mem_univ _, fun hn => (hn he).elim⟩
    · obtain ⟨U,W,hU,hW,hw,hu,hd⟩ := t2_separation ((entryTip_injective T v).ne he)
      exact ⟨U,W,hU,hW,hw,hu,fun _ => hd⟩
  choose U W hU hW hw hu hd using h
  refine ⟨fun w => ⋂ u, (U w u ∩ W u w), ?_, ?_⟩
  · intro w
    exact ⟨isOpen_iInter_of_finite (fun u => (hU w u).inter (hW u w)),
      mem_iInter.mpr fun u => ⟨hw w u,hu u w⟩⟩
  · intro w u hwu
    rw [Set.disjoint_left]
    intro p hp hq
    exact Set.disjoint_left.mp (hd w u hwu) (mem_iInter.mp hp u).1 (mem_iInter.mp hq w).2

/-- One synchronized finite choice of inward lengths, leaving the seam parameter fixed. -/
private theorem entryLengths :
    ∃ a : BranchVertex T v 1 → ℝ,
      (∀ w, 0 < a w ∧ a w ≤ 1) ∧
      ∀ {w u : BranchVertex T v 1}, w ≠ u → ∀ (t r : I),
        (t : ℝ) ≤ a w → (r : ℝ) ≤ a u →
        firstEntryStage T v w t ≠ firstEntryStage T v u r := by
  obtain ⟨O,hO,hd⟩ := disjoint_entry_neighborhoods T v
  have h (w : BranchVertex T v 1) :
      ∃ a : ℝ, (0 < a ∧ a ≤ 1) ∧ ∀ t : I, (t : ℝ) ≤ a → firstEntryStage T v w t ∈ O w := by
    have ho := (hO w).1.preimage (firstEntryStage T v w).continuous
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho 0 (hO w).2
    refine ⟨min 1 (ε / 2), ⟨lt_min zero_lt_one (half_pos hε), min_le_left _ _⟩, ?_⟩
    intro t ht
    apply he
    rw [Metric.mem_ball]
    change dist (t : ℝ) 0 < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (ht.trans (min_le_right _ _)) (half_lt_self hε)
  choose a ha hmem using h
  refine ⟨a,ha,?_⟩
  intro w u hwu t r ht hr he
  exact Set.disjoint_left.mp (hd hwu) (hmem w t ht) (he ▸ hmem u r hr)

def firstEntryLength (w : BranchVertex T v 1) : ℝ := (entryLengths T v).choose w

theorem firstEntryLength_pos (w : BranchVertex T v 1) : 0 < firstEntryLength T v w :=
  ((entryLengths T v).choose_spec.1 w).1

theorem firstEntryLength_le_one (w : BranchVertex T v 1) : firstEntryLength T v w ≤ 1 :=
  ((entryLengths T v).choose_spec.1 w).2

def firstEntryTime (w : BranchVertex T v 1) (t : I) : I :=
  ⟨firstEntryLength T v w * (t : ℝ),
    mul_nonneg (firstEntryLength_pos T v w).le t.property.1,
    (mul_le_of_le_one_right (firstEntryLength_pos T v w).le t.property.2).trans
      (firstEntryLength_le_one T v w)⟩

private theorem firstEntryTime_le (w : BranchVertex T v 1) (t : I) :
    (firstEntryTime T v w t : ℝ) ≤ firstEntryLength T v w :=
  mul_le_of_le_one_right (firstEntryLength_pos T v w).le t.property.2

@[simp] theorem firstEntryTime_zero (w : BranchVertex T v 1) :
    firstEntryTime T v w 0 = 0 := by
  apply Subtype.ext
  exact mul_zero _

theorem firstEntryTime_injective (w : BranchVertex T v 1) : Injective (firstEntryTime T v w) := by
  intro t u h
  apply Subtype.ext
  exact mul_left_cancel₀ (firstEntryLength_pos T v w).ne' (congrArg Subtype.val h)

private theorem firstEntryStage_short_injective :
    Injective (fun p : BranchVertex T v 1 × I => firstEntryStage T v p.1 (firstEntryTime T v p.1 p.2)) := by
  rintro ⟨w,t⟩ ⟨u,r⟩ h
  have hwu : w = u := by
    by_contra hn
    exact (entryLengths T v).choose_spec.2 hn _ _
      (firstEntryTime_le T v w t) (firstEntryTime_le T v u r) h
  subst u
  exact Prod.ext rfl (firstEntryTime_injective T v w (firstEntryStage_injective T v w h))

/-- The literal depth-six block homeomorphism to its range in stage seven. -/
def firstParentToRange :
    FiniteKinkPlumbing.Space (T.sign 6 v) ≃ₜ range (blockIn T 7 6 (by decide) v) := by
  let F := blockIn T 7 6 (by decide) v
  have hf : Injective F := fun _ _ h =>
    (isClosedEmbedding_nodeBlock T 6 v).injective (congrArg Subtype.val h)
  exact (F.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph

/-- An inward edge in the original parent block for every original attaching port. -/
def firstParentArc (w : BranchVertex T v 1) : C(I,FiniteKinkPlumbing.Space (T.sign 6 v)) :=
  let h := firstEntryTime T v w
  let F := firstEntryStage T v w
  let f : C(I,range (blockIn T 7 6 (by decide) v)) :=
    ⟨fun t => ⟨F (h t), firstEntryStage_parent T v w (h t)⟩,
      (F.continuous.comp ((continuous_const.mul continuous_subtype_val).subtype_mk _)).subtype_mk _⟩
  ((firstParentToRange T v).symm : C(_, _)).comp f

theorem firstParentArc_stage (w : BranchVertex T v 1) (t : I) :
    blockIn T 7 6 (by decide) v (firstParentArc T v w t) =
      firstEntryStage T v w (firstEntryTime T v w t) :=
  congrArg Subtype.val ((firstParentToRange T v).apply_symm_apply _)

def firstParentArcInBranch (w : BranchVertex T v 1) : C(I,Branch T v 1) :=
  (branchStep T v 0).comp (((branchRootHomeomorph T v) : C(_, _)).comp (firstParentArc T v w))

theorem firstParentArcInBranch_stage (w : BranchVertex T v 1) (t : I) :
    (firstParentArcInBranch T v w t).val =
      firstEntryStage T v w (firstEntryTime T v w t) :=
  firstParentArc_stage T v w t

theorem firstParentArcInBranch_zero (w : BranchVertex T v 1) :
    firstParentArcInBranch T v w 0 = firstCollarArc T v w 1 := by
  apply Subtype.ext
  rw [firstParentArcInBranch_stage, firstEntryTime_zero, firstEntryStage_zero]

theorem firstParentArc_zero (w : BranchVertex T v 1) :
    firstParentArc T v w 0 = firstParentMark T v ⟨w,axisMark (FirstCount T v w)⟩ := by
  have he := firstParentArcInBranch_zero T v w
  rw [firstCollarArc_one] at he
  exact (isClosedEmbedding_nodeBlock T 6 v).injective
    (congrArg (fun p : Branch T v 1 => p.val.val) he)

theorem firstParentArc_explicit_zero (w : BranchVertex T v 1) :
    firstParentArc T v w 0 =
      CoreFramedTubeBridge.explicitAttachMap (T.sign 6 v) (fun _ => FirstCount T v w)
        (firstPort T v w) (axisMark (FirstCount T v w)) := by
  rw [firstParentArc_zero, firstParentMark_apply]
  let a := axisMark (FirstCount T v w)
  let e := FiniteCorrectedOuterMark.markingTwist (T.sign 7 w.val)
  have he : e a = a := FiniteCorrectedOuterMark.markingTwist_center _ a.1
  have hs : e.symm a = a := e.injective ((e.apply_symm_apply a).trans he.symm)
  rw [hs]

theorem firstParentArc_interior (w : BranchVertex T v 1) {t : I} (ht : t ≠ 0) :
    (firstParentArcInBranch T v w t).val ∈ interior (range (blockIn T 7 6 (by decide) v)) := by
  rw [firstParentArcInBranch_stage]
  apply firstEntryStage_mem_parent_interior
  intro h
  exact ht (firstEntryTime_injective T v w (h.trans (firstEntryTime_zero T v w).symm))

theorem firstParentArc_avoids_seams (w : BranchVertex T v 1) {t : I} (ht : t ≠ 0) :
    (firstParentArcInBranch T v w t).val ∉ seamLocus T 7 := by
  rw [firstParentArcInBranch_stage]
  apply firstEntryStage_avoids_seams
  intro h
  exact ht (firstEntryTime_injective T v w (h.trans (firstEntryTime_zero T v w).symm))

def firstParentArcFamily : C(BranchVertex T v 1 × I,Branch T v 1) :=
  ⟨fun p => firstParentArcInBranch T v p.1 p.2, by
    rw [continuous_prod_of_discrete_left]
    exact fun w => (firstParentArcInBranch T v w).continuous⟩

theorem isClosedEmbedding_firstParentArcFamily : IsClosedEmbedding (firstParentArcFamily T v) := by
  apply (firstParentArcFamily T v).continuous.isClosedEmbedding
  intro p q h
  have he := congrArg (fun x : Branch T v 1 => x.val) h
  change (firstParentArcInBranch T v p.1 p.2).val =
    (firstParentArcInBranch T v q.1 q.2).val at he
  rw [firstParentArcInBranch_stage, firstParentArcInBranch_stage] at he
  exact firstEntryStage_short_injective T v he

end Poincare4D.ActualMitosis
