import StageStarOpen

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageStarNeighborhood
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge
open ActualCorrectedAttachmentBoundary

/-- The local corrected quotient retains precisely the local parent faces. -/
theorem local_parent_boundary_iff (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    adjunctionLower (i := starMark T d v) (starAttach T d v) p ∈
        retainedBoundary (T.sign d v) (childCounts T d v) (childSigns T d v) ↔
      p ∈ keptParent (T.sign d v) (childCounts T d v) :=
  MarkedAdjunctionBoundary.lower_mem_iff _ _ (injective_correctedChildMark (childSigns T d v))
    (injective_parentMark (T.sign d v) (childCounts T d v)) _ _ _
    (childMark_mem_kept_iff (childCounts T d v) (childSigns T d v))
    (parentMark_mem_kept_iff (T.sign d v) (childCounts T d v)) p

/-- This membership statement uses the actual child's index, not a uniform
or one-child replacement of the original finite family. -/
theorem local_child_boundary_iff (T : LevelTree) (d : ℕ) (v : Vertex T d)
    (k : Fin (T.kinkCount d v)) (p : FiniteKinkPlumbing.Space (childSigns T d v k)) :
    adjunctionCell (starMark T d v) (starAttach T d v) ⟨k,p⟩ ∈
        retainedBoundary (T.sign d v) (childCounts T d v) (childSigns T d v) ↔
      p ∈ incomingKept (childSigns T d v k) := by
  refine (MarkedAdjunctionBoundary.cell_mem_iff _ _ (injective_correctedChildMark (childSigns T d v))
    (injective_parentMark (T.sign d v) (childCounts T d v)) _ _ _
    (childMark_mem_kept_iff (childCounts T d v) (childSigns T d v))
    (parentMark_mem_kept_iff (T.sign d v) (childCounts T d v)) ⟨k,p⟩).trans ?_
  change (p ∈ FiniteKinkBoundary.boundarySet (childSigns T d v k) ∧
      ¬ ∃ a : FiniteKinkMarkedAttachment.Trace (childCounts T d v),
        a ∈ traceInterior (childCounts T d v) ∧ starMark T d v a = ⟨k,p⟩) ↔
    (p ∈ FiniteKinkBoundary.boundarySet (childSigns T d v k) ∧
      ¬ ∃ a, ‖(a.2 : Plane)‖ < normalRadius ∧
        FiniteCorrectedOuterMark.correctedMark (childSigns T d v k) a = p)
  apply and_congr_right
  intro _
  apply not_congr
  constructor
  · rintro ⟨⟨j,a⟩,ha,h⟩
    have hj : j=k := congrArg Sigma.fst h
    subst j
    exact ⟨a,ha,eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨⟨k,a⟩,ha,congrArg (Sigma.mk k) h⟩

theorem not_selected_of_depth (T : LevelTree) (d e : ℕ) (v : Vertex T d) (w : Vertex T e)
    (h0 : e ≠ d) (h1 : e ≠ d+1) : ¬ selectedIndex T d v ⟨e,w⟩ := by
  rintro (h | ⟨k,h⟩)
  · exact h0 (congrArg Sigma.fst h)
  · exact h1 (congrArg Sigma.fst h)

/-- On the star open set a nonroot parent cannot lie on its incoming torus:
that would give an excluded representative in the preceding level. -/
theorem parent_not_incoming (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v))
    (hp : stageBlock T N d (le_trans (Nat.le_succ d) hd) v p ∈ starOpenSet T N d v) :
    d ≠ 0 → p ∉ range (FiniteCorrectedOuterMark.correctedMark (T.sign d v)) := by
  cases d with
  | zero => exact fun h => False.elim (h rfl)
  | succ e =>
    intro _ hh
    obtain ⟨a,ha⟩ := hh
    have he : e+1 ≤ N := by omega
    have hs := complete_corrected_seam T N e he v a
    apply hp
    rw [←ha,←hs]
    exact mem_external_of_not_selected T N (e+1) e (by omega) v (T.children e v).1
      (not_selected_of_depth T (e+1) e v _ (by omega) (by omega)) _

/-- On the star open set an immediate child cannot lie on a seam to a
further original block when that further level is present in Stage T N. -/
theorem child_not_outgoing (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (v : Vertex T d) (k : Fin (T.kinkCount d v))
    (p : FiniteKinkPlumbing.Space (childSigns T d v k))
    (hp : stageBlock T N (d+1) hd (childVertex T d v k) p ∈ starOpenSet T N d v)
    (hn : d+1 < N) :
    p ∉ range (FiniteKinkMarkedAttachment.parentMark
      (explicitAttachMap (childSigns T d v k) (childCounts T (d+1) (childVertex T d v k)))) := by
  rintro ⟨⟨j,a⟩,ha⟩
  have he : (d+1)+1 ≤ N := by omega
  have hs := seam_coherence T N (d+1) he (childVertex T d v k) ⟨j,a⟩
  change stageBlock T N ((d+1)+1) he (childVertex T (d+1) (childVertex T d v k) j)
      (FiniteCorrectedOuterMark.correctedMark _ a) =
    stageBlock T N (d+1) _ (childVertex T d v k) (starAttach T (d+1) (childVertex T d v k) ⟨j,a⟩) at hs
  apply hp
  rw [←ha]
  change stageBlock T N (d+1) hd (childVertex T d v k)
    (starAttach T (d+1) (childVertex T d v k) ⟨j,a⟩) ∈ externalBlocks T N d v
  rw [←hs]
  exact mem_external_of_not_selected T N d ((d+1)+1) he v _
    (not_selected_of_depth T d ((d+1)+1) v _ (by omega) (by omega)) _

theorem parent_kept_iff_on_open (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d)
    (p : FiniteKinkPlumbing.Space (T.sign d v))
    (hp : stageBlock T N d (le_trans (Nat.le_succ d) hd) v p ∈ starOpenSet T N d v) :
    p ∈ keptBlock T N d v ↔ p ∈ keptParent (T.sign d v) (childCounts T d v) := by
  constructor
  · intro h
    exact h.2.2 (by omega)
  · intro h
    refine ⟨h.1,?_,fun _ => h⟩
    intro h0
    refine ⟨h.1,?_⟩
    rintro ⟨a,_,ha⟩
    exact parent_not_incoming T N d hd v p hp h0 ⟨a,ha⟩

theorem child_kept_iff_on_open (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d)
    (k : Fin (T.kinkCount d v)) (p : FiniteKinkPlumbing.Space (childSigns T d v k))
    (hp : stageBlock T N (d+1) hd (childVertex T d v k) p ∈ starOpenSet T N d v) :
    p ∈ keptBlock T N (d+1) (childVertex T d v k) ↔ p ∈ incomingKept (childSigns T d v k) := by
  constructor
  · intro h
    exact h.2.1 (by omega)
  · intro h
    refine ⟨h.1,fun _ => h,?_⟩
    intro hn
    refine ⟨h.1,?_⟩
    rintro ⟨a,_,ha⟩
    exact child_not_outgoing T N d hd v k p hp hn ⟨a,ha⟩

/-- Exact retained-boundary transport on the entire open neighbourhood, not
only a statement about the seam or the central generator circles. -/
theorem boundary_iff_on_open (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (v : Vertex T d)
    (x : Star T d v) (hx : starMap T N d hd v x ∈ starOpenSet T N d v) :
    starMap T N d hd v x ∈ retainedStageBoundary T N ↔
      x ∈ retainedBoundary (T.sign d v) (childCounts T d v) (childSigns T d v) := by
  induction x using Quot.inductionOn with
  | h x =>
    cases x with
    | inl b =>
      rcases b with ⟨k,p⟩
      change stageBlock T N (d+1) hd (childVertex T d v k) p ∈ retainedStageBoundary T N ↔
        adjunctionCell (starMark T d v) (starAttach T d v) ⟨k,p⟩ ∈ _
      rw [stageBlock_mem_iff,local_child_boundary_iff]
      exact child_kept_iff_on_open T N d hd v k p hx
    | inr p =>
      change stageBlock T N d (le_trans (Nat.le_succ d) hd) v p ∈ retainedStageBoundary T N ↔
        adjunctionLower (i := starMark T d v) (starAttach T d v) p ∈ _
      rw [stageBlock_mem_iff,local_parent_boundary_iff]
      exact parent_kept_iff_on_open T N d hd v p hx

end Poincare4D.ActualStageStarNeighborhood
