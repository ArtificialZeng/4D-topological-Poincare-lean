import CorrectedWindowComparison

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology Function
namespace Poincare4D.ActualCorrectedInfiniteCasson
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

/-- Complete original corrected attaching torus, at its original radius and
with every normal parameter; not just its central generator circle. -/
theorem complete_corrected_seam (T : LevelTree) (n d : ℕ) (hd : d+1 ≤ n)
    (w : Vertex T (d+1))
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w)) :
    stageBlock T n d (le_trans (Nat.le_succ d) hd) (T.children d w).1
      (CoreFramedTubeBridge.explicitAttachMap (T.sign d (T.children d w).1)
        (fun _ => T.kinkCount (d+1) w) (T.children d w).2 a)=
    stageBlock T n (d+1) hd w
      (FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a) :=
  Quotient.sound (.rel _ _ (.seam d w a))

theorem injective_stageBlock (T : LevelTree) (n d : ℕ) (hd : d ≤ n) (v : Vertex T d) :
    Injective (stageBlock T n d hd v) := by
  intro p q he
  have h := congrArg (fun x => (InfiniteCorrected.homeomorph T (inclusion T n x)).val) he
  exact (isClosedEmbedding_nodeBlock T d v).injective h

theorem isClosedEmbedding_stageBlock (T : LevelTree) (n d : ℕ) (hd : d ≤ n) (v : Vertex T d) :
    IsClosedEmbedding (stageBlock T n d hd v) :=
  (stageBlock T n d hd v).continuous.isClosedEmbedding (injective_stageBlock T n d hd v)

theorem surjective_root_stage (T : LevelTree) :
    Surjective (stageBlock T 0 0 le_rfl (rootVertex T)) := by
  intro x
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨⟨⟨d,v⟩,p⟩,hd⟩
    have hh : d=0 := Nat.eq_zero_of_le_zero hd
    subst d
    have hv := rootVertex_unique T v
    subst v
    exact ⟨p,rfl⟩

/-- The base of this tower is the original unfilled plumbing block. -/
def rootStageHomeomorph (T : LevelTree) :
    FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T)) ≃ₜ Stage T 0 :=
  (isClosedEmbedding_stageBlock T 0 0 le_rfl (rootVertex T)).isEmbedding.toHomeomorphOfSurjective
    (surjective_root_stage T)

theorem rootStageHomeomorph_mark (T : LevelTree)
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T))) :
    rootStageHomeomorph T (FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)) a)=
      stageRootMark T 0 a := rfl

theorem isClosedEmbedding_stageRootMark (T : LevelTree) (n : ℕ) :
    IsClosedEmbedding (stageRootMark T n) :=
  (isClosedEmbedding_stageBlock T n 0 (Nat.zero_le n) (rootVertex T)).comp
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _)

theorem range_inclusion (T : LevelTree) (n : ℕ) :
    range (inclusion T n)=⋃ d : Fin (n+1), ⋃ v : Vertex T d, range (InfiniteCorrected.blockIn T d v) := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using Quotient.inductionOn with
    | h x =>
      rcases x with ⟨⟨⟨d,v⟩,p⟩,hd⟩
      exact mem_iUnion.mpr ⟨⟨d,Nat.lt_succ_of_le hd⟩,mem_iUnion.mpr ⟨v,p,rfl⟩⟩
  · intro x hx
    obtain ⟨d,hv⟩ := mem_iUnion.mp hx
    obtain ⟨v,p,rfl⟩ := mem_iUnion.mp hv
    exact ⟨stageBlock T n d (Nat.le_of_lt_succ d.isLt) v p,rfl⟩

theorem stages_cover (T : LevelTree) : ⋃ n,range (inclusion T n)=univ := by
  apply eq_univ_of_forall
  intro x
  induction x using Quotient.inductionOn with
  | h x => exact mem_iUnion.mpr ⟨x.1.1,stageQuotient T x.1.1 ⟨x,le_refl _⟩,rfl⟩

theorem successive_range (T : LevelTree) (n : ℕ) :
    range (inclusion T (n+1))=range (inclusion T n) ∪
      ⋃ v : Vertex T (n+1),range (InfiniteCorrected.blockIn T (n+1) v) := by
  rw [range_inclusion T (n+1),range_inclusion T n]
  ext x
  constructor
  · intro hx
    obtain ⟨d,hv⟩ := mem_iUnion.mp hx
    obtain ⟨v,p,rfl⟩ := mem_iUnion.mp hv
    rcases d with ⟨d,hbound⟩
    by_cases hd : d=n+1
    · right
      subst d
      exact mem_iUnion.mpr ⟨v,p,rfl⟩
    · left
      have hdn : d<n+1 := by omega
      exact mem_iUnion.mpr ⟨⟨d,hdn⟩,mem_iUnion.mpr ⟨v,p,rfl⟩⟩
  · rintro (hx|hx)
    · obtain ⟨d,hv⟩ := mem_iUnion.mp hx
      obtain ⟨v,p,rfl⟩ := mem_iUnion.mp hv
      exact mem_iUnion.mpr ⟨⟨d,Nat.lt_succ_of_lt d.isLt⟩,mem_iUnion.mpr ⟨v,p,rfl⟩⟩
    · obtain ⟨v,p,rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨n+1,Nat.lt_succ_self _⟩,mem_iUnion.mpr ⟨v,p,rfl⟩⟩

end Poincare4D.ActualCorrectedInfiniteCasson
#print axioms Poincare4D.ActualCorrectedInfiniteCasson.rootStageHomeomorph
#print axioms Poincare4D.ActualCorrectedInfiniteCasson.complete_corrected_seam
#print axioms Poincare4D.ActualCorrectedInfiniteCasson.successive_range
