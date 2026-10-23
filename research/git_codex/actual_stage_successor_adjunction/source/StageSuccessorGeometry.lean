import StageSuccessorTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageSuccessorAdjunction
open Set Topology Function ContinuousMap
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson CoreFramedTubeBridge

def newIn (T : LevelTree) (n : ℕ) : C(NewBlocks T n,Stage T (n+1)) :=
  ⟨fun x => stageBlock T (n+1) (n+1) le_rfl x.1 x.2,
    continuous_sigma (fun w => (stageBlock T (n+1) (n+1) le_rfl w).continuous)⟩

abbrev oldIn (T : LevelTree) (n : ℕ) := stageMap T (Nat.le_succ n)

def fold (T : LevelTree) (n : ℕ) : C(NewBlocks T n ⊕ Stage T n,Stage T (n+1)) :=
  ⟨Sum.elim (newIn T n) (oldIn T n),
    (newIn T n).continuous.sumElim (oldIn T n).continuous⟩

theorem next_coherence (T : LevelTree) (n : ℕ) (a : NewMarks T n) :
    newIn T n (nextMark T n a) = oldIn T n (nextAttach T n a) := by
  exact (complete_corrected_seam T (n+1) n le_rfl a.1 a.2).symm

theorem injective_newIn (T : LevelTree) (n : ℕ) : Injective (newIn T n) := by
  rintro ⟨v,p⟩ ⟨w,q⟩ h
  have hh := congrArg (fun z => (InfiniteCorrected.homeomorph T (inclusion T (n+1) z)).val) h
  change nodeBlock T (n+1) v p = nodeBlock T (n+1) w q at hh
  have hv : v = w := by
    by_contra hne
    exact disjoint_left.mp (disjoint_regions T (n+1) hne)
      ⟨block (T.sign (n+1) v) p,rfl⟩ ⟨block (T.sign (n+1) w) q,hh.symm⟩
  subst w
  have hp := (isClosedEmbedding_nodeBlock T (n+1) v).injective hh
  subst q
  rfl

theorem injective_nextMark (T : LevelTree) (n : ℕ) : Injective (nextMark T n) := by
  rintro ⟨v,a⟩ ⟨w,b⟩ h
  have hv : v=w := congrArg Sigma.fst h
  subst w
  have hab : FiniteCorrectedOuterMark.correctedMark (T.sign (n+1) v) a =
      FiniteCorrectedOuterMark.correctedMark (T.sign (n+1) v) b := Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
  have he := (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).injective hab
  subst b
  rfl

theorem injective_nextAttach (T : LevelTree) (n : ℕ) : Injective (nextAttach T n) := by
  intro a b h
  apply injective_nextMark T n
  apply injective_newIn T n
  rw [next_coherence,next_coherence,h]

theorem surjective_fold (T : LevelTree) (n : ℕ) : Surjective (fold T n) := by
  intro x
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨⟨⟨d,v⟩,p⟩,hd⟩
    change d ≤ n+1 at hd
    by_cases he : d=n+1
    · subst d
      exact ⟨Sum.inl ⟨v,p⟩,rfl⟩
    · have hn : d≤n := by omega
      exact ⟨Sum.inr (stageBlock T n d hn v p),rfl⟩

theorem fold_cross (T : LevelTree) (n : ℕ) (a : NewBlocks T n) (x : Stage T n) :
    newIn T n a = oldIn T n x ↔
      ∃ z : NewMarks T n, nextMark T n z = a ∧ nextAttach T n z = x := by
  constructor
  · intro he
    rcases a with ⟨w,p⟩
    induction x using Quotient.inductionOn with
    | h x =>
      rcases x with ⟨⟨⟨d,v⟩,q⟩,hd⟩
      have hh := congrArg (fun z => (InfiniteCorrected.homeomorph T (inclusion T (n+1) z)).val) he
      change nodeBlock T (n+1) w p = nodeBlock T d v q at hh
      have hdn : d=n := by
        by_contra hne
        have hlt : d<n := lt_of_le_of_ne hd hne
        have hm : nodeBlock T (n+1) w p ∈ InfiniteCorrected.levelSet T (d+2) :=
          InfiniteCorrected.antitone_levelSet T (by omega)
            (mem_iUnion.mpr ⟨w,⟨block (T.sign (n+1) w) p,rfl⟩⟩)
        rw [hh] at hm
        exact InfiniteCorrected.block_not_mem_two_levels T d v q hm
      subst d
      have hv : v=(T.children n w).1 := by
        by_contra hne
        exact disjoint_left.mp (disjoint_regions T n hne)
          ⟨block (T.sign n v) q,rfl⟩
          (region_nested T n w ⟨block (T.sign (n+1) w) p,hh⟩)
      subst v
      obtain ⟨z,hq,hp⟩ := (InfiniteCorrected.adjacent_block_equal_iff T n w q p).mp hh.symm
      refine ⟨⟨w,z⟩,?_,?_⟩
      · exact congrArg (Sigma.mk w) hp.symm
      · change stageBlock T n n le_rfl (T.children n w).1 _ = stageBlock T n n _ _ q
        rw [hq]
  · rintro ⟨z,rfl,rfl⟩
    exact next_coherence T n z

end Poincare4D.ActualStageSuccessorAdjunction
