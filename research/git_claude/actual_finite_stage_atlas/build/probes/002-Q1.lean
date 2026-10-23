import StageStarTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageOffSeam
open Set Metric Topology Function GlobalSelfPlumbing DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary CoreFramedTubeBridge

variable (T : LevelTree) (N : ℕ)

/-! ## Which original blocks can share a point of `Stage T N` -/

theorem nodeBlock_eq_of_stage {d e : ℕ} {hd : d ≤ N} {he : e ≤ N} {v : Vertex T d} {w : Vertex T e}
    {p : FiniteKinkPlumbing.Space (T.sign d v)} {q : FiniteKinkPlumbing.Space (T.sign e w)}
    (h : stageBlock T N d hd v p = stageBlock T N e he w q) :
    CassonDesignRealization.ArbitraryTree.nodeBlock T d v p = CassonDesignRealization.ArbitraryTree.nodeBlock T e w q :=
  congrArg (fun x => (InfiniteCorrected.homeomorph T (inclusion T N x)).val) h

theorem same_level {d : ℕ} {hd hd' : d ≤ N} {v w : Vertex T d}
    {p : FiniteKinkPlumbing.Space (T.sign d v)} {q : FiniteKinkPlumbing.Space (T.sign d w)}
    (h : stageBlock T N d hd v p = stageBlock T N d hd' w q) : v = w := by
  by_contra hv
  have h' := nodeBlock_eq_of_stage T N h
  exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T d hv)
    ⟨CassonDesignRealization.ArbitraryTree.block (T.sign d v) p,rfl⟩ ⟨CassonDesignRealization.ArbitraryTree.block (T.sign d w) q,h'.symm⟩

theorem adjacent_level {d : ℕ} {hd : d ≤ N} {hd' : d+1 ≤ N} {v : Vertex T d} {w : Vertex T (d+1)}
    {p : FiniteKinkPlumbing.Space (T.sign d v)} {q : FiniteKinkPlumbing.Space (T.sign (d+1) w)}
    (h : stageBlock T N d hd v p = stageBlock T N (d+1) hd' w q) : (T.children d w).1 = v := by
  by_contra hv
  have h' := nodeBlock_eq_of_stage T N h
  exact disjoint_left.mp (CassonDesignRealization.ArbitraryTree.disjoint_regions T d (Ne.symm hv))
    ⟨CassonDesignRealization.ArbitraryTree.block (T.sign d v) p,rfl⟩
    (CassonDesignRealization.ArbitraryTree.region_nested T d w ⟨CassonDesignRealization.ArbitraryTree.block (T.sign (d+1) w) q,h'.symm⟩)

theorem far_levels {d e : ℕ} (hde : d+2 ≤ e) {hd : d ≤ N} {he : e ≤ N} {v : Vertex T d} {w : Vertex T e}
    (p : FiniteKinkPlumbing.Space (T.sign d v)) (q : FiniteKinkPlumbing.Space (T.sign e w)) :
    stageBlock T N d hd v p ≠ stageBlock T N e he w q := by
  intro h
  have h' := nodeBlock_eq_of_stage T N h
  have hm : CassonDesignRealization.ArbitraryTree.nodeBlock T e w q ∈ InfiniteCorrected.levelSet T (d+2) :=
    InfiniteCorrected.antitone_levelSet T hde (mem_iUnion.mpr ⟨w,⟨CassonDesignRealization.ArbitraryTree.block (T.sign e w) q,rfl⟩⟩)
  rw [← h'] at hm
  exact InfiniteCorrected.block_not_mem_two_levels T d v p hm

/-- Every point of `Stage T N` is a point of some original block (levels `0..N`). -/
theorem exists_block (x : Stage T N) :
    ∃ (d : ℕ) (hd : d ≤ N) (v : Vertex T d) (p : FiniteKinkPlumbing.Space (T.sign d v)),
      stageBlock T N d hd v p = x := by
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with ⟨⟨⟨d,v⟩,p⟩,hd⟩
    exact ⟨d,hd,v,p,rfl⟩

theorem child_of_parent {d : ℕ} {v : Vertex T d} {w : Vertex T (d+1)} (h : (T.children d w).1 = v) :
    ∃ k, w = ActualStageStarNeighborhood.childVertex T d v k := by
  generalize hc : T.children d w = c at h
  rcases c with ⟨v',k⟩
  change v' = v at h
  subst h
  exact ⟨k,((T.children d).symm_apply_apply w).symm.trans (congrArg (T.children d).symm hc)⟩

end Poincare4D.ActualFiniteStageOffSeam
