import PrefixComparisonCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CorrectedPrefixComparison
open Set Topology Function
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

/-- The exact frozen target, with no geometric or recognition assumptions. -/
def comparison (T : LevelTree) : Comparison T where
  e := homeomorph T
  block_eq := homeomorph_block T
  root_eq := homeomorph_root T
  naturality := homeomorph_naturality T
  base_eq := homeomorph_base T

theorem prefixComparisonTarget_holds : prefixComparisonTarget :=
  fun T => ⟨comparison T⟩

/-- The complete corrected torus, including its closed normal rim, is the
same seam on the actual R3 carrier. -/
theorem subspace_complete_seam (T : LevelTree) (m d : ℕ) (hd : d+1 ≤ m)
    (w : Vertex T (d+1))
    (a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w)) :
    PlacementContractR3.blockIn T m d (le_trans (Nat.le_succ d) hd) (T.children d w).1
      (CoreFramedTubeBridge.explicitAttachMap (T.sign d (T.children d w).1)
        (fun _ => T.kinkCount (d+1) w) (T.children d w).2 a) =
    PlacementContractR3.blockIn T m (d+1) hd w
      (FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a) := by
  have h := congrArg (homeomorph T m)
    (ActualCorrectedInfiniteCasson.complete_corrected_seam T m d hd w a)
  simpa only [homeomorph_block] using h

/-- Exact old-prefix/new-block intersection. This is the gluing lemma at each
successor: no older block, extra point or smaller normal torus is substituted. -/
theorem step_intersection_iff (T : LevelTree) (m : ℕ)
    (x : ActualCorrectedInfiniteCasson.Stage T m) (w : Vertex T (m+1))
    (q : FiniteKinkPlumbing.Space (T.sign (m+1) w)) :
    read T m x = nodeBlock T (m+1) w q ↔
      ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount (m+1) w),
        x = ActualCorrectedInfiniteCasson.stageBlock T m m le_rfl (T.children m w).1
          (CoreFramedTubeBridge.explicitAttachMap (T.sign m (T.children m w).1)
            (fun _ => T.kinkCount (m+1) w) (T.children m w).2 a) ∧
        q = FiniteCorrectedOuterMark.correctedMark (T.sign (m+1) w) a := by
  constructor
  · intro h
    induction x using Quotient.inductionOn with
    | h x =>
      rcases x with ⟨⟨⟨d,v⟩,p⟩,hd⟩
      change nodeBlock T d v p = nodeBlock T (m+1) w q at h
      change d ≤ m at hd
      by_cases hdm : d = m
      · subst d
        have hv : v = (T.children m w).1 := by
          by_contra hv
          exact disjoint_left.mp (disjoint_regions T m hv)
            ⟨block (T.sign m v) p,rfl⟩
            (region_nested T m w ⟨block (T.sign (m+1) w) q,h.symm⟩)
        subst v
        obtain ⟨a,hp,hq⟩ := (InfiniteCorrected.adjacent_block_equal_iff T m w p q).mp h
        exact ⟨a,congrArg (ActualCorrectedInfiniteCasson.stageBlock T m m le_rfl
          (T.children m w).1) hp,hq⟩
      · have hfar : d+2 ≤ m+1 := by omega
        have hm : nodeBlock T (m+1) w q ∈ InfiniteCorrected.levelSet T (d+2) :=
          InfiniteCorrected.antitone_levelSet T hfar
            (mem_iUnion.mpr ⟨w,⟨block (T.sign (m+1) w) q,rfl⟩⟩)
        rw [←h] at hm
        exact False.elim (InfiniteCorrected.block_not_mem_two_levels T d v p hm)
  · rintro ⟨a,rfl,rfl⟩
    exact (InfiniteCorrected.adjacent_block_equal_iff T m w _ _).mpr ⟨a,rfl,rfl⟩

/-- Base of the finite-prefix induction: the original unfilled root block. -/
theorem stageSet_zero (T : LevelTree) :
    PlacementContractR3.stageSet T 0 = range (nodeBlock T 0 (rootVertex T)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨d,hv⟩ := mem_iUnion.mp hx
    obtain ⟨v,p,hp⟩ := mem_iUnion.mp hv
    have hd : d.val = 0 := by omega
    rcases d with ⟨d,hd'⟩
    dsimp at hd
    subst d
    have hv := rootVertex_unique T v
    subst v
    exact ⟨p,hp⟩
  · rintro ⟨p,rfl⟩
    exact mem_iUnion.mpr ⟨⟨0,by omega⟩,mem_iUnion.mpr ⟨rootVertex T,p,rfl⟩⟩

/-- Successor of the prefix induction: adjoin exactly the next finite level. -/
theorem stageSet_succ (T : LevelTree) (m : ℕ) :
    PlacementContractR3.stageSet T (m+1) = PlacementContractR3.stageSet T m ∪
      ⋃ v : Vertex T (m+1),range (nodeBlock T (m+1) v) := by
  ext x
  constructor
  · intro hx
    obtain ⟨d,hv⟩ := mem_iUnion.mp hx
    obtain ⟨v,p,rfl⟩ := mem_iUnion.mp hv
    rcases d with ⟨d,hd⟩
    by_cases he : d = m+1
    · subst d
      exact Or.inr (mem_iUnion.mpr ⟨v,p,rfl⟩)
    · exact Or.inl (mem_iUnion.mpr ⟨⟨d,by omega⟩,mem_iUnion.mpr ⟨v,p,rfl⟩⟩)
  · rintro (hx|hx)
    · exact PlacementContractR3.stageSet_mono T (Nat.le_succ m) hx
    · obtain ⟨v,p,rfl⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨m+1,by omega⟩,mem_iUnion.mpr ⟨v,p,rfl⟩⟩

/-- The whole root agrees with the accepted corrected presentation adapter. -/
theorem homeomorph_root_ambient (T : LevelTree) (m : ℕ) (a : PlacementContractR3.RootTorus T) :
    (homeomorph T m (ActualCorrectedInfiniteCasson.stageRootMark T m a)).val = rootOuter T a := by
  rw [homeomorph_root]
  exact (CorrectedPresentation.rootMarkTarget_holds T).2.2 m a

/-- The comparison uses exactly the already accepted infinite corrected union
coordinates, restricted to each finite prefix. -/
theorem agrees_accepted_union (T : LevelTree) :
    ∃ E : InfiniteCorrected.BlockUnion T ≃ₜ InfiniteCorrected.Complement T,
      E = InfiniteCorrected.homeomorph T ∧
      ∀ m (x : ActualCorrectedInfiniteCasson.Stage T m),
        (homeomorph T m x).val = (E (ActualCorrectedInfiniteCasson.inclusion T m x)).val := by
  obtain ⟨E,hE,_,_,_⟩ := CorrectedPresentation.correctedUnionTarget_holds T
  subst E
  exact ⟨InfiniteCorrected.homeomorph T,rfl,fun _ _ => rfl⟩

end Poincare4D.CorrectedPrefixComparison
