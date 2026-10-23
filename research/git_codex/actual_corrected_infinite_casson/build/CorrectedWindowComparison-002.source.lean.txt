import CorrectedColimit

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology Function
namespace Poincare4D.ActualCorrectedInfiniteCasson
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

/-- Every original node in a finite level range has a native child path. -/
theorem exists_window_occurrence (T : LevelTree) (height d e : ℕ)
    (hde : d ≤ e) (he : e ≤ d+height) (w : Vertex T e) :
    ∃ v : Vertex T d, Nonempty (Windows.Occurrence T height d v e w) := by
  induction height generalizing d with
  | zero =>
    have hh : e=d := by omega
    subst e
    exact ⟨w,⟨.root 0 d w⟩⟩
  | succ height ih =>
    by_cases hh : e=d
    · subst e
      exact ⟨w,⟨.root (height+1) d w⟩⟩
    · have hnext : d+1≤e := by omega
      have hlast : e≤(d+1)+height := by omega
      obtain ⟨u,⟨a⟩⟩ := ih (d+1) hnext hlast
      refine ⟨(T.children d u).1,⟨.child (T.children d u).2 ?_⟩⟩
      have hu : Windows.childVertex T d (T.children d u).1 (T.children d u).2=u :=
        (T.children d).symm_apply_apply u
      simpa only [hu] using a

theorem exists_root_window_occurrence (T : LevelTree) (n d : ℕ) (hd : d ≤ n)
    (v : Vertex T d) : Nonempty (Windows.Occurrence T n 0 (rootVertex T) d v) := by
  obtain ⟨w,hw⟩ := exists_window_occurrence T n 0 d (Nat.zero_le d) (by simpa using hd) v
  simpa only [rootVertex_unique T w] using hw

/-- Only the original block images in a corrected capped window are kept.
The terminal cap interiors are not silently added to the finite stage. -/
def unfilledWindowSet (T : LevelTree) (n : ℕ) : Set (Windows.Window T n 0 (rootVertex T)) :=
  ⋃ d : Fin (n+1), ⋃ v : Vertex T d,
    ⋃ a : Windows.Occurrence T n 0 (rootVertex T) d v, range (Windows.occurrenceIn a)

def windowRead (T : LevelTree) (n : ℕ) :
    Stage T n → Windows.Window T n 0 (rootVertex T) :=
  fun x => (Windows.coordinates T n 0 (rootVertex T)).symm
    (InfiniteCorrected.homeomorph T (inclusion T n x)).val

theorem continuous_windowRead (T : LevelTree) (n : ℕ) : Continuous (windowRead T n) :=
  (Windows.coordinates T n 0 (rootVertex T)).symm.continuous.comp
    (continuous_subtype_val.comp ((InfiniteCorrected.homeomorph T).continuous.comp
      (continuous_inclusion T n)))

theorem injective_windowRead (T : LevelTree) (n : ℕ) : Injective (windowRead T n) := by
  intro x y h
  apply injective_inclusion T n
  apply (InfiniteCorrected.homeomorph T).injective
  apply Subtype.ext
  exact (Windows.coordinates T n 0 (rootVertex T)).symm.injective h

theorem windowRead_block (T : LevelTree) (n d : ℕ) (hd : d ≤ n) (v : Vertex T d)
    (a : Windows.Occurrence T n 0 (rootVertex T) d v)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    windowRead T n (stageBlock T n d hd v p)=Windows.occurrenceIn a p := by
  apply (Windows.coordinates T n 0 (rootVertex T)).injective
  change (Windows.coordinates T n 0 (rootVertex T))
    ((Windows.coordinates T n 0 (rootVertex T)).symm _)=_
  rw [Homeomorph.apply_symm_apply]
  exact InfiniteCorrected.homeomorph_window_occurrence a p

theorem range_windowRead (T : LevelTree) (n : ℕ) :
    range (windowRead T n)=unfilledWindowSet T n := by
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    induction x using Quotient.inductionOn with
    | h x =>
      rcases x with ⟨⟨⟨d,v⟩,p⟩,hd⟩
      obtain ⟨a⟩ := exists_root_window_occurrence T n d hd v
      refine mem_iUnion.mpr ⟨⟨d,Nat.lt_succ_of_le hd⟩,
        mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨a,p,?_⟩⟩⟩
      exact (windowRead_block T n d hd v a p).symm
  · intro x hx
    obtain ⟨d,hv⟩ := mem_iUnion.mp hx
    obtain ⟨v,ha⟩ := mem_iUnion.mp hv
    obtain ⟨a,p,rfl⟩ := mem_iUnion.mp ha
    exact ⟨stageBlock T n d (Nat.le_of_lt_succ d.isLt) v p,
      windowRead_block T n d _ v a p⟩

instance t2RootWindow (T : LevelTree) (n : ℕ) :
    T2Space (Windows.Window T n 0 (rootVertex T)) :=
  (Windows.coordinates T n 0 (rootVertex T)).symm.t2Space

/-- Identification with the UNFILLED part of the existing corrected finite
window, not with the whole terminally capped window. -/
def finiteWindowHomeomorph (T : LevelTree) (n : ℕ) :
    Stage T n ≃ₜ unfilledWindowSet T n :=
  ((continuous_windowRead T n).isClosedEmbedding (injective_windowRead T n)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_windowRead T n))

theorem finiteWindowHomeomorph_block (T : LevelTree) (n d : ℕ) (hd : d ≤ n)
    (v : Vertex T d) (a : Windows.Occurrence T n 0 (rootVertex T) d v)
    (p : FiniteKinkPlumbing.Space (T.sign d v)) :
    (finiteWindowHomeomorph T n (stageBlock T n d hd v p)).val=Windows.occurrenceIn a p :=
  windowRead_block T n d hd v a p

/-- The same original block survives every stage transition and the existing
corrected capped-window coordinate expansion, point for point. -/
theorem windowRead_stageMap (T : LevelTree) (n : ℕ) (x : Stage T n) :
    windowRead T (n+1) (stageMap T (Nat.le_succ n) x)=
      Windows.expansion T n 0 (rootVertex T) (windowRead T n x) := by
  apply (Windows.coordinates T (n+1) 0 (rootVertex T)).injective
  simp only [windowRead,Windows.expansion,Homeomorph.trans_apply,Homeomorph.apply_symm_apply,
    inclusion_stageMap]

end Poincare4D.ActualCorrectedInfiniteCasson
#print axioms Poincare4D.ActualCorrectedInfiniteCasson.finiteWindowHomeomorph
#print axioms Poincare4D.ActualCorrectedInfiniteCasson.windowRead_stageMap
