import H2JFiniteSupports
import H2KGerms

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem designed_bottom_ridges_disjoint (O : AnchoredOutput seed) (i : ℕ) {n m : ℕ} (hnm : n < m) :
    Disjoint (bottomRidge O i n) (bottomRidge O i m) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have hpq : q = p := congrArg (fun x : W U => x.val.1) he
  exact disjoint_left.1 (tail_shell_frontiers_disjoint O hnm) hp (hpq ▸ hq)

theorem designed_top_ridges_disjoint (O : AnchoredOutput seed) (i : ℕ) {n m : ℕ} (hnm : n < m) :
    Disjoint (topRidge O i n) (topRidge O i m) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
  have hpq : q = p := Subtype.ext (congrArg (fun x : W U => x.val.1) he)
  exact disjoint_left.1 (tail_shell_frontiers_disjoint O hnm) hp (hpq ▸ hq)

theorem designed_opposite_ridges_disjoint (O : AnchoredOutput seed) (i n m : ℕ) :
    Disjoint (bottomRidge O i n) (topRidge O i m) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨p,_,rfl⟩ ⟨q,_,he⟩
  have hed := congrArg (level U) he
  rw [topSlice_level,bottomSlice_level] at hed
  linarith [squeezeScale_le O i]


/-- All chosen cut/end strata have disjoint compact windows with the
correct carrier reads and a strict gap to every slab. -/
theorem rawRidge_clearances (O : AnchoredOutput seed) (i : ℕ) :
    ∃ C : Bool × CutRole → Set (W U),
      (∀ j, IsCompact (C j) ∧ ridgeAt O i j ⊆ interior (C j) ∧
         C j ⊆ germRegion O i j) ∧
      Pairwise (fun j k => Disjoint (C j) (C k)) := by
  classical
  let : Fintype CutRole := Fintype.ofList [.first,.middle,.finish] (by intro x; cases x <;> simp)
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  let K := ridgeAt O i
  have hfm : (canonicalWindows O).first i < (canonicalWindows O).middle i := ((canonical_selection O).1.2.2.1 i).1
  have hmf : (canonicalWindows O).middle i < (canonicalWindows O).finish i := ((canonical_selection O).1.2.2.1 i).2.1
  have hi : Injective (cutIndex O i) := by
    intro j k h
    cases j <;> cases k <;> dsimp only [cutIndex] at h
    · rfl
    · exact (ne_of_lt hfm h).elim
    · exact (ne_of_lt (hfm.trans hmf) h).elim
    · exact (ne_of_gt hfm h).elim
    · rfl
    · exact (ne_of_lt hmf h).elim
    · exact (ne_of_gt (hfm.trans hmf) h).elim
    · exact (ne_of_gt hmf h).elim
    · rfl
  have hd : Pairwise (fun j k => Disjoint (K j) (K k)) := by
    rintro ⟨s,a⟩ ⟨t,b⟩ h
    cases s <;> cases t
    · have hn : cutIndex O i a ≠ cutIndex O i b := fun he => h (Prod.ext rfl (hi he))
      rcases lt_or_gt_of_ne hn with he | he
      · exact designed_bottom_ridges_disjoint O i he
      · exact (designed_bottom_ridges_disjoint O i he).symm
    · exact designed_opposite_ridges_disjoint O i _ _
    · exact (designed_opposite_ridges_disjoint O i _ _).symm
    · have hn : cutIndex O i a ≠ cutIndex O i b := fun he => h (Prod.ext rfl (hi he))
      rcases lt_or_gt_of_ne hn with he | he
      · exact designed_top_ridges_disjoint O i he
      · exact (designed_top_ridges_disjoint O i he).symm

  exact finite_disjoint_clearances (ridgeAt_compact O i) (germRegion_open O i) (ridge_in_germRegion O i) hd

end Poincare4D.H2K
