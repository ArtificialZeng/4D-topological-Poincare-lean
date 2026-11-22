import H2JFiniteSupports

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def indexedRawRidge (O : AnchoredOutput seed) (i : ℕ) (j : Bool × CutRole) : Set (W U) :=
  if j.1 then pushedTopRidge O i (cutIndex O i j.2) else pushedBottomRidge O i (cutIndex O i j.2)

/-- The six raw strata are already compact and pairwise disjoint for the
actual cuts. Their support candidates can be separated inside the collar.
This result makes no assumption about positions of the four slabs. -/
theorem actual_raw_disjoint_clearances (O : AnchoredOutput seed) (i : ℕ) :
    ∃ C : Bool × CutRole → Set (W U),
      (∀ j, IsCompact (C j) ∧ indexedRawRidge O i j ⊆ interior (C j) ∧
        C j ⊆ range (boundaryCollar U).map) ∧ Pairwise (fun j k => Disjoint (C j) (C k)) := by
  classical
  let : Fintype CutRole := Fintype.ofList [.first,.middle,.finish] (by intro x; cases x <;> simp)
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  let D := canonicalFit O i
  let K := indexedRawRidge O i
  let G := fun j : Bool × CutRole => if j.1 then backedByCap U ∩ level U ⁻¹' Ioo (3/4:ℝ) 1
    else level U ⁻¹' Ioo (0:ℝ) (1/4)
  have hc (j : Bool × CutRole) : IsCompact (K j) := by
    rcases j with ⟨s,n⟩
    cases s
    · exact pushedBottomRidge_compact O i _
    · exact pushedTopRidge_compact O i _
  have ho (j : Bool × CutRole) : IsOpen (G j) := by
    rcases j with ⟨s,n⟩
    cases s
    · exact isOpen_Ioo.preimage (continuous_level U)
    · exact (backedByCap_open U).inter (isOpen_Ioo.preimage (continuous_level U))
  have hs (j : Bool × CutRole) : K j ⊆ G j := by
    rcases j with ⟨s,n⟩
    cases s
    · rintro _ ⟨p,_,rfl⟩
      change level U (bottomSlice U D.b_pos D.b_le p) ∈ Ioo (0:ℝ) (1/4)
      rw [bottomSlice_level]
      exact ⟨by linarith [D.b_pos],by linarith [D.b_le]⟩
    · rintro _ ⟨p,_,rfl⟩
      refine ⟨p.property,?_⟩
      change level U (topSlice U D.b_pos D.b_le p) ∈ Ioo (3/4:ℝ) 1
      rw [topSlice_level]
      exact ⟨by linarith [D.b_le],by linarith [D.b_pos]⟩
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
      · exact bottom_ridges_disjoint O i he
      · exact (bottom_ridges_disjoint O i he).symm
    · exact opposite_ridges_disjoint O i _ _
    · exact (opposite_ridges_disjoint O i _ _).symm
    · have hn : cutIndex O i a ≠ cutIndex O i b := fun he => h (Prod.ext rfl (hi he))
      rcases lt_or_gt_of_ne hn with he | he
      · exact top_ridges_disjoint O i he
      · exact (top_ridges_disjoint O i he).symm
  obtain ⟨C,hC,hCD⟩ := finite_disjoint_clearances hc ho hs hd
  refine ⟨C,fun j => ⟨(hC j).1,(hC j).2.1,?_⟩,hCD⟩
  apply (hC j).2.2.trans
  rw [range_boundaryCollar,range_bottomStrip,range_topStrip]
  rcases j with ⟨s,n⟩
  cases s
  · intro x hx
    exact Or.inl (show level U x ≤ 1/4 from hx.2.le)
  · intro x hx
    exact Or.inr ⟨hx.1,show 3/4 ≤ level U x from hx.2.1.le⟩

end Poincare4D.H2J
