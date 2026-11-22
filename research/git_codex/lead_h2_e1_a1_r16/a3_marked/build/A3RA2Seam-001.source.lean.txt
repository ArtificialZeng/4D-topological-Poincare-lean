import A3RMarkObstruction
import A2XActual

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open NativeComparisonTransport
open A2X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {O : AnchoredOutput seed} {w : Windows O}

private theorem top_squeeze_local {b a : ℝ} (hb : 0 < b) (hb' : b ≤ 1/4)
    (ha : 4*b < a) (ha' : a < 5*b) :
    squeeze b (1-b) (1 - (2*(a-4*b))/8) = 1-a/8 := by
  let r : ℝ := 1-(2*(a-4*b))/8
  have hbr : b ≤ r := by dsimp [r]; linarith
  have hcr : 1-b ≤ r := by dsimp [r]; linarith
  change squeeze b (1-b) r = _
  unfold squeeze
  rw [max_eq_left (by linarith : (r+b)/2 ≤ r),min_eq_right (by linarith : (r+(1-b))/2 ≤ r)]
  dsimp [r]
  ring

private theorem qAway_seam_strip {i : ℕ} (D : FittedPatches w i)
    (hfm : w.first i ≤ w.middle i)
    {q : U} (hq : Sum.inr q ∈ D.qAway) (a : WidthTwo)
    (ha : (a : ℝ) < 5*D.b) :
    (boundaryCollar U).map (Sum.inr q,a) ∈ (D.Qplus hfm).carrier := by
  rw [D.Qplus_carrier hfm]
  by_cases hle : a ≤ D.depth
  · right
    left
    exact ⟨(Sum.inr q,a),⟨hq,a.property.1,hle⟩,rfl⟩
  · have hgt : 4*D.b < (a : ℝ) := lt_of_not_ge hle
    let d : WidthTwo := ⟨2*((a : ℝ) - 4*D.b),by
      constructor <;> linarith [D.b_pos,D.b_le]⟩
    have hdlt : (d : ℝ) < D.upperClearance := by
      change 2*((a : ℝ)-4*D.b) < D.upperClearance
      linarith [D.fit,D.b_pos]
    let y := (boundaryCollar U).map (Sum.inr q,d)
    have hy : y ∈ w.Q i := D.upper_contained _ (Or.inl (Or.inr hq)) d hdlt
    left
    refine ⟨⟨y,hy⟩,?_⟩
    change D.track (1,⟨y,forward_Q_in_whole i hfm hy⟩) = _
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change level U (D.track (1,⟨y,forward_Q_in_whole i hfm hy⟩)) =
        level U ((boundaryCollar U).map (Sum.inr q,a))
      rw [show D.track = compactTrack D.b_pos D.b_le D.cutoff_lo D.cutoff_lt from rfl,
        compactTrack_level]
      change (1-1)*_ + (1:ℝ)*squeeze D.b (1-D.b) (1-(2*((a:ℝ)-4*D.b))/8) = 1-(a:ℝ)/8
      rw [top_squeeze_local D.b_pos D.b_le hgt ha]
      ring

/-- On the actual fitted Qplus at index zero, the upper endpoint
of a slab is a genuine interior seam of the enlarged carrier. -/
theorem actualQplus_upper_interior_seam (h : E1SelectionR2 w) :
    ∃ x : W U, x ∈ interior ((a2Layout h).Qplus 0).carrier ∧
      x ∈ ((a2Layout h).Qplus 0).upper ∧ nativeModel.IsInteriorPoint x := by
  let D := fittedAt h 0
  let hfm := (h.1.2.2.1 0).1.le
  have htop : upperSide w 0 = .top := by rw [upperSide,first_zero_of_e1R2 h]; decide
  have hs : D.qAway ⊆ endBases U .top := by simpa only [htop] using D.qAway_side
  obtain ⟨m,hm⟩ := D.qAway_interior
  obtain ⟨q,rfl⟩ := (show m ∈ range (Sum.inr : U → P ⊕ U) from hs (interior_subset hm))
  let x := (boundaryCollar U).map (Sum.inr q,D.depth)
  let B : Set U := Sum.inr ⁻¹' interior D.qAway
  let A : Set P := Subtype.val '' B
  let V : Set (W U) := (fun y : W U => y.val.1) ⁻¹' A ∩
      (level U) ⁻¹' Ioo (1-(5*D.b)/8) (1-(3*D.b)/8)
  have hA : IsOpen A := U.isOpen.isOpenMap_subtype_val _ (isOpen_interior.preimage continuous_inr)
  have hV : IsOpen V := (hA.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_Ioo.preimage (continuous_level U))
  have hxV : x ∈ V := by
    refine ⟨⟨q,hm,rfl⟩,?_⟩
    change 1-(5*D.b)/8 < 1-(4*D.b)/8 ∧ 1-(4*D.b)/8 < 1-(3*D.b)/8
    constructor <;> linarith [D.b_pos]
  have hVC : V ⊆ (D.Qplus hfm).carrier := by
    rintro y ⟨hyA,hy⟩
    obtain ⟨u,hu,huy⟩ := (show y.val.1 ∈ A from hyA)
    have hyl : 1-(5*D.b)/8 < level U y := hy.1
    have hyu : level U y < 1-(3*D.b)/8 := hy.2
    let a : WidthTwo := ⟨8*(1-level U y),by constructor <;> linarith [D.b_pos,D.b_le]⟩
    have hy' : (boundaryCollar U).map (Sum.inr u,a) = y := by
      apply Subtype.ext
      apply Prod.ext
      · exact huy
      · apply Subtype.ext
        change 1-(8*(1-level U y))/8 = level U y
        ring
    rw [← hy']
    exact qAway_seam_strip D hfm (interior_subset (show Sum.inr u ∈ interior D.qAway from hu)) a
      (by change 8*(1-level U y) < 5*D.b; linarith)
  have hxC : x ∈ interior (D.Qplus hfm).carrier := (interior_maximal hVC hV) hxV
  have hxU : x ∈ (D.Qplus hfm).upper :=
    ⟨(Sum.inr q,D.depth),⟨Or.inl (interior_subset hm),rfl⟩,rfl⟩
  have hxD : 0 < physicalDepth x := by
    change 0 < (1-(4*D.b)/8)*(1-(1-(4*D.b)/8))
    apply mul_pos <;> linarith [D.b_pos,D.b_le]
  have hi : nativeModel.IsInteriorPoint x := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).2
    intro h'
    have hc : x ∈ cylinderBoundary U := by
      rw [cylinderBoundary,bottomFace,topFace,← CappedBoundary.boundary_eq_ends (E := Euclidean4)]
      exact h'
    exact hxD.ne' ((physicalDepth_zero_iff x).2 hc)
  exact ⟨x,hxC,hxU,hi⟩

theorem actualQplus_no_boundaryData (h : E1SelectionR2 w) :
    IsEmpty (B2S.BoundaryData ((a2Layout h).Qplus 0)) := by
  obtain ⟨x,hC,hU,hi⟩ := actualQplus_upper_interior_seam h
  exact no_boundaryData_of_interior_upper hC hU hi

theorem actualQplus_no_roundedInput (h : E1SelectionR2 w) :
    IsEmpty (RoundedInput ((a2Layout h).Qplus 0)) :=
  ⟨fun A => (actualQplus_no_boundaryData h).false A.boundaryData⟩

/-- The actual producer inhabits A2 at these windows, while its
standalone marks fail the A3 input before R2 or R3 admissibility. -/
theorem actualA2_pre_rounding_counterexample (O : AnchoredOutput seed) :
    ∃ (w : Windows O) (L : Layout w) (S : SlabLayout L) (E : ∀ i, SlabPushR2 S i),
      E1SelectionR2 w ∧ A2TargetR2 L S E ∧ IsEmpty (RoundedInput (L.Qplus 0)) := by
  let h := e1a_selection_holds O
  exact ⟨e1aWindows O,a2Layout h,actualSlabLayout h (a2Layout h),
    actualSlabPush h (a2Layout h),h,actualA2_holds h,actualQplus_no_roundedInput h⟩

end Poincare4D.H2F
