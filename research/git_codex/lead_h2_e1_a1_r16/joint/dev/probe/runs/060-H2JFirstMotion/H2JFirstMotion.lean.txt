import H2JFirstClearance
import H2JRidgeMotion
import H2JFixedRidge

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L A2X A2XFit NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Whole-ridge motion on actual canonical data, for every index whose
upper physical side is the bottom. No fitted footprint is changed. -/
theorem actual_firstBottom_motion (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (hs : upperSide (canonicalWindows O) i = .bottom) :
    let r := pushedBottomRidge O i ((canonicalWindows O).first i)
    let g := pushedInwardDepth O i .bottom
    ∃ (ε : ℝ), 0 < ε ∧ ∃ (M : SlabPreservingMotion O B X i) (f : W U → ℝ) (C : Set (W U)),
      IsCompact C ∧ (∀ t x, x ∉ C → M.move (t,x) = x) ∧
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f ∧ r ⊆ interior C ∧
      ((M.finish '' (canonicalY O i).carrier) ∩ interior C = {x | 0 ≤ chamfer ε (f x,g x)} ∩ interior C) ∧
      ((M.finish '' (canonicalZ O i).carrier) ∩ interior C = {x | 0 ≤ chamfer ε (f x,g x)} ∩ interior C) ∧
      (∃ x ∈ r, x ∈ (canonicalY O i).carrier ∧ x ∉ M.finish '' (canonicalY O i).carrier) := by
  let n := (canonicalWindows O).first i
  let r := pushedBottomRidge O i n
  let D := canonicalFit O i
  let g := pushedInwardDepth O i .bottom
  have hn := firstBottom_positive O i hs
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨C,hC,hrC,hCG⟩ := exists_compact_between (pushedBottomRidge_compact O i n)
    (firstBottomNeighbourhood_open O i) (firstBottom_clearance O i hs)
  obtain ⟨f,V,K,R,hfs,hfr,hVs,hVC,hVcmp,hK,hR,hKR,hRC,hrK,hzero,hv⟩ := actualBottomField O i n hn hC hrC
  have hslabs : Disjoint C (fittedSlabs O i) := disjoint_left.2 fun _ hx => (hCG hx).2
  have hcollar : C ⊆ range (boundaryCollar U).map := by
    rw [range_boundaryCollar, range_bottomStrip]
    intro x hx
    have hl : level U x < 3*D.b/4 := (hCG hx).1.1.2
    exact Or.inl (show level U x ≤ 1/4 from by linarith [D.b_le])
  have hEnds : Disjoint (tsupport V) (cylinderBoundary U) := by
    refine disjoint_left.2 fun x hx hb => ?_
    have hl : level U x ∈ Ioo 0 (3*D.b/4) := (hCG (hVC hx)).1.1
    have hlt : level U x < 1 := by linarith [hl.2,D.b_le]
    have hh : 0 < physicalDepth x := mul_pos hl.1 (sub_pos.2 hlt)
    exact hh.ne' ((physicalDepth_zero_iff x).2 hb)
  obtain ⟨F⟩ := nativeFlowFamily_exists V hVs hVcmp hEnds
  obtain ⟨ε,hε,M,hfix,himage⟩ := ridgeMotion_of_field (O := O) (B := B) (X := X) (i := i) hfs
    (show ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g from level_smooth.sub contMDiff_const)
    hC hK hR hKR hRC (fun x _ hh => hrK ((hzero x).1 hh)) hcollar hslabs F hv
  have hY := himage (canonicalY O i).carrier (fun x hx =>
    (firstBottom_carrier_read O i hfr (hCG (interior_subset hx))).1)
  have hZ := himage (canonicalZ O i).carrier (fun x hx =>
    (firstBottom_carrier_read O i hfr (hCG (interior_subset hx))).2)
  obtain ⟨x,hx⟩ := pushedBottomRidge_nonempty O i hn
  have hx0 := (hzero x).2 hx
  have hfx : f x = 0 := congrArg Prod.fst hx0
  have hgx : g x = 0 := congrArg Prod.snd hx0
  have hxY := (firstBottom_carrier_read O i hfr (hCG (interior_subset (hrC hx)))).1.2 ⟨hfx.ge,hgx.ge⟩
  refine ⟨ε,hε,M,f,C,hC,hfix,hfs,hrC,hY,hZ,x,hx,hxY,?_⟩
  intro hh
  have hl : 0 ≤ chamfer ε (f x,g x) := (show x ∈ {x | 0 ≤ chamfer ε (f x,g x)} ∩ interior C from
    hY ▸ ⟨hh,hrC hx⟩).1
  rw [hx0] at hl
  have hc := (chamfer_local hε).2.2.1
  linarith

/-- Index one is an actual nonempty instance of the whole-ridge motion. -/
theorem canonical_index_one_bottom (O : AnchoredOutput seed) : upperSide (canonicalWindows O) 1 = .bottom := by
  unfold upperSide
  rw [Windows.first,O.ends.selected.parity,(canonical_selection O).2]
  simp

end Poincare4D.H2J
