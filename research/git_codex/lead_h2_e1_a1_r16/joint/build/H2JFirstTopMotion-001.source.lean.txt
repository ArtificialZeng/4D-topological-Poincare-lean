import H2JFirstTopClearance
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
upper physical side is the top. No fitted footprint is changed. -/
theorem actual_firstTop_motion (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ)
    (hn : 0 < (canonicalWindows O).first i) (hs : upperSide (canonicalWindows O) i = .top) :
    let r := pushedTopRidge O i ((canonicalWindows O).first i)
    let g := pushedInwardDepth O i .top
    ∃ (ε : ℝ), 0 < ε ∧ ∃ (M : SlabPreservingMotion O B X i) (f : W U → ℝ) (C : Set (W U)),
      IsCompact C ∧ (∀ t x, x ∉ C → M.move (t,x) = x) ∧
      ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ f ∧ r ⊆ interior C ∧
      ((M.finish '' (canonicalY O i).carrier) ∩ interior C = {x | 0 ≤ chamfer ε (f x,g x)} ∩ interior C) ∧
      ((M.finish '' (canonicalZ O i).carrier) ∩ interior C = {x | 0 ≤ chamfer ε (f x,g x)} ∩ interior C) ∧
      (∃ x ∈ r, x ∈ (canonicalY O i).carrier ∧ x ∉ M.finish '' (canonicalY O i).carrier) := by
  let n := (canonicalWindows O).first i
  let r := pushedTopRidge O i n
  let D := canonicalFit O i
  let g := pushedInwardDepth O i .top
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) := nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨C,hC,hrC,hCG⟩ := exists_compact_between (pushedTopRidge_compact O i n)
    (firstTopNeighbourhood_open O i) (firstTop_clearance O i hs)
  have hcap : C ⊆ backedByCap U := fun _ hx => (hCG hx).1.1.1
  obtain ⟨f,V,K,R,hfs,hfr,hVs,hVC,hVcmp,hK,hR,hKR,hRC,hrK,hzero,hv⟩ := actualTopField O i n hC hcap hrC
  have hslabs : Disjoint C (fittedSlabs O i) := disjoint_left.2 fun _ hx => (hCG hx).2
  have hcollar : C ⊆ range (boundaryCollar U).map := by
    rw [range_boundaryCollar, range_topStrip]
    intro x hx
    have hl : 1-3*D.b/4 < level U x := (hCG hx).1.1.2.1
    exact Or.inr ⟨hcap hx,show 3/4 ≤ level U x from by linarith [D.b_le]⟩
  have hEnds : Disjoint (tsupport V) (cylinderBoundary U) := by
    refine disjoint_left.2 fun x hx hb => ?_
    have hl : level U x ∈ Ioo (1-3*D.b/4) 1 := (hCG (hVC hx)).1.1.2
    have hpos : 0 < level U x := by linarith [hl.1,D.b_le]
    have hh : 0 < physicalDepth x := mul_pos hpos (sub_pos.2 hl.2)
    exact hh.ne' ((physicalDepth_zero_iff x).2 hb)
  obtain ⟨F⟩ := nativeFlowFamily_exists V hVs hVcmp hEnds
  obtain ⟨ε,hε,M,hfix,himage⟩ := ridgeMotion_of_field (O := O) (B := B) (X := X) (i := i) hfs
    (show ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g from contMDiff_const.sub level_smooth)
    hC hK hR hKR hRC (fun x hc hh => hrK ((hzero x hc).1 hh)) hcollar hslabs F hv
  have hY := himage (canonicalY O i).carrier (fun x hx =>
    (firstTop_carrier_read O i hfr (hCG (interior_subset hx)) (interior_subset hx)).1)
  have hZ := himage (canonicalZ O i).carrier (fun x hx =>
    (firstTop_carrier_read O i hfr (hCG (interior_subset hx)) (interior_subset hx)).2)
  obtain ⟨x,hx⟩ := pushedTopRidge_nonempty O i hn
  have hx0 := (hzero x (interior_subset (hrC hx))).2 hx
  have hfx : f x = 0 := congrArg Prod.fst hx0
  have hgx : g x = 0 := congrArg Prod.snd hx0
  have hxY := (firstTop_carrier_read O i hfr (hCG (interior_subset (hrC hx))) (interior_subset (hrC hx))).1.2 ⟨hfx.ge,hgx.ge⟩
  refine ⟨ε,hε,M,f,C,hC,hfix,hfs,hrC,hY,hZ,x,hx,hxY,?_⟩
  intro hh
  have hl : 0 ≤ chamfer ε (f x,g x) := (show x ∈ {x | 0 ≤ chamfer ε (f x,g x)} ∩ interior C from
    hY ▸ ⟨hh,hrC hx⟩).1
  rw [hx0] at hl
  have hc := (chamfer_local hε).2.2.1
  linarith

theorem first_positive_index (O : AnchoredOutput seed) {i : ℕ} (hi : 0 < i) :
    0 < (canonicalWindows O).first i := by
  rw [← first_zero_of_e1R2 (canonical_selection O)]
  exact e1_first_strict (canonical_selection O).1 hi

end Poincare4D.H2J
