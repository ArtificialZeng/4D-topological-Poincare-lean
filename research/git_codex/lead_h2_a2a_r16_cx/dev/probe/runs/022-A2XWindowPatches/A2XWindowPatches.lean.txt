import A2XPatches

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open H1.Handle DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Bases cut from the physical traces of the two literal shells. The fourth
base extends across the previous cut at positive lower indices. -/
structure WindowPatches (w : Windows O) (i : ℕ) where
  yAway : Set (P ⊕ U)
  yToward : Set (P ⊕ U)
  qAway : Set (P ⊕ U)
  qToward : Set (P ⊕ U)
  yAway_compact : IsCompact yAway
  yToward_compact : IsCompact yToward
  qAway_compact : IsCompact qAway
  qToward_compact : IsCompact qToward
  yAway_resident : ∃ m ∈ interior yAway, foot U m ∈ w.Y i
  yAway_extends : 0 < w.first i → ∃ m ∈ yAway, foot U m ∉ w.Y i
  yToward_interior : (interior yToward).Nonempty
  qAway_interior : (interior qAway).Nonempty
  qToward_interior : (interior qToward).Nonempty
  yAway_side : yAway ⊆ endBases U (lowerSide w i)
  yToward_side : yToward ⊆ endBases U (upperSide w i)
  qAway_side : qAway ⊆ endBases U (upperSide w i)
  qToward_side : qToward ⊆ endBases U (upperSide w i)
  yToward_disjoint_qAway : Disjoint yToward qAway
  yToward_disjoint_qToward : Disjoint yToward qToward
  qAway_disjoint_qToward : Disjoint qAway qToward
  upperClearance : ℝ
  upperClearance_pos : 0 < upperClearance
  upper_contained : ∀ p ∈ yToward ∪ qAway ∪ qToward, ∀ a : WidthTwo,
    (a : ℝ) < upperClearance → (boundaryCollar U).map (p,a) ∈ w.Q i

/-- At a positive first cut we can use an actual away footprint in the
gap to its predecessor. Zero needs no external footprint. -/
private theorem exists_away_extension (w : Windows O) (i : ℕ) :
    ∃ A : Set (P ⊕ U), IsCompact A ∧ A ⊆ endBases U (lowerSide w i) ∧
      (0 < w.first i → ∃ m ∈ A, foot U m ∉ w.Y i) := by
  by_cases hn : 0 < w.first i
  · obtain ⟨x,hxs,hx⟩ := side_meets_open_shell O (lowerSide w i)
      (show w.first i - 1 < w.first i by omega)
    rw [← foot_image_endBases (U := U)] at hxs
    obtain ⟨m,hm,rfl⟩ := hxs
    let G := endBases U (lowerSide w i) ∩ (foot U) ⁻¹' (tail w (w.first i))ᶜ
    have ho : IsOpen G := (isOpen_endBases (lowerSide w i)).inter
      ((O.ends.raw.closed _).isOpen_compl.preimage (foot_continuous U))
    obtain ⟨A,hAc,hAi,hAs⟩ := exists_compact_chart_patch ho (show m ∈ G from ⟨hm,hx.2⟩)
    exact ⟨A,hAc,fun _ h => (hAs h).1,
      fun _ => ⟨m,interior_subset hAi,fun h => hx.2 h.1⟩⟩
  · exact ⟨∅,isCompact_empty,empty_subset _,fun h => False.elim (hn h)⟩

theorem windowPatches_nonempty (w : Windows O) (i : ℕ)
    (hfm : w.first i < w.middle i) (hmf : w.middle i < w.finish i) :
    Nonempty (WindowPatches w i) := by
  let GY := interior (tail w (w.first i)) \ tail w (w.middle i)
  let GQ := interior (tail w (w.middle i)) \ tail w (w.finish i)
  have hGY : IsOpen GY := isOpen_interior.sdiff (O.ends.raw.closed _)
  have hGQ : IsOpen GQ := isOpen_interior.sdiff (O.ends.raw.closed _)
  obtain ⟨y,hys,hy⟩ := side_meets_open_shell O (lowerSide w i) hfm
  obtain ⟨q,hqs,hq⟩ := side_meets_open_shell O (upperSide w i) hmf
  obtain ⟨V,p,_,hV,hp,hVs,_,hpy,_⟩ := collar_rectangle (U := U) (G := GY) hGY _ hys hy
  obtain ⟨A,hAc,hAi,hAs⟩ := exists_compact_chart_patch hV hp
  obtain ⟨A',hA'c,hA's,hA'e⟩ := exists_away_extension w i
  obtain ⟨T,m,ε,hT,hm,hTs,hε,_,hbox⟩ := collar_rectangle (U := U) (G := GQ) hGQ _ hqs hq
  obtain ⟨B,C,D,hBc,hCc,hDc,hBi,hCi,hDi,hBs,hCs,hDs,hBC,hBD,hCD⟩ := three_patches hT hm
  refine ⟨{
    yAway := A ∪ A'
    yToward := B
    qAway := C
    qToward := D
    yAway_compact := hAc.union hA'c
    yToward_compact := hBc
    qAway_compact := hCc
    qToward_compact := hDc
    yAway_resident := ⟨p,interior_mono subset_union_left hAi,?_⟩
    yAway_extends := fun h => let ⟨x,hx,he⟩ := hA'e h; ⟨x,Or.inr hx,he⟩
    yToward_interior := hBi
    qAway_interior := hCi
    qToward_interior := hDi
    yAway_side := union_subset (hAs.trans hVs) hA's
    yToward_side := hBs.trans hTs
    qAway_side := hCs.trans hTs
    qToward_side := hDs.trans hTs
    yToward_disjoint_qAway := hBC
    yToward_disjoint_qToward := hBD
    qAway_disjoint_qToward := hCD
    upperClearance := ε
    upperClearance_pos := hε
    upper_contained := ?_ }⟩
  · rw [hpy]
    exact ⟨interior_subset hy.1, fun h => hy.2 (interior_subset h)⟩
  · intro x hx a ha
    have hxt : x ∈ T := union_subset (union_subset hBs hCs) hDs hx
    have h := hbox x hxt a ha
    exact ⟨interior_subset h.1, fun hh => h.2 (interior_subset hh)⟩

end Poincare4D.A2X
