import H2LCanonical

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F A2X NativeComparisonTransport

/-- Remember the actual chart ball that supplied the compact footprint. -/
structure CoordinateFootprint (D : Type) [TopologicalSpace D] [ChartedSpace Euclidean4 D] where
  centre : D
  radius : ℝ
  positive : 0 < radius
  target : Metric.closedBall (chartAt Euclidean4 centre centre) radius ⊆
    (chartAt Euclidean4 centre).target
  centre_in : centre ∈ interior ((chartAt Euclidean4 centre).symm ''
    Metric.closedBall (chartAt Euclidean4 centre centre) radius)

namespace CoordinateFootprint
variable {D : Type} [TopologicalSpace D] [ChartedSpace Euclidean4 D]

def carrier (B : CoordinateFootprint D) : Set D :=
  (chartAt Euclidean4 B.centre).symm '' Metric.closedBall (chartAt Euclidean4 B.centre B.centre) B.radius

theorem compact (B : CoordinateFootprint D) : IsCompact B.carrier :=
  (isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt Euclidean4 B.centre).symm.continuousOn.mono B.target)

theorem contains (B : CoordinateFootprint D) : (interior B.carrier).Nonempty := ⟨B.centre,B.centre_in⟩

theorem within {V : Set D} (hV : IsOpen V) {p : D} (hp : p ∈ V) :
    ∃ B : CoordinateFootprint D, B.centre = p ∧ B.carrier ⊆ V := by
  obtain ⟨r,hr,ht,_,hi,hs⟩ := exists_closed_chart_ball hV hp
  exact ⟨⟨p,r,hr,ht,hi⟩,rfl,hs⟩

end CoordinateFootprint

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A supplier of clear slab patches for a future corrected choice. The
extra clearance is retained as exact open collar rectangles. -/
structure SharpFittedPatches (w : Windows O) (i : ℕ) extends FittedPatches w i where
  bottomResident : CoordinateFootprint (P ⊕ U)
  bottomExtra : Option (CoordinateFootprint (P ⊕ U))
  upperY : CoordinateFootprint (P ⊕ U)
  upperQAway : CoordinateFootprint (P ⊕ U)
  upperQToward : CoordinateFootprint (P ⊕ U)
  bottom_eq : yAway = bottomResident.carrier ∪ (bottomExtra.elim ∅ CoordinateFootprint.carrier)
  yt_eq : yToward = upperY.carrier
  qa_eq : qAway = upperQAway.carrier
  qt_eq : qToward = upperQToward.carrier
  lower_clear : ∀ p ∈ yAway,
    foot U p ∈ (interior (tail w (w.first i)) \ tail w (w.middle i)) ∪ (tail w (w.first i))ᶜ
  upperWindow : Opens (P ⊕ U)
  upper_in : yToward ∪ qAway ∪ qToward ⊆ upperWindow
  upper_clear : ∀ p ∈ upperWindow, ∀ a : WidthTwo, (a : ℝ) < upperClearance →
    (boundaryCollar U).map (p,a) ∈ interior (tail w (w.middle i)) \ tail w (w.finish i)

private theorem sharp_bottom_extra (w : Windows O) (i : ℕ) :
    ∃ B : Option (CoordinateFootprint (P ⊕ U)),
      let A := B.elim ∅ CoordinateFootprint.carrier
      IsCompact A ∧ A ⊆ endBases U (lowerSide w i) ∩ (foot U) ⁻¹' (tail w (w.first i))ᶜ ∧
        (0 < w.first i → ∃ p ∈ A, foot U p ∉ w.Y i) := by
  by_cases h : 0 < w.first i
  · obtain ⟨x,hxs,hx⟩ := side_meets_open_shell O (lowerSide w i)
      (show w.first i - 1 < w.first i by omega)
    rw [← foot_image_endBases (U := U)] at hxs
    obtain ⟨p,hp,rfl⟩ := hxs
    let V := endBases U (lowerSide w i) ∩ (foot U) ⁻¹' (tail w (w.first i))ᶜ
    have hv : IsOpen V := (isOpen_endBases (lowerSide w i)).inter
      ((O.ends.raw.closed _).isOpen_compl.preimage (foot_continuous U))
    obtain ⟨B,hp',hsub⟩ := CoordinateFootprint.within hv (show p ∈ V from ⟨hp,hx.2⟩)
    exact ⟨some B,B.compact,hsub,
      fun _ => ⟨B.centre,interior_subset B.centre_in,fun hh => hx.2 (hp' ▸ hh.1)⟩⟩
  · exact ⟨none,isCompact_empty,empty_subset _,fun hp => False.elim (h hp)⟩

/-- The sharper patch geometry is inhabited on every anchored window.
Only the fitted patch choice is changed in this supplier. -/
theorem sharpFittedPatches_nonempty (w : Windows O) (i : ℕ)
    (hfm : w.first i < w.middle i) (hmf : w.middle i < w.finish i) :
    Nonempty (SharpFittedPatches w i) := by
  let GY := interior (tail w (w.first i)) \ tail w (w.middle i)
  let GQ := interior (tail w (w.middle i)) \ tail w (w.finish i)
  obtain ⟨y,hys,hy⟩ := side_meets_open_shell O (lowerSide w i) hfm
  obtain ⟨q,hqs,hq⟩ := side_meets_open_shell O (upperSide w i) hmf
  obtain ⟨V,p,εY,hV,hp,hVs,hεY,hpy,hlo⟩ := collar_rectangle (U := U) (G := GY)
    (isOpen_interior.sdiff (O.ends.raw.closed _)) _ hys hy
  obtain ⟨A,hAc,hAs⟩ := CoordinateFootprint.within hV hp
  obtain ⟨A',hA'c,hA's,hAe⟩ := sharp_bottom_extra w i
  let E := A'.elim ∅ CoordinateFootprint.carrier
  obtain ⟨T,m,ε,hT,hm,hTs,hε,_,hhi⟩ := collar_rectangle (U := U) (G := GQ)
    (isOpen_interior.sdiff (O.ends.raw.closed _)) _ hqs hq
  obtain ⟨B₀,C₀,D₀,_,_,_,⟨x,hx⟩,⟨u,hu⟩,⟨v,hv⟩,hB₀,hC₀,hD₀,hBC,hBD,hCD⟩ := three_patches hT hm
  obtain ⟨B,_,hBs⟩ := CoordinateFootprint.within isOpen_interior hx
  obtain ⟨C,_,hCs⟩ := CoordinateFootprint.within isOpen_interior hu
  obtain ⟨D,_,hDs⟩ := CoordinateFootprint.within isOpen_interior hv
  have hb := hBs.trans (interior_subset.trans hB₀)
  have hc := hCs.trans (interior_subset.trans hC₀)
  have hd := hDs.trans (interior_subset.trans hD₀)
  have hall : B.carrier ∪ C.carrier ∪ D.carrier ⊆ T := union_subset (union_subset hb hc) hd
  have hfoot : ∀ s ∈ A.carrier, foot U s ∈ GY := by
    intro s hs
    exact hlo s (hAs hs) collarZero (by exact hεY)
  obtain ⟨c,_,hc',hcut⟩ := exists_upperCut (tail_shell_compact O (w.first i) (w.finish i))
  let b := min (1/4 : ℝ) (min (ε/8) (1-c))
  have bpos : 0 < b := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hbe : b ≤ ε/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hbc : b ≤ 1-c := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨{
    yAway := A.carrier ∪ E
    yToward := B.carrier
    qAway := C.carrier
    qToward := D.carrier
    yAway_compact := A.compact.union hA'c
    yToward_compact := B.compact
    qAway_compact := C.compact
    qToward_compact := D.compact
    yAway_resident := ⟨A.centre,interior_mono subset_union_left A.centre_in,?_⟩
    yAway_extends := fun hs => let ⟨z,hz,h⟩ := hAe hs; ⟨z,Or.inr hz,h⟩
    yToward_interior := B.contains
    qAway_interior := C.contains
    qToward_interior := D.contains
    yAway_side := union_subset (hAs.trans hVs) (hA's.trans inter_subset_left)
    yToward_side := hb.trans hTs
    qAway_side := hc.trans hTs
    qToward_side := hd.trans hTs
    yToward_disjoint_qAway := hBC.mono (hBs.trans interior_subset) (hCs.trans interior_subset)
    yToward_disjoint_qToward := hBD.mono (hBs.trans interior_subset) (hDs.trans interior_subset)
    qAway_disjoint_qToward := hCD.mono (hCs.trans interior_subset) (hDs.trans interior_subset)
    upperClearance := ε
    upperClearance_pos := hε
    upper_contained := fun p hp a ha => let h := hhi p (hall hp) a ha
      ⟨interior_subset h.1,fun hi => h.2 (interior_subset hi)⟩
    b := b
    b_pos := bpos
    b_le := min_le_left _ _
    fit := by linarith
    upperCut := fun x hx hU => (hcut x hx hU).trans (by linarith)
    bottomResident := A
    bottomExtra := A'
    upperY := B
    upperQAway := C
    upperQToward := D
    bottom_eq := rfl
    yt_eq := rfl
    qa_eq := rfl
    qt_eq := rfl
    lower_clear := fun p hp => hp.elim (fun h => Or.inl (hfoot p h)) (fun h => Or.inr (hA's h).2)
    upperWindow := ⟨T,hT⟩
    upper_in := hall
    upper_clear := hhi }⟩
  have hp' := hfoot A.centre (interior_subset A.centre_in)
  exact ⟨interior_subset hp'.1,fun h => hp'.2 (interior_subset h)⟩

/-- Non-vacuity on the exact E1 choice of this scope. -/
theorem sharpFittedPatches_at (O : AnchoredOutput seed) (i : ℕ) :
    Nonempty (SharpFittedPatches (canonicalWindows O) i) :=
  sharpFittedPatches_nonempty _ _ ((canonical_selection O).1.2.2.1 i).1
    ((canonical_selection O).1.2.2.1 i).2.1

end Poincare4D.H2L
