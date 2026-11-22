import H2LMarking

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5
open H2F A2X
open H1.Handle (Side sideSet)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}

def oppositeEnd : Side → Side
  | .bottom => .top
  | .top => .bottom

theorem lowerSide_opposite_upper (w : Windows O) (i : ℕ) :
    lowerSide w i = oppositeEnd (upperSide w i) := by
  unfold lowerSide upperSide
  split <;> rfl

abbrev footprintCarrier (U : Opens P) (B : Set (P ⊕ U)) (d : WidthTwo) : Set (W U) :=
  (boundaryCollar U).map '' (B ×ˢ Icc collarZero d)

theorem footprintCarrier_union (A B : Set (P ⊕ U)) (d : WidthTwo) :
    footprintCarrier U (A ∪ B) d = footprintCarrier U A d ∪ footprintCarrier U B d := by
  simp only [footprintCarrier,union_prod,image_union]

theorem exposed_of_union {s : Side} {A : Set (W U)} {B : Set (P ⊕ U)} (d : WidthTwo)
    (hA : ∀ x ∈ A, (d : ℝ) ≤ stripDepth s x) (hB : B ⊆ endBases U s) :
    ExposedBand (A ∪ footprintCarrier U B d) s (d : ℝ) B := by
  refine ⟨d.property.2,hB,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hr⟩
    rcases hx with ha | ⟨⟨m,a⟩,⟨hm,ha⟩,rfl⟩
    · exact False.elim ((not_lt_of_ge (hA x ha)) hr.2)
    · change stripDepth s ((boundaryCollar U).map (m,a)) ∈ Ioo 0 (d : ℝ) at hr
      rw [stripDepth_on (hB hm)] at hr
      exact ⟨(m,a),⟨hm,hr⟩,rfl⟩
  · rintro ⟨⟨m,a⟩,⟨hm,ha⟩,rfl⟩
    refine ⟨Or.inr ⟨(m,a),⟨hm,?_⟩,rfl⟩,?_⟩
    · exact ⟨ha.1.le,ha.2.le⟩
    · change stripDepth s ((boundaryCollar U).map (m,a)) ∈ Ioo 0 (d : ℝ)
      rw [stripDepth_on (hB hm)]
      exact ha

namespace A2XFit

variable (D : FittedPatches w i)

theorem pushDepth_far (s : Side) {x : W U}
    (hx : x ∈ range D.wholeImage) : (D.depth : ℝ) ≤ stripDepth s x := by
  have hh := D.track_one_band (show x ∈ range (fun x : w.whole i => D.track (1,x)) from hx)
  have hl : D.b/2 ≤ level U x := hh.1
  have hh' : level U x ≤ 1-D.b/2 := hh.2
  cases s with
  | bottom => change 4 * D.b ≤ 8 * level U x; linarith
  | top => change 4 * D.b ≤ 8 * (1 - level U x); linarith

theorem oppositeDepth_far {x : W U}
    (hx : x ∈ footprintCarrier U D.yAway D.depth) :
    (D.depth : ℝ) ≤ stripDepth (upperSide w i) x := by
  obtain ⟨⟨m,a⟩,⟨hm,_⟩,rfl⟩ := hx
  have hb := D.yAway_side hm
  rw [lowerSide_opposite_upper] at hb
  have hd : (D.depth : ℝ) ≤ 6 := by change 4*D.b ≤ 6; linarith [D.b_le]
  exact hd.trans (stripDepth_opposite hb a)

theorem Y_exposed (hmf : w.middle i ≤ w.finish i) :
    ExposedBand (D.Yplus hmf).carrier (upperSide w i) (D.depth : ℝ) D.yToward := by
  rw [D.Yplus_carrier hmf]
  change ExposedBand
    (range (D.Yimage hmf) ∪ (footprintCarrier U D.yAway D.depth ∪ footprintCarrier U D.yToward D.depth))
    (upperSide w i) (D.depth : ℝ) D.yToward
  rw [← union_assoc]
  refine exposed_of_union D.depth ?_ D.yToward_side
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨y,rfl⟩ := hx
    exact pushDepth_far D _ ⟨⟨y.val, forward_Y_in_whole i hmf y.property⟩,rfl⟩
  · exact oppositeDepth_far D hx

theorem Q_exposed (hfm : w.first i ≤ w.middle i) :
    ExposedBand (D.Qplus hfm).carrier (upperSide w i) (D.depth : ℝ) (D.qAway ∪ D.qToward) := by
  rw [D.Qplus_carrier hfm]
  change ExposedBand
    (range (D.Qimage hfm) ∪ (footprintCarrier U D.qAway D.depth ∪ footprintCarrier U D.qToward D.depth))
    (upperSide w i) (D.depth : ℝ) (D.qAway ∪ D.qToward)
  rw [← footprintCarrier_union]
  refine exposed_of_union D.depth ?_ (union_subset D.qAway_side D.qToward_side)
  rintro _ ⟨y,rfl⟩
  exact pushDepth_far D _ ⟨⟨y.val,forward_Q_in_whole i hfm y.property⟩,rfl⟩

theorem Z_exposed :
    ExposedBand D.Z.carrier (upperSide w i) (D.depth : ℝ)
      (D.yToward ∪ D.qAway ∪ D.qToward) := by
  change ExposedBand (range D.wholeImage ∪ footprintCarrier U
    ((D.yAway ∪ D.yToward) ∪ (D.qAway ∪ D.qToward)) D.depth) _ _ _
  have he : (D.yAway ∪ D.yToward) ∪ (D.qAway ∪ D.qToward) =
      D.yAway ∪ (D.yToward ∪ D.qAway ∪ D.qToward) := by
    rw [union_assoc,union_assoc]
  rw [he,footprintCarrier_union,← union_assoc]
  refine exposed_of_union D.depth ?_ (union_subset (union_subset D.yToward_side D.qAway_side) D.qToward_side)
  intro x hx
  exact hx.elim (pushDepth_far D _) (oppositeDepth_far D)

end A2XFit

theorem endBases_preconnected (seed : OriginalRealization U) (s : Side) :
    IsPreconnected (endBases U s) := by
  let : ContractibleSpace (W U) := seed.contractible
  cases s with
  | bottom =>
    have hsurj : Surjective seed.bottom_retraction := fun p =>
      ⟨bottom (U : Set P) p, DFunLike.congr_fun seed.bottom_retracts p⟩
    have h := isPreconnected_range ((show Continuous (Sum.inl : P → P ⊕ U) from continuous_inl).comp seed.bottom_retraction.continuous)
    rwa [range_comp,hsurj.range_eq,image_univ] at h
  | top =>
    have hsurj : Surjective seed.top_retraction := fun p =>
      ⟨top (U : Set P) p, DFunLike.congr_fun seed.top_retracts p⟩
    have h := isPreconnected_range ((show Continuous (Sum.inr : U → P ⊕ U) from continuous_inr).comp seed.top_retraction.continuous)
    rwa [range_comp,hsurj.range_eq,image_univ] at h

/-- A fitted upper footprint is a genuine proper patch of the physical
side, so its frontier supplies side and endpoint residents. -/
theorem upperPatch_frontier (D : FittedPatches w i) (hm : 0 < w.middle i) {B : Set (P ⊕ U)}
    (hB : IsCompact B) (hBi : (interior B).Nonempty)
    (hBs : B ⊆ endBases U (upperSide w i)) (hsub : B ⊆ D.yToward ∪ D.qAway ∪ D.qToward) :
    (frontier B).Nonempty := by
  obtain ⟨p,hps,hp⟩ := side_exterior_of_positive_tail O (upperSide w i) hm
  rw [← foot_image_endBases] at hps
  obtain ⟨x,hxs,rfl⟩ := hps
  have hxb : x ∉ B := by
    intro hx
    exact hp (D.upper_contained x (hsub hx) collarZero (by exact D.upperClearance_pos)).1
  have hpconn := endBases_preconnected seed (upperSide w i)
  by_contra hF
  have hcover : endBases U (upperSide w i) ⊆ interior B ∪ Bᶜ := by
    intro y hy
    by_cases hyB : y ∈ B
    · left
      by_contra hyI
      exact hF ⟨y,subset_closure hyB,hyI⟩
    · exact Or.inr hyB
  obtain ⟨z,hz⟩ := hBi
  obtain ⟨y,_,hyi,hyo⟩ := hpconn _ _ isOpen_interior hB.isClosed.isOpen_compl hcover
    ⟨z,hBs (interior_subset hz),hz⟩ ⟨x,hxs,hxb⟩
  exact hyo (interior_subset hyi)

end Poincare4D.H2L
