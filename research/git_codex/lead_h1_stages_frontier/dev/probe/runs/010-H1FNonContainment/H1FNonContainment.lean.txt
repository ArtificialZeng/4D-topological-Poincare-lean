import H1FStages

/-! Continuation 3: exact protected tail bound, explicit initial-side anchors,
and necessary low points. The unconditional original theorem remains incomplete. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The existing, exact superlevel bound on each positive protected tail. -/
theorem tail_subset_superlevel (R : OriginalRealization U) (T : ProtectedTails R)
    {m : ℕ} (hm : 0 < m) :
    T.tail m ⊆ {w | R.inputs.level (T.provenance.lo m) < R.function w} :=
  fun _ hw => T.provenance.above hm hw

/-- Three strict index gaps separate successive lower-band indices. -/
theorem three_mul_le_lo (R : OriginalRealization U) (T : ProtectedTails R) (m : ℕ) :
    3 * m ≤ T.provenance.lo m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h₁ := T.provenance.lo_lt n
    have h₂ := T.provenance.lt_hi n
    have h₃ := T.provenance.hi_lt n
    omega

/-- Proposed missing side-normalization field: nonempty low side sublevels.
Top is first used at m=1, bottom at m=2; the index bounds are 3 and 6. -/
def SideSublevelAnchors (R : OriginalRealization U) : Prop :=
  (∃ u : U, R.top_function u ≤ R.inputs.level 3) ∧
  (∃ p : P, R.bottom_function p ≤ R.inputs.level 6)

/-- The named side-sublevel field supplies the exact positive-stage low points. -/
theorem sideLowPoints_of_sideSublevelAnchors (R : OriginalRealization U)
    (hanchors : SideSublevelAnchors R) : SideLowPoints R := by
  intro T m hm
  have hlo := three_mul_le_lo R T m
  by_cases ho : m % 2 = 1
  · obtain ⟨u, hu⟩ := hanchors.1
    have hi : 3 ≤ T.provenance.lo m := by omega
    refine ⟨top (U : Set P) u, ?_, ?_⟩
    · simpa only [minusSide, ho, ite_true, sideSet] using mem_range_self u
    · rw [R.top_baseline]
      exact hu.trans ((levels_strictMono R).monotone hi)
  · obtain ⟨p, hp⟩ := hanchors.2
    have hmod := Nat.mod_lt m (by decide : 0 < 2)
    have hi : 6 ≤ T.provenance.lo m := by omega
    refine ⟨bottom (U : Set P) p, ?_, ?_⟩
    · simpa only [minusSide, ho, ite_false, sideSet] using mem_range_self p
    · rw [R.bottom_baseline]
      exact hp.trans ((levels_strictMono R).monotone hi)

/-- Full SideNonContainment, conditional on the precise named missing field. -/
theorem sideNonContainment_of_sideSublevelAnchors (R : OriginalRealization U)
    (hanchors : SideSublevelAnchors R) : SideNonContainment R :=
  sideNonContainment_of_lowPoints R (sideLowPoints_of_sideSublevelAnchors R hanchors)

/-- The original full stage target, with the same named-field hypothesis. -/
theorem stagesMeetFrontier_of_sideSublevelAnchors (R : OriginalRealization U)
    (hanchors : SideSublevelAnchors R) : stagesMeetFrontier R :=
  stagesMeetFrontier_of_sides R (sideNonContainment_of_sideSublevelAnchors R hanchors)

/-- Alternative upstream field: the first original compact set meets both ends. -/
def InitialExhaustionMeetsSides (R : OriginalRealization U) : Prop :=
  ((R.original_exhaustion 0 : Set (W U)) ∩ sideSet U .top).Nonempty ∧
  ((R.original_exhaustion 0 : Set (W U)) ∩ sideSet U .bottom).Nonempty

/-- Exact existing fields used: original_exhaustion_inside, exhaustion_eq,
then top_baseline/bottom_baseline. -/
theorem sideSublevelAnchors_of_initialExhaustionMeetsSides (R : OriginalRealization U)
    (hinit : InitialExhaustionMeetsSides R) : SideSublevelAnchors R := by
  have hlow {w : W U} (hw : w ∈ R.original_exhaustion 0) :
      R.function w ≤ R.inputs.level 0 := by
    exact (mem_exhaustion R 0 w).mp (interior_subset (R.original_exhaustion_inside 0 hw))
  constructor
  · obtain ⟨w, hw, u, rfl⟩ := hinit.1
    refine ⟨u, ?_⟩
    rw [← R.top_baseline u]
    exact (hlow hw).trans ((levels_strictMono R).monotone (by decide : 0 ≤ 3))
  · obtain ⟨w, hw, p, rfl⟩ := hinit.2
    refine ⟨p, ?_⟩
    rw [← R.bottom_baseline p]
    exact (hlow hw).trans ((levels_strictMono R).monotone (by decide : 0 ≤ 6))

/-- A second precisely named missing-field route to the unchanged full target. -/
theorem sideNonContainment_of_initialExhaustionMeetsSides (R : OriginalRealization U)
    (hinit : InitialExhaustionMeetsSides R) : SideNonContainment R :=
  sideNonContainment_of_sideSublevelAnchors R
    (sideSublevelAnchors_of_initialExhaustionMeetsSides R hinit)

/-- Canonical stage0 forces genuine low side values if the full target holds. -/
theorem sideNonContainment_requires_originalLowPoints (R : OriginalRealization U)
    (hN : SideNonContainment R) {m : ℕ} (hm : 0 < m) :
    ∃ w ∈ sideSet U (minusSide m), R.function w < R.inputs.level (3*m+1) := by
  by_contra! hnone
  apply hN (stage0 R) m hm
  intro w hw
  change w ∈ stage0Tail R m
  rw [stage0Tail_pos R hm]
  exact hnone w hw

/-- Necessary initial top-side inequality; this is not a sufficient hypothesis. -/
theorem sideNonContainment_requires_topBelowFour (R : OriginalRealization U)
    (hN : SideNonContainment R) : ∃ u : U, R.top_function u < R.inputs.level 4 := by
  obtain ⟨w, hw, hf⟩ := sideNonContainment_requires_originalLowPoints R hN (by decide : 0 < 1)
  change w ∈ range (top (U : Set P)) at hw
  obtain ⟨u, rfl⟩ := hw
  exact ⟨u, by simpa only [R.top_baseline] using hf⟩

/-- Necessary initial bottom-side inequality, from canonical stage m=2. -/
theorem sideNonContainment_requires_bottomBelowSeven (R : OriginalRealization U)
    (hN : SideNonContainment R) : ∃ p : P, R.bottom_function p < R.inputs.level 7 := by
  obtain ⟨w, hw, hf⟩ := sideNonContainment_requires_originalLowPoints R hN (by decide : 0 < 2)
  change w ∈ range (bottom (U : Set P)) at hw
  obtain ⟨p, rfl⟩ := hw
  exact ⟨p, by simpa only [R.bottom_baseline] using hf⟩

/-- Certified obstruction: a too-low fourth selected level defeats the target. -/
theorem not_sideNonContainment_of_topAboveFour (R : OriginalRealization U)
    (hhigh : ∀ u : U, R.inputs.level 4 ≤ R.top_function u) : ¬ SideNonContainment R := by
  intro hN
  obtain ⟨u, hu⟩ := sideNonContainment_requires_topBelowFour R hN
  exact not_lt_of_ge (hhigh u) hu

/-- In particular, an early selected level below the supplied global lower
bound cannot satisfy the requested unconditional side target. -/
theorem not_sideNonContainment_of_fourthLevel_le_negThree (R : OriginalRealization U)
    (hlevel : R.inputs.level 4 ≤ -3) : ¬ SideNonContainment R := by
  apply not_sideNonContainment_of_topAboveFour R
  intro u
  have hf := (R.function_bounded_below (top (U : Set P) u)).le
  rw [R.top_baseline] at hf
  exact hlevel.trans hf

/-- Cofinality alone provides low points uniformly at sufficiently deep stages. -/
theorem eventual_sideNonContainment (R : OriginalRealization U) :
    ∃ N : ℕ, ∀ (T : ProtectedTails R) (m : ℕ), N ≤ m → 0 < m →
      ¬ sideSet U (minusSide m) ⊆ T.tail m := by
  obtain ⟨p, hp⟩ := R.cap_nonempty
  let u : U := ⟨p, hp⟩
  obtain ⟨N, hN⟩ := R.inputs.cofinal (max (R.top_function u) (R.bottom_function p))
  refine ⟨N, ?_⟩
  intro T m hNm hm hsub
  have hi : R.inputs.level N ≤ R.inputs.level (T.provenance.lo m) :=
    (levels_strictMono R).monotone (hNm.trans (T.provenance.le_lo m))
  by_cases ho : m % 2 = 1
  · have hs : top (U : Set P) u ∈ sideSet U (minusSide m) := by
      simpa only [minusSide, ho, ite_true, sideSet] using mem_range_self u
    apply not_mem_tail_of_le_lower R T hm (w := top (U : Set P) u) ?_ (hsub hs)
    rw [R.top_baseline]
    exact ((le_max_left _ _).trans hN.le).trans hi
  · have hs : bottom (U : Set P) p ∈ sideSet U (minusSide m) := by
      simpa only [minusSide, ho, ite_false, sideSet] using mem_range_self p
    apply not_mem_tail_of_le_lower R T hm (w := bottom (U : Set P) p) ?_ (hsub hs)
    rw [R.bottom_baseline]
    exact ((le_max_right _ _).trans hN.le).trans hi

end Poincare4D.H1.Handle.H1F
