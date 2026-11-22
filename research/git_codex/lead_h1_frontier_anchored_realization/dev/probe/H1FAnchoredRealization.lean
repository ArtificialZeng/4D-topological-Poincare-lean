import H1FNonContainment

/-! Restart the original compact exhaustion far enough to contain both side
points, then construct the Morse data that depend on the new exhaustion. -/

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.H1F

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open CountableMorseSupplier DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- A cofinal restart whose first compact set is exactly the chosen old compact set. -/
def restartCompactExhaustion {X : Type*} [TopologicalSpace X]
    (K : CompactExhaustion X) (k : ℕ) : CompactExhaustion X where
  toFun n := K (k + n)
  isCompact' n := K.isCompact (k + n)
  subset_interior_succ' n := by
    simpa only [Nat.add_assoc] using K.subset_interior_succ (k + n)
  iUnion_eq' := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨n, hn⟩ := K.exists_mem x
    exact ⟨n, K.subset (Nat.le_add_left n k) hn⟩

/-- Rechoose the levels, buffered attachment data and colimit from the same
original Morse data and side deformations, using the supplied compact exhaustion. -/
def rebuildOriginalRealization (R : OriginalRealization U) (K : CompactExhaustion (W U))
    (hK : ∀ n, ProperEndExhaustion.StepControl (bottom (U : Set P)) (top (U : Set P))
      R.bottom_deformation.toHomotopy.toContinuousMap
      R.top_deformation.toHomotopy.toContinuousMap (K n) (K (n + 1))) :
    OriginalRealization U := by
  let existsMorse := exists_actual_countable_decomposition_from_original_morse_data
    R.data R.bottom_baseline R.top_baseline
    R.bottom_deformation.toHomotopy.toContinuousMap
    R.top_deformation.toHomotopy.toContinuousMap K hK
  let A := existsMorse.choose
  let hA := existsMorse.choose_spec
  let Q := hA.2.choose
  let hQ := hA.2.choose_spec
  let E := hQ.2.2.2.choose
  let hE := hQ.2.2.2.choose_spec
  exact {
    cap_nonempty := R.cap_nonempty
    cap_euclidean := R.cap_euclidean
    cap_disk := R.cap_disk
    contractible := R.contractible
    simply_connected := R.simply_connected
    simply_connected_at_infinity := R.simply_connected_at_infinity
    bottom_retraction := R.bottom_retraction
    top_retraction := R.top_retraction
    bottom_deformation := R.bottom_deformation
    top_deformation := R.top_deformation
    original_exhaustion := K
    bottom_retracts := R.bottom_retracts
    top_retracts := R.top_retracts
    bottom_proper := R.bottom_proper
    top_proper := R.top_proper
    bottom_retraction_proper := R.bottom_retraction_proper
    top_retraction_proper := R.top_retraction_proper
    bottom_deformation_proper := R.bottom_deformation_proper
    top_deformation_proper := R.top_deformation_proper
    original_control := hK
    function := R.function
    bottom_function := R.bottom_function
    top_function := R.top_function
    data := R.data
    function_bounded_below := R.function_bounded_below
    bottom_baseline := R.bottom_baseline
    top_baseline := R.top_baseline
    inputs := A
    neighborhood_eq := hA.1
    exhaustion := Q
    exhaustion_eq := hQ.1
    original_exhaustion_inside := hQ.2.1
    control := hQ.2.2.1
    realization := E
    realization_eq := hE.1
    point := hE.2.1
    ends := hE.2.2.1
    closed_stages := hE.2.2.2
  }

private def sideAnchorPoint (R : OriginalRealization U) : U :=
  ⟨R.cap_nonempty.choose, R.cap_nonempty.choose_spec⟩

private def sideAnchorIndex (R : OriginalRealization U) : ℕ :=
  max (R.original_exhaustion.find (bottom (U : Set P) (sideAnchorPoint R).val))
    (R.original_exhaustion.find (top (U : Set P) (sideAnchorPoint R)))

/-- Choose an anchored realization on precisely the original P, U and capped cylinder. -/
def anchoredOriginalRealization (R : OriginalRealization U) : OriginalRealization U :=
  rebuildOriginalRealization R (restartCompactExhaustion R.original_exhaustion (sideAnchorIndex R))
    (fun n => R.original_control (sideAnchorIndex R + n))

/-- The original controlled exhaustion in the new realization is precisely a restart. -/
theorem anchoredOriginalRealization_exhaustion_shift (R : OriginalRealization U) :
    ∃ k : ℕ, ∀ n, (anchoredOriginalRealization R).original_exhaustion n =
      R.original_exhaustion (k + n) :=
  ⟨sideAnchorIndex R, fun _ => rfl⟩

/-- The zero stage of the restarted original exhaustion contains both images
of the very same point of the cap. -/
theorem anchoredOriginalRealization_zero_contains_side_points (R : OriginalRealization U) :
    ∃ u : U, bottom (U : Set P) u.val ∈ (anchoredOriginalRealization R).original_exhaustion 0 ∧
      top (U : Set P) u ∈ (anchoredOriginalRealization R).original_exhaustion 0 := by
  let u := sideAnchorPoint R
  let K := R.original_exhaustion
  change ∃ u : U, bottom (U : Set P) u.val ∈ K (sideAnchorIndex R) ∧
    top (U : Set P) u ∈ K (sideAnchorIndex R)
  exact ⟨u, K.subset (le_max_left _ _) (K.mem_find _),
    K.subset (le_max_right _ _) (K.mem_find _)⟩

theorem anchoredOriginalRealization_initialExhaustionMeetsSides (R : OriginalRealization U) :
    InitialExhaustionMeetsSides (anchoredOriginalRealization R) := by
  obtain ⟨u, hbottom, htop⟩ := anchoredOriginalRealization_zero_contains_side_points R
  exact ⟨⟨top (U : Set P) u, htop, mem_range_self u⟩,
    ⟨bottom (U : Set P) u.val, hbottom, mem_range_self u.val⟩⟩

theorem anchoredOriginalRealization_stagesMeetFrontier (R : OriginalRealization U) :
    stagesMeetFrontier (anchoredOriginalRealization R) :=
  stagesMeetFrontier_of_sideSublevelAnchors (anchoredOriginalRealization R)
    (sideSublevelAnchors_of_initialExhaustionMeetsSides (anchoredOriginalRealization R)
      (anchoredOriginalRealization_initialExhaustionMeetsSides R))

/-- A fresh witness for both properties, keeping the same U in its type. -/
theorem exists_anchoredOriginalRealization (R : OriginalRealization U) :
    ∃ R' : OriginalRealization U, InitialExhaustionMeetsSides R' ∧ stagesMeetFrontier R' :=
  ⟨anchoredOriginalRealization R, anchoredOriginalRealization_initialExhaustionMeetsSides R,
    anchoredOriginalRealization_stagesMeetFrontier R⟩

theorem anchoredOriginalRealization_function (R : OriginalRealization U) :
    (anchoredOriginalRealization R).function = R.function := rfl

theorem anchoredOriginalRealization_bottom_function (R : OriginalRealization U) :
    (anchoredOriginalRealization R).bottom_function = R.bottom_function := rfl

theorem anchoredOriginalRealization_top_function (R : OriginalRealization U) :
    (anchoredOriginalRealization R).top_function = R.top_function := rfl

theorem anchoredOriginalRealization_bottom_retraction (R : OriginalRealization U) :
    (anchoredOriginalRealization R).bottom_retraction = R.bottom_retraction := rfl

theorem anchoredOriginalRealization_top_retraction (R : OriginalRealization U) :
    (anchoredOriginalRealization R).top_retraction = R.top_retraction := rfl

/-- The homotopies themselves have definitionally the same dependent type. -/
theorem anchoredOriginalRealization_bottom_deformation (R : OriginalRealization U) :
    (anchoredOriginalRealization R).bottom_deformation = R.bottom_deformation := rfl

theorem anchoredOriginalRealization_top_deformation (R : OriginalRealization U) :
    (anchoredOriginalRealization R).top_deformation = R.top_deformation := rfl

theorem anchoredOriginalRealization_data (R : OriginalRealization U) :
    (anchoredOriginalRealization R).data = R.data := rfl

/-- The original puncture producer can choose the anchored witness at its output,
with its charted space, smooth structure and open cap held fixed. -/
theorem exists_anchored_original_countable_morse_decomposition
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R' : OriginalRealization U,
          InitialExhaustionMeetsSides R' ∧ stagesMeetFrontier R' := by
  obtain ⟨c, hc, U, ⟨R⟩⟩ := exists_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, exists_anchoredOriginalRealization R⟩

/-- Consume precisely the Q4 argument of the existing first H1 consumer. -/
theorem improveTargets_of_geometry_for_anchoredOriginalRealization (R : OriginalRealization U) :
    let R' := anchoredOriginalRealization R
    i2GeometryW R' → i3GeometryW R' → i4GeometryWR21 R' → i5GeometryW R' →
      ∀ k, k < 5 → improveTarget R' k := by
  intro R' g2 g3 g4 g5
  exact H1I2.improveTargets_of_geometry R' g2 g3 g4 g5
    (anchoredOriginalRealization_stagesMeetFrontier R)

end Poincare4D.H1.Handle.H1F
