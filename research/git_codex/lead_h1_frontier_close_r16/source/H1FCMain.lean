import H1FAnchoredRealization
import I2CClosure
import H1NeatLevel

set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.H1FC

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open Poincare4D.H1.Handle.H1F

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- All five improvements on the re-chosen realization. -/
theorem h1Improve_of_i3_i4_i5 (seed : OriginalRealization U) :
    let R := anchoredOriginalRealization seed
    i3GeometryW R → i4GeometryWR21 R → i5GeometryW R →
      ∀ k, k < 5 → improveTarget R k := by
  intro R i3 i4 i5
  exact improveTargets_of_geometry_for_anchoredOriginalRealization seed
    (H1I2.R16.i2GeometryW_holds R) i3 i4 i5

/-- Assembly at an index already fixed by the caller, with frontier evidence at that index. -/
theorem h1Target_of_i3_i4_i5_of_stagesMeetFrontier (R : OriginalRealization U)
    (i3 : i3GeometryW R) (i4 : i4GeometryWR21 R) (i5 : i5GeometryW R)
    (frontier : stagesMeetFrontier R) : H1Target R :=
  h1Target_of_leaves R
    (H1I2.improveTargets_of_geometry R (H1I2.R16.i2GeometryW_holds R) i3 i4 i5 frontier)
    (neatLevelTarget_holds U)

/-- The frozen H1 target on the re-chosen realization. -/
theorem h1Target_of_i3_i4_i5 (seed : OriginalRealization U) :
    let R := anchoredOriginalRealization seed
    i3GeometryW R → i4GeometryWR21 R → i5GeometryW R → H1Target R := by
  intro R i3 i4 i5
  exact h1Target_of_leaves R (h1Improve_of_i3_i4_i5 seed i3 i4 i5)
    (neatLevelTarget_holds U)

/-- A top side strictly above the fourth level lies in the interior of the first stage-0 tail. -/
theorem not_stagesMeetFrontier_of_topStrictlyAboveFour (R : OriginalRealization U)
    (high : ∀ u : U, R.inputs.level 4 < R.top_function u) : ¬ stagesMeetFrontier R := by
  intro meets
  have tail_eq : (stage0 R).tail 1 = originalTail R 4 := rfl
  have top_interior : sideSet U (minusSide 1) ⊆ interior ((stage0 R).tail 1) := by
    rw [tail_eq]
    have contained : {w : W U | R.inputs.level 4 < R.function w} ⊆ originalTail R 4 := by
      intro w hw
      exact (show R.inputs.level 4 < R.function w from hw).le
    have opened : IsOpen {w : W U | R.inputs.level 4 < R.function w} :=
      isOpen_lt continuous_const (function_continuous R)
    apply Set.Subset.trans _ (interior_maximal contained opened)
    change range (top (U : Set P)) ⊆ _
    rintro _ ⟨u, rfl⟩
    change R.inputs.level 4 < R.function (top (U : Set P) u)
    rw [R.top_baseline]
    exact high u
  obtain ⟨p, hp⟩ := R.cap_nonempty
  let u : U := ⟨p, hp⟩
  have on_top : top (U : Set P) u ∈ sideSet U (minusSide 1) := mem_range_self u
  obtain ⟨y, hy, hy_frontier⟩ := meets (stage0 R) 1 Nat.one_pos (top (U : Set P) u)
    ⟨interior_subset (top_interior on_top), on_top⟩
  exact hy_frontier.2 (top_interior (connectedComponentIn_subset _ _ hy).2)

/-- Re-choosing changes the index whenever the fixed realization lacks the frontier property. -/
theorem anchored_ne_of_not_stagesMeetFrontier (R : OriginalRealization U)
    (missing : ¬ stagesMeetFrontier R) : anchoredOriginalRealization R ≠ R := by
  intro same
  exact missing (same ▸ anchoredOriginalRealization_stagesMeetFrontier R)

/-- Bind the realization once at the puncture producer, then assemble H1 at that index. -/
theorem exists_anchored_h1Target_of_i3_i4_i5
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧
            (i3GeometryW R → i4GeometryWR21 R → i5GeometryW R → H1Target R) := by
  obtain ⟨c, hc, U, R, initial, meets⟩ :=
    exists_anchored_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, initial, meets, fun i3 i4 i5 =>
    h1Target_of_i3_i4_i5_of_stagesMeetFrontier R i3 i4 i5 meets⟩

end Poincare4D.H1.Handle.H1FC
