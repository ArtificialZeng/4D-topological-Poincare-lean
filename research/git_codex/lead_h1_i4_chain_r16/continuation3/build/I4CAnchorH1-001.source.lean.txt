import H1FCMain
import I4CRepairR22

/-!
# T1 — Anchored H1 assembly restated with the canonical repaired I4 leaf `i4GeometryWR22` (`I4CAnchorH1`)

Restates `H1FCMain`'s anchored H1 assembly (`h1Improve_of_i3_i4_i5`,
`h1Target_of_i3_i4_i5_of_stagesMeetFrontier`, `h1Target_of_i3_i4_i5`, and
`exists_anchored_h1Target_of_i3_i4_i5`) with `i4GeometryWR22` in place of the
refuted `i4GeometryWR21`, with NO other change to hypotheses or outputs.
Also supplies the non-vacuity producer for `OriginalRealization U` and `stagesMeetFrontier R`
from any homotopy 4-sphere (`exists_anchored_original_countable_morse_decomposition`).
-/
set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I4C

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open Poincare4D.H1.Handle.H1F

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-- All five improvements on the anchored realization using `i4GeometryWR22`. -/
theorem h1Improve_of_i3_i4R22_i5 (seed : OriginalRealization U) :
    let R := anchoredOriginalRealization seed
    i3GeometryW R → i4GeometryWR22 R → i5GeometryW R →
      ∀ k, k < 5 → improveTarget R k := by
  intro R i3 i4 i5
  exact improveTargets_of_geometry_R22 R (H1I2.R16.i2GeometryW_holds R) i3 i4 i5
    (anchoredOriginalRealization_stagesMeetFrontier seed)

/-- Assembly at an index already fixed by the caller, with frontier evidence at that index. -/
theorem h1Target_of_i3_i4R22_i5_of_stagesMeetFrontier (R : OriginalRealization U)
    (i3 : i3GeometryW R) (i4 : i4GeometryWR22 R) (i5 : i5GeometryW R)
    (frontier : stagesMeetFrontier R) : H1Target R :=
  h1Target_of_leaves R
    (improveTargets_of_geometry_R22 R (H1I2.R16.i2GeometryW_holds R) i3 i4 i5 frontier)
    (neatLevelTarget_holds U)

/-- T1: The frozen H1 target on the anchored realization, with canonical I4 leaf `i4GeometryWR22`. -/
theorem h1Target_of_i3_i4R22_i5 (seed : OriginalRealization U) :
    let R := anchoredOriginalRealization seed
    i3GeometryW R → i4GeometryWR22 R → i5GeometryW R → H1Target R := by
  intro R i3 i4 i5
  exact h1Target_of_leaves R (h1Improve_of_i3_i4R22_i5 seed i3 i4 i5)
    (neatLevelTarget_holds U)

/-- Bind the realization once at the puncture producer (`M ≃ₕ Sphere4`, `p : M`), proving
non-vacuity of `OriginalRealization U` + `stagesMeetFrontier R` and assembling `H1Target R`. -/
theorem exists_anchored_h1Target_of_i3_i4R22_i5
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧
            (i3GeometryW R → i4GeometryWR22 R → i5GeometryW R → H1Target R) := by
  obtain ⟨c, hc, U, R, initial, meets⟩ :=
    exists_anchored_original_countable_morse_decomposition h p
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
  let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
  exact ⟨c, hc, U, R, initial, meets, fun i3 i4 i5 =>
    h1Target_of_i3_i4R22_i5_of_stagesMeetFrontier R i3 i4 i5 meets⟩

end Poincare4D.H1.Handle.I4C
