import OriginalCountableMorseDecomposition
import PoincareUniverseLift
import BoundaryEndAdapter
import CompactBlockStageConsumer

/-!
# Top of the chain: a terminal for the Morse realization's own `U` (frozen target)

Lead takeover of task `LEAD-CX-TOPCHAIN` A and B (the Codex CLI session stopped before a freeze: six failed
compiles, all on a search path that still listed the vanished `/tmp/ds27` objects). The candidate statement of A is
the one drafted in that session.

Problem. The frozen endpoints `poincare_of_actual_bare_proper_product` and
`poincare_of_actual_compact_block_charts_core` ask for a product (block charts) for EVERY open `U` of the
punctured space with the listed properties. Every producer on the actual `W` gives ONE `U`:
`exists_original_countable_morse_decomposition : ∃ c hc U, Nonempty (OriginalRealization U)`.

* `OwnRealizationProduct`: for every Type-0 homotopy 4-sphere `N`, puncture `p`, the smooth structure `c`, `hc`
  and every open `U` that carries an `OriginalRealization`, a homeomorphism
  `CappedCylinder U ≃ₜ ({p}ᶜ : Set N) × unitInterval`. The solver may use `h`, `p`, `c`, `hc` and every field of
  the realization.
* `OwnRealizationBlockCharts`: the same with compact block charts
  `CompactBlockCharts (CappedCylinder U) (({p}ᶜ : Set N) × unitInterval)` in place of the homeomorphism.

**`originalRealizationTerminalTarget`.**
A. `OwnRealizationProduct` implies the theorem for every `M : Type u` homotopy equivalent to the 4-sphere.
B. `OwnRealizationBlockCharts` implies `OwnRealizationProduct`, hence the theorem.

So the single residual hypothesis of the whole project can be read as: compact block charts for the capped
cylinder of the Morse realization (Freedman 1982 §10 before its last step).

Not claimed: any product, block chart, handle cancellation, Casson handle, DET. Both statements are conditional.
The original theorem is INCOMPLETE.
-/

noncomputable section

set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.TopChainTerminal

open Poincare4D ProperCobordism OriginalCountableMorseDecomposition

universe u

/-- A product for the realization's own `U`. -/
def OwnRealizationProduct : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace Euclidean4 N]
    (_h : N ≃ₕ Sphere4) (p : N) (c : ChartedSpace Euclidean4 ({p}ᶜ : Set N)),
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c;
    ∀ (hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set N)),
    letI : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set N) := hc;
    ∀ (U : Opens ({p}ᶜ : Set N)), OriginalRealization U →
      Nonempty (CappedCylinder (U : Set ({p}ᶜ : Set N)) ≃ₜ ({p}ᶜ : Set N) × unitInterval)

/-- Compact block charts for the realization's own `U`. -/
def OwnRealizationBlockCharts : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace Euclidean4 N]
    (_h : N ≃ₕ Sphere4) (p : N) (c : ChartedSpace Euclidean4 ({p}ᶜ : Set N)),
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c;
    ∀ (hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set N)),
    letI : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set N) := hc;
    ∀ (U : Opens ({p}ᶜ : Set N)), OriginalRealization U →
      CompactBlockStage.ActualCompactBlockCharts p U

/-- **A terminal for the realization's own `U`, and the consolidated conditional endpoint.** -/
def originalRealizationTerminalTarget : Prop :=
  (OwnRealizationProduct →
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M],
      (M ≃ₕ Sphere4) → Nonempty (M ≃ₜ Sphere4)) ∧
  (OwnRealizationBlockCharts → OwnRealizationProduct)

end Poincare4D.TopChainTerminal
