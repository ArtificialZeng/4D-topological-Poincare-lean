import H345MasterR4
import ActualFilledEndComponents
import OriginalRegularTailPush
import CommonFiniteIteration

/-! Row 4 (Morse, level bands, countable attachment on the same W):
compiled T3 connection terms and exact T3 gap propositions. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.RAU

open OriginalCountableMorseDecomposition Section10Skeleton ProperCobordism
open CountableBufferedAttachments H1.Handle.H1F
attribute [local instance] CappedBoundary.cappedChartedSpace
  CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace

/-! ## T3 CONNECTED terms (Row 4 accepted theorems -> Frame consumer inputs) -/

/-- Row 4 original countable Morse realization connects unconditionally to H1's anchored
realization (`anchoredOriginalRealization`) with `stagesMeetFrontier` on the same `W U`. -/
theorem r4_original_to_anchored_connected
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        letI : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ (U : Opens ({p}ᶜ : Set M)) (seed : OriginalRealization U),
          H1.Handle.stagesMeetFrontier (anchoredOriginalRealization seed) := by
  obtain ⟨c, hc, U, ⟨seed⟩⟩ := exists_original_countable_morse_decomposition h p
  exact ⟨c, hc, U, seed, anchoredOriginalRealization_stagesMeetFrontier seed⟩

/-- Row 4's `H1.neatLevelTarget_holds`, `H1I2.R16.i2GeometryW_holds`, and
`anchoredOriginalRealization_stagesMeetFrontier` are already connected into `H1Target`
modulo the three remaining leaves `H1LeavesR22` (`i3`, `i4`, `i5`). -/
theorem r4_h1_anchored_reduction_connected
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    (seed : OriginalRealization U) (h : H345.H1LeavesR22 seed) :
    H1.H1Target (anchoredOriginalRealization seed) :=
  H345.h1Target_of_namedLeavesR22 seed h

/-- Row 4's original colimit homeomorphism (`actualCountableHomeomorph`) is carried directly
by every `OriginalRealization U` (including `anchoredOriginalRealization seed`). -/
theorem r4_colimit_realization_connected
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    (R : OriginalRealization U) :
    R.realization =
      actualCountableHomeomorph R.inputs R.data.smooth R.data.sublevels
        R.bottom_baseline R.top_baseline :=
  R.realization_eq

/-! ## T3 GAP propositions (exact missing statements for Row 4 consumers) -/

/-- GAP R4.1: Supplying the remaining three H1 leaves (`i3GeometryW`, `i4GeometryWR22`,
`i5GeometryW`) on `anchoredOriginalRealization seed` to produce improved ends `H1Output`
(protected exchanges + neat frontiers + five cumulative invariants) on the same `W U`. -/
def R4Gap_OwnH1LeavesR22 : Prop :=
  H345.OwnH1LeavesR22

/-- GAP R4.2: Supplying the relative 2/3 Morse presentation, level bands, slabs, and
verified frame `OwnH2LeavesR2 labels` (`H2Read O labels`) on the anchored H1 output. -/
def R4Gap_OwnH2LeavesR2 (labels : H2F.Diagram106Labels) : Prop :=
  H345.OwnH2LeavesR2 labels

/-- GAP R4.3: Gluing the relative Morse fields/flows and middle-level regular exports on
a verified H2 blueprint into `ExportDraft` + `ExportChecks` (`MIDDLE`, `FLOW`, `SUPPORT`, `ORBITS`). -/
def R4Gap_ExportChecks (labels : H2F.Diagram106Labels) : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    (seed : OriginalRealization U) (O : H2F.AnchoredOutput seed)
    (C : H345.H2Read O labels),
    ∃ joint : H345.R3.ExportDraft C.blueprint,
      H345.R4.ExportChecks (C := C) joint

end Poincare4D.RAU
