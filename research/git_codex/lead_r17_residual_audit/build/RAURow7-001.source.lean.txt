import H345MasterR4

/-! Row 7 (Normal tubes, orientation, Whitney framing preparation):
compiled T3 connection terms and exact T3 gap propositions. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.RAU

open OriginalCountableMorseDecomposition Section10Skeleton
attribute [local instance] CappedBoundary.cappedChartedSpace
  CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace

/-! ## T3 CONNECTED terms (Row 7 accepted theorems -> Frame / Row 11 interfaces) -/

/-- Row 7 winding classification (`CircleDegreeWinding`, `FreeNormalLoopClassification`)
connects directly into Row 11's `R11F.relativeGaugeExtension_iff_winding`. -/
theorem r7_winding_gauge_connected {r : ℝ} (hr : 0 < r)
    (φ ψ : C(Poincare4D.R11F.GaugeCircle r, Circle)) :
    Poincare4D.R11F.RelativeGaugeExtension hr φ ψ ↔
      Poincare4D.R11F.gaugeWinding hr φ = Poincare4D.R11F.gaugeWinding hr ψ :=
  Poincare4D.R11F.relativeGaugeExtension_iff_winding hr φ ψ

/-- Row 7 actual-W sphere tubes and continuous normal frames inhabit an actual
`OriginalRealization U` for every Type-0 homotopy 4-sphere `M` and puncture `p`. -/
theorem r7_actual_continuous_normal_frames_connected
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        letI : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ (U : Opens ({p}ᶜ : Set M)) (R : OriginalRealization U),
          ∀ n : ℕ,
            OriginalSmoothSphereTubes.HasActualStageSeparation R n ∧
              ∀ q : {x | R.function x ∈ Icc (R.inputs.buffer n) (R.inputs.level (n + 1)) ∧
                  DifferentialGeometry.Topology.Morse.IsCriticalPointAt
                    NativeComparisonTransport.nativeModel R.function x},
                OriginalSmoothSphereTubes.HasActualFramedSphereTubes ((R.inputs.family n).interior.D q) ∧
                Nonempty (RefinedHandleCollars.ActualHandleCollars ((R.inputs.family n).interior.D q)) :=
  OriginalSmoothSphereTubes.exists_original_realization_with_continuous_normal_frames h p

/-- Downstream consumer check: `H4WhitneyFramingLeaf M` and `CalibratedAtlasLeaf M`
produce `H345.R4.FittedProducts M` in the master frame. -/
def r7_fittedProducts_of_framing_and_atlas
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {O : H1.H1Output R}
    {B : H2R5.BlueprintR21 O} {F : H3.FlowExportR3 B}
    {Pk : H3.PackageR3 B F} {H : H345.R2.H4Read Pk}
    (M : H345.R4.H4BoundaryPhaseReads H)
    (hF : H345.R4.H4WhitneyFramingLeaf M)
    (hA : H345.R4.CalibratedAtlasLeaf M) :
    H345.R4.FittedProducts M :=
  H345.R4.fittedProducts M hF hA

/-! ## T3 GAP propositions (exact missing statements for Row 7 consumers) -/

/-- GAP R7.1: Constructing the measured two-sheet boundary phase reads `H4BoundaryPhaseReads H`
(both `CoreShadowInput` and `RelativePhaseRead`) on every actual B-minus and X return. -/
def R7Gap_H4BoundaryPhaseReads : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {O : H1.H1Output R}
    {B : H2R5.BlueprintR21 O} {F : H3.FlowExportR3 B}
    (Pk : H3.PackageR3 B F) (H : H345.R2.H4Read Pk),
    Nonempty (H345.R4.H4BoundaryPhaseReads H)

/-- GAP R7.2: Jointly producing `H4BoundaryPhaseReads H` with vanishing Whitney framing defect
(`H4WhitneyFramingLeaf M`) on an H3/H4 package whose source towers carry the Whitney framing.
Note: universally quantifying over arbitrary `M` (or untwisted-unchecked `Pk`) is false;
`H3` does not yet encode the sheet-to-tower attaching-framing comparison (`CHECKPOINT.md §7.1(b)`). -/
def R7Gap_H4FramingOnSelectedPackage : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {seed : OriginalRealization U} {labels : H2F.Diagram106Labels}
    {O : H2F.AnchoredOutput seed} (C : H345.H2Read O labels) (K : H345.R4.H3Family seed labels),
    ∃ (joint : H345.R3.ExportDraft C.blueprint)
      (checked : H345.R4.ExportChecks (C := C) joint)
      (middle : H2R5PortBridge.RawMiddle C.blueprint.core)
      (selected : H345.R4.SelectedPhases (H345.R4.exportInput C joint checked) middle
        (K (H345.R4.exportInput C joint checked) middle))
      (h4 : H345.R2.H4Read ((selected.toAccepted (H345.R4.exportInput C joint checked) middle).toR3
        (H345.R4.exportInput C joint checked) middle))
      (M : H345.R4.H4BoundaryPhaseReads h4),
      H345.R4.H4WhitneyFramingLeaf M ∧ H345.R4.CalibratedAtlasLeaf M

/-- GAP R7.4: Supplying stage separation and framed critical-sphere tubes on the anchored
realization `anchoredOriginalRealization seed` (bridging the existential Row 7 tube theorem
to the universal `seed : OriginalRealization U` quantifier of `H345MasterR4`). -/
def R7Gap_AnchoredSphereTubes : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (seed : OriginalRealization U),
    let R := H1.Handle.H1F.anchoredOriginalRealization seed
    ∀ n : ℕ,
      OriginalSmoothSphereTubes.HasActualStageSeparation R n ∧
        ∀ q : {x | R.function x ∈ Icc (R.inputs.buffer n) (R.inputs.level (n + 1)) ∧
            DifferentialGeometry.Topology.Morse.IsCriticalPointAt
              NativeComparisonTransport.nativeModel R.function x},
          OriginalSmoothSphereTubes.HasActualFramedSphereTubes ((R.inputs.family n).interior.D q)

end Poincare4D.RAU
