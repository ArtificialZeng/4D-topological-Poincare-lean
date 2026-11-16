import H1I2Prelim
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual compatible level collars at the two prescribed frontier endpoints. -/
theorem request_endpoint_collars {X : Set (W U)} (N : NeatFrontier U X)
    (A : ArcRequest X) :
    ∃ O : Set (W U), IsOpen O ∧ {A.source, A.target} ⊆ O ∧
      ∃ ε : ℝ, 0 < ε ∧ Nonempty (HCLevelCollars N O ε) := by
  have hK : IsCompact ({A.source, A.target} : Set (W U)) :=
    (isCompact_singleton : IsCompact ({A.target} : Set (W U))).insert A.source
  apply hcCompactLevelCollarsTarget_holds X N _ hK
  intro w hw
  rcases hw with hw | hw
  · subst w; exact request_source_height N A
  · have hw' : w = A.target := by simpa using hw
    subst w; exact request_target_height N A

/-- Negative level-flow time puts a frontier point outside the old tail. -/
theorem collar_negative_exterior {X : Set (W U)} (N : NeatFrontier U X)
    {O : Set (W U)} {ε : ℝ} (C : HCLevelCollars N O ε)
    {w : W U} (hw : w ∈ O) (hlevel : N.ρ w = N.c)
    {s : ℝ} (hs : s ∈ Ioo (-ε) ε) (hneg : s < 0) : C.fflow (w, s) ∉ X := by
  intro hx
  have hxlevel := (Set.ext_iff.mp N.eq (C.fflow (w, s))).mp hx
  have hh := C.fflow_level w hw s hs
  change N.c ≤ N.ρ (C.fflow (w, s)) at hxlevel
  rw [hh, hlevel] at hxlevel
  linarith
end Poincare4D.H1.Handle.H1I2
