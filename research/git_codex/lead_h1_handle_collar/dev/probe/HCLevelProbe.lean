import HCUniform
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
/-! Compact-level collar germs. This record omits the batch, O, G, and every
compact-neighbourhood field of CollarData. Its existence is an OPEN analytic input. -/
structure HCLevelCollars {X : Set (W U)} (N : NeatFrontier U X)
    (R : Set (W U)) (ε : ℝ) where
  fflow : W U × ℝ → W U
  fflow_smooth : ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ fflow
    (R ×ˢ Ioo (-ε) ε)
  fflow_zero : ∀ w ∈ R, fflow (w, 0) = w
  fflow_level : ∀ w ∈ R, ∀ s ∈ Ioo (-ε) ε, N.ρ (fflow (w, s)) = N.ρ w + s
  fflow_strata : ∀ w ∈ R, ∀ s ∈ Ioo (-ε) ε, ∀ e : Side,
    (fflow (w, s) ∈ sideSet U e ↔ w ∈ sideSet U e)
  bflow : P × ℝ → W U
  bflow_smooth : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ bflow
    ({p | bottom (U : Set P) p ∈ R} ×ˢ Ico 0 ε)
  bflow_zero : ∀ p, bottom (U : Set P) p ∈ R → bflow (p, 0) = bottom (U : Set P) p
  bflow_level : ∀ p, bottom (U : Set P) p ∈ R →
    ∀ t ∈ Ico 0 ε, N.ρ (bflow (p, t)) = N.ρ (bottom (U : Set P) p)
  bflow_off : ∀ p, bottom (U : Set P) p ∈ R →
    ∀ t ∈ Ioo 0 ε, bflow (p, t) ∈ interiorStratum U
  bflow_inj : InjOn bflow
    ({p | bottom (U : Set P) p ∈ R} ×ˢ Ico 0 ε)
  tflow : U × ℝ → W U
  tflow_smooth : ContMDiffOn (𝓘(ℝ,Euclidean4).prod 𝓘(ℝ)) nativeModel ∞ tflow
    ({u | top (U : Set P) u ∈ R} ×ˢ Ico 0 ε)
  tflow_zero : ∀ u, top (U : Set P) u ∈ R → tflow (u, 0) = top (U : Set P) u
  tflow_level : ∀ u, top (U : Set P) u ∈ R →
    ∀ t ∈ Ico 0 ε, N.ρ (tflow (u, t)) = N.ρ (top (U : Set P) u)
  tflow_off : ∀ u, top (U : Set P) u ∈ R →
    ∀ t ∈ Ioo 0 ε, tflow (u, t) ∈ interiorStratum U
  tflow_inj : InjOn tflow
    ({u | top (U : Set P) u ∈ R} ×ˢ Ico 0 ε)

variable (U) in
/-- OPEN: smooth compatible collars near each compact subset of the neat level. -/
def hcCompactLevelCollarsTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (K : Set (W U)),
    IsCompact K → K ⊆ {w | N.ρ w = N.c} →
    ∃ R : Set (W U), IsOpen R ∧ K ⊆ R ∧
      ∃ η : ℝ, 0 < η ∧ Nonempty (HCLevelCollars N R η)

end Poincare4D.H1.Handle
