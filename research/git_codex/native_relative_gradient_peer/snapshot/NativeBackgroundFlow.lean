import NativeRegularBackground
import NativeCompleteFlowContinuity

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap
open ProperCobordism NativeComparisonTransport NativeFlow NativeBoundaryFlow
open NativeRegularSlabProduct DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {K : Set (CappedCylinder (U:Set P))}

/-- The newly constructed original native background has a genuinely
complete boundary-preserving flow. Smooth native completeness was proved
previously and is consumed at the actual compact field, without Boundaryless. -/
theorem NativeRegularBackground.hasCompleteSolutionFamily
    (F : NativeRegularBackground U g K) : HasNativeCompleteSolutionFamily U F.V :=
  exists_capped_complete_solution_family U F.V F.smooth F.tangent_ends F.compact

/-- The same actual flow has a global continuous dependence, preserves both
literal physical ends, and its original g-height never increases. -/
theorem NativeRegularBackground.exists_continuous_antitone_flow
    (F : NativeRegularBackground U g K)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) :
    ∃ Φ : CappedCylinder (U:Set P) → ℝ → CappedCylinder (U:Set P),
      (∀x, Φ x 0=x) ∧ (∀x, IsMIntegralCurve (Φ x) F.V) ∧
      (∀x s t, Φ x (t+s)=Φ (Φ x s) t) ∧
      Continuous (fun z : ℝ×CappedCylinder (U:Set P) => Φ z.2 z.1) ∧
      (∀x t, (Φ x t∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (Φ x t∈range (top (U:Set P)) ↔ x∈range (top (U:Set P))) ∧
        (Φ x t∈tsupport F.V ↔ x∈tsupport F.V)) ∧
      (∀x, x∉tsupport F.V → ∀t, Φ x t=x) ∧
      ∀x, Antitone (fun t => g (Φ x t)) := by
  obtain ⟨Φ,hzero,hcurve,hadd,hcont,hends,hfix⟩ :=
    exists_continuous_native_complete_family U F.V F.compact F.hasCompleteSolutionFamily
  refine ⟨Φ,hzero,hcurve,hadd,hcont,hends,hfix,?_⟩
  intro x
  have hd (t:ℝ) := hasDerivAt_df_comp_integralCurve (I:=nativeModel) g hg F.V (hcurve x) t
  apply antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv]
  exact (F.bounds (Φ x t)).2

end Poincare4D.NativeRelativeCriticalSwap
