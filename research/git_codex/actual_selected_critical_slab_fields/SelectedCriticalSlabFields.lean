import SelectedCriticalSlabConditions
import ActualRadialExteriorFlow

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSelectedCriticalSlabFields
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles
open RegularMorseSphereLevels RegularChartFamilyRefinement ActualCriticalSafeSlab
open ActualMorseLevelSpheres OriginalSmoothSphereTubes ActualRadialExteriorPatch

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {a b : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- For the actual selected chart IN the rebuilt family, all critical-slab
and physical-window hypotheses are derived from existing separation data.
The function and chart map are unchanged; the smaller actual handle is used
consistently. No separate gap/window/field/flow certificate is an input. -/
theorem exists_refined_joint_safe_slab_field_and_flow
    (D₀ : OriginalMorseData U g f₀ f₁) (J : JointFamily U g f₀ f₁ a b N)
    (hinj : Set.InjOn g {x | IsCriticalPointAt nativeModel g x})
    (q : {x : CappedCylinder (U:Set P) | g x ∈ Icc a b ∧ IsCriticalPointAt nativeModel g x})
    (hq : J.interior.k q = 2)
    (hphysical : (∀ y : P, f₀ y = g q.val → ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ y) ∧
      (∀ y : U, f₁ y = g q.val → ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ y))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hρr : ρ < handleRadius (indexTwoChart ((refinedJointFamily D₀ J).interior.D q) hq)) :
    ∃ V : ActualRadialExteriorField
        (indexTwoChart ((refinedJointFamily D₀ J).interior.D q) hq)
        (safeSlab (indexTwoChart ((refinedJointFamily D₀ J).interior.D q) hq) ρ)
        (matchingAnnulus (indexTwoChart ((refinedJointFamily D₀ J).interior.D q) hq) ρ),
      Nonempty (ActualRadialExteriorFlow V) := by
  let S := selectedSphereChart D₀ J q
  let J' := refinedJointFamily D₀ J
  let Dq := indexTwoChart (J'.interior.D q) hq
  have hheight : handleHeight Dq = handleHeight S.chart :=
    indexTwoChart_handleHeight _ hq
  have hOnly : ∀ x ∈ criticalSlab Dq, IsCriticalPointAt nativeModel g x → x = q.val := by
    intro x hx hxcrit
    apply selected_chart_native_singleton S q.val rfl q.property.2 hinj x
    · change g x ∈ Icc (g q.val-handleHeight Dq) (g q.val+handleHeight Dq/2) at hx
      simpa only [hheight] using hx
    · exact hxcrit
  have hends := selected_chart_physical_windows D₀ S hphysical
  have hB : ∀ y : P, f₀ y ∈ Icc (g q.val-handleHeight Dq)
      (g q.val+handleHeight Dq/2) → ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ y := by
    simpa only [hheight] using hends.1
  have hT : ∀ y : U, f₁ y ∈ Icc (g q.val-handleHeight Dq)
      (g q.val+handleHeight Dq/2) → ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ y := by
    simpa only [hheight] using hends.2
  obtain ⟨V⟩ := exists_joint_safe_slab_field D₀ J' q hq hρ hρr hOnly hB hT
  exact ⟨V, V.has_complete_flow⟩

end Poincare4D.ActualSelectedCriticalSlabFields
