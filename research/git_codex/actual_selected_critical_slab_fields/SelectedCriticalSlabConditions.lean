import OriginalSafeSlabField
import ActualJointFamilyRefinement
import OriginalBoundarySeparatedFramedRealization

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
open ActualIsolatedCriticalValueGap
open ActualMorseLevelSpheres OriginalSmoothSphereTubes

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {c : ℝ}

/-- The already selected chart's LITERAL critical slab lies in its produced
punctured three-stratum gap. This is proved for every height in the closed
slab, rather than only the two regular sphere values. -/
theorem selected_chart_slab_in_gap {k : ℕ} {hk : k ≤ 5}
    {D : MorseChart 5 k hk c fiveModel g} (S : RegularSphereChart D)
    {t : ℝ} (ht : t ∈ Icc (c - handleHeight S.chart) (c + handleHeight S.chart / 2)) :
    |t-c| < S.δ := by
  have hlevels := regularSphereChart_levels S
  have hh := attachingHeight_pos S.chart
  rw [abs_lt]
  constructor <;> linarith [S.positive, ht.1, ht.2]

/-- The two whole physical windows are regular, including the critical
height c itself. The punctured-gap producer is used away from c; the actual
boundary-separated realization supplies the missing central value. -/
theorem selected_chart_physical_windows {k : ℕ} {hk : k ≤ 5}
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : MorseChart 5 k hk c fiveModel g} (S : RegularSphereChart D)
    (hphysical : (∀ y : P, f₀ y = c → ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ y) ∧
      (∀ y : U, f₁ y = c → ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ y)) :
    (∀ y : P, f₀ y ∈ Icc (c-handleHeight S.chart) (c+handleHeight S.chart/2) →
      ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ y) ∧
    (∀ y : U, f₁ y ∈ Icc (c-handleHeight S.chart) (c+handleHeight S.chart/2) →
      ¬ IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ y) := by
  have hreg : ∀ t : ℝ, |t-c| < S.δ → t ≠ c →
      RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t := by
    intro t ht htc
    have h := S.regular t ht htc
    rwa [original_bottom_restriction_eq D₀, original_top_restriction_eq D₀] at h
  constructor
  · intro y hy
    by_cases hc : f₀ y = c
    · exact hphysical.1 y hc
    · exact (hreg _ (selected_chart_slab_in_gap S hy) hc).2.1 y rfl
  · intro y hy
    by_cases hc : f₁ y = c
    · exact hphysical.2 y hc
    · exact (hreg _ (selected_chart_slab_in_gap S hy) hc).2.2 y rfl

/-- Same-function injectivity of critical values removes same-height native
critical points, which a punctured gap alone cannot exclude. -/
theorem selected_chart_native_singleton {k : ℕ} {hk : k ≤ 5}
    {D : MorseChart 5 k hk c fiveModel g} (S : RegularSphereChart D)
    (q : CappedCylinder (U:Set P)) (hc : g q = c)
    (hq : IsCriticalPointAt nativeModel g q)
    (hinj : Set.InjOn g {x | IsCriticalPointAt nativeModel g x}) :
    ∀ x, g x ∈ Icc (c-handleHeight S.chart) (c+handleHeight S.chart/2) →
      IsCriticalPointAt nativeModel g x → x = q := by
  intro x hx hcrit
  by_cases hxc : g x = c
  · exact hinj hcrit hq (hxc.trans hc.symm)
  · exact False.elim ((S.regular _ (selected_chart_slab_in_gap S hx) hxc).1 x rfl hcrit)

/-- Reindexing the existing chart does not change its actual handle scale. -/
theorem indexTwoChart_handleHeight {k : ℕ} {hk : k ≤ 5}
    (D : MorseChart 5 k hk c fiveModel g) (h : k = 2) :
    handleHeight (indexTwoChart D h) = handleHeight D := by
  subst k
  rfl

end Poincare4D.ActualSelectedCriticalSlabFields
