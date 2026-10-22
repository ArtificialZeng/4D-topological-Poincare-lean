import ParametricUniformSeparation

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ParametricImmersionSeparation
open ManifoldRelativeImmersion

/-- Expanded original native target, retaining the actual family and source set. -/
theorem original_native_parametric_uniform_separation
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : F→ℂ→X) (S : Set ℂ) (hS : IsCompact S)
    (hjoint : ∀x∈S,ContMDiffAt 𝓘(ℝ, F × ℂ) JFour ∞ (uncurry β) (0,x))
    (himm : ∀x∈S,Injective (mfderiv IPlane JFour (β 0) x))
    (hint : ∀x∈S,JFour.IsInteriorPoint (β 0 x)) :
    ∃ V : Set F, IsOpen V ∧ (0:F)∈V ∧ ∃ ε : ℝ,0<ε ∧
      ∀v∈V,∀x∈S,∀y∈S,dist x y<ε→β v x=β v y→x=y :=
  parametricUniformSeparationTarget_holds F X β S hS hjoint himm hint

/-- The form needed by a subsequent small-parameter choice: a SINGLE epsilon
works eventually in parameter, before that parameter is chosen. -/
theorem eventually_parametric_uniform_separation
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : F→ℂ→X) (S : Set ℂ) (hS : IsCompact S)
    (hjoint : ∀x∈S,ContMDiffAt 𝓘(ℝ, F × ℂ) JFour ∞ (uncurry β) (0,x))
    (himm : ∀x∈S,Injective (mfderiv IPlane JFour (β 0) x))
    (hint : ∀x∈S,JFour.IsInteriorPoint (β 0 x)) :
    ∃ ε : ℝ,0<ε ∧ ∀ᶠ v in 𝓝 (0:F),
      ∀x∈S,∀y∈S,dist x y<ε→β v x=β v y→x=y := by
  obtain ⟨V,hVo,h0V,ε,hε,hsep⟩ := parametric_uniform_separation β S hS hjoint himm hint
  exact ⟨ε,hε,Filter.eventually_of_mem (hVo.mem_nhds h0V) hsep⟩
end Poincare4D.ParametricImmersionSeparation
