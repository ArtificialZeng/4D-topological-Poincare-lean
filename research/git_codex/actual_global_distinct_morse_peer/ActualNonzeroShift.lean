import ActualNativeCriticalValueShift

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeCriticalValueShift
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ}

/-- The producer is not restricted to the neutral ε=0 case: arbitrarily small
strictly positive changes produce genuinely different actual Morse functions. -/
theorem exists_arbitrarily_small_nonzero_actual_shift
    (D₀ : OriginalMorseData U g f₀ f₁)
    {k : ℕ} {hk : k≤5} {c a b : ℝ}
    (D : MorseChart 5 k hk c fiveModel g)
    (hc : IsCriticalPointAt nativeModel g D.p) (hp : g D.p∈Ioo a b)
    (η : ℝ) (hη : 0<η) :
    ∃ε:ℝ,0<ε ∧ ε<η ∧ ∃g' : CappedCylinder (U:Set P)→ℝ,
      Nonempty (OriginalMorseData U g' f₀ f₁) ∧ g' D.p=g D.p+ε ∧ g'≠g ∧
      (∀x,IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀x,IsCriticalPointAt nativeModel g x → morseIndex nativeModel g' x=morseIndex nativeModel g x) ∧
      (∀x:P,g' (bottom (U:Set P) x)=f₀ x) ∧
      (∀x:U,g' (top (U:Set P) x)=f₁ x) := by
  obtain ⟨δ,hδ,hsmall⟩ := Metric.mem_nhds_iff.mp
    (eventually_exists_actual_critical_value_shift D₀ D hc hp)
  let ε := min δ η/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hεδ : ε<δ := by
    have hmin := min_le_left δ η
    dsimp [ε]
    linarith
  have hεη : ε<η := by
    have hmin := min_le_right δ η
    dsimp [ε]
    linarith
  have hball : ε∈Metric.ball (0:ℝ) δ := by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hε] using hεδ
  obtain ⟨g',D',K,hK,hKD,hKi,heq,heqD,hm,hcrit,hindex,hp',hothers,hbottom,htop,hN,hBN,hTN⟩ :=
    hsmall hball
  refine ⟨ε,hε,hεη,g',⟨D'⟩,hp',?_,hcrit,hindex,hbottom,htop⟩
  intro heqfun
  have hpoint := congrFun heqfun D.p
  rw [hpoint] at hp'
  linarith

end Poincare4D.ActualNativeCriticalValueShift
