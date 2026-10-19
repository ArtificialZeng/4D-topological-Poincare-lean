import ActualSphereRegularCollars

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.RefinedHandleCollars
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleAttachment ProperMorseHandleCharts
open CountableMorseSupplier NativeComparisonTransport RegularMorseSphereLevels
open RegularCollarAttachment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {k : ℕ} {hk : k≤5} {c : ℝ} {D₀ : MorseChart 5 k hk c fiveModel g}

/-- Actual same-side collars for this GIVEN already selected S. This
producer never chooses another S and never shrinks the handle again. -/
theorem exists_original_collars_for_given_sphere_chart
    (D : OriginalMorseData U g f₀ f₁) (S : RegularSphereChart D₀) :
    Nonempty (SphereRegularCollars S) := by
  have hu := sphere_positive_band_regular S
  have hl := sphere_negative_band_regular S
  obtain ⟨Cu⟩ := exists_actual_regular_collar_attachment U g
    (c+(handleRadius S.chart)^2/2) (c+S.δ/2)
    (fun x : P=>g (bottom (U:Set P) x)) (fun x : U=>g (top (U:Set P) x))
    D.smooth D.sublevels (fun _=>rfl) (fun _=>rfl)
    (regularSphereChart_levels S).2.1
    (fun x hx=>(hu _ hx).1 x rfl)
    (fun x hx=>(hu _ hx).2.1 x rfl)
    (fun x hx=>(hu _ hx).2.2 x rfl)
  obtain ⟨Cl⟩ := exists_actual_regular_collar_attachment U g
    (c-S.δ/2) (c-handleHeight S.chart)
    (fun x : P=>g (bottom (U:Set P) x)) (fun x : U=>g (top (U:Set P) x))
    D.smooth D.sublevels (fun _=>rfl) (fun _=>rfl)
    (regularSphereChart_levels S).2.2.1
    (fun x hx=>(hl _ hx).1 x rfl)
    (fun x hx=>(hl _ hx).2.1 x rfl)
    (fun x hx=>(hl _ hx).2.2 x rfl)
  exact ⟨⟨Cu,Cl⟩⟩

end Poincare4D.RefinedHandleCollars
