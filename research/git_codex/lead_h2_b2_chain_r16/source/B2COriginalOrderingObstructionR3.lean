import B2CRelativeTrajectorySwap
import B2CProductSeedR2

noncomputable section
set_option autoImplicit false
open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport CountableMorseSupplier
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem sphere_const_critical (x : Sphere4) :
    IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun _ : Sphere4 => (0 : ℝ)) x := by
  simp [IsCriticalPointAt]

private theorem sphere_const_not_nondegenerate (x : Sphere4) :
    ¬ IsNondegenerateCriticalPointAt 𝓘(ℝ,Euclidean4) (fun _ : Sphere4 => (0 : ℝ)) x := by
  intro h
  have hchart (z : Euclidean4) : chartHessianBilinAt (fun _ : Euclidean4 => (0 : ℝ)) z = 0 := by
    ext v w
    simp [chartHessianBilinAt]
  have hz : chartHessianAt (fun _ : Euclidean4 => (0 : ℝ))
      (extChartAt 𝓘(ℝ,Euclidean4) x x) = 0 := by
    simp [chartHessianAt, hchart]
  obtain ⟨v,hv⟩ := exists_ne (0 : Euclidean4)
  apply hv
  have hh := h.2
  change (QuadraticMap.associated (R := ℝ) (chartHessianAt (fun _ : Euclidean4 => (0 : ℝ))
      (extChartAt 𝓘(ℝ,Euclidean4) x x))).SeparatingLeft at hh
  rw [hz, map_zero] at hh
  exact hh v (fun _ => by simp)

/-- All states on this marked product have constant height on the whole
physical bottom. The global original-data adapter requires a Morse restriction
there. This is a contradiction at the very first field of the ordering cutoff. -/
theorem product_state_no_original_morse_dataR3 (S : MorseState productBoundaryR2)
    (f₀ : Sphere4 → ℝ) (f₁ : productCapR2 → ℝ) :
    ¬ Nonempty (OriginalMorseData productCapR2 S.f f₀ f₁) := by
  rintro ⟨O⟩
  have hf : f₀ = fun _ => (0 : ℝ) := by
    funext x
    let y := bottom (productCapR2 : Set Sphere4) x
    have hy : y ∈ productTriadR2.lower := mem_range_self x
    have hN : y ∈ productBoundaryR2.N :=
      productBoundaryR2.faces_in (Or.inl hy)
    have hBase := (S.fixed hN).trans (productBoundaryR2.lower y hy)
    have hForm := O.bottom_form (O.bottom_in (mem_range_self x))
    change S.f y = f₀ x + 0 at hForm
    linarith
  let x : Sphere4 := Classical.choice inferInstance
  apply sphere_const_not_nondegenerate x
  exact hf ▸ O.bottom_morse x (hf.symm ▸ sphere_const_critical x)

theorem product_marked_cutoff_isEmptyR3 (S : MorseState productBoundaryR2)
    (p q : W productCapR2) : IsEmpty (B2CMarkedTrajectoryCutoff S p q) :=
  ⟨fun C => product_state_no_original_morse_dataR3 S C.bottomHeight C.topHeight ⟨C.original⟩⟩

end Poincare4D.B2S
