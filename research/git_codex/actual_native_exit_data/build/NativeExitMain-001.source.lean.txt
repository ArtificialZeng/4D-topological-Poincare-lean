import NativeExitCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeExitData
open Set Filter Metric Topology
open Poincare4D.CoreReembedding
open Poincare4D.CoreReembedding.CleanDiskExitArc
open Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
variable {J : ModelWithCorners ℝ E H'}
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
variable {I : ModelWithCorners ℝ ℂ H}

/-- Native ExitData built from the actual immersion and a regular boundary lift.
The only interior assumption concerns the selected source point. -/
theorem exists_exit_data_of_interior [IsManifold I ∞ N]
    (f : N → M) (hf : ContMDiff I J ∞ f)
    (himm : ∀ y, IsDiffImmersionAt I J f y)
    (δ : ℂ → M) (q : ℂ) (hδ : MDifferentiableAt 𝓘(ℝ, ℂ) J δ q)
    (γ : ℝ → N) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hγimm : IsDiffImmersionAt 𝓘(ℝ, ℝ) I γ 0)
    (hinterior : I.IsInteriorPoint (γ 0))
    (hboundary : (fun u => f (γ u)) =ᶠ[𝓝 0] (fun u => δ (boundaryCurve q u)))
    (hunique : ∀ y, f y = δ q → y = γ 0)
    (htrans : ¬ (mfderiv I J f (γ 0)).range ≤ (mfderiv 𝓘(ℝ, ℂ) J δ q).range)
    (U : Set N) (hU : IsOpen U) (hγU : γ 0 ∈ U) :
    ∃ b : ExitData (I := I) (J := J) f δ q,
      b.chart.source ⊆ U ∧ b.chart.symm 0 = γ 0 ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) J b.param 0) := by
  let a₀ := DifferentialGeometry.Manifold.interiorChart I ∞ (γ 0)
  have hx₀ : γ 0 ∈ a₀.source :=
    (DifferentialGeometry.Manifold.mem_interiorChart_source_iff I ∞ (γ 0)).mpr hinterior
  let c := ActualArcDiskClearing.restrictSourceOpen
    (OrdinaryEndpointSource.centered a₀ (γ 0)) U hU
  have hxc : γ 0 ∈ c.source := ⟨hx₀, hγU⟩
  have hcx : c (γ 0) = 0 := OrdinaryEndpointSource.centered_self a₀ (γ 0)
  obtain ⟨b, hxb, hbx, hbc, hb0, hbaxis⟩ :=
    BoundaryEndpointSource.exists_axis_chart c γ hγ hγimm hxc hcx
  have hbi : b.symm (0 : ℂ) = γ 0 := by
    have h := b.left_inv hxb
    rw [hbx] at h
    exact h
  let F : ℂ → M := fun z => f (b.symm z)
  have hF : ContMDiffOn 𝓘(ℝ, ℂ) J ∞ F b.target :=
    hf.comp_contMDiffOn b.symm.contMDiffOn
  have hformula : ∀ y ∈ b.source, f y = F (b y) := by
    intro y hy
    exact (congrArg f (b.left_inv hy)).symm
  have hFi : IsDiffImmersionAt 𝓘(ℝ, ℂ) J F 0 :=
    (himm (γ 0)).comp_isLocalDiffeomorphAt_left hbi
      (b.symm.isLocalDiffeomorphAt _ _ _ hb0) (by simp)
  have hshared : (fun u : ℝ => F (u : ℂ)) =ᶠ[𝓝 0]
      (fun u : ℝ => δ (boundaryCurve q u)) := by
    filter_upwards [hbaxis, hboundary] with u hu hv
    exact (congrArg f hu).trans hv
  have hcenter : F 0 = δ q := by
    simpa only [Complex.ofReal_zero, boundaryCurve_zero] using hshared.self_of_nhds
  have hnon : ¬ (mfderiv 𝓘(ℝ, ℂ) J F 0).range ≤ (mfderiv 𝓘(ℝ, ℂ) J δ q).range := by
    rw [show (mfderiv 𝓘(ℝ, ℂ) J F 0).range =
      (mfderiv I J f (γ 0)).range from
      parametrization_tangentPlane b (γ 0) hxb hbx f hf F hformula]
    exact htrans
  have hFD : MDifferentiableAt 𝓘(ℝ, ℂ) J F 0 :=
    (hF.contMDiffAt (b.open_target.mem_nhds hb0)).mdifferentiableAt (by simp)
  exact ⟨{ chart := b
           zero_mem := hb0
           param := F
           smoothSet := b.target
           isOpen_smoothSet := b.open_target
           zero_mem_smoothSet := hb0
           smooth := hF
           center := hcenter
           formula := hformula
           transverse := boundary_germ_transverse F δ hFD q hδ hshared hnon
           boundary := hshared
           unique := fun y hy => (hunique y hy).trans hbi.symm },
    (fun y hy => (hbc hy).2), hbi, hFi.mfderiv_injective⟩

/-- The frozen literal target, with no additional geometric input. -/
theorem nativeExitDataTarget_holds : nativeExitDataTarget := by
  intro E _ _ H' M _ _ _ J H N _ _ _ I _ f hf himm δ q hδ γ hγ hγimm hinterior hboundary hunique htrans U hU hγU
  exact exists_exit_data_of_interior f hf himm δ q hδ γ hγ hγimm hinterior hboundary hunique htrans U hU hγU

end Poincare4D.ActualNativeExitData
