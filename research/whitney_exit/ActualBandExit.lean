import UpperArcExitParameter
import LocalBoundaryLift
import BandExitTangent
import ActualFamilyEndpointClearing
import HalfDiskClearingInputs

/-! The stationary boundary band supplies an actual ordinary exit of the
same reparameterized disk. The boundary point, its regular lifted curve,
its full-source fibre and its transverse tangent are all constructed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.WhitneyExit
open Set Filter Metric Topology Function
open WhitneyFillingPosition WhitneyBoundaryRealization CleanArcRealization
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open CoreReembedding CoreReembedding.CleanDiskExitArc
open CoreReembedding.FiniteActualDiskClearing
open scoped ContDiff Manifold

/-- A genuine raw stationary band constructs the literal finite-clearing
exit data, without taking a lift, reparameterization, endpoint chart or
tangent noncontainment as an input. -/
theorem exists_actual_band_exit
    {N : Type*} [TopologicalSpace N] [ChartedSpace Plane N]
    [IsManifold 𝓘(ℝ,Plane) ∞ N]
    (f : N → FourSpace) (hf : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) ∞ f)
    (himm : ∀ x, IsDiffImmersionAt 𝓘(ℝ,Plane) 𝓘(ℝ,FourSpace) f x)
    {σ : Plane → FourSpace} (hσ : ContDiff ℝ ∞ σ)
    (data : PreClearingBandData 𝓘(ℝ,Plane) f σ)
    (g : Plane → FourSpace) (hg : ContDiff ℝ ∞ g)
    (J : Set Plane) (hJ : IsOpen J) (hΓJ : halfBoundary ⊆ J)
    (hagree : EqOn g σ J) (E : Set Plane) (hE : E.Finite) :
    ∃ q : Plane, ‖q‖ = 1 ∧ q ∉ exceptionalParameters E ∧
      Nonempty (ExitData f (g ∘ phi) q) := by
  obtain ⟨t,ht,hqE⟩ := UpperArcExitParameter.exists_avoiding_exceptional E hE
  obtain ⟨hqnorm,hqpos,hphi,_,hcorner⟩ := UpperArcExitParameter.circle_data t ht
  let q := UpperArc.circle t
  have hqΓ : q ∈ halfBoundary := by
    refine ⟨hqnorm.le,hqpos.le,Or.inl ?_⟩
    rw [Complex.normSq_eq_norm_sq,hqnorm,one_pow]
  have hgerm : g =ᶠ[𝓝 q] σ := by
    filter_upwards [hJ.mem_nhds (hΓJ hqΓ)] with z hz
    exact hagree hz
  obtain ⟨V,hV,h0V,hr,hr0,hdr,hcurve,hinterval⟩ :=
    UpperArcExitParameter.exitParameter_data t ht
  let r := UpperArcExitParameter.exitParameter t
  have htcc : t ∈ Icc (-1 : ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  obtain ⟨γ,hγ,hγimm,hγeq,hγ0,_⟩ := LocalBoundaryLift.exists_local_boundary_lift
    data.a t (data.target t htcc) r hV h0V hr hr0 hdr
  have hb : Tendsto (fun u : ℝ => phi (boundaryCurve q u)) (𝓝 0) (𝓝 q) := by
    have hb' : Tendsto (boundaryCurve q) (𝓝 (0 : ℝ)) (𝓝 q) := by
      simpa only [boundaryCurve_zero] using (contDiff_boundaryCurve q).continuous.tendsto 0
    have hφq : phi q = q := hphi
    simpa only [hφq,Function.comp_def] using (continuous_phi.continuousAt.tendsto.comp hb')
  have hnear := hgerm.comp_tendsto hb
  have hboundary : (fun u : ℝ => f (γ u)) =ᶠ[𝓝 0]
      (fun u => (g ∘ phi) (boundaryCurve q u)) := by
    filter_upwards [hγeq,hcurve,hinterval,hnear] with u hgu hcu hru hgs
    have hcc : r u ∈ Icc (-1 : ℝ) 1 := ⟨hru.1.le,hru.2.le⟩
    calc
      f (γ u) = f (data.a.symm (r u : Plane)) := congrArg f hgu
      _ = data.S (r u : Plane) := (data.formula _ (data.target _ hcc)).symm
      _ = σ (UpperArc.circle (r u)) := data.shared _ (data.intervalJ hcc)
      _ = σ (phi (boundaryCurve q u)) := congrArg σ hcu.symm
      _ = (g ∘ phi) (boundaryCurve q u) := hgs.symm
  have hvalue : (g ∘ phi) q = σ (UpperArc.circle t) := by
    change g (phi (UpperArc.circle t)) = _
    rw [hphi]
    exact hgerm.self_of_nhds
  have hunique : ∀ y, f y = (g ∘ phi) q → y = γ 0 := by
    intro y hy
    obtain ⟨hys,hyt⟩ := data.fullFiber t htcc y (hy.trans hvalue)
    rw [hγ0]
    exact (data.a.left_inv hys).symm.trans (congrArg data.a.symm hyt)
  have htrans : ¬ ActualEndpointClearing.tangentPlane f (γ 0) ≤
      LinearMap.range (fderiv ℝ (g ∘ phi) q).toLinearMap := by
    rw [hγ0]
    exact BandExitTangent.band_exit_tangent_noncontainment
      f hf hσ data g hg t ht hgerm hphi hcorner
  have hsmooth : ContDiffOn ℝ ∞ (g ∘ phi) (exceptionalParameters E)ᶜ :=
    (contDiffOn_comp_phi hg.contDiffOn).mono (by intro z hz hc; exact hz (Or.inl hc))
  exact ⟨q,hqnorm,hqE,ActualFamilyEndpointClearing.exists_piecewise_exit_data
    f hf himm (g ∘ phi) (exceptionalParameters E) (finite_exceptionalParameters hE)
      hsmooth q hqE γ hγ hγimm hboundary hunique htrans⟩

end Poincare4D.WhitneyExit
