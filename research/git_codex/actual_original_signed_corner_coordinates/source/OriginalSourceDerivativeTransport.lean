import OriginalComplexSourceOrientation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalSignedCornerCoordinates
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualNativeStartData ActualOriginalStationarySourceChart CanonicalSphereArcNormal
open ManifoldRelativeImmersion

/-- The actual longitudinal derivative of the canonical sphere variation. -/
theorem sphereVariation_first_column (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0) (1,0) =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t 1 := by
  let i : ℝ → ℝ×ℝ := fun s => (s,0)
  have hi : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ×ℝ) ∞ i :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  have hdi : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ×ℝ) i t 1 = (1,0) := by
    rw [mfderiv_eq_fderiv]
    have hd : HasFDerivAt i ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0:ℝ) t)
    rw [hd.fderiv]
    rfl
  have hc := DFunLike.congr_fun (mfderiv_comp t
    ((sphereVariation_smooth γ hγ).mdifferentiableAt (by simp))
    (hi.mdifferentiableAt (by simp))) 1
  have he : sphereVariation γ ∘ i = γ := funext (sphereVariation_zero γ)
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) (sphereVariation γ ∘ i) t 1 =
    mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0)
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ×ℝ) i t 1) at hc
  rw [he,hdi] at hc
  exact hc.symm

/-- The transverse derivative is precisely the existing canonical sphere
normal, retaining the actual basepoint equality. -/
theorem sphereVariation_second_column (γ : ℝ → CellBoundary 3) (t : ℝ) :
    mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0) (0,1) =
      canonicalNativeNormal γ t := by
  have hcast {x y : CellBoundary 3} (h : x=y)
      (v : TangentSpace 𝓘(ℝ,E2) x) : (show TangentSpace 𝓘(ℝ,E2) y from h ▸ v) = v := by
    cases h
    rfl
  exact (hcast (sphereVariation_zero γ t)
    (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0) (0,1))).symm

/-- Source-chart cancellation is only asserted on the genuine open source
of c. It yields an actual germ, rather than a globally valid inverse law. -/
theorem sourceTransition_inverse_germ (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (c : PartialDiffeomorph 𝓘(ℝ,E2) IPlane (CellBoundary 3) ℂ ∞)
    (t : ℝ) (ht : γ t ∈ c.source) :
    (c.symm ∘ sourceTransition γ c) =ᶠ[𝓝 (t,0)] sphereVariation γ := by
  have hs : ∀ᶠ p in 𝓝 (t,0), sphereVariation γ p ∈ c.source :=
    ((sphereVariation_smooth γ hγ).continuous.continuousAt).eventually
      (c.open_source.mem_nhds (by simpa only [sphereVariation_zero] using ht))
  filter_upwards [hs] with p hp
  exact c.left_inv hp

/-- Actual derivative transport through the SAME source chart. No chosen
normal column, positive orientation or successful endpoint equation enters. -/
theorem original_source_derivative_transport
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (f : CellBoundary 3 → X)
    (hf : ContMDiff 𝓘(ℝ,E2) JFour ∞ f)
    (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (c : PartialDiffeomorph 𝓘(ℝ,E2) IPlane (CellBoundary 3) ℂ ∞)
    (t : ℝ) (ht : γ t ∈ c.source) (v : ℝ×ℝ) :
    mfderiv IPlane JFour (f ∘ c.symm) (c (γ t))
      (fderiv ℝ (sourceTransition γ c) (t,0) v) =
    mfderiv 𝓘(ℝ,E2) JFour f (γ t)
      (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0) v) := by
  have hsrc : sphereVariation γ (t,0) ∈ c.source := by
    simpa only [sphereVariation_zero] using ht
  have hT : ContMDiffAt 𝓘(ℝ,ℝ×ℝ) IPlane ∞ (sourceTransition γ c) (t,0) :=
    (c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hsrc)).comp (t,0)
      (sphereVariation_smooth γ hγ).contMDiffAt
  have hS : ContMDiffAt IPlane JFour ∞ (f ∘ c.symm) (c (γ t)) :=
    hf.contMDiffAt.comp _ (c.symm.contMDiffOn.contMDiffAt
      (c.open_target.mem_nhds (c.map_source ht)))
  have hTzero : sourceTransition γ c (t,0) = c (γ t) := by
    simp only [sourceTransition,comp_apply,sphereVariation_zero]
  have hS' := hS
  rw [←hTzero] at hS'
  have hcL := mfderiv_comp (t,0) (hS'.mdifferentiableAt (by simp))
    (hT.mdifferentiableAt (by simp))
  have hcR := mfderiv_comp (t,0) (hf.mdifferentiableAt (by simp))
    ((sphereVariation_smooth γ hγ).mdifferentiableAt (by simp))
  have he := (sourceTransition_inverse_germ γ hγ c t ht).fun_comp f
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,ℝ×ℝ)) (I' := JFour)
  change mfderiv 𝓘(ℝ,ℝ×ℝ) JFour ((f ∘ c.symm) ∘ sourceTransition γ c) (t,0) =
    mfderiv 𝓘(ℝ,ℝ×ℝ) JFour (f ∘ sphereVariation γ) (t,0) at hd
  rw [hcL,hcR,hTzero,sphereVariation_zero] at hd
  have h := DFunLike.congr_fun hd v
  rw [mfderiv_eq_fderiv] at h
  exact h

end Poincare4D.ActualOriginalSignedCornerCoordinates
