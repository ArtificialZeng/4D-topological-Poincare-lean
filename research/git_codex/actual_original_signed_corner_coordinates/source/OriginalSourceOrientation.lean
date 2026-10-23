import OriginalSignedCoordinatesTarget
import StationarySphereArcChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalSignedCornerCoordinates
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualNativeStartData ActualOriginalStationarySourceChart
open CanonicalSphereArcNormal ManifoldRelativeImmersion

/-- The actual transition from the canonical sphere variation to the fixed
original source chart. No orientation of that chart is chosen here. -/
def sourceTransition (γ : ℝ → CellBoundary 3)
    (c : PartialDiffeomorph 𝓘(ℝ,E2) IPlane (CellBoundary 3) ℂ ∞) : (ℝ×ℝ) → ℂ :=
  c ∘ sphereVariation γ

/-- Actual transverse coefficient of the fixed source chart. -/
def sourceOrientationScalar (γ : ℝ → CellBoundary 3)
    (c : PartialDiffeomorph 𝓘(ℝ,E2) IPlane (CellBoundary 3) ℂ ∞) (t : ℝ) : ℝ :=
  (fderiv ℝ (sourceTransition γ c) (t,0) ((0,1):ℝ×ℝ)).im

/-- Smoothness is asserted on the genuine inverse image of the fixed chart
source, rather than for a fictitious globally smooth source representative. -/
theorem sourceTransition_contDiffOn (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (c : PartialDiffeomorph 𝓘(ℝ,E2) IPlane (CellBoundary 3) ℂ ∞) :
    ContDiffOn ℝ ∞ (sourceTransition γ c) (sphereVariation γ ⁻¹' c.source) := by
  exact (c.contMDiffOn.comp (sphereVariation_smooth γ hγ).contMDiffOn
    (fun _ h => h)).contDiffOn

/-- The two-dimensional derivative is genuinely injective at each original
regular arc point in the SAME chart. -/
theorem sourceTransition_rank (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (c : PartialDiffeomorph 𝓘(ℝ,E2) IPlane (CellBoundary 3) ℂ ∞)
    (t : ℝ) (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t))
    (ht : γ t ∈ c.source) : Injective (fderiv ℝ (sourceTransition γ c) (t,0)) := by
  have hc : sphereVariation γ (t,0) ∈ c.source := by
    simpa only [sphereVariation_zero] using ht
  have hcD := c.isLocalDiffeomorphAt 𝓘(ℝ,E2) IPlane ∞ hc
  have hv : MDifferentiableAt 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E2) (sphereVariation γ) (t,0) :=
    (sphereVariation_smooth γ hγ).mdifferentiableAt (by simp)
  have hh := mfderiv_comp (t,0) (hcD.mdifferentiableAt (by simp)) hv
  have hm : Injective (mfderiv 𝓘(ℝ,ℝ×ℝ) IPlane (c ∘ sphereVariation γ) (t,0)) := by
    rw [hh]
    exact (hcD.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (sphereVariation_rank γ hγ t hr)
  rw [mfderiv_eq_fderiv] at hm
  intro u v huv
  have he := hm (a₁ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (t,0)).symm u)
    (a₂ := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (t,0)).symm v) (by
      simpa [sourceTransition] using congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        ((c ∘ sphereVariation γ) (t,0))).symm huv)
  simpa using congrArg (NormedSpace.fromTangentSpace (𝕜 := ℝ) (t,0)) he

/-- Closed-interval equality suffices at BOTH endpoints: uniqueness of the
real derivative is used, not a false open-axis equality. -/
theorem sourceTransition_first_column (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (c : PartialDiffeomorph 𝓘(ℝ,E2) IPlane (CellBoundary 3) ℂ ∞)
    (hsource : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ c.source)
    (hclock : ∀ t ∈ Icc (0:ℝ) 1, c (γ t) = ((2*t-1:ℝ):ℂ))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    fderiv ℝ (sourceTransition γ c) (t,0) ((1,0):ℝ×ℝ) = (2:ℂ) := by
  let F := sourceTransition γ c
  let i : ℝ → ℝ×ℝ := fun u => (u,0)
  let clock : ℝ → ℂ := fun u => ((2*u-1:ℝ):ℂ)
  have hU : IsOpen (sphereVariation γ ⁻¹' c.source) :=
    c.open_source.preimage (sphereVariation_smooth γ hγ).continuous
  have htU : (t,0) ∈ sphereVariation γ ⁻¹' c.source := by
    simpa only [mem_preimage,sphereVariation_zero] using hsource t ht
  have hF : DifferentiableAt ℝ F (t,0) :=
    ((sourceTransition_contDiffOn γ hγ c).contDiffAt (hU.mem_nhds htU)).differentiableAt (by simp)
  have hi : HasFDerivAt i ((ContinuousLinearMap.id ℝ ℝ).prod (0:ℝ→L[ℝ]ℝ)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const (0:ℝ) t)
  have hFi : DifferentiableAt ℝ (F ∘ i) t := hF.comp t hi.differentiableAt
  have hclockD : HasDerivAt clock (2:ℂ) t := by
    change HasDerivAt (Complex.ofRealCLM ∘ fun u : ℝ => 2*u-1) (2:ℂ) t
    simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).const_mul 2).sub_const 1)
  have he : EqOn (F ∘ i) clock (Icc (0:ℝ) 1) := by
    intro u hu
    exact (congrArg c (sphereVariation_zero γ u)).trans (hclock u hu)
  have hd : fderiv ℝ (F ∘ i) t = fderiv ℝ clock t := by
    rw [← fderivWithin_eq_fderiv (uniqueDiffOn_Icc_zero_one t ht) hFi,
      ← fderivWithin_eq_fderiv (uniqueDiffOn_Icc_zero_one t ht) hclockD.differentiableAt]
    exact fderivWithin_congr' he ht
  have heval := DFunLike.congr_fun hd (1:ℝ)
  rw [fderiv_comp t hF hi.differentiableAt, hi.fderiv] at heval
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply,zero_apply] using
    heval.trans (by simpa only [fderiv_apply_one_eq_deriv] using hclockD.deriv)

/-- The actual imaginary source coefficient cannot vanish, including at the
closed endpoints, since the full source transition is locally invertible. -/
theorem sourceOrientationScalar_ne_zero (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (c : PartialDiffeomorph 𝓘(ℝ,E2) IPlane (CellBoundary 3) ℂ ∞)
    (hsource : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ c.source)
    (hclock : ∀ t ∈ Icc (0:ℝ) 1, c (γ t) = ((2*t-1:ℝ):ℂ))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hr : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) :
    sourceOrientationScalar γ c t ≠ 0 := by
  let L := fderiv ℝ (sourceTransition γ c) (t,0)
  have h1 : L (1,0) = (2:ℂ) := sourceTransition_first_column γ hγ c hsource hclock t ht
  have hinj : Injective L := sourceTransition_rank γ hγ c t hr (hsource t ht)
  intro hz
  have him : (L (0,1)).im = 0 := hz
  have he : L ((0,1):ℝ×ℝ) = L (((L (0,1)).re/2) • ((1,0):ℝ×ℝ)) := by
    rw [map_smul,h1]
    apply Complex.ext
    · simp only [Complex.smul_re,Complex.re_ofNat]
      ring
    · simpa using him
  have hh : (1:ℝ) = 0 := by simpa using congrArg Prod.snd (hinj he)
  exact one_ne_zero hh

/-- Continuity of the actual transverse coefficient on the entire closed arc. -/
theorem sourceOrientationScalar_continuous (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (c : PartialDiffeomorph 𝓘(ℝ,E2) IPlane (CellBoundary 3) ℂ ∞)
    (hsource : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ c.source) :
    Continuous (fun t : Icc (0:ℝ) 1 => sourceOrientationScalar γ c t) := by
  have hU : IsOpen (sphereVariation γ ⁻¹' c.source) :=
    c.open_source.preimage (sphereVariation_smooth γ hγ).continuous
  have hD := (sourceTransition_contDiffOn γ hγ c).continuousOn_fderiv_of_isOpen hU
    (show (1:ℕ∞ω) ≤ ∞ by simp)
  have haxis : Continuous (fun t : Icc (0:ℝ) 1 => ((t:ℝ), (0:ℝ))) :=
    continuous_subtype_val.prodMk continuous_const
  have hmap : ∀ t : Icc (0:ℝ) 1,
      ((t:ℝ), (0:ℝ)) ∈ sphereVariation γ ⁻¹' c.source := by
    intro t
    simpa only [mem_preimage, sphereVariation_zero] using hsource t t.property
  exact Complex.continuous_im.comp ((hD.comp_continuous haxis hmap).clm_apply continuous_const)

/-- A nonzero actual scalar family on a connected parameter domain has positive
pairwise products. This does not choose either sign for the scalar. -/
theorem continuous_nonzero_product_pos {Y : Type*} [TopologicalSpace Y]
    [PreconnectedSpace Y] (f : Y → ℝ) (hf : Continuous f)
    (hne : ∀ y, f y ≠ 0) (a b : Y) : 0 < f a * f b := by
  rcases lt_or_gt_of_ne (hne a) with ha | ha
  · rcases lt_or_gt_of_ne (hne b) with hb | hb
    · exact mul_pos_of_neg_of_neg ha hb
    · obtain ⟨x, hx⟩ := intermediate_value_univ a b hf ⟨ha.le, hb.le⟩
      exact False.elim (hne x hx)
  · rcases lt_or_gt_of_ne (hne b) with hb | hb
    · obtain ⟨x, hx⟩ := intermediate_value_univ b a hf ⟨hb.le, ha.le⟩
      exact False.elim (hne x hx)
    · exact mul_pos ha hb

/-- The SAME source chart contributes a positive product at the two endpoints;
its orientation is arbitrary and was not normalized to +1. -/
theorem sourceOrientationScalar_endpoint_product_pos (γ : ℝ → CellBoundary 3)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (c : PartialDiffeomorph 𝓘(ℝ,E2) IPlane (CellBoundary 3) ℂ ∞)
    (hsource : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ c.source)
    (hclock : ∀ t ∈ Icc (0:ℝ) 1, c (γ t) = ((2*t-1:ℝ):ℂ))
    (hr : ∀ t ∈ Icc (0:ℝ) 1, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t)) :
    0 < sourceOrientationScalar γ c 0 * sourceOrientationScalar γ c 1 := by
  exact continuous_nonzero_product_pos
    (fun t : Icc (0:ℝ) 1 => sourceOrientationScalar γ c t)
    (sourceOrientationScalar_continuous γ hγ c hsource)
    (fun t => sourceOrientationScalar_ne_zero γ hγ c hsource hclock t t.property
      (hr t t.property)) ⟨0, by simp⟩ ⟨1, by simp⟩

end Poincare4D.ActualOriginalSignedCornerCoordinates
