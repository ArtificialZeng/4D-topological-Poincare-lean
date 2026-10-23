import LocalCircularExtensions

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualLocalCircularBandPair
open CleanArcRealization WhitneyBoundaryRealization

/-- Global smooth extensions with actual open equality neighborhoods of both
closed boundary arcs. The original functions remain the specified germs. -/
structure ExtendedCircularData (δ χ σ : Plane → FourSpace) where
  delta : Plane → FourSpace
  chi : Plane → FourSpace
  sigma : Plane → FourSpace
  vDelta : Set Plane
  vChi : Set Plane
  vSigma : Set Plane
  delta_smooth : ContDiff ℝ ∞ delta
  chi_smooth : ContDiff ℝ ∞ chi
  sigma_smooth : ContDiff ℝ ∞ sigma
  vDelta_open : IsOpen vDelta
  vChi_open : IsOpen vChi
  vSigma_open : IsOpen vSigma
  vDelta_axis : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ vDelta
  vDelta_circle : ∀ t ∈ Icc (-1 : ℝ) 1, UpperArc.circle t ∈ vDelta
  vChi_axis : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ vChi
  vSigma_axis : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ vSigma
  delta_eqOn : EqOn delta δ vDelta
  chi_eqOn : EqOn chi χ vChi
  sigma_eqOn : EqOn sigma σ vSigma
  delta_fderiv : ∀ t ∈ Icc (-1 : ℝ) 1, fderiv ℝ delta (t : Plane) = fderiv ℝ δ (t : Plane)
  chi_fderiv : ∀ t ∈ Icc (-1 : ℝ) 1, fderiv ℝ chi (t : Plane) = fderiv ℝ χ (t : Plane)
  sigma_fderiv : ∀ t ∈ Icc (-1 : ℝ) 1, fderiv ℝ sigma (t : Plane) = fderiv ℝ σ (t : Plane)
  delta_radial_fderiv : ∀ t ∈ Icc (-1 : ℝ) 1,
    fderiv ℝ (delta ∘ UpperArc.radial) (t : Plane) =
      fderiv ℝ (δ ∘ UpperArc.radial) (t : Plane)

/-- Exactly the local-domain assumptions of the circular-band target give
one set of globally smooth extensions preserving all required original germs.
No clean-column, sign, or global smoothness assumption is required. -/
theorem exists_extendedCircularData
    (δ χ σ : Plane → FourSpace) (Uδ Uχ Uσ : Set Plane)
    (hUδ : IsOpen Uδ) (hUχ : IsOpen Uχ) (hUσ : IsOpen Uσ)
    (hδarc : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ Uδ ∧ UpperArc.circle t ∈ Uδ)
    (hχarc : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ Uχ)
    (hσarc : ∀ t ∈ Icc (-1 : ℝ) 1, (t : Plane) ∈ Uσ)
    (hδ : ContDiffOn ℝ ∞ δ Uδ) (hχ : ContDiffOn ℝ ∞ χ Uχ)
    (hσ : ContDiffOn ℝ ∞ σ Uσ) :
    Nonempty (ExtendedCircularData δ χ σ) := by
  let R : Set Plane := Complex.ofReal '' Icc (-1 : ℝ) 1
  let C : Set Plane := UpperArc.circle '' Icc (-1 : ℝ) 1
  have hR : IsCompact R := isCompact_Icc.image Complex.continuous_ofReal
  have hC : IsCompact C := isCompact_Icc.image UpperArc.contDiff_circle.continuous
  have hRδ : R ∪ C ⊆ Uδ := by
    rintro z (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
    · exact (hδarc t ht).1
    · exact (hδarc t ht).2
  have hRχ : R ⊆ Uχ := by
    rintro z ⟨t,ht,rfl⟩
    exact hχarc t ht
  have hRσ : R ⊆ Uσ := by
    rintro z ⟨t,ht,rfl⟩
    exact hσarc t ht
  obtain ⟨d,hd,Vd,hVd,hRd,_,heqd⟩ :=
    exists_smooth_extension_near_compact δ (R ∪ C) Uδ (hR.union hC) hUδ hRδ hδ
  obtain ⟨c,hc,Vc,hVc,hRc,_,heqc⟩ :=
    exists_smooth_extension_near_compact χ R Uχ hR hUχ hRχ hχ
  obtain ⟨s,hs,Vs,hVs,hRs,_,heqs⟩ :=
    exists_smooth_extension_near_compact σ R Uσ hR hUσ hRσ hσ
  have hda (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : (t : Plane) ∈ Vd :=
    hRd (Or.inl ⟨t,ht,rfl⟩)
  have hdc (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : UpperArc.circle t ∈ Vd :=
    hRd (Or.inr ⟨t,ht,rfl⟩)
  have hca (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : (t : Plane) ∈ Vc := hRc ⟨t,ht,rfl⟩
  have hsa (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : (t : Plane) ∈ Vs := hRs ⟨t,ht,rfl⟩
  have hgd (z : Plane) (hz : z ∈ Vd) : d =ᶠ[𝓝 z] δ := by
    filter_upwards [hVd.mem_nhds hz] with y hy
    exact heqd hy
  have hgc (z : Plane) (hz : z ∈ Vc) : c =ᶠ[𝓝 z] χ := by
    filter_upwards [hVc.mem_nhds hz] with y hy
    exact heqc hy
  have hgs (z : Plane) (hz : z ∈ Vs) : s =ᶠ[𝓝 z] σ := by
    filter_upwards [hVs.mem_nhds hz] with y hy
    exact heqs hy
  refine ⟨⟨d,c,s,Vd,Vc,Vs,hd,hc,hs,hVd,hVc,hVs,hda,hdc,hca,hsa,heqd,heqc,heqs,
    ?_,?_,?_,?_⟩⟩
  · intro t ht
    exact (hgd _ (hda t ht)).fderiv_eq
  · intro t ht
    exact (hgc _ (hca t ht)).fderiv_eq
  · intro t ht
    exact (hgs _ (hsa t ht)).fderiv_eq
  · intro t ht
    have hz : UpperArc.radial (t : Plane) ∈ Vd := by
      simpa only [UpperArc.radial_real] using hdc t ht
    have he : (d ∘ UpperArc.radial) =ᶠ[𝓝 (t : Plane)] δ ∘ UpperArc.radial :=
      (hgd _ hz).comp_tendsto UpperArc.contDiff_radial.continuous.continuousAt
    exact he.fderiv_eq

end Poincare4D.ActualLocalCircularBandPair

#print axioms Poincare4D.ActualLocalCircularBandPair.exists_extendedCircularData
