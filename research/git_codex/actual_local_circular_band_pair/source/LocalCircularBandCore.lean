import LocalCircularGermTransport
import LocalCircularSheetReads

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualLocalCircularBandPair
open CleanArcRealization WhitneyBoundaryRealization

/-- Both endpoint germs are obtained from the same actual circular patches.
Global smooth extensions are only auxiliary: every requested original sheet
formula is retained on a proved open neighborhood of the whole closed arc.
The explicitly supplied clean columns and geometric signs are not discharged
by this local analytic construction. -/
theorem localCircularBandPairTarget_holds : localCircularBandPairTarget := by
  intro δ χ σ Uδ Uχ Uσ hUδ hUχ hUσ hδarc hχarc hσarc hδ hχ hσ hm hs hpm hpp
  obtain ⟨G⟩ := exists_extendedCircularData δ χ σ Uδ Uχ Uσ
    hUδ hUχ hUσ hδarc hχarc hσarc hδ hχ hσ
  have hcm (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      boundaryColumns G.delta G.chi t = boundaryColumns δ χ t := by
    simp only [boundaryColumns,G.delta_fderiv t ht,G.chi_fderiv t ht]
  have hcs (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      boundaryColumns (G.delta ∘ UpperArc.radial) G.sigma t =
        boundaryColumns (δ ∘ UpperArc.radial) σ t := by
    simp only [boundaryColumns,G.delta_radial_fderiv t ht,G.sigma_fderiv t ht]
  have hvol (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      volumeCovector (boundaryColumns G.delta G.chi t)
        (fderiv ℝ G.sigma (t : Plane) Complex.I) =
      volumeCovector (boundaryColumns δ χ t) (fderiv ℝ σ (t : Plane) Complex.I) := by
    rw [hcm t ht,G.sigma_fderiv t ht]
  have hpm' : 0 < volumeCovector (boundaryColumns G.delta G.chi (-1))
      (fderiv ℝ G.sigma (-1 : Plane) Complex.I) := by
    rw [show (-1 : Plane) = ((-1 : ℝ) : Plane) by simp]
    rw [hvol (-1) (by norm_num)]
    simpa only [Complex.ofReal_neg,Complex.ofReal_one] using hpm
  have hpp' : 0 < volumeCovector (boundaryColumns G.delta G.chi 1)
      (fderiv ℝ G.sigma (1 : Plane) Complex.I) := by
    rw [show (1 : Plane) = ((1 : ℝ) : Plane) by simp]
    rw [hvol 1 (by norm_num)]
    exact hpp
  obtain ⟨E,hE,hEs,Fm,hFm,hmzero,hmsheet,hmm,hmp,hmlocal⟩ :=
    exists_circular_moving_band G.delta_smooth G.chi_smooth G.sigma_smooth
      (fun t ht => (hcm t ht).symm ▸ hm t ht) hpm' hpp'
  obtain ⟨Fs,hFs,hszero,hssheet,hsm,hsp,hslocal⟩ :=
    exists_circular_stationary_band G.delta_smooth G.chi_smooth G.sigma_smooth E hE hEs
      (fun t ht => (hcs t ht).symm ▸ hs t ht) hpm' hpp'
  refine ⟨E,hE,hEs,Fm,Fs,hFm,hFs,
    movingReadDomain G.vDelta G.vChi,stationaryReadDomain G.vDelta G.vSigma,
    isOpen_movingReadDomain G.vDelta_open G.vChi_open,
    isOpen_stationaryReadDomain G.vDelta_open G.vSigma_open,
    movingZero_subset_movingReadDomain G.vDelta_axis G.vChi_axis,
    movingZero_subset_stationaryReadDomain G.vDelta_circle G.vSigma_axis,
    ?_,?_,?_,?_,?_,?_,hmlocal,hslocal⟩
  · intro z hz
    exact (hmzero z).trans (G.delta_eqOn hz.1)
  · intro z hz
    exact (hszero z).trans (G.delta_eqOn hz.1)
  · intro p hp hz
    exact (hmsheet p hz).trans (movingBoundaryMap_eq_on_sheet
      G.delta_eqOn G.chi_eqOn hp hz)
  · intro p hp hz
    exact (hssheet p hz).trans (stationaryBoundaryMap_eq_on_sheet
      G.delta_eqOn G.sigma_eqOn hp hz)
  · exact physical_band_corner_germ E hE G.delta G.chi G.sigma Fm Fs
      (Or.inl rfl) (hEs (-1) (by norm_num)) hmm hsm
  · exact physical_band_corner_germ E hE G.delta G.chi G.sigma Fm Fs
      (Or.inr rfl) (hEs 1 (by norm_num)) hmp hsp

end Poincare4D.ActualLocalCircularBandPair

#print axioms Poincare4D.ActualLocalCircularBandPair.localCircularBandPairTarget_holds
