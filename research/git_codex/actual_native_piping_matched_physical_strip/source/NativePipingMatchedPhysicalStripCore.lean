import NativePipingMatchedPhysicalStripTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualNativePipingMatchedPhysicalStrip
open ManifoldRelativeImmersion (JFour)
open CleanArcRealization (axis)
open CoreReembedding.ActualArcCassonTransport
  (startAxis exitAxis continuous_startAxis continuous_exitAxis)
open ManifoldArcRealization (exists_matched_arc_germs_in_chart manifoldAmbientWindow)

theorem nativePipingMatchedPhysicalStripTarget_holds : nativePipingMatchedPhysicalStripTarget := by
  intro X _ _ _ _ A βs f₀ f₁ Uβ U₀ U₁ hUβ hU₀ hU₁ hβ hf₀ hf₁ hTβ hU₀0 hU₁0 hA
    hβreg hstart hf₀reg htrans hexit hshared
  obtain ⟨L,D₀,δ₀,hδ₀,hPlane,hBox₀,hStart,hExit⟩ :=
    exists_matched_arc_germs_in_chart A hUβ hU₀ hU₁ hβ hf₀ hf₁ hTβ hU₀0 hU₁0
      (fun t ht => (hA t ht).2) (fun t ht => (hA t ht).1) hβreg hstart hf₀reg htrans hexit hshared
  let D := manifoldAmbientWindow D₀ A.target A.open_target
  have hPlaneD : (fun z : ℂ => D (z,0)) =ᶠ[𝓝ˢ (Complex.ofReal '' Icc (0 : ℝ) 1)] βs :=
    hPlane
  have hRead (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : D (axis t) = βs (t : ℂ) :=
    (hPlaneD.filter_mono (nhds_le_nhdsSet
      (show (t : ℂ) ∈ Complex.ofReal '' Icc (0 : ℝ) 1 from ⟨t,ht,rfl⟩))).self_of_nhds
  have hAxisD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : axis t ∈ D.source := by
    change axis t ∈ D₀.source ∩ D₀ ⁻¹' A.target
    refine ⟨?_,?_⟩
    · have hComplex : (⟨t,0⟩ : ℂ) = (t : ℂ) := by
        apply Complex.ext <;> simp
      simpa only [axis,hComplex] using hBox₀ t ht 0 0 (by simpa using hδ₀.le)
    · change D (axis t) ∈ A.target
      rw [hRead t ht, ← (hA t ht).2]
      exact A.map_source (hA t ht).1
  let C : Set (ℂ × ℂ) := axis '' Icc (0 : ℝ) 1
  have hC : IsCompact C :=
    isCompact_Icc.image (Complex.continuous_ofReal.prodMk continuous_const)
  have hCD : C ⊆ D.source := by
    rintro _ ⟨t,ht,rfl⟩
    exact hAxisD t ht
  obtain ⟨δ,hδ,hClosed⟩ := hC.exists_cthickening_subset_open D.open_source hCD
  refine ⟨L,D,δ,hδ,inter_subset_right,hPlaneD,?_,hClosed,?_,?_,?_⟩
  · intro t ht
    refine ⟨hAxisD t ht,hRead t ht,?_,?_⟩
    · rw [← hRead t ht]
      exact D.map_source (hAxisD t ht)
    · rw [← hRead t ht]
      exact D.left_inv (hAxisD t ht)
  · intro t ht u w huw
    apply hClosed
    apply mem_cthickening_of_dist_le ((⟨t,u⟩ : ℂ),w) (axis t) δ C ⟨t,ht,rfl⟩
    have hImag : (⟨t,u⟩ : ℂ) - (t : ℂ) = (u : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simpa [axis,dist_eq_norm,Prod.norm_def,hImag,norm_mul,Complex.norm_real,Complex.norm_I,
      Real.norm_eq_abs] using huw
  · have hCenter : startAxis 0 ∈ D.source := by
      simpa [startAxis,axis] using hAxisD 0 (by norm_num)
    filter_upwards [
      continuous_startAxis.continuousAt.preimage_mem_nhds (D.open_source.mem_nhds hCenter),
      hStart] with w hw he
    exact ⟨hw,he⟩
  · have hCenter : exitAxis 0 ∈ D.source := by
      simpa [exitAxis,axis] using hAxisD 1 (by norm_num)
    filter_upwards [
      continuous_exitAxis.continuousAt.preimage_mem_nhds (D.open_source.mem_nhds hCenter),
      hExit] with z hz he
    exact ⟨hz,he⟩

end Poincare4D.ActualNativePipingMatchedPhysicalStrip

#print axioms Poincare4D.ActualNativePipingMatchedPhysicalStrip.nativePipingMatchedPhysicalStripTarget_holds
