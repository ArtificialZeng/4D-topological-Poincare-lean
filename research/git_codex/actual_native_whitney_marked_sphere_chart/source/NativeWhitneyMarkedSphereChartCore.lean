import NativeWhitneyMarkedSphereChartLiteral
import NativeWhitneyLowerOverlapCoefficientCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyMarkedSphereChart
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualNativeWhitneySphereChartSign (NativeSphereChart sphereChartOutwardSign nativeSphereChartOutwardSignTarget_holds)
open ActualNativeWhitneyAnchoredEndpointSign (anchoredSphereFrameDet)
open ActualNativeWhitneyLowerOverlapCoefficient (markedSphereComplexInverseDerivative)
open ActualNativeChartMixedCoefficient (complexCoordinateFrame)
open ActualNativeWhitneyOriginalPairCollar (originalPairCornerAlpha)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)

private theorem marked_source (x : CellBoundary 3) :
    (markedSphereComplexChart x).source =
      (DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ x).source := by
  let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ x
  change κ.source ∩ κ ⁻¹' univ = κ.source
  simp

theorem nativeWhitneyMarkedSphereChartSignTarget_holds : nativeWhitneyMarkedSphereChartSignTarget := by
  intro x κ c
  refine ⟨marked_source x,?_⟩
  intro K u w hK hPos
  have hx : x ∈ κ.source := mem_extChartAt_source x
  obtain ⟨hc,hDb⟩ := markedSphereComplexInverseDerivative x x hx
  have hxC : x ∈ c.source := hc
  have hInv : c ∘ c.symm =ᶠ[𝓝 (c x)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hxC)] with z hz
    exact c.right_inv hz
  let A : E2 →L[ℝ] ℂ := mfderiv SphereModel IPlane c x
  let B : ℂ →L[ℝ] E2 := mfderiv IPlane SphereModel c.symm (c x)
  let L : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ x)
  have hB : B = L.comp sphereComplexCoordinates.symm.toContinuousLinearMap := hDb
  have hLK : L = K.toContinuousLinearMap := hK.symm
  rw [hLK] at hB
  have hForward (z : ℂ) : A (B z) = z := by
    have h := mfderiv_comp_apply_of_eq (c x) (c.mdifferentiableAt (by simp) hxC)
      (c.symm.mdifferentiableAt (by simp) (c.map_source hxC)) (c.left_inv hxC) z
    rw [hInv.mfderiv_eq,mfderiv_id] at h
    exact h.symm
  have hRead (v : E2) : A v = sphereComplexCoordinates (K.symm v) := by
    let z := sphereComplexCoordinates (K.symm v)
    have hBz : B z = v := by
      calc
        B z = K (sphereComplexCoordinates.symm z) := DFunLike.congr_fun hB z
        _ = v := by simp [z]
    exact (congrArg A hBz).symm.trans (hForward z)
  have hδ : (complexCoordinateFrame A u w).det = anchoredSphereFrameDet K u w := by
    simp [complexCoordinateFrame, Matrix.det_fin_two, anchoredSphereFrameDet, hRead]
  have hSign : ((SignType.sign (complexCoordinateFrame A u w).det : SignType) : ℤ) =
      sphereChartOutwardSign c x :=
    ((nativeSphereChartOutwardSignTarget_holds c).2.2 x hxC u w hPos).2
  rwa [hδ] at hSign

theorem nativeWhitneyMarkedSphereChartArcSignTarget_holds : nativeWhitneyMarkedSphereChartArcSignTarget := by
  intro X ι _ _ _ _ S g R E i Γ Δ rev G t hAxes hEndpoint ht hs J c
  let p := (E i).val.1
  let κ := DifferentialGeometry.PartialDiffeomorph.extChartAt SphereModel ∞ p
  have hSeg (z : ℝ) (hz : z ∈ J) : z ∈ Icc (0 : ℝ) 1 ∧ seamTime rev z ∈ ball (0 : ℝ) G.radius := by
    cases rev with
    | false =>
      have hz' : z ∈ Icc (0 : ℝ) t := by simpa [J,seamTime,uIcc_of_le ht.1] using hz
      have hT : t < G.radius := by simpa [seamTime,Real.dist_eq,abs_of_nonneg ht.1] using hs
      refine ⟨⟨hz'.1,hz'.2.trans ht.2⟩,?_⟩
      simpa [seamTime,Real.dist_eq,abs_of_nonneg hz'.1] using hz'.2.trans_lt hT
    | true =>
      have hz' : z ∈ Icc t (1 : ℝ) := by simpa [J,seamTime,uIcc_of_ge ht.2] using hz
      have hzS : 0 ≤ 1 - z := sub_nonneg.mpr hz'.2
      have htS : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hT : 1 - t < G.radius := by simpa [seamTime,Real.dist_eq,abs_of_nonneg htS] using hs
      refine ⟨⟨ht.1.trans hz'.1,hz'.2⟩,?_⟩
      simpa [seamTime,Real.dist_eq,abs_of_nonneg hzS] using (sub_le_sub_left hz'.1 1).trans_lt hT
  let v (z : ℝ) := κ p + originalPairCornerAlpha S Γ rev G.chart (seamTime rev z)
  have hAxis (z : ℝ) (hz : z ∈ J) : v z ∈ κ.target ∧ Γ z = κ.symm (v z) ∧ Γ z ∈ κ.source := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hTarget,hRead,hSource,_⟩ := hAxes z (hSeg z hz).1 (hSeg z hz).2
    have hTime : seamTime rev (seamTime rev z) = z := by cases rev <;> simp [seamTime]
    dsimp only [v,originalPairCornerAlpha]
    rw [hTime]
    exact ⟨hTarget,hRead,hSource⟩
  have hΓSource : MapsTo Γ J c.source := by
    intro z hz
    have hSource : c.source = κ.source := marked_source p
    exact hSource ▸ (hAxis z hz).2.2
  have hTime : Continuous (seamTime rev) := by
    cases rev
    · change Continuous (id : ℝ → ℝ)
      exact continuous_id
    · change Continuous (fun z : ℝ => 1 - z)
      exact continuous_const.sub continuous_id
  have hv : ContinuousOn v J := continuousOn_const.add
    (G.alpha_smooth.continuousOn.comp hTime.continuousOn (fun z hz => (hSeg z hz).2))
  have hΓ : ContinuousOn Γ J := by
    apply (κ.symm.contMDiffOn.continuousOn.comp hv (fun z hz => (hAxis z hz).1)).congr
    intro z hz
    exact (hAxis z hz).2.1
  refine ⟨hΓSource,hΓ,?_⟩
  let F : J → c.source := fun z => ⟨Γ z.val,hΓSource z.property⟩
  have hF : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp hΓ).subtype_mk (fun z => hΓSource z.property)
  have hSign := (nativeSphereChartOutwardSignTarget_holds c).2.1.comp_continuous hF
  have : PreconnectedSpace J := Subtype.preconnectedSpace isPreconnected_uIcc
  intro z hz
  have h := hSign.apply_eq_of_preconnectedSpace ⟨z,hz⟩ ⟨seamTime rev 0,left_mem_uIcc⟩
  change sphereChartOutwardSign c (Γ z) = sphereChartOutwardSign c (Γ (seamTime rev 0)) at h
  rwa [hEndpoint] at h

#print axioms nativeWhitneyMarkedSphereChartSignTarget_holds
#print axioms nativeWhitneyMarkedSphereChartArcSignTarget_holds
end Poincare4D.ActualNativeWhitneyMarkedSphereChart
