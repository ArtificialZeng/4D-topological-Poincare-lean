import NativeWhitneyMiddleLiftContinuityLiteral
import NativeWhitneyLensSeamCoordinatesCore
import NormalQuotientTopology
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
open Set Function Bundle Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyMiddleLiftContinuity
open WholeWhitneyCollar (upper lens lensUpper)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNormalQuotientBundle (NormalTotal NativePullback nativeQuotient_continuous)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)

theorem nativeWhitneyMiddleUpperLiftContinuityTarget_holds :
    nativeWhitneyMiddleUpperLiftContinuityTarget := by
  intro X _ _ _ _ β g R H₀ H₁ Q Δ ν Φ W U ρ l u η δ hη hl hu hUnit hChart hJet hClean J F T v
  obtain ⟨hρ,_,hΦSource,_,_,hΔ,_,_,hData⟩ := hChart
  have hJOpen : IsOpen J := isOpen_Ioo
  have hMiddle : J ⊆ Ioo l u := by
    intro t ht
    change originalJetLower η < t ∧ t < originalJetUpper η at ht
    obtain ⟨ha,hb⟩ := ht
    unfold originalJetLower at ha
    unfold originalJetUpper at hb
    exact ⟨by linarith,by linarith⟩
  have hReads (t : ℝ) (ht : t ∈ J) :
      let B := (mfderiv IPlane JFour β (F (t,0))).range
      let L := (mfderiv IPlane JFour g (Δ t)).range
      β (F (t,0)) = Q (t,0) ∧ β (F (t,0)) = Φ (Δ t,0) ∧
      B.mkQ (v t) ∉ L.map B.mkQ := by
    obtain ⟨_,hQ,hg,_,_,_,_,_,_,_,_,_,_,_,hNot⟩ := hClean t ht
    exact ⟨hQ,hg.trans (hData t (hMiddle ht)).2.1.symm,hNot⟩
  let yAxis : ℝ → ℂ × ℂ := fun t => (Δ t,0)
  have hSrc (t : ℝ) (ht : t ∈ J) : yAxis t ∈ Φ.source := by
    rw [hΦSource]
    exact ⟨(hData t (hMiddle ht)).1,mem_ball_self hρ⟩
  let inp : ℝ → TangentBundle TubeModel (ℂ × ℂ) := fun t => ⟨yAxis t,(0,Complex.I * ν t)⟩
  have hInput : ContinuousOn inp J := by
    have hFirst : ContinuousOn (fun t : ℝ => (⟨Δ t,0⟩ : TangentBundle IPlane ℂ)) J :=
      (tangentBundleModelSpaceHomeomorph IPlane).symm.continuous.comp_continuousOn
        ((hΔ.continuousOn.mono hMiddle).prodMk continuousOn_const)
    have hSecond : ContinuousOn (fun t : ℝ => (⟨0,Complex.I * ν t⟩ : TangentBundle IPlane ℂ)) J :=
      (tangentBundleModelSpaceHomeomorph IPlane).symm.continuous.comp_continuousOn
        (continuousOn_const.prodMk (continuousOn_const.mul hJet.normal_smooth.continuous.continuousOn))
    have hProd : Continuous (fun q : TangentBundle IPlane ℂ × TangentBundle IPlane ℂ =>
        (equivTangentBundleProd IPlane ℂ IPlane ℂ).symm q) :=
      (contMDiff_equivTangentBundleProd_symm (I := IPlane) (I' := IPlane) (n := ∞)).continuous
    exact hProd.comp_continuousOn (hFirst.prodMk hSecond)
  have hTangent : ContinuousOn (fun t => tangentMap TubeModel JFour Φ (inp t)) J := by
    apply hJOpen.continuousOn_iff.mpr
    intro t ht
    have hΦ := Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds (hSrc t ht))
    exact (hΦ.continuousAt_tangentMap (x₀ := inp t) (by simp)).comp
      (hInput.continuousAt (hJOpen.mem_nhds ht))
  have hNative : ContinuousOn (fun t : ℝ => (⟨β (F (t,0)),v t⟩ : TangentBundle JFour X)) J := by
    apply hTangent.congr
    intro t ht
    change (⟨β (F (t,0)),v t⟩ : TangentBundle JFour X) = ⟨Φ (Δ t,0),v t⟩
    rw [(hReads t ht).2.1]
  refine ⟨hNative,hReads,?_⟩
  have hSeam := nativeWhitneyLensSeamCoordinatesTarget_holds.1 true
  have hBase : MapsTo (fun t : ℝ => F (t,0)) J T := by
    intro t ht
    change planeCoordinates (planeCoordinates.symm (seamEdgeChart true (t,0))) ∈ lens
    rw [planeCoordinates.apply_symm_apply]
    have hAxis : seamEdgeChart true (t,0) = upper t := hSeam.2.2 t
    rw [hAxis]
    exact (lensUpper ⟨t,Ioo_subset_Icc_self (hUnit (hMiddle ht))⟩).property
  refine ⟨hBase,?_⟩
  dsimp only
  let b : J → T := fun t => ⟨F (t.val,0),hBase t.property⟩
  have hF : Continuous (fun t : ℝ => F (t,0)) :=
    planeCoordinates.symm.continuous.comp
      (hSeam.1.continuous.comp (continuous_id.prodMk continuous_const))
  have hb : Continuous b := (hF.comp continuous_subtype_val).subtype_mk (fun t => hBase t.property)
  have hv : Continuous (fun t : J => (⟨β (b t),v t.val⟩ : TangentBundle JFour X)) :=
    continuousOn_iff_continuous_domRestrict.mp hNative
  have hPull : Continuous (fun t : J => (⟨b t,v t.val⟩ : NativePullback β T)) := by
    apply (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
      (TangentSpace JFour) (fun z : T => β z)).continuous_iff.mpr
    exact hb.prodMk hv
  exact (nativeQuotient_continuous β T).comp hPull

#print axioms nativeWhitneyMiddleUpperLiftContinuityTarget_holds
end Poincare4D.ActualNativeWhitneyMiddleLiftContinuity
