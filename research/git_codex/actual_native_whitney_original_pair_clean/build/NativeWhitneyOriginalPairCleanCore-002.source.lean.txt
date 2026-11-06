import NativeWhitneyOriginalPairCleanLiteral
import NativeWhitneyOriginalPairImmersionCore
import NativeWhitneyInteriorSelfTransCore
import NativeWhitneyInteriorCleanCore

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary loopCircle)

namespace Poincare4D.ActualNativeWhitneyOriginalPairClean
open WhitneyBoundaryCircle
open WholeWhitneyCollar (Plane Lens lens diam upper lensDiam lensUpper planeModel)
open CollarFillingInsertion (lens_frontier_iff)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyOriginalPairImmersion (nativeWhitneyOriginalPairImmersionTarget_holds)
open ActualNativeWhitneyInteriorSelfTrans (nativeWhitneyInteriorSelfTransTarget_holds)
open ActualNativeWhitneyInteriorClean (nativeWhitneyInteriorCleanTarget_holds)

/-- Apply both relative general-position steps to the same original lens,
transporting their exact homotopies to the original plane/lens parameters. -/
theorem nativeWhitneyOriginalPairCleanTarget_holds : nativeWhitneyOriginalPairCleanTarget := by
  intro X ι _ _ _ _ S g R E i j hR hS hG hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨Γ,Δ,e,c₀,c₁,η,H,V,hΓ0,hΓ1,hΔ0,hΔ1,he,hNull,hHalves,hη,hηsmall,hVO,
    hVF,hVC,hHS,hHR,hHClosed,hHEmbed,hHRead,hC₀,hC₁,χ,D,F,F',hχ,hDE,hF,hF'I,hF'Front,
    d,W,hdS,hdI,hdR,hWO,hWF,hWV,hdH,hdEmbed,hdHalf,hdRead,A,hAEnds,hAI,hAFix⟩ :=
    nativeWhitneyOriginalPairImmersionTarget_holds X ι S g R E i j hR hS hG hSR hSI
      hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨K,β,hK,hKF,hKW,hβClosed,hβS,hβI,hβR,hβT,_hβPairs,_hβInv,_hβImages,
    hβd,_U,B,hUC,hUS,_hβGerm,hBEnds,hBI,hBFix⟩ :=
    nativeWhitneyInteriorSelfTransTarget_holds X d W hdS hdI hdR hWO hWF hdEmbed
  obtain ⟨γ,hγS,hγI,hγR,hγT,hγTriple,hγClean,hγPairs,hγInv,hγImages,hγFeet,hγβ,
    _hγEmbed,_hγDiam,_hγUpper,hPacket,C,hCEnds,hCI,hCFix⟩ :=
    nativeWhitneyInteriorCleanTarget_holds X β K hβS hβI hβR hβT hK hKF hβClosed.isEmbedding
  have hFrontK : frontier lens ⊆ K := hKF.trans interior_subset
  have hγd (z : Plane) (hz : z ∈ K) : γ (planeCoordinates.symm z) = d z :=
    (hγβ z hz).trans (hβd z hz)
  have hγH (z : Plane) (hz : z ∈ K) : γ (planeCoordinates.symm z) = H z :=
    (hγd z hz).trans (hdH (hKW hz))
  have hγClosed : IsClosedEmbedding (fun z : K => γ (planeCoordinates.symm z.val)) := by
    have heq : (fun z : K => γ (planeCoordinates.symm z.val)) =
        (fun z : K => β (planeCoordinates.symm z.val)) :=
      funext fun z => hγβ z.val z.property
    rw [heq]
    exact hβClosed
  have hDiamK (t : unitInterval) : diam t ∈ K :=
    hFrontK ((lens_frontier_iff (lensDiam t)).mpr (Or.inl rfl))
  have hUpperK (t : unitInterval) : upper t ∈ K :=
    hFrontK ((lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl))
  have hγHalf (t : unitInterval) :
      γ (planeCoordinates.symm (diam t)) = e (firstHalf t) ∧
      γ (planeCoordinates.symm (upper t)) = e (secondHalf t) :=
    ⟨(hγd _ (hDiamK t)).trans (hdHalf t).1,(hγd _ (hUpperK t)).trans (hdHalf t).2⟩
  have hγRead (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      γ (planeCoordinates.symm (diam t)) = S (Γ t) ∧
      γ (planeCoordinates.symm (upper t)) = g (Δ t) :=
    ⟨(hγd _ (hDiamK ⟨t,ht⟩)).trans (hdRead t ht).1,
      (hγd _ (hUpperK ⟨t,ht⟩)).trans (hdRead t ht).2⟩
  let D' : C(Lens,X) := ⟨fun z => d z.val,hdS.continuous.comp continuous_subtype_val⟩
  let sourceCoord : C(Lens,ℂ) :=
    ⟨fun z => planeCoordinates.symm z.val,planeCoordinates.symm.continuous.comp continuous_subtype_val⟩
  let B' : C(Lens,X) := (⟨β,hβS.continuous⟩ : C(ℂ,X)).comp sourceCoord
  let C' : C(Lens,X) := (⟨γ,hγS.continuous⟩ : C(ℂ,X)).comp sourceCoord
  let coordPair : C(unitInterval × Lens,unitInterval × ℂ) :=
    ⟨fun p => (p.1,sourceCoord p.2),continuous_fst.prodMk (sourceCoord.continuous.comp continuous_snd)⟩
  let B₀ : C(unitInterval × Lens,X) := B.comp coordPair
  have hB₀Ends (z : Lens) : B₀ (0,z) = D' z ∧ B₀ (1,z) = B' z := by
    constructor
    · change B (0,planeCoordinates.symm z.val) = d z.val
      simpa only [planeCoordinates.apply_symm_apply] using (hBEnds (planeCoordinates.symm z.val)).1
    · exact (hBEnds (planeCoordinates.symm z.val)).2
  have hB₀Fix (t : unitInterval) (z : Lens) (hz : z.val ∈ K) : B₀ (t,z) = d z.val := by
    have hOut : planeCoordinates.symm z.val ∉
        (planeCoordinates ⁻¹' interior lens) \ (planeCoordinates ⁻¹' K) := by
      intro he
      apply he.2
      change planeCoordinates (planeCoordinates.symm z.val) ∈ K
      simpa only [planeCoordinates.apply_symm_apply] using hz
    change B (t,planeCoordinates.symm z.val) = d z.val
    simpa only [planeCoordinates.apply_symm_apply] using hBFix t (planeCoordinates.symm z.val) hOut
  have hdFront (z : Lens) (hz : z.val ∈ frontier lens) : d z.val = F' z :=
    ((hAEnds z).2.symm.trans (hAFix 1 z hz)).trans (hF'Front z hz).symm
  let J₀ : ContinuousMap.Homotopy F' D' :=
    { toContinuousMap := A, map_zero_left := fun z => (hAEnds z).1,
      map_one_left := fun z => (hAEnds z).2 }
  let J₁ : ContinuousMap.Homotopy D' B' :=
    { toContinuousMap := B₀, map_zero_left := fun z => (hB₀Ends z).1,
      map_one_left := fun z => (hB₀Ends z).2 }
  let J₂ : ContinuousMap.Homotopy B' C' :=
    { toContinuousMap := C, map_zero_left := fun z => (hCEnds z).1,
      map_one_left := fun z => (hCEnds z).2 }
  let J₀₁ := J₀.trans J₁
  let J := J₀₁.trans J₂
  refine ⟨Γ,Δ,e,c₀,c₁,η,H,V,hΓ0,hΓ1,hΔ0,hΔ1,he,hNull,hHalves,hη,hηsmall,
    hVO,hVF,hVC,hHS,hHR,hHClosed,hHEmbed,hHRead,hC₀,hC₁,
    χ,D,F,F',hχ,hDE,hF,hF'I,hF'Front,d,W,hdS,hdI,hdR,hWO,hWF,hWV,hdH,hdEmbed,hdHalf,hdRead,
    K,γ,hK,hKF,hKW,(fun z hz => ⟨hγd z hz,hγH z hz⟩),hγClosed,
    hγS,hγI,hγR,hγT,hγTriple,hγClean,hγPairs,hγInv,hγImages,hγFeet,hγHalf,hγRead,hPacket,
    J.toContinuousMap,(fun z => ⟨J.map_zero_left z,J.map_one_left z⟩),?_,?_⟩
  · rintro ⟨t,z⟩
    change JFour.IsInteriorPoint (J (t,z))
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · exact hAI _
      · exact hBI _
    · exact hCI _
  · intro t z hz
    change J (t,z) = F' z
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · exact (hAFix _ z hz).trans (hF'Front z hz).symm
      · exact (hB₀Fix _ z (hFrontK hz)).trans (hdFront z hz)
    · exact (hCFix _ z (hFrontK hz)).trans ((hβd _ (hFrontK hz)).trans (hdFront z hz))

end Poincare4D.ActualNativeWhitneyOriginalPairClean
