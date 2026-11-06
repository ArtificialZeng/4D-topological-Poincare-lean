import NativeWhitneySelectedEdgeGermLiteral
import NativeWhitneyLensSeamCoordinatesCore
import LensBoundaryFacts

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneySelectedEdgeGerm
open WholeWhitneyCollar (Plane lens lensDiam lensUpper planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open CollarFillingInsertion (lens_frontier_iff)
open ActualNativeWhitneyCollarPaste (nativeEdgePatch nativeEdgeStrip)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)

/-- The unchanged edge chart is a smooth change of source. Its inverse
gives surjectivity of its derivative to the native complex source. -/
private theorem selected_edge_source_surjective (side : Bool) (z : Plane)
    (hs : ContDiff ℝ ∞ (seamEdgeChart side)) (hi : Involutive (seamEdgeChart side)) :
    let F : Plane → ℂ := planeCoordinates.symm ∘ seamEdgeChart side
    Surjective (mfderiv planeModel IPlane F z) := by
  intro F
  let G : ℂ → Plane := seamEdgeChart side ∘ planeCoordinates
  have hF : ContMDiff planeModel IPlane ∞ F :=
    (planeCoordinates.symm.contDiff.comp hs).contMDiff
  have hG : ContMDiff IPlane planeModel ∞ G :=
    (hs.comp planeCoordinates.contDiff).contMDiff
  have hGF (x : Plane) : G (F x) = x := by
    change seamEdgeChart side (planeCoordinates (planeCoordinates.symm (seamEdgeChart side x))) = x
    rw [planeCoordinates.apply_symm_apply]
    exact hi x
  have hFG : F ∘ G = id := by
    funext w
    change planeCoordinates.symm (seamEdgeChart side (seamEdgeChart side (planeCoordinates w))) = w
    rw [hi (planeCoordinates w),planeCoordinates.symm_apply_apply]
  have hD := mfderiv_comp (F z) (hF.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))
  rw [hFG,mfderiv_id,hGF z] at hD
  intro w
  exact ⟨mfderiv IPlane planeModel G (F z) w,
    congrArg (fun D : ℂ →L[ℝ] ℂ => D w) hD.symm⟩

/-- Every middle point of each original edge keeps its actual open germ,
inward derivative and native tangent plane on the same protected disk. -/
theorem nativeWhitneySelectedEdgeGermTarget_holds :
    nativeWhitneySelectedEdgeGermTarget := by
  intro X _ _ _ _ β H H₀ H₁ P O side η δ Φ sheet γ ν hβ hO hFront hβH hη hδ hHP hJet t ht z F
  obtain ⟨hSeam,_⟩ := nativeWhitneyLensSeamCoordinatesTarget_holds
  obtain ⟨hs,hi,hAxis⟩ := hSeam side
  have hlo : η/2 < t := by
    have h := ht.1
    unfold originalJetLower at h
    linarith
  have hhi : t < 1-η/2 := by
    have h := ht.2
    unfold originalJetUpper at h
    linarith
  have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  have hzStrip : z ∈ nativeEdgeStrip η δ := ⟨⟨hlo,hhi⟩,neg_lt_zero.mpr hδ,hδ⟩
  have hzBand : z ∈ edgeBand (originalJetLower η) (originalJetUpper η) δ :=
    ⟨ht,neg_lt_zero.mpr hδ,hδ⟩
  have hzFront : seamEdgeChart side z ∈ frontier lens := by
    let u : unitInterval := ⟨t,ht01⟩
    change seamEdgeChart side (t,0) ∈ frontier lens
    rw [hAxis t]
    cases side
    · exact (lens_frontier_iff (lensDiam u)).mpr (Or.inl rfl)
    · exact (lens_frontier_iff (lensUpper u)).mpr (Or.inr rfl)
  have hStripOpen : IsOpen (nativeEdgeStrip η δ) := isOpen_Ioo.prod isOpen_Ioo
  have hpreOpen : IsOpen (seamEdgeChart side ⁻¹' O) := hO.preimage hs.continuous
  have heq : (β ∘ F) =ᶠ[𝓝 z] P := by
    filter_upwards [hStripOpen.mem_nhds hzStrip,
      hpreOpen.mem_nhds (show seamEdgeChart side z ∈ O from hFront hzFront)] with q hq hqO
    calc
      β (F q) = H (seamEdgeChart side q) := hβH hqO
      _ = P (seamEdgeChart side (seamEdgeChart side q)) := hHP ⟨q,hq,rfl⟩
      _ = P q := congrArg P (hi q)
  have hpoint : β (F z) = P z := heq.eq_of_nhds
  have hF : ContMDiff planeModel IPlane ∞ F :=
    (planeCoordinates.symm.contDiff.comp hs).contMDiff
  have hSurj : Surjective (mfderiv planeModel IPlane F z) :=
    selected_edge_source_surjective side z hs hi
  have hGermDeriv : mfderiv planeModel JFour (β ∘ F) z = mfderiv planeModel JFour P z :=
    heq.mfderiv_eq
  have hDP : mfderiv planeModel JFour P z =
      (mfderiv IPlane JFour β (F z)).comp (mfderiv planeModel IPlane F z) :=
    hGermDeriv.symm.trans (mfderiv_comp z (hβ.mdifferentiableAt (by simp))
      (hF.mdifferentiableAt (by simp)))
  have hRange : (mfderiv IPlane JFour β (F z)).range =
      (mfderiv planeModel JFour P z).range := by
    rw [hDP]
    ext w
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨a,ha⟩ := hSurj v
      exact ⟨a,congrArg (mfderiv IPlane JFour β (F z)) ha⟩
    · rintro ⟨v,rfl⟩
      exact ⟨mfderiv planeModel IPlane F z v,rfl⟩
  have hΦg : (fun q : Plane => Φ.symm (β (F q))) =ᶠ[𝓝 z]
      (fun q : Plane => Φ.symm (P q)) :=
    heq.mono fun _ hq => congrArg Φ.symm hq
  have htgt := (hJet.target_and_sheet z hzBand).1
  have hsheet := (hJet.target_and_sheet z hzBand).2.mpr (show z.2 = 0 from rfl)
  have hAxisJet := hJet.axis_and_jet t ht
  exact ⟨heq,hpoint,hpoint.symm ▸ htgt,hpoint.symm ▸ hsheet,hRange,
    (congrArg Φ.symm hpoint).trans hAxisJet.1,
    (congrArg (fun D : Plane →L[ℝ] (ℂ × ℂ) => (D (0,1)).2) hΦg.fderiv_eq).trans hAxisJet.2⟩

end Poincare4D.ActualNativeWhitneySelectedEdgeGerm
#print axioms Poincare4D.ActualNativeWhitneySelectedEdgeGerm.nativeWhitneySelectedEdgeGermTarget_holds
