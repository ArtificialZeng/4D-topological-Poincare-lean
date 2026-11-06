import NativeWhitneyLowerLiftContinuityLiteral
import NativeWhitneyMiddleSphereLiftCore
import NativeWhitneyLensSeamCoordinatesCore
import NormalQuotientTopology

noncomputable section
set_option autoImplicit false
open Set Function Bundle Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerLiftContinuity
open WholeWhitneyCollar (diam lens lensDiam planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNormalQuotientBundle (NormalTotal NativePullback nativeQuotient_continuous)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyMiddleSphereLift (nativeWhitneyMiddleSphereLiftTarget_holds)

theorem nativeWhitneyMiddleLowerLiftContinuityTarget_holds :
    nativeWhitneyMiddleLowerLiftContinuityTarget := by
  intro X _ _ _ _ β S Γ e Φ H₀ H₁ P ν W U ρ l u η δ hS hRank heSrc hΓ hUnit
    hη hδ hl hu γ hChart hP hJet hClean J F T v
  have hMargins (t : ℝ) (ht : t ∈ J) : η/2 < t ∧ t < 1-η/2 ∧ l < t ∧ t < u := by
    change originalJetLower η < t ∧ t < originalJetUpper η at ht
    obtain ⟨ha,hb⟩ := ht
    unfold originalJetLower at ha
    unfold originalJetUpper at hb
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have hOuter : J ⊆ Ioo (η/2) (1-η/2) := fun t ht =>
    ⟨(hMargins t ht).1,(hMargins t ht).2.1⟩
  have hMiddle : J ⊆ Ioo l u := fun t ht => (hMargins t ht).2.2
  have hLift := nativeWhitneyMiddleSphereLiftTarget_holds X S Γ e Φ W U ρ l u P ν
    (η/2) (1-η/2) (originalJetLower η) (originalJetUpper η) δ
    hS hRank heSrc hΓ hUnit hδ hOuter hMiddle hChart hP
    (fun z hz => (hJet.target_and_sheet z hz).1) (fun t _ => hJet.normal_ne_zero t) hJet.axis_and_jet
  have hRead (t : ℝ) (ht : t ∈ J) :
      β (F (t,0)) = P (t,0) ∧ (mfderiv IPlane JFour β (F (t,0))).range =
        (mfderiv planeModel JFour P (t,0)).range := by
    obtain ⟨_,hBase,_,_,_,hRange,_⟩ := hClean t ht
    exact ⟨hBase,hRange⟩
  have hNative : ContinuousOn (fun t : ℝ => (⟨β (F (t,0)),v t⟩ : TangentBundle JFour X)) J := by
    apply hLift.1.congr
    intro t ht
    change (⟨β (F (t,0)),v t⟩ : TangentBundle JFour X) = ⟨P (t,0),v t⟩
    rw [(hRead t ht).1]
  refine ⟨hNative,?_,?_⟩
  · intro t ht B L D
    obtain ⟨_,hΦRead,hIn,hMeet,hFin,hNe⟩ := hLift.2 t ht
    obtain ⟨hβP,hRange⟩ := hRead t ht
    have hB : B = D.range := hRange
    refine ⟨hβP,hβP.trans (hP.axis t (hOuter ht)),hB,hIn,?_,?_,?_,?_⟩
    · exact (congrArg (fun x : X => (mfderiv JFour TubeModel Φ.symm x (v t) : ℂ × ℂ)) hβP).trans hΦRead
    · rw [hB]
      exact hMeet
    · rw [hB]
      exact hFin
    · rw [hB]
      exact hNe
  · have hSeam := nativeWhitneyLensSeamCoordinatesTarget_holds.1 false
    have hBase : MapsTo (fun t : ℝ => F (t,0)) J T := by
      intro t ht
      change planeCoordinates (planeCoordinates.symm (seamEdgeChart false (t,0))) ∈ lens
      rw [planeCoordinates.apply_symm_apply]
      have hAxis : seamEdgeChart false (t,0) = diam t := hSeam.2.2 t
      rw [hAxis]
      exact (lensDiam ⟨t,Ioo_subset_Icc_self (hUnit (hMiddle ht))⟩).property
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

#print axioms nativeWhitneyMiddleLowerLiftContinuityTarget_holds
end Poincare4D.ActualNativeWhitneyLowerLiftContinuity
