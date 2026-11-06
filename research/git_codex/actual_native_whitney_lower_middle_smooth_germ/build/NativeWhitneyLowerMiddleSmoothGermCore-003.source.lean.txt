import NativeWhitneyLowerMiddleSmoothGermTarget
import NativeWhitneyLensSeamCoordinatesCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerMiddleSmoothGerm
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneySignedEdgePaste (signedEdgePasteStart)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalPureLeftEnd)
open ActualNativeWhitneyLensSeamCoordinates
  (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneySmoothBoundarySplice (signedSpliceSource signedSpliceNative originalSpliceMiddle)

theorem nativeWhitneyLowerMiddleSmoothGermTarget_holds : nativeWhitneyLowerMiddleSmoothGermTarget := by
  intro X _ _ _ _ β S Γ e Φ W U ρ l u γ hChart hβRead v t ht
  obtain ⟨hρ,_,hSource,_,_,hγSmooth,_,_,hAxis⟩ := hChart
  have hBaseGerm : (fun s => β (signedSpliceSource false s)) =ᶠ[𝓝 t] (fun s => Φ (γ s,0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hβRead s hs).trans (hAxis s hs).2.1.symm
  let velocity : ℝ → ℂ := fun s => fderiv ℝ γ s (1 : ℝ)
  have hVelocity : ContDiffOn ℝ ∞ velocity (Ioo l u) :=
    (hγSmooth.fderiv_of_isOpen isOpen_Ioo (by simp)).clm_apply contDiffOn_const
  have hVel : ContDiffAt ℝ ∞ (fun s => Complex.I * velocity s) t :=
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => Complex.I) t).mul
      (hVelocity.contDiffAt (isOpen_Ioo.mem_nhds ht))
  have hγ : ContDiffAt ℝ ∞ γ t := hγSmooth.contDiffAt (isOpen_Ioo.mem_nhds ht)
  let first : ℝ → TangentBundle IPlane ℂ :=
    fun s => ⟨γ s,Complex.I * velocity s⟩
  let zeroVector : TangentBundle IPlane ℂ := ⟨0,0⟩
  have hFirst : ContMDiffAt 𝓘(ℝ,ℝ) IPlane.tangent ∞ first t :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := IPlane) (n := ∞)).contMDiffAt.comp t
      (hγ.prodMk hVel).contMDiffAt
  have hZero : ContMDiffAt 𝓘(ℝ,ℝ) IPlane.tangent ∞
      (fun _ : ℝ => zeroVector) t := contMDiffAt_const
  let inp : ℝ → TangentBundle TubeModel (ℂ × ℂ) :=
    fun s => ⟨(γ s,0),(Complex.I * velocity s,0)⟩
  have hInput : ContMDiffAt 𝓘(ℝ,ℝ) TubeModel.tangent ∞ inp t :=
    (contMDiff_equivTangentBundleProd_symm (I := IPlane) (I' := IPlane) (n := ∞)).contMDiffAt.comp t
      (hFirst.prodMk hZero)
  have hMem : (inp t).proj ∈ Φ.source := by
    rw [hSource]
    exact ⟨(hAxis t ht).1,mem_ball_self hρ⟩
  have hΦ := Φ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hMem)
  have hTangent := (hΦ.contMDiffAt_tangentMap (X := inp t) (m := ∞) (by simp)).comp t hInput
  refine ⟨hBaseGerm, hTangent.congr_of_eventuallyEq ?_⟩
  filter_upwards [hBaseGerm] with s hs
  change (⟨β (signedSpliceSource false s),v s⟩ : TangentBundle JFour X) =
    ⟨Φ (γ s,0),v s⟩
  rw [hs]

theorem nativeWhitneyProtectedLowerMiddleSmoothGermTarget_holds :
    nativeWhitneyProtectedLowerMiddleSmoothGermTarget := by
  intro X ι _ _ _ _ S g R E i j D a
  have hRead (t : ℝ) (ht : t ∈ Ioo D.l D.u) :
      D.β (signedSpliceSource false t) = S (D.Γ t) := by
    have h := (D.boundaryRead t (Ioo_subset_Icc_self (D.middleTime ht))).1
    change D.β (planeCoordinates.symm (seamEdgeChart false (t,0))) = _
    rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.1 false).2.2 t]
    simpa only [Bool.false_eq_true,ite_false] using h
  have hLower := nativeWhitneyLowerMiddleSmoothGermTarget_holds X D.β S D.Γ D.eS D.ΦS
    D.WS D.US D.ρS D.l D.u D.lowerChart hRead
  have hA : D.η/4 < a := by
    dsimp [a,signedEdgePasteStart,originalJetLower,originalPureLeftEnd]
    linarith [D.etaPos]
  have hSub : Icc a (1-a) ⊆ Ioo D.l D.u := by
    intro t ht
    exact ⟨(D.lowerTime.trans hA).trans_le ht.1,ht.2.trans_lt (by linarith [D.upperTime])⟩
  have hLiteral : originalSpliceMiddle D false = fun t =>
      mfderiv TubeModel JFour D.ΦS ((D.eS ∘ D.Γ) t,0)
        (Complex.I * fderiv ℝ (D.eS ∘ D.Γ) t (1 : ℝ),0) := by
    funext t
    change (1 : ℝ) • (mfderiv TubeModel JFour D.ΦS ((D.eS ∘ D.Γ) t,0)
      (Complex.I * fderiv ℝ (D.eS ∘ D.Γ) t (1 : ℝ),0)) = _
    exact one_smul ℝ _
  have hSmooth (t : ℝ) (ht : t ∈ Ioo D.l D.u) :
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
        (signedSpliceNative D.β false (originalSpliceMiddle D false)) t := by
    rw [hLiteral]
    exact (hLower t ht).2
  exact ⟨hSub,hSmooth,fun t ht => hSmooth t (hSub ht)⟩

end Poincare4D.ActualNativeWhitneyLowerMiddleSmoothGerm
#print axioms Poincare4D.ActualNativeWhitneyLowerMiddleSmoothGerm.nativeWhitneyLowerMiddleSmoothGermTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyLowerMiddleSmoothGerm.nativeWhitneyProtectedLowerMiddleSmoothGermTarget_holds
