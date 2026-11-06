import NativeWhitneyCommonMiddleSignsTarget
import NativeWhitneyMiddleHorizontalSignCore
import NativeWhitneySphereChartSignCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCommonMiddleSigns
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyMiddleHorizontalSign (nativeWhitneyMiddleHorizontalSignTarget_holds)
open ActualNativeWhitneySphereChartSign (nativeSphereChartOutwardSignTarget_holds)
open ActualNativeWhitneyUpperGaugeBlock (realDetSign)

theorem nativeWhitneyCommonMiddleSignsTarget_holds : nativeWhitneyCommonMiddleSignsTarget := by
  intro X _ _ _ _ S g R Γ Δ eS ΦS ΦD WS WD U V ρS ρD l u
    heSource heTarget hΓ hInterior hS hg hRankS hRankD hΔ hChartS hChartD σS σD σE
  have hSource : MapsTo Γ (Ioo l u) eS.source := by
    intro t ht
    rw [heSource,mem_compl_iff,mem_singleton_iff]
    exact fun he => (ne_of_gt (hInterior ht).1) (hΓ he)
  have hInv : ContMDiff IPlane SphereModel ∞ eS.symm := by
    apply contMDiffOn_univ.mp
    rw [← heTarget]
    exact eS.symm.contMDiffOn
  have hSphereRank : ∀ t ∈ Ioo l u,
      Injective (mfderiv IPlane JFour (S ∘ eS.symm) ((eS ∘ Γ) t)) := by
    intro t ht
    let z := eS (Γ t)
    have hInvRank : Injective (mfderiv IPlane SphereModel eS.symm z) :=
      (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
        eS.symm (by simp) (eS.map_source (hSource ht))).bijective.injective
    change Injective (mfderiv IPlane JFour (S ∘ eS.symm) z)
    rw [mfderiv_comp z (hS.mdifferentiableAt (by simp)) (hInv.mdifferentiableAt (by simp))]
    exact (hRankS _).comp hInvRank
  have hDiskRank : ∀ t ∈ Ioo l u, Injective (mfderiv IPlane JFour g (Δ t)) :=
    fun t ht => hRankD _ (hΔ t ht)
  have hSphere := nativeWhitneyMiddleHorizontalSignTarget_holds X ΦS WS U (range S) ρS l u
    (S ∘ eS.symm) (eS ∘ Γ) (S ∘ Γ) (hS.comp hInv) hChartS hSphereRank
  have hDisk := nativeWhitneyMiddleHorizontalSignTarget_holds X ΦD WD V
    (g '' closedBall (0 : ℂ) R) ρD l u g Δ (g ∘ Δ) hg hChartD hDiskRank
  have hCoordinatePath : ContinuousOn ((eS : _ → ℂ) ∘ Γ) (Ioo l u) :=
    hChartS.2.2.2.2.2.1.continuousOn
  have hΓContinuous : ContinuousOn Γ (Ioo l u) :=
    (hInv.continuous.comp_continuousOn hCoordinatePath).congr
      (fun _ ht => (eS.left_inv (hSource ht)).symm)
  have hΓLift : Continuous (fun t : Ioo l u => (⟨Γ t.val,hSource t.property⟩ : eS.source)) :=
    (continuousOn_iff_continuous_domRestrict.mp hΓContinuous).subtype_mk _
  have hOutward := nativeSphereChartOutwardSignTarget_holds eS
  have hLocal := hOutward.2.1.comp_continuous hΓLift
  let _ : PreconnectedSpace (Ioo l u) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hSignNonzero (L : ℂ →L[ℝ] ℂ) (hDet : LinearMap.det L.toLinearMap ≠ 0) :
      realDetSign L ≠ 0 := by
    unfold realDetSign
    rcases hDet.lt_or_gt with hNeg | hPos
    · simp [sign_neg hNeg]
    · simp [sign_pos hPos]
  refine ⟨?_,?_⟩
  · intro t ht
    refine ⟨hSignNonzero _ (hSphere.2.1 t ht).2.2,
      hSignNonzero _ (hDisk.2.1 t ht).2.2,?_⟩
    rcases (hOutward.1 _ (hSource ht)).2 with he | he
    · rw [show σE t = 1 from he]
      decide
    · rw [show σE t = -1 from he]
      decide
  · intro s hs t ht
    exact ⟨congrArg (fun q : SignType => (q : ℤ)) (hSphere.2.2 s hs t ht).1,
      congrArg (fun q : SignType => (q : ℤ)) (hDisk.2.2 s hs t ht).1,
      hLocal.apply_eq_of_preconnectedSpace ⟨s,hs⟩ ⟨t,ht⟩⟩

end Poincare4D.ActualNativeWhitneyCommonMiddleSigns
#print axioms Poincare4D.ActualNativeWhitneyCommonMiddleSigns.nativeWhitneyCommonMiddleSignsTarget_holds
