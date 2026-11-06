import OriginalSignedPairSquaresLiteral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology

namespace Poincare4D.ActualOriginalSignedPairSquares
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace NativeMixedSurjectiveOn)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeSpherePositiveFrame (actual_sphere_positive_frame_exists)
open ActualRetainedWhitneyCorners (actual_native_mixed_from_coefficient)
open ActualIsolatedNativeWhitneyChart (isolatedNativeWhitneyChartTarget_holds)
open ActualNativeWhitneyArcSquare (nativeWhitneyArcSquareTarget_holds)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The second germ uses the original curve with its actual affine parameter reversal. -/
theorem reversed_whitney_velocity (A : ℝ → X) (hA : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ A) :
    mfderiv 𝓘(ℝ,ℝ) JFour (fun t : ℝ => A (1-t)) 0 (1:ℝ) =
      -mfderiv 𝓘(ℝ,ℝ) JFour A 1 (1:ℝ) := by
  let reverse : ℝ → ℝ := fun t => 1-t
  have hReverse : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ reverse :=
    contMDiff_const.sub contMDiff_id
  have hd : HasDerivAt reverse (-1) 0 :=
    (hasDerivAt_id (0:ℝ)).const_sub (1:ℝ)
  have hD : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) reverse 0 (1:ℝ) = -1 := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ reverse 0 (1:ℝ) = -1
    rw [fderiv_apply_one_eq_deriv, hd.deriv]
  have hchain := mfderiv_comp_apply (g := A) (f := reverse) (x := (0:ℝ))
    (hA.mdifferentiableAt (by simp)) (hReverse.mdifferentiableAt (by simp)) (1:ℝ)
  change mfderiv 𝓘(ℝ,ℝ) JFour (A ∘ reverse) 0 (1:ℝ) = _
  rw [hchain, hD]
  rw [show reverse (0 : ℝ) = (1 : ℝ) from sub_zero (1 : ℝ), map_neg]

variable [T2Space X] [IsManifold JFour ∞ X]

private theorem original_square_at {ι : Type}
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i : ι)
    (Γ : ℝ → CellBoundary 3) (Δ : ℝ → ℂ)
    (hPhys : Injective (fun j => S (E j).val.1))
    (hS : ContMDiff SphereModel JFour ∞ S) (hg : ContMDiff IPlane JFour ∞ g)
    (hInt : JFour.IsInteriorPoint (S (E i).val.1))
    (hMix : NativeMixedSurjectiveOn g S ({((E i).val.2.val, (E i).val.1)} : Set MixedSpace))
    (hΓ0 : Γ 0 = (E i).val.1) (hΔ0 : Δ 0 = (E i).val.2.val)
    (hΔ : Continuous Δ) (hInside : Δ 0 ∈ ball (0:ℂ) R)
    (hA : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (S ∘ Γ)) (hB : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (g ∘ Δ))
    (hvA : mfderiv 𝓘(ℝ,ℝ) JFour (S ∘ Γ) 0 (1:ℝ) ≠ 0)
    (hvB : mfderiv 𝓘(ℝ,ℝ) JFour (g ∘ Δ) 0 (1:ℝ) ≠ 0) :
    originalNativeCornerSquareAtProperty S g R E i Γ Δ := by
  have hDisk : (E i).val.2.val ∈ ball (0:ℂ) R := hΔ0 ▸ hInside
  obtain ⟨c₀,c,r,hSrc,hZero,hSub,hTSub,hSame,hInv,hr,hT,hAxisD,hAxisS,hSheet⟩ :=
    isolatedNativeWhitneyChartTarget_holds X ι S g R E i hPhys hS hg hInt hMix hDisk
  refine ⟨c₀,c,r,hSrc,hZero,hSub,hTSub,hSame,hInv,hr,hT,hAxisD,hAxisS,hSheet,?_⟩
  have h0 : (S ∘ Γ) 0 = (g ∘ Δ) 0 := by
    simpa only [Function.comp_apply, hΓ0, hΔ0] using (E i).property
  exact nativeWhitneyArcSquareTarget_holds X S g R Γ Δ c r hΔ hInside hA hB h0
    (by simpa only [Function.comp_apply, hΓ0] using hSrc)
    (by simpa only [Function.comp_apply, hΓ0] using hZero)
    hT hSheet hvA hvB

/-- Both squares are on the very arcs and circle in the input witness. -/
theorem originalSignedPairSquaresTarget_holds : originalSignedPairSquaresTarget := by
  intro X ι _ _ _ _ oX S S' g R E E' i j σi σj hS hg hInt hPhys
    hTransport hSignI hSignJ hnzi hnzj hCircle
  have mixedAt : ∀ (index : ι) (sign : ℤ),
      (∀ u w : EuclideanSpace ℝ (Fin 2), positiveFrame (E index).val.1 u w →
        orientedSpherePlaneCoefficient oX S g (E index).val.1 (E index).val.2
          (E index).property u w = sign) → sign ≠ 0 →
      NativeMixedSurjectiveOn g S' ({((E' index).val.2.val, (E' index).val.1)} : Set MixedSpace) := by
    intro index sign hSign hnz
    obtain ⟨u,w,hPositive⟩ := actual_sphere_positive_frame_exists (E index).val.1
    refine actual_native_mixed_from_coefficient X oX S' g (E' index).val.1 (E' index).val.2
      (E' index).property u w (hS.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)) ?_
    rwa [hTransport index u w, hSign u w hPositive]
  obtain ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsm,hΔsm,hΓreg,hΔreg,hAvoid,
    hInjA,hInjB,hCross,hA,hB,hvA,hvB,e,he,hFirst,hSecond,hRange,hLeft,hRight,
    hLeftSm,hRightSm,hLeftReg,hRightReg,hNull,h0,h1,hLI0,hLI1⟩ := hCircle
  have ht0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have ht1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have hReverse : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : ℝ => 1-t) :=
    contMDiff_const.sub contMDiff_id
  refine ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsm,hΔsm,hΓreg,hΔreg,hAvoid,
    hInjA,hInjB,hCross,hA,hB,hvA,hvB,e,he,hFirst,hSecond,hRange,hLeft,hRight,
    hLeftSm,hRightSm,hLeftReg,hRightReg,hNull,h0,h1,hLI0,hLI1,?_,?_⟩
  · exact original_square_at S' g R E' i Γ Δ hPhys hS hg (hInt _) (mixedAt i σi hSignI hnzi)
      hΓ0 hΔ0 hΔsm.continuous (hAvoid 0 ht0).2.1 hA hB (hvA 0 ht0) (hvB 0 ht0)
  · refine original_square_at S' g R E' j (fun t => Γ (1-t)) (fun t => Δ (1-t))
      hPhys hS hg (hInt _) (mixedAt j σj hSignJ hnzj)
      (by simpa only [sub_zero] using hΓ1) (by simpa only [sub_zero] using hΔ1)
      (hΔsm.continuous.comp hReverse.continuous)
      (by simpa only [sub_zero] using (hAvoid 1 ht1).2.1)
      (hA.comp hReverse) (hB.comp hReverse) ?_ ?_
    · change mfderiv 𝓘(ℝ,ℝ) JFour (fun t : ℝ => (S' ∘ Γ) (1-t)) 0 (1:ℝ) ≠ 0
      rw [reversed_whitney_velocity _ hA]
      exact neg_ne_zero.mpr (hvA 1 ht1)
    · change mfderiv 𝓘(ℝ,ℝ) JFour (fun t : ℝ => (g ∘ Δ) (1-t)) 0 (1:ℝ) ≠ 0
      rw [reversed_whitney_velocity _ hB]
      exact neg_ne_zero.mpr (hvB 1 ht1)

end Poincare4D.ActualOriginalSignedPairSquares
#print axioms Poincare4D.ActualOriginalSignedPairSquares.reversed_whitney_velocity
#print axioms Poincare4D.ActualOriginalSignedPairSquares.originalSignedPairSquaresTarget_holds
