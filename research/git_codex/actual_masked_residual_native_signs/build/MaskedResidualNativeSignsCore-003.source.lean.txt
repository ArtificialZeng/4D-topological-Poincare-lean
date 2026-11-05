import MaskedResidualNativeSignsLiteral
import MaskedResidualNativeSignsConstancy
import MaskedResidualNativeSignsGerms
import MaskedFiniteChartControlMain
import NativeChartMixedNonsingularMain
import NativeChartMixedCoefficientMain
import SameGMixedHitFamily

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMaskedResidualNativeSigns
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalMixedTransversality ActualMaskedCapSphereFeet
open ActualNativeChartMixedCoefficient ActualTwoCapCompressionSphere
open ActualMaskedFiniteChartControl ActualNativeChartMixedNonsingular

/-- A literal equality of actual source points preserves the coefficient
including its equality-certified physical tangent transport. -/
theorem nativeCoefficient_source_eq {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (f g : ℂ → X)
    (x x' y : ℂ) (h : f x=g y) (h' : f x'=g y) (he : x=x') :
    nativeChartPlaneCoefficient c f g x y h=nativeChartPlaneCoefficient c f g x' y h' := by
  subst x'
  rfl

/-- The actual finite fixed-chart producer and the actual native point-rank
producer supply every geometric premise of the internal IVT step. The SAME
old e/chi/G and ALL caller sphere profiles remain fixed throughout. -/
theorem maskedResidualNativeSignsTarget_holds : maskedResidualNativeSignsTarget := by
  classical
  intro X _ _ _ _ cap g C hC P G Q χ eta0 heta0 hetarho hcap hg hcapInt hχ hχrange
    hsupport hχone hjoint e he0 he htrans
  obtain ⟨eta,heta,hlt,charts,hold,hcontrol,hDg⟩ :=
    actual_masked_finite_chart_control X cap g C hC P G Q χ eta0 heta0 hetarho
      hcap hg hcapInt hχ hχrange hsupport hχone hjoint e he0 he htrans
  let inc : ball (0:ℂ) eta → ball (0:ℂ) eta0 :=
    fun v=>⟨v.val,ball_subset_ball hlt.le v.property⟩
  let es := fun v : ball (0:ℂ) eta=>e (inc v)
  let zero : ball (0:ℂ) eta := ⟨0,mem_ball_self heta⟩
  have hfs (v : ball (0:ℂ) eta) : ContMDiff IPlane JFour ∞ (maskedParallel G χ v.val) :=
    maskedParallel_smooth hcap G χ hχ hχrange hsupport v.val
      (ball_subset_ball hetarho.le (inc v).property)
  have hpoint (v : ball (0:ℂ) eta) (j : oldMixed cap g C) :
      PlaneMixedSurjectiveOn (maskedParallel G χ v.val) g ({(es v j).val} : Set (ℂ × ℂ)) := by
    intro p hp hpEq
    have hp' : p=(es v j).val := mem_singleton_iff.mp hp
    subst p
    exact htrans (inc v) (es v j).val
      ⟨(es v j).property.1,(es v j).property.2.1⟩ hpEq
  have hrank (v : ball (0:ℂ) eta) (j : oldMixed cap g C) :=
    actual_native_chart_mixed_nonsingular X (charts j) (maskedParallel G χ v.val) g
      (hfs v) hg (es v j).val.1 (es v j).val.2 (es v j).property.2.2
      (hcontrol v j).1 (hpoint v j)
  let B (j : oldMixed cap g C) (v : ball (0:ℂ) eta) : ℂ →L[ℝ] (ℂ × ℂ) :=
    fderiv ℝ (fun y : ℂ=>charts j (g y)) (es v j).val.2
  let D (j : oldMixed cap g C) (v : ball (0:ℂ) eta) : ℝ :=
    (ActualIntersectionSign.jointMatrix stdFirstSheetMatrix (complexSheetMatrix (B j v))).det
  have hDc (j : oldMixed cap g C) : Continuous (D j) := writtenDet_continuous (B j) (hDg j)
  have hDn (j : oldMixed cap g C) (v : ball (0:ℂ) eta) : D j v≠0 := by
    have hd := (hrank v j).2.2
    rw [(hcontrol v j).2.2.2.1] at hd
    exact hd
  have hcoeff (v : ball (0:ℂ) eta) (j : oldMixed cap g C) :
      nativeChartPlaneCoefficient (charts j) (maskedParallel G χ v.val) g
        (es v j).val.1 (es v j).val.2 (es v j).property.2.2=
        ((SignType.sign (D j v) : SignType) : ℤ) := by
    rw [nativeChartPlaneCoefficient_eq_written (charts j) (maskedParallel G χ v.val) g
      (hfs v) hg (es v j).val.1 (es v j).val.2 (es v j).property.2.2 (hcontrol v j).1,
      (hcontrol v j).2.2.2.1]
    rfl
  let nu (j : oldMixed cap g C) : ℤ := ((SignType.sign (D j zero) : SignType) : ℤ)
  have hnu (j : oldMixed cap g C) : nu j=1 ∨ nu j= -1 := by
    have hu := (hrank zero j).2.1
    rwa [hcoeff zero j] at hu
  have hconstant (v : ball (0:ℂ) eta) (j : oldMixed cap g C) :
      nativeChartPlaneCoefficient (charts j) (maskedParallel G χ v.val) g
        (es v j).val.1 (es v j).val.2 (es v j).property.2.2=nu j :=
    (hcoeff v j).trans (ball_nonzero_sign_eq (D j) (hDc j) (hDn j) v zero)
  refine ⟨eta,heta,hlt,charts,nu,hnu,hold,?_,?_,?_,?_⟩
  · intro v j
    exact ⟨(hcontrol v j).1,(hcontrol v j).2.1,(hcontrol v j).2.2.1,
      (hcontrol v j).2.2.2.1,hconstant v j⟩
  · intro v j
    exact hconstant (negParameter v) j
  · intro j
    exact ⟨hDc j,hDn j⟩
  · intro ao κ hao _hao1 hκ hκao hprotected hmask cSphere β δ a b hP v j
    let qL := lowerSource es v j
    let qU := upperSource es v j
    let S := selectedSphere cSphere G χ κ β δ a b v.val
    have hdeepL : ‖(es v j).val.1‖<1-ao :=
      selected_foot_deep G χ ao hprotected _ (es v j).property.1 (hmask (inc v) j)
    have hdeepU : ‖(es (negParameter v) j).val.1‖<1-ao :=
      selected_foot_deep G χ ao hprotected _ (es (negParameter v) j).property.1
        (hmask (inc (negParameter v)) j)
    obtain ⟨hcoordL,hcoordU,hheightL,hheightU⟩ := actual_inverse_sources es v j
      (by linarith : ‖(es v j).val.1‖<1)
      (by linarith : ‖(es (negParameter v) j).val.1‖<1)
    have hnormL : ‖CompressionSphere.capCoord qL‖<1-ao := by rw [hcoordL];exact hdeepL
    have hnormU : ‖CompressionSphere.capCoord qU‖<1-ao := by rw [hcoordU];exact hdeepU
    have hGermL : S =ᶠ[𝓝 qL] (maskedParallel G χ v.val) ∘ CompressionSphere.capCoord :=
      selectedSphere_lower_germ cSphere G χ ao κ hao hκ hκao β δ a b hP v.val qL hheightL hnormL
    have hGermU : S =ᶠ[𝓝 qU] (maskedParallel G χ (-v.val)) ∘ CompressionSphere.capCoord :=
      selectedSphere_upper_germ cSphere G χ ao κ hao hκ hκao β δ a b hP v.val qU hheightU hnormU
    have hL : S qL=g (es v j).val.2 := by
      have hp := hGermL.eq_of_nhds
      change S qL=maskedParallel G χ v.val (CompressionSphere.capCoord qL) at hp
      rw [hcoordL] at hp
      exact hp.trans (es v j).property.2.2
    have hU : S qU=g (es (negParameter v) j).val.2 := by
      have hp := hGermU.eq_of_nhds
      change S qU=maskedParallel G χ (-v.val) (CompressionSphere.capCoord qU) at hp
      rw [hcoordU] at hp
      exact hp.trans (es (negParameter v) j).property.2.2
    refine ⟨hdeepL,hdeepU,hcoordL,hcoordU,hheightL,hheightU,hGermL,hGermU,hL,hU,?_,?_⟩
    · intro u w hpos
      have hcap : maskedParallel G χ v.val (CompressionSphere.capCoord qL)=g (es v j).val.2 := by
        rw [hcoordL]
        exact (es v j).property.2.2
      have hsource : S qL∈(charts j).source := by rw [hL];exact (hcontrol v j).2.1
      have hd := actual_native_chart_mixed_coefficient.2 X (charts j)
        (maskedParallel G χ v.val) g (hfs v) hg S qL (es v j).val.2
        (Or.inl hheightL) hGermL hcap hL hsource u w hpos
      have hn : CompressionSphere.sh qL<0 := by linarith
      rw [ite_eq_left hn,neg_one_mul] at hd
      have hplane : nativeChartPlaneCoefficient (charts j) (maskedParallel G χ v.val) g
          (CompressionSphere.capCoord qL) (es v j).val.2 hcap=nu j := by
        exact (nativeCoefficient_source_eq (charts j) (maskedParallel G χ v.val) g
          (CompressionSphere.capCoord qL) (es v j).val.1 (es v j).val.2
          hcap (es v j).property.2.2 hcoordL).trans (hconstant v j)
      exact hd.trans (congrArg Neg.neg hplane)
    · intro u w hpos
      have hcap : maskedParallel G χ (-v.val) (CompressionSphere.capCoord qU)=
          g (es (negParameter v) j).val.2 := by
        rw [hcoordU]
        exact (es (negParameter v) j).property.2.2
      have hsource : S qU∈(charts j).source := by
        rw [hU]
        exact (hcontrol (negParameter v) j).2.1
      have hd := actual_native_chart_mixed_coefficient.2 X (charts j)
        (maskedParallel G χ (-v.val)) g (hfs (negParameter v)) hg S qU
        (es (negParameter v) j).val.2 (Or.inr hheightU) hGermU hcap hU hsource u w hpos
      have hn : ¬CompressionSphere.sh qU<0 := by linarith
      rw [ite_eq_right hn,one_mul] at hd
      have hplane : nativeChartPlaneCoefficient (charts j) (maskedParallel G χ (-v.val)) g
          (CompressionSphere.capCoord qU) (es (negParameter v) j).val.2 hcap=nu j := by
        exact (nativeCoefficient_source_eq (charts j) (maskedParallel G χ (-v.val)) g
          (CompressionSphere.capCoord qU) (es (negParameter v) j).val.1
          (es (negParameter v) j).val.2 hcap (es (negParameter v) j).property.2.2 hcoordU).trans
            (hconstant (negParameter v) j)
      exact hd.trans hplane

end Poincare4D.ActualMaskedResidualNativeSigns
#print axioms Poincare4D.ActualMaskedResidualNativeSigns.maskedResidualNativeSignsTarget_holds
