import MaskedResidualGlobalSignsLiteral
import MaskedResidualGlobalSignsGauge
import MaskedResidualNativeSignsMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMaskedResidualGlobalSigns
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalMixedTransversality ActualMaskedCapSphereFeet
open ActualNativeChartMixedCoefficient ActualTwoCapCompressionSphere
open ActualMaskedResidualNativeSigns ActualNativeChartGlobalSignBridge

/-- The old native producer is consumed ONCE, retaining its entire result on
its SAME eta/charts/nu. Actual g/e continuity supplies gamma, and the genuine
ambient orientation bridge supplies one computed gauge for both v and -v. -/
theorem maskedResidualGlobalSignsTarget_holds : maskedResidualGlobalSignsTarget := by
  classical
  intro X _ _ _ _ oX cap g C hC P G Q χ eta0 heta0 hetarho hcap hg hcapInt hχ hχrange
    hsupport hχone hjoint e he0 he htrans
  obtain ⟨eta,heta,hlt,charts,nu,hOld⟩ := actual_masked_residual_native_signs
    X cap g C hC P G Q χ eta0 heta0 hetarho hcap hg hcapInt hχ hχrange
      hsupport hχone hjoint e he0 he htrans
  let inc : ball (0:ℂ) eta → ball (0:ℂ) eta0 :=
    fun v=>⟨v.val,ball_subset_ball hlt.le v.property⟩
  let es := fun v : ball (0:ℂ) eta=>e (inc v)
  let zero : ball (0:ℂ) eta := ⟨0,mem_ball_self heta⟩
  have hData := hOld
  rcases hData with ⟨hNu,_hCenter,hControl,_hNegative,_hDet,hEndpoint⟩
  let gamma (j : oldMixed cap g C) (v : ball (0:ℂ) eta) : X := g (es v j).val.2
  have hGamma (j : oldMixed cap g C) : Continuous (gamma j) := by
    have hs : Continuous (fun v : ball (0:ℂ) eta=>(es v j).val) :=
      he.comp ((continuous_parameter_restriction hlt).prodMk continuous_const)
    exact hg.continuous.comp (continuous_snd.comp hs)
  have hSource (j : oldMixed cap g C) (v : ball (0:ℂ) eta) :
      gamma j v∈(charts j).source := (hControl v j).2.1
  let delta (j : oldMixed cap g C) : ℤ :=
    actualChartOrientationGauge oX (charts j) (gamma j zero)
  let mu (j : oldMixed cap g C) : ℤ := delta j*nu j
  have hGauge (j : oldMixed cap g C) :=
    computed_chart_gauge_on_ball oX (charts j) eta heta (gamma j) (hGamma j) (hSource j)
  refine ⟨eta,heta,hlt,charts,nu,hOld,delta,mu,?_,?_,?_,?_⟩
  · intro j
    exact ⟨(hGauge j).1,integer_units_mul (delta j) (nu j) (hGauge j).1 (hNu j),rfl,rfl⟩
  · intro j
    exact ⟨hGamma j,hSource j⟩
  · intro v j
    exact (hGauge j).2 v
  · intro ao κ hao hao1 hκ hκao hprotected hmask cSphere β δ a b hP v j
    let qL := lowerSource es v j
    let qU := upperSource es v j
    let S := selectedSphere cSphere G χ κ β δ a b v.val
    obtain ⟨_hNormL,_hNormU,_hcoordL,_hcoordU,_hHeightL,_hHeightU,_hGermL,_hGermU,
      hL,hU,hNativeL,hNativeU⟩ :=
      hEndpoint ao κ hao hao1 hκ hκao hprotected hmask cSphere β δ a b hP v j
    have hBridge := actual_native_chart_global_sign_bridge X oX (charts j)
    refine ⟨hL,hU,?_,?_⟩
    · intro u w hpositive
      have hn := hNativeL u w hpositive
      have hc : S qL∈(charts j).source := by
        have hphysical : S qL=gamma j v := hL
        exact hphysical.symm ▸ hSource j v
      have hGaugeL : actualChartOrientationGauge oX (charts j) (S qL)=delta j :=
        (congrArg (actualChartOrientationGauge oX (charts j)) hL).trans ((hGauge j).2 v)
      refine ⟨hn,?_⟩
      calc
        orientedSpherePlaneCoefficient oX S g qL (es v j).val.2 hL u w=
            actualChartOrientationGauge oX (charts j) (S qL) *
              nativeChartSphereFrameCoefficient (charts j) S g qL (es v j).val.2 hL u w :=
          hBridge.2.2 S g qL (es v j).val.2 hL hc u w
        _=delta j * (-nu j) := by rw [hGaugeL,hn]
        _= -mu j := mul_neg (delta j) (nu j)
    · intro u w hpositive
      have hn := hNativeU u w hpositive
      have hc : S qU∈(charts j).source := by
        have hphysical : S qU=gamma j (negParameter v) := hU
        exact hphysical.symm ▸ hSource j (negParameter v)
      have hGaugeU : actualChartOrientationGauge oX (charts j) (S qU)=delta j :=
        (congrArg (actualChartOrientationGauge oX (charts j)) hU).trans
          ((hGauge j).2 (negParameter v))
      refine ⟨hn,?_⟩
      calc
        orientedSpherePlaneCoefficient oX S g qU (es (negParameter v) j).val.2 hU u w=
            actualChartOrientationGauge oX (charts j) (S qU) *
              nativeChartSphereFrameCoefficient (charts j) S g qU
                (es (negParameter v) j).val.2 hU u w :=
          hBridge.2.2 S g qU (es (negParameter v) j).val.2 hU hc u w
        _=delta j*nu j := by rw [hGaugeU,hn]
        _=mu j := rfl

end Poincare4D.ActualMaskedResidualGlobalSigns
#print axioms Poincare4D.ActualMaskedResidualGlobalSigns.maskedResidualGlobalSignsTarget_holds
