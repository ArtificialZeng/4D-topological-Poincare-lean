import NativePipingSimultaneousWindowsTarget
import NativePipingSimultaneousWindowsLiteral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativePipingSimultaneousWindows
open ManifoldRelativeImmersion (JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open CleanArcRealization
open CoreReembedding.ActualArcCassonTransport

/-- Both original whole-source restrictions hold simultaneously. The inverse
read places the lens coordinates in the final smaller chart source. -/
theorem nativePipingSimultaneousWindowsTarget_holds : nativePipingSimultaneousWindowsTarget := by
  intro X _ _ _ _ β hβ γ σ V d hV hVσ hTV hσγ hdS hdT hdRead hFiber D hAxis hPlane
    R g hg a₀ b₀ ha₀ hb₀ haBall hbBall hab g₀ g₁ hga hgb hstart hexit hcenter₀ hcenter₁ hcap
  obtain ⟨W,hWS,hWT,hWF,hWI,hWPlane,hWAxis,hLens⟩ :=
    ActualNativePipingFullLensWindow.nativePipingFullLensWindowTarget_holds
      X β hβ γ σ V d hV hVσ hTV hσγ hdS hdT hdRead hFiber D hAxis hPlane
  have hstartW : ((fun w => W (startAxis w)) =ᶠ[𝓝 0] g₀) := by
    simpa only [hWF] using hstart
  have hexitW : ((fun z => W (exitAxis z)) =ᶠ[𝓝 0] g₁) := by
    simpa only [hWF] using hexit
  have hcenterW₀ : ∀ x ∈ closedBall (0 : ℂ) R, g x = W (axis 0) → x = a₀.symm 0 := by
    simpa only [hWF] using hcenter₀
  have hcenterW₁ : ∀ x ∈ closedBall (0 : ℂ) R, g x = W (axis 1) → x = b₀.symm 0 := by
    simpa only [hWF] using hcenter₁
  have hcapW : ∀ t ∈ Ioo (0 : ℝ) 1, W (axis t) ∉ g '' closedBall (0 : ℂ) R := by
    simpa only [hWF] using hcap
  obtain ⟨a,b,E,hES,hET,haF,hbF,haI,hbI,hEF,hEI,ha0,hb0,haS,hbS,haR,hbR,
    habE,hEAxis,hCap,hA,hB⟩ :=
    ActualNativePipingCompactCapCharts.nativePipingCompactCapChartsTarget_holds
      X R g hg a₀ b₀ ha₀ hb₀ haBall hbBall hab W (fun t ht => (hWAxis t ht).1)
      g₀ g₁ hga hgb hstartW hexitW hcenterW₀ hcenterW₁ hcapW
  refine ⟨a,b,E,hES.trans hWS,hET.trans hWT,haF,hbF,haI,hbI,
    hEF.trans hWF,hEI.trans hWI,ha0,hb0,haS,hbS,haR,hbR,habE,?_,hCap,hA,hB,?_,?_⟩
  · intro t ht
    have hv : E (axis t) = β (γ t) :=
      (congrFun hEF (axis t)).trans (hWAxis t ht).2.1
    exact ⟨hEAxis t ht,hv,hv ▸ E.left_inv (hEAxis t ht)⟩
  · simpa only [hEF] using hWPlane
  · intro z hz hzE
    obtain ⟨hzV,v,hvV,hvre,hσv,hvW,hβv⟩ := hLens z hz (hET hzE)
    have hInv : E.symm (β z) = (v,0) := by
      rw [hEI,hβv]
      exact W.left_inv hvW
    have hvE : (v,0) ∈ E.source := by
      exact hInv ▸ E.map_target hzE
    exact ⟨hzV,v,hvV,hvre,hσv,hvE,hβv.trans (congrFun hEF (v,0)).symm⟩

end Poincare4D.ActualNativePipingSimultaneousWindows
#print axioms Poincare4D.ActualNativePipingSimultaneousWindows.nativePipingSimultaneousWindowsTarget_holds
