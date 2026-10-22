import SmoothNormalTransition

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualNormalTransition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Smoothness of the ACTUAL atlas transition over an open source manifold.
The canonical quotient topology and derivative trivializations are unchanged. -/
theorem quotient_coordChange_contMDiffOn {d : ℂ → X} {x y : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x) (F : ImmersionChart d y)
    (Ω : Opens ℂ) :
    letI : ChartedSpace ℂ (Ω : Set ℂ) := inferInstanceAs (ChartedSpace ℂ Ω)
    ContMDiffOn IPlane 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
      (fun z => ((normalTrivialization hd C (Ω : Set ℂ)).coordChangeL ℝ
        (normalTrivialization hd F (Ω : Set ℂ)) z : ℂ →L[ℝ] ℂ))
      (normalPatch C (Ω : Set ℂ) ∩ normalPatch F (Ω : Set ℂ)) := by
  letI : ChartedSpace ℂ (Ω : Set ℂ) := inferInstanceAs (ChartedSpace ℂ Ω)
  intro z hz
  have hlocal : ContMDiffAt IPlane 𝓘(ℝ, ℂ →L[ℝ] ℂ) ∞
      (fun w : (Ω : Set ℂ) => ambientNormalChange C F w) z := by
    exact contMDiffAt_subtype_iff.mpr (ambientNormalChange_contMDiffAt hd C F z hz.1 hz.2)
  have heq : (fun w => ((normalTrivialization hd C (Ω : Set ℂ)).coordChangeL ℝ
      (normalTrivialization hd F (Ω : Set ℂ)) w : ℂ →L[ℝ] ℂ)) =ᶠ[𝓝 z]
      (fun w : (Ω : Set ℂ) => ambientNormalChange C F w) := by
    filter_upwards [((normalPatch_open C (Ω : Set ℂ)).inter
      (normalPatch_open F (Ω : Set ℂ))).mem_nhds hz] with w hw
    rw [ambientNormalChange_eq C F w hw.1 hw.2]
    apply ContinuousLinearMap.ext
    intro a
    exact normalTrivialization_change hd C F (Ω : Set ℂ) w hw.1 hw.2 a
  exact (hlocal.congr_of_eventuallyEq heq).contMDiffWithinAt

/-- The genuine Mathlib C-infinity mixin is DERIVED for the honest bundle classes. -/
theorem quotient_contMDiffVectorBundle {d : ℂ → X}
    (hd : ContMDiff IPlane JFour ∞ d) (Ω : Opens ℂ)
    (C : ∀ z : Ω, ImmersionChart d z) :
    letI : ChartedSpace ℂ (Ω : Set ℂ) := inferInstanceAs (ChartedSpace ℂ Ω)
    letI := normalFiberBundle hd (Ω : Set ℂ) C
    letI := normalVectorBundle hd (Ω : Set ℂ) C
    ContMDiffVectorBundle ∞ ℂ (NormalFiber d (Ω : Set ℂ)) IPlane := by
  letI : ChartedSpace ℂ (Ω : Set ℂ) := inferInstanceAs (ChartedSpace ℂ Ω)
  letI := normalFiberBundle hd (Ω : Set ℂ) C
  letI := normalVectorBundle hd (Ω : Set ℂ) C
  constructor
  intro e f he hf
  obtain ⟨x,rfl⟩ := he.out
  obtain ⟨y,rfl⟩ := hf.out
  exact quotient_coordChange_contMDiffOn hd (C x) (C y) Ω

end Poincare4D.ActualSmoothNormalQuotientBundle
#print axioms Poincare4D.ActualSmoothNormalQuotientBundle.quotient_contMDiffVectorBundle
