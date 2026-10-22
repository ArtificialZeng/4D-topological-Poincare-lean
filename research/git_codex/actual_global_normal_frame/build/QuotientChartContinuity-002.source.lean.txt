import GlobalNormalFrameTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalNormalFrame
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualQuotientSectionLifting
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The two suppliers use the SAME literal canonical quotient CLE. Different
continuity proofs and chart-domain proofs do not change the linear map. -/
theorem patchCoordinates_eq_chartQuotientCoordinates {d : ℂ→X} {x : ℂ}
    (hd : ContMDiff IPlane JFour ∞ d) (C : ImmersionChart d x)
    (z : ℂ) (hz : z-x∈ball 0 C.radius) :
    patchCoordinates hd C z hz=chartQuotientCoordinates hd C z hz := by
  rfl

/-- Actual total-space continuity implies coordinate continuity in EVERY
actual immersion chart, using its genuine quotient trivialization. -/
theorem quotient_section_continuous_in_every_chart {d : ℂ→X}
    (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (σ : ∀ z : S, DiskNormalQuotient d z)
    (hσ : Continuous (fun z : S=> (⟨z,σ z⟩ : NormalTotal d S))) :
    QuotientSectionContinuousInCharts d hd S σ := by
  intro x C
  let e := normalTrivialization hd C S
  let f : chartPatch C S→NormalTotal d S := fun z=>⟨z.val,σ z.val⟩
  have hf : Continuous f := hσ.comp continuous_subtype_val
  have hs : ∀ z : chartPatch C S, f z∈e.source := by
    intro z
    apply e.mem_source.mpr
    exact z.property
  have hc : Continuous (fun z : chartPatch C S=>(e (f z)).2) :=
    (e.continuousOn.comp_continuous hf hs).snd
  apply hc.congr
  intro z
  have hz : (z.val : ℂ)-x∈ball 0 C.radius := z.property
  change (if h : (z.val : ℂ)-x∈ball 0 C.radius then
    patchCoordinates hd C z.val h (σ z.val) else 0)=_
  rw [dite_eq_left hz,patchCoordinates_eq_chartQuotientCoordinates]

end Poincare4D.ActualGlobalNormalFrame
