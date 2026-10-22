import ActualRelativeZeroSmoothing

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothZeroExtension
open DifferentialGeometry.Topology ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualIntegerFramingObstruction ActualWholeWhitneyBoundarySection ActualWholeBoundaryInteger
open ActualSmoothPrescribedBoundaryGerm WholeWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Complete exact frozen conditional zero-extension producer. The actual zero
input is used through the sealed continuous equivalence; the actual smooth germ
is preserved as a quotient section on a produced OPEN whole-frontier room. -/
theorem smoothZeroExtensionTarget_holds : smoothZeroExtensionTarget := by
  intro X _ _ _ _ d hd e he sigma D u U hU hfront hu hn hb hz
  obtain ⟨h,hh,hKn,V,hV,hfrontV,hVU,hfix⟩ :=
    actual_zero_smooth_relative_coefficient he D u U hU hfront hu hb hz
  let C := D.coordinates
  let v := nativeFromCoefficient C h
  let Ω : Set ℂ := (C.room.omega : Set ℂ) ∩ {z | h z≠0}
  have hΩ : IsOpen Ω := C.room.omega.isOpen.inter (isOpen_ne_fun hh.continuous continuous_const)
  have hKΩ : complexLens⊆Ω := fun z hz => ⟨C.room.contains hz,hKn z hz⟩
  have hv : ContMDiffOn IPlane JFour.tangent ∞
      (fun z => (⟨d z,v z⟩ : TangentBundle JFour X)) Ω := by
    intro z hz
    exact (nativeFromCoefficient_smoothAt C h hh ⟨z,hz.1⟩).contMDiffWithinAt
  have hvn : ∀ z∈Ω,(Submodule.Quotient.mk (v z) : DiskNormalQuotient d z)≠0 := by
    intro z hz he
    have hc := nativeFromCoefficient_value C h ⟨z,hz.1⟩
    rw [he,map_zero] at hc
    exact hz.2 hc.symm
  have hVΩ : V⊆Ω := by
    intro z hzV
    have hzU := hVU (subset_closure hzV)
    refine ⟨hzU.2,?_⟩
    intro he
    apply hn z hzU.1
    apply (basisCoordinate (C.basis ⟨z,hzU.2⟩)).injective
    rw [map_zero]
    exact (originalCoefficient_on_room C u ⟨z,hzU.2⟩).symm.trans
      ((hfix (subset_closure hzV)).symm.trans he)
  refine ⟨Ω,hΩ,hKΩ,v,hv,hvn,V,hV,hfrontV,?_,?_⟩
  · intro z hzV
    exact ⟨(hVU (subset_closure hzV)).1,hVΩ hzV⟩
  · intro z hzV
    have hzC := (hVΩ hzV).1
    apply (basisCoordinate (C.basis ⟨z,hzC⟩)).injective
    exact (nativeFromCoefficient_value C h ⟨z,hzC⟩).trans
      ((hfix (subset_closure hzV)).trans (originalCoefficient_on_room C u ⟨z,hzC⟩))

end Poincare4D.ActualSmoothZeroExtension
