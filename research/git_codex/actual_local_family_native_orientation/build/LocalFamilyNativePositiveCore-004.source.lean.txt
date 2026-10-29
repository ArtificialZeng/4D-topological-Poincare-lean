import NativeTangentCoordinateCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualLocalFamilyNativeOrientation
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open GlobalPlumbingInteriorAtlas (ambientEquiv)

/-- Transport positive ACTUAL physical changes through the SAME exp/log
half-space charts to the SAME native tangent trivializations. -/
theorem localFamilyNativePositive_from_model
    (hModel : halfModelCoordinatePositiveTarget) : localFamilyNativePositiveTarget := by
  intro M _ _ ι src map h hPhysical
  let := lChartedSpace h
  let := lIsManifold h
  intro p x hx
  let i := (h.cover x).choose
  let j := (h.cover p).choose
  obtain ⟨τ,_hτSmooth,hτEq,hτPositive⟩ := hPhysical i j
  let y := (extChartAt (𝓡∂ 4) x) x
  have hxChart : x∈(chartAt (EuclideanHalfSpace 4) p).source := by
    exact Eq.mp (congrArg (fun U : Set M => x∈U)
      (TangentBundle.trivializationAt_baseSet (I := 𝓡∂ 4) p)) hx
  have hyTarget : y∈(extChartAt (𝓡∂ 4) x).target :=
    (extChartAt (𝓡∂ 4) x).map_source (mem_extChartAt_source x)
  have hyRange : y∈range (𝓡∂ 4) := by
    exact ⟨(chartAt (EuclideanHalfSpace 4) x) x,rfl⟩
  have hpre : (extChartAt (𝓡∂ 4) x).symm ⁻¹'
      (chartAt (EuclideanHalfSpace 4) p).source ∈ 𝓝 y := by
    apply (continuousAt_extChartAt_symm x).preimage_mem_nhds
    simpa only [y,(extChartAt (𝓡∂ 4) x).left_inv (mem_extChartAt_source x)] using
      (chartAt (EuclideanHalfSpace 4) p).open_source.mem_nhds hxChart
  have hSource : ∀ z : E4,z∈range (𝓡∂ 4) →
      z∈(extChartAt (𝓡∂ 4) x).target →
      (extChartAt (𝓡∂ 4) x).symm z∈(chartAt (EuclideanHalfSpace 4) p).source →
      (𝓡∂ 4).symm z∈((lHalfChart h i).symm ≫ₕ lHalfChart h j).source := by
    intro z _hzRange hzTarget hzPre
    rw [extChartAt_target] at hzTarget
    change (𝓡∂ 4).symm z∈((chartAt (EuclideanHalfSpace 4) x).symm ≫ₕ
      chartAt (EuclideanHalfSpace 4) p).source
    refine ⟨hzTarget.1,?_⟩
    simpa only [extChartAt_coe_symm,Function.comp_apply,
      OpenPartialHomeomorph.symm_symm,mem_preimage] using hzPre
  have hyPre : (extChartAt (𝓡∂ 4) x).symm y∈(chartAt (EuclideanHalfSpace 4) p).source := by
    simpa only [y,(extChartAt (𝓡∂ 4) x).left_inv (mem_extChartAt_source x)] using hxChart
  have hAt := lTransition_eq h i j τ hτEq (hSource y hyRange hyTarget hyPre) hyRange
  have hyPositive : 0 < y 0 := hAt.2.1
  have hPhysicalPoint := hAt.2.2
  have hPositive := hτPositive _ hPhysicalPoint
  have hDiff : DifferentiableAt ℝ τ (ambientEquiv.symm (logMap y)) := by
    by_contra hn
    rw [fderiv_zero_of_not_differentiableAt hn] at hPositive
    simp at hPositive
  have hAnalytic := hModel τ y hyPositive hDiff hPositive
  let F : E4 → E4 := (extChartAt (𝓡∂ 4) p) ∘ (extChartAt (𝓡∂ 4) x).symm
  let G : E4 → E4 := fun z => expMap (ambientEquiv (τ (ambientEquiv.symm (logMap z))))
  have hFG : F =ᶠ[𝓝[range (𝓡∂ 4)] y] G := by
    filter_upwards [self_mem_nhdsWithin,
      extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 4) x,
      Filter.mem_of_superset (show (extChartAt (𝓡∂ 4) x).symm ⁻¹'
        (chartAt (EuclideanHalfSpace 4) p).source ∈ 𝓝[range (𝓡∂ 4)] y from
          nhdsWithin_le_nhds hpre) (fun z hz => hz)] with z hzRange hzTarget hzPre
    have hf := (lTransition_eq h i j τ hτEq (hSource z hzRange hzTarget hzPre) hzRange).1
    have hi : lHalfChart h i = chartAt (EuclideanHalfSpace 4) x := rfl
    have hj : lHalfChart h j = chartAt (EuclideanHalfSpace 4) p := rfl
    rw [hi,hj] at hf
    simpa only [F,G,extChartAt_coe,extChartAt_coe_symm,Function.comp_apply,
      OpenPartialHomeomorph.trans_apply] using hf
  have hRangeNhds : range (𝓡∂ 4)∈𝓝 y := by
    have hopen : IsOpen {z : E4 | 0 < z 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).continuous
    apply Filter.mem_of_superset (hopen.mem_nhds hyPositive)
    intro z hz
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact le_of_lt (show (0:ℝ) < z 0 from hz)
  rw [tangent_chart_det_eq_fderivWithin]
  change 0 < LinearMap.det (fderivWithin ℝ F (range (𝓡∂ 4)) y).toLinearMap
  rw [hFG.fderivWithin_eq_of_mem hyRange,fderivWithin_of_mem_nhds hRangeNhds]
  exact hAnalytic

end Poincare4D.ActualLocalFamilyNativeOrientation
#print axioms Poincare4D.ActualLocalFamilyNativeOrientation.localFamilyNativePositive_from_model
