import NativeSpherePunctureLiteral

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeSpherePunctureChart
open Set Function Metric
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (equalSetChartedSpace cellBoundary3_set_eq_sphere)

private theorem transport_puncture
    (A B : Set (EuclideanSpace ℝ (Fin 3))) (h : A = B)
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B]
    (hB : ∀ p : B,
      ∃ e : PartialDiffeomorph SphereModel IPlane B ℂ ∞,
        e.source = {p}ᶜ ∧ e.target = univ ∧
        ContMDiff IPlane SphereModel ∞ e.symm ∧
        ∀ z : ℂ, Injective (mfderiv IPlane SphereModel e.symm z)) :
    letI := equalSetChartedSpace (H := EuclideanSpace ℝ (Fin 2)) h
    ∀ p : A, ∃ e : PartialDiffeomorph SphereModel IPlane A ℂ ∞,
      e.source = {p}ᶜ ∧ e.target = univ ∧
      ContMDiff IPlane SphereModel ∞ e.symm ∧
      ∀ z : ℂ, Injective (mfderiv IPlane SphereModel e.symm z) := by
  subst B
  exact hB

theorem actual_native_sphere_puncture : nativeSpherePunctureTarget := by
  apply transport_puncture _ _ cellBoundary3_set_eq_sphere
  intro p
  let a : PartialDiffeomorph SphereModel SphereModel
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (EuclideanSpace ℝ (Fin 2)) ∞ :=
    { toPartialEquiv := (chartAt (EuclideanSpace ℝ (Fin 2)) (-p)).toPartialEquiv
      open_source := (chartAt (EuclideanSpace ℝ (Fin 2)) (-p)).open_source
      open_target := (chartAt (EuclideanSpace ℝ (Fin 2)) (-p)).open_target
      contMDiffOn_toFun := contMDiffOn_chart
      contMDiffOn_invFun := contMDiffOn_chart_symm }
  have ha : a.source = {p}ᶜ := by
    change (stereographic' 2 (-(-p))).source = {p}ᶜ
    simp
  have hb : a.target = univ := by
    change (stereographic' 2 (-(-p))).target = univ
    simp
  let L := Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv
  let e := a.trans L.toDiffeomorph.toPartialDiffeomorph
  have hsource : e.source = {p}ᶜ := by
    change a.source ∩ a ⁻¹' univ = {p}ᶜ
    simpa using ha
  have htarget : e.target = univ := by
    change univ ∩ L.symm ⁻¹' a.target = univ
    rw [hb]
    simp
  refine ⟨e, hsource, htarget, ?_, ?_⟩
  · apply contMDiffOn_univ.mp
    simpa only [show e.symm.source = e.target from rfl, htarget] using e.symm.contMDiffOn
  · intro z
    have hz : z ∈ e.symm.source := by
      change z ∈ e.target
      rw [htarget]
      exact mem_univ z
    exact ((PartialDiffeomorph.isLocalDiffeomorphAt IPlane SphereModel ∞ e.symm hz).mfderivToContinuousLinearEquiv (by simp)).injective

theorem actual_native_sphere_puncture_literal : nativeSpherePunctureLiteralTarget :=
  nativeSpherePuncture_exact.mp actual_native_sphere_puncture

end Poincare4D.ActualNativeSpherePunctureChart
#print axioms Poincare4D.ActualNativeSpherePunctureChart.actual_native_sphere_puncture
#print axioms Poincare4D.ActualNativeSpherePunctureChart.actual_native_sphere_puncture_literal
