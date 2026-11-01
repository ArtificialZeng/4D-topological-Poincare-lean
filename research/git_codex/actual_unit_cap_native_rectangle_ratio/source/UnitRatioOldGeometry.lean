import UnitRectangleRatioTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleRatio
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualUnitCapNativeBottomCoordinates ActualUnitCapNativeRectangleCoordinates
open ActualOldBaselineNormalReading ActualDoublePointNormalForm
abbrev V4 := ActualUnitPolarTwistPatch.Four
abbrev P2 := ActualUnitCapIntegerInsertion.Plane
abbrev NV := EuclideanSpace ℝ (Fin 4)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def oldChartJet (L : UnitCapIntegerInsertionData E m caller) (q : NativeRect) : V4 ≃L[ℝ] NV :=
  (show E.chart.toOpenPartialHomeomorph.MDifferentiable ActualUnitPolarTwistPatch.sourceModel JFour from
    ⟨E.chart.mdifferentiableOn (by simp),E.chart.symm.mdifferentiableOn (by simp)⟩).mfderiv
      ((L.P.fit q.val (L.P.rectangle_in q.property)).1)

def oldA (L : UnitCapIntegerInsertionData E m caller) (q : NativeRect) :
    V4 ≃L[ℝ] TangentSpace JFour (cap (rectSource L q)) :=
  (oldChartJet L q).trans (tangentTransport (oldBaseEq L q))

lemma oldA_actual (L : UnitCapIntegerInsertionData E m caller) (q : NativeRect) (v : V4) :
    oldA L q v=tangentTransport (oldBaseEq L q)
      (mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart (oldPoint L q) v) := rfl

lemma oldA_native (L : UnitCapIntegerInsertionData E m caller) (q : NativeRect) (v : V4) :
    (show NV from oldA L q v)=oldChartJet L q v := transport_apply (oldBaseEq L q) _

/-- Actual scaled OLD baseline derivative, reusing the existing context-free
baseline linear map rather than old lens fitting or model calculus. -/
lemma old_physical_derivative (L : UnitCapIntegerInsertionData E m caller) (q : NativeRect) :
    mfderiv ActualUnitPolarTwistPatch.planeModel JFour (physicalBaseline E L.P.epsilon) q.val=
      (mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart (oldPoint L q)).comp
        ((L.P.epsilon • ContinuousLinearMap.id ℝ V4).comp baselineLinear) := by
  have hs := (L.P.fit q.val (L.P.rectangle_in q.property)).1
  have hi : MDifferentiableAt ActualUnitPolarTwistPatch.planeModel ActualUnitPolarTwistPatch.sourceModel
      (centeredScale L.P.epsilon ∘ ClosedBoundaryTwistPatch.straightBaseline) q.val :=
    ((scale_smooth L.P.epsilon).comp ActualNativeTwistFitting.baseline_smooth).contMDiff.mdifferentiableAt (by simp)
  have hB := (ActualNativeTwistFitting.baseline_smooth.differentiable (by simp) q.val).hasFDerivAt
  rw [baseline_fderiv] at hB
  have hd := (scale_hasFDerivAt L.P.epsilon (ClosedBoundaryTwistPatch.straightBaseline q.val)).comp q.val hB
  change mfderiv ActualUnitPolarTwistPatch.planeModel JFour
    (E.chart ∘ (centeredScale L.P.epsilon ∘ ClosedBoundaryTwistPatch.straightBaseline)) q.val=_
  rw [mfderiv_comp q.val (E.chart.mdifferentiableAt (by simp) hs) hi,mfderiv_eq_fderiv,hd.fderiv]
  ext v
  rfl

/-- The old cap derivative is computed from the real baseline equality on
OPEN L.V and the SAME actual source derivative CLE; no derivative success input. -/
lemma old_baseline_range (L : UnitCapIntegerInsertionData E m caller)
    (hcap : ContMDiff IPlane JFour ∞ cap) (q : NativeRect) :
    (show ℂ →L[ℝ] NV from mfderiv IPlane JFour cap (rectSource L q)).range=
      (show P2 →L[ℝ] NV from mfderiv ActualUnitPolarTwistPatch.planeModel JFour (physicalBaseline E L.P.epsilon) q.val).range := by
  have hq := L.rectangle_in q.property
  have hs := L.V_source hq
  have he : cap ∘ L.sourceChart =ᶠ[𝓝 q.val] physicalBaseline E L.P.epsilon :=
    Filter.eventuallyEq_of_mem (L.open_V.mem_nhds hq) (fun z hz=>(L.baseline z hz).symm)
  have hdEq := he.mfderiv_eq (I:=ActualUnitPolarTwistPatch.planeModel) (I':=JFour)
  have hN : (show P2 →L[ℝ] NV from mfderiv ActualUnitPolarTwistPatch.planeModel JFour (cap ∘ L.sourceChart) q.val)=
      (show P2 →L[ℝ] NV from mfderiv ActualUnitPolarTwistPatch.planeModel JFour (physicalBaseline E L.P.epsilon) q.val) :=
    hdEq.trans (by rfl)
  have hchain : (show P2 →L[ℝ] NV from mfderiv ActualUnitPolarTwistPatch.planeModel JFour (cap ∘ L.sourceChart) q.val)=
      (show ℂ →L[ℝ] NV from mfderiv IPlane JFour cap (L.sourceChart q.val)).comp
        (mfderiv ActualUnitPolarTwistPatch.planeModel IPlane L.sourceChart q.val) :=
    mfderiv_comp q.val (hcap.mdifferentiableAt (by simp)) (L.sourceChart.mdifferentiableAt (by simp) hs)
  have hD := hN.symm.trans hchain
  let DS : P2 ≃L[ℝ] ℂ :=
    (show L.sourceChart.toOpenPartialHomeomorph.MDifferentiable ActualUnitPolarTwistPatch.planeModel IPlane from
      ⟨L.sourceChart.mdifferentiableOn (by simp),L.sourceChart.symm.mdifferentiableOn (by simp)⟩).mfderiv hs
  have hsource : (show ℂ →L[ℝ] NV from mfderiv IPlane JFour cap (L.sourceChart q.val)).range=
      (show P2 →L[ℝ] NV from mfderiv ActualUnitPolarTwistPatch.planeModel JFour (physicalBaseline E L.P.epsilon) q.val).range := by
    rw [hD]
    ext v
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨w,hw⟩ := DS.surjective a
      exact ⟨w,congrArg (mfderiv IPlane JFour cap (L.sourceChart q.val)) hw⟩
    · rintro ⟨w,rfl⟩
      exact ⟨DS w,rfl⟩
  have hz := congrArg (fun z : ℂ=>(show ℂ →L[ℝ] NV from mfderiv IPlane JFour cap z).range) (rect_source_chart L q)
  exact hz.symm.trans hsource

lemma old_class_nonzero (L : UnitCapIntegerInsertionData E m caller)
    (hcap : ContMDiff IPlane JFour ∞ cap) (q : NativeRect) :
    (Submodule.Quotient.mk (oldA L q ClosedBoundaryTwistPatch.e1) : DiskNormalQuotient cap (rectSource L q))≠0 := by
  intro hz
  have hm := (Submodule.Quotient.mk_eq_zero _).mp hz
  rw [old_baseline_range L hcap q] at hm
  obtain ⟨w,hw⟩ := hm
  have hd := congrArg (fun D : P2 →L[ℝ] NV=>D w) (old_physical_derivative L q)
  have hjet : oldChartJet L q (L.P.epsilon • baselineLinear w)=oldChartJet L q ClosedBoundaryTwistPatch.e1 :=
    hd.symm.trans (hw.trans (oldA_native L q _))
  have hlin := (oldChartJet L q).injective hjet
  apply e1_not_baseline_range
  exact ⟨L.P.epsilon • w,(map_smul baselineLinear L.P.epsilon w).trans hlin⟩
end Poincare4D.ActualUnitCapNativeRectangleRatio
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.old_class_nonzero
