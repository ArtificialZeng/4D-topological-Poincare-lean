import UnitCapRectangleTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualUnitCapPrescribedSection ActualUnitCapNativeBottomCoordinates ActualIntegerFrequencyQuotient
open ActualDoublePointNormalForm

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

def rectA (L : UnitCapIntegerInsertionData E m caller) (q : Rect) :
    ActualUnitCapNativeBottomCoordinates.Four ≃L[ℝ] TangentSpace JFour (L.capNew (rectSource L q)) :=
  (chartJet L q.val (L.rectangle_in q.property)).trans (tangentTransport (rectBaseEq L q))

lemma rectA_actual (L : UnitCapIntegerInsertionData E m caller) (q : Rect) (v : ActualUnitCapNativeBottomCoordinates.Four) :
    rectA L q v=tangentTransport (rectBaseEq L q)
      (mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart (rectPoint L q) v) := rfl

lemma rectA_native (L : UnitCapIntegerInsertionData E m caller) (q : Rect) (v : ActualUnitCapNativeBottomCoordinates.Four) :
    (show Native from rectA L q v)=chartJet L q.val (L.rectangle_in q.property) v :=
  transport_apply (rectBaseEq L q) _

lemma rectA_inverse_native (L : UnitCapIntegerInsertionData E m caller) (q : Rect)
    (v : TangentSpace JFour (L.capNew (rectSource L q))) :
    (rectA L q).symm v=(chartJet L q.val (L.rectangle_in q.property)).symm v := by
  change (chartJet L q.val (L.rectangle_in q.property)).symm
    ((tangentTransport (rectBaseEq L q)).symm v)=_
  exact congrArg (chartJet L q.val (L.rectangle_in q.property)).symm (transport_symm_native (rectBaseEq L q) v)

lemma rectA_inverse_actual (L : UnitCapIntegerInsertionData E m caller) (q : Rect)
    (v : TangentSpace JFour (L.capNew (rectSource L q))) :
    (rectA L q).symm v=mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm
      (L.capNew (rectSource L q)) v := by
  calc
    _ = (chartJet L q.val (L.rectangle_in q.property)).symm v := rectA_inverse_native L q v
    _ = mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm (E.chart (rectPoint L q)) v := rfl
    _ = _ := congrArg (fun x : X=>(show Native →L[ℝ] ActualUnitCapNativeBottomCoordinates.Four from
      mfderiv JFour ActualUnitPolarTwistPatch.sourceModel E.chart.symm x) v) (rectBaseEq L q)

lemma rect_source_chart (L : UnitCapIntegerInsertionData E m caller) (q : Rect) :
    L.sourceChart q.val=rectSource L q := L.source_formula _

lemma rect_reading_kernel (L : UnitCapIntegerInsertionData E m caller) (q : Rect) :
    (readingOperator L q.val (L.rectangle_in q.property)).ker=
      (show ℂ →L[ℝ] Native from mfderiv IPlane JFour L.capNew (rectSource L q)).range := by
  have h := reading_kernel_source L q.val (L.rectangle_in q.property) q.property.2.1
  exact h.trans (congrArg (fun z : ℂ=>(show ℂ →L[ℝ] Native from mfderiv IPlane JFour L.capNew z).range)
    (rect_source_chart L q))

def rectQuotient (L : UnitCapIntegerInsertionData E m caller) (q : Rect) :
    DiskNormalQuotient L.capNew (rectSource L q) →ₗ[ℝ] ℂ :=
  (mfderiv IPlane JFour L.capNew (rectSource L q)).range.liftQ
    (readingOperator L q.val (L.rectangle_in q.property)).toLinearMap
    (le_of_eq (rect_reading_kernel L q).symm)

lemma rectQuotient_mk (L : UnitCapIntegerInsertionData E m caller) (q : Rect) (v : Native) :
    rectQuotient L q (Submodule.Quotient.mk v)=multiReading m q.val
      ((chartJet L q.val (L.rectangle_in q.property)).symm v) := rfl

lemma rectQuotient_bijective (L : UnitCapIntegerInsertionData E m caller) (q : Rect) : Bijective (rectQuotient L q) := by
  constructor
  · apply (rectQuotient L q).ker_eq_bot.mp
    ext x
    refine Submodule.Quotient.induction_on _ x ?_
    intro v
    change readingOperator L q.val (L.rectangle_in q.property) v=0 ↔
      (Submodule.Quotient.mk v : DiskNormalQuotient L.capNew (rectSource L q))=0
    rw [Submodule.Quotient.mk_eq_zero,←rect_reading_kernel L q]
    rfl
  · intro w
    refine ⟨Submodule.Quotient.mk (chartJet L q.val (L.rectangle_in q.property) (multiRightInverse m q.val w)),?_⟩
    rw [rectQuotient_mk,ContinuousLinearEquiv.symm_apply_apply]
    exact DFunLike.congr_fun (multi_right_inverse m q.val q.property.2.1) w

def rectQ (L : UnitCapIntegerInsertionData E m caller) (q : Rect) :
    DiskNormalQuotient L.capNew (rectSource L q) ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofBijective (rectQuotient L q) (rectQuotient_bijective L q)

lemma rectQ_mk (L : UnitCapIntegerInsertionData E m caller) (q : Rect)
    (v : TangentSpace JFour (L.capNew (rectSource L q))) :
    rectQ L q (Submodule.Quotient.mk v)=multiReading m q.val ((rectA L q).symm v) := by
  exact congrArg (multiReading m q.val) (rectA_inverse_native L q v).symm

lemma rectQ_symm (L : UnitCapIntegerInsertionData E m caller) (q : Rect) (w : ℂ) :
    (rectQ L q).symm w=Submodule.Quotient.mk (rectA L q (multiRightInverse m q.val w)) := by
  apply (rectQ L q).injective
  rw [LinearEquiv.apply_symm_apply,rectQ_mk,ContinuousLinearEquiv.symm_apply_apply]
  exact (DFunLike.congr_fun (multi_right_inverse m q.val q.property.2.1) w).symm
end Poincare4D.ActualUnitCapNativeRectangleCoordinates
#print axioms Poincare4D.ActualUnitCapNativeRectangleCoordinates.rectQ_symm
