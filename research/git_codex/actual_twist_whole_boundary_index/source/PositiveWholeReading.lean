import WholeBoundaryIndexTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualTwistWholeBoundaryIndex
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding ActualWholePatchQuotient
open ActualPositiveBoundaryTwist RectangleExcisionTakeover

def mirroredReading (R : Plane→Four→L[ℝ]ℂ) (q : Plane) : Four→L[ℝ]ℂ :=
  (-Complex.conjCLE.toContinuousLinearMap).comp ((R q).comp T)

@[simp] theorem mirroredReading_apply (R : Plane→Four→L[ℝ]ℂ) (q : Plane) (w : Four) :
    mirroredReading R q w= -(starRingEnd ℂ) (R q (T w)) := rfl

@[simp] theorem mirroredReading_e1 (R : Plane→Four→L[ℝ]ℂ) (q : Plane) :
    mirroredReading R q ClosedBoundaryTwistPatch.e1=
      (starRingEnd ℂ) (R q ClosedBoundaryTwistPatch.e1) := by
  simp

theorem complexify_C (p : Plane) :
    complexify (C p)= -(starRingEnd ℂ) (complexify p) := by
  apply Complex.ext <;> simp [complexify,Complex.equivRealProdCLM_symm_apply]

theorem mirroredReading_continuous {R : Plane→Four→L[ℝ]ℂ}
    (hc : ContinuousOn R ClosedBoundaryTwistPatch.rectangle) :
    ContinuousOn (mirroredReading R) ClosedBoundaryTwistPatch.rectangle := by
  have h : Continuous (fun A : Four→L[ℝ]ℂ =>
      (-Complex.conjCLE.toContinuousLinearMap).comp (A.comp T)) := by fun_prop
  exact h.comp_continuousOn hc

theorem mirroredReading_kernel {τ : ℝ} {R : Plane→Four→L[ℝ]ℂ}
    (hR : WholeCoordinates τ R) (q : Plane) (hq : q∈ClosedBoundaryTwistPatch.rectangle) :
    (mirroredReading R q).ker=(fderiv ℝ Fplus q).range := by
  ext w
  change -(starRingEnd ℂ) (R q (T w))=0 ↔ w∈(fderiv ℝ Fplus q).range
  have hc : ∀ z : ℂ, -(starRingEnd ℂ) z=0 ↔ z=0 := by intro z; simp
  rw [hc]
  change T w∈(R q).ker ↔ _
  rw [(hR.2.1 q hq).1]
  simpa using (range_transport q (T w)).symm

theorem mirroredReading_surjective {τ : ℝ} {R : Plane→Four→L[ℝ]ℂ}
    (hR : WholeCoordinates τ R) (q : Plane) (hq : q∈ClosedBoundaryTwistPatch.rectangle) :
    Surjective (mirroredReading R q) := by
  intro z
  obtain ⟨w,hw⟩ := (hR.2.1 q hq).2.1 (-(starRingEnd ℂ) z)
  refine ⟨T w,?_⟩
  simp [hw]

def mirroredQuotientReading {τ : ℝ} {R : Plane→Four→L[ℝ]ℂ}
    (hR : WholeCoordinates τ R) (q : Plane) (hq : q∈ClosedBoundaryTwistPatch.rectangle) :
    Qplus q→L[ℝ]ℂ :=
  (fderiv ℝ Fplus q).range.liftQL (mirroredReading R q)
    (le_of_eq (mirroredReading_kernel hR q hq).symm)

theorem mirroredQuotientReading_bijective {τ : ℝ} {R : Plane→Four→L[ℝ]ℂ}
    (hR : WholeCoordinates τ R) (q : Plane) (hq : q∈ClosedBoundaryTwistPatch.rectangle) :
    Bijective (mirroredQuotientReading hR q hq) := by
  constructor
  · apply (mirroredQuotientReading hR q hq).toLinearMap.ker_eq_bot.mp
    ext x
    refine Submodule.Quotient.induction_on _ x ?_
    intro w
    change mirroredReading R q w=0 ↔ (Submodule.Quotient.mk w : Qplus q)=0
    rw [Submodule.Quotient.mk_eq_zero,←mirroredReading_kernel hR q hq]
    rfl
  · intro z
    obtain ⟨w,hw⟩ := mirroredReading_surjective hR q hq z
    exact ⟨Submodule.Quotient.mk w,hw⟩

def mirroredQuotientEquiv {τ : ℝ} {R : Plane→Four→L[ℝ]ℂ}
    (hR : WholeCoordinates τ R) (q : Plane) (hq : q∈ClosedBoundaryTwistPatch.rectangle) :
    Qplus q ≃L[ℝ]ℂ := by
  letI : IsClosed ((fderiv ℝ Fplus q).range : Set Four) :=
    (fderiv ℝ Fplus q).range.closed_of_finiteDimensional
  exact (LinearEquiv.ofBijective (mirroredQuotientReading hR q hq).toLinearMap
    (mirroredQuotientReading_bijective hR q hq)).toContinuousLinearEquiv

@[simp] theorem mirroredQuotientEquiv_mk {τ : ℝ} {R : Plane→Four→L[ℝ]ℂ}
    (hR : WholeCoordinates τ R) (q : Plane) (hq : q∈ClosedBoundaryTwistPatch.rectangle) (w : Four) :
    mirroredQuotientEquiv hR q hq (Submodule.Quotient.mk w)=mirroredReading R q w := rfl

theorem positiveWholeCoordinates {τ : ℝ} {R : Plane→Four→L[ℝ]ℂ}
    (hR : WholeCoordinates τ R) : PositiveWholeCoordinates τ (mirroredReading R) := by
  refine ⟨mirroredReading_continuous hR.1,?_,?_⟩
  · intro q hq
    exact ⟨mirroredReading_kernel hR q hq,mirroredReading_surjective hR q hq,
      mirroredQuotientEquiv hR q hq,mirroredQuotientEquiv_mk hR q hq⟩
  · intro w
    rw [mirroredReading_apply,hR.2.2.1 (T w)]
    exact (complexify_C _).symm
end Poincare4D.ActualTwistWholeBoundaryIndex
