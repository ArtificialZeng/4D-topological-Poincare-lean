import PositiveGeometry
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualPositiveBoundaryTwist
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
@[simp] theorem C_apply (p : Plane) : C p=(-p.1,p.2) := rfl
@[simp] theorem J_apply (p : Plane) : J p=(p.1,-p.2) := rfl
@[simp] theorem C_involution (p : Plane) : C (C p)=p := by simp
@[simp] theorem J_involution (p : Plane) : J (J p)=p := by simp
theorem C_injective : Injective C := fun x y h => by simpa using congrArg C h
theorem J_bijective : Bijective J :=
  ⟨fun x y h=>by simpa using congrArg J h,fun y=>⟨J y,J_involution y⟩⟩
theorem range_transport (q : Plane) (w : Four) :
    T w∈(fderiv ℝ Fplus q).range ↔ w∈(fderiv ℝ completePatch q).range := by
  constructor
  · rintro ⟨v,hv⟩; rw [positive_fderiv] at hv; change T (fderiv ℝ completePatch q v)=T w at hv; exact ⟨v,T_injective hv⟩
  · rintro ⟨v,rfl⟩; exact ⟨v,by simp⟩
def forward (q : Plane) : ClosedBoundaryTwistPatch.Q q →ₗ[ℝ] Qplus q :=
  (fderiv ℝ completePatch q).range.liftQ
    ((fderiv ℝ Fplus q).range.mkQ.comp T.toLinearMap) (by
      intro w hw; change (Submodule.Quotient.mk (T w) : Qplus q)=0
      rw [Submodule.Quotient.mk_eq_zero]; exact (range_transport q w).mpr hw)
def backward (q : Plane) : Qplus q →ₗ[ℝ] ClosedBoundaryTwistPatch.Q q :=
  (fderiv ℝ Fplus q).range.liftQ
    ((fderiv ℝ completePatch q).range.mkQ.comp T.toLinearMap) (by
      intro w hw; change (Submodule.Quotient.mk (T w) : ClosedBoundaryTwistPatch.Q q)=0
      rw [Submodule.Quotient.mk_eq_zero]
      exact (range_transport q (T w)).mp (by simpa using hw))
def quotientTransport (q : Plane) : ClosedBoundaryTwistPatch.Q q ≃ₗ[ℝ] Qplus q :=
  { forward q with
    invFun := backward q
    left_inv := by intro x; refine Submodule.Quotient.induction_on _ x ?_; intro w; change Submodule.Quotient.mk (T (T w))=_; rw [T_involution]
    right_inv := by intro x; refine Submodule.Quotient.induction_on _ x ?_; intro w; change Submodule.Quotient.mk (T (T w))=_; rw [T_involution] }
@[simp] theorem quotientTransport_mk (q : Plane) (w : Four) :
    quotientTransport q (Submodule.Quotient.mk w)=Submodule.Quotient.mk (T w) := rfl

theorem positive_zero_iff (q : Plane) :
    (Submodule.Quotient.mk ClosedBoundaryTwistPatch.e1 : Qplus q)=0 ↔
    (Submodule.Quotient.mk ClosedBoundaryTwistPatch.e1 : ClosedBoundaryTwistPatch.Q q)=0 := by
  rw [Submodule.Quotient.mk_eq_zero,Submodule.Quotient.mk_eq_zero]
  have h := range_transport q (-ClosedBoundaryTwistPatch.e1)
  simpa using h

theorem readingPlus_e1 (q : Plane) : readingPlus q ClosedBoundaryTwistPatch.e1=sectionReadingPlus q := by
  simp [readingPlus,sectionReadingPlus,ClosedBoundaryTwistPatch.reading_e1]
theorem readingPlus_e2 (q : Plane) : readingPlus q (-ClosedBoundaryTwistPatch.e2)=(1,0) := by
  simp [readingPlus,ClosedBoundaryTwistPatch.reading_e2]
theorem readingPlus_e3 (q : Plane) : readingPlus q ClosedBoundaryTwistPatch.e3=(0,1) := by
  simp [readingPlus,ClosedBoundaryTwistPatch.reading_e3]
theorem readingPlus_kernel (q : Plane) (ha : aCoeff q≠0) :
    (readingPlus q).ker=(fderiv ℝ Fplus q).range := by
  ext w
  change C (ClosedBoundaryTwistPatch.reading q (T w))=0 ↔ w∈(fderiv ℝ Fplus q).range
  have hc : ∀ p : Plane, C p=0 ↔ p=0 := fun p=>by constructor; intro h; exact C_injective (by simpa using h); intro h; simp [h]
  rw [hc]
  change T w∈(ClosedBoundaryTwistPatch.reading q).ker ↔ _
  rw [reading_kernel q ha]
  simpa using (range_transport q (T w)).symm

theorem readingPlus_surjective (q : Plane) : Surjective (readingPlus q) := by
  intro y; obtain ⟨w,hw⟩ := reading_surjective q (C y)
  refine ⟨T w,?_⟩; simp [readingPlus,hw]
def quotientReadingPlus (q : Plane) (ha : aCoeff q≠0) : Qplus q →L[ℝ] Plane :=
  (fderiv ℝ Fplus q).range.liftQL (readingPlus q) (le_of_eq (readingPlus_kernel q ha).symm)
theorem quotientReadingPlus_bijective (q : Plane) (ha : aCoeff q≠0) : Bijective (quotientReadingPlus q ha) := by
  constructor
  · apply (quotientReadingPlus q ha).toLinearMap.ker_eq_bot.mp
    ext x; refine Submodule.Quotient.induction_on _ x ?_; intro w
    change readingPlus q w=0 ↔ (Submodule.Quotient.mk w : Qplus q)=0
    rw [Submodule.Quotient.mk_eq_zero,←readingPlus_kernel q ha]; rfl
  · intro y; obtain ⟨w,hw⟩ := readingPlus_surjective q y; exact ⟨Submodule.Quotient.mk w,hw⟩
def quotientEquivPlus (q : Plane) (ha : aCoeff q≠0) : Qplus q ≃L[ℝ] Plane := by
  letI : IsClosed ((fderiv ℝ Fplus q).range : Set Four) :=
    (fderiv ℝ Fplus q).range.closed_of_finiteDimensional
  exact (LinearEquiv.ofBijective (quotientReadingPlus q ha).toLinearMap
    (quotientReadingPlus_bijective q ha)).toContinuousLinearEquiv
@[simp] theorem quotientEquivPlus_mk (q : Plane) (ha : aCoeff q≠0) (w : Four) :
    quotientEquivPlus q ha (Submodule.Quotient.mk w)=readingPlus q w := rfl
end Poincare4D.ActualPositiveBoundaryTwist
