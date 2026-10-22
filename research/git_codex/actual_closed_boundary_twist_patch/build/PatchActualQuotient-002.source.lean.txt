import PatchQuotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ClosedBoundaryTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip

def quotientReading (q : Plane) (ha : aCoeff q≠0) : Q q →L[ℝ] Plane :=
  (fderiv ℝ completePatch q).range.liftQL (reading q) (le_of_eq (reading_kernel q ha).symm)

theorem quotientReading_bijective (q : Plane) (ha : aCoeff q≠0) : Bijective (quotientReading q ha) := by
  constructor
  · apply (quotientReading q ha).toLinearMap.ker_eq_bot.mp
    ext x
    refine Submodule.Quotient.induction_on _ x ?_
    intro w
    change reading q w=0 ↔ (Submodule.Quotient.mk w : Q q)=0
    rw [Submodule.Quotient.mk_eq_zero,←reading_kernel q ha]
    rfl
  · intro y
    obtain ⟨w,hw⟩ := reading_surjective q y
    exact ⟨Submodule.Quotient.mk w,hw⟩

def quotientEquiv (q : Plane) (ha : aCoeff q≠0) : Q q ≃L[ℝ] Plane := by
  letI : IsClosed ((fderiv ℝ completePatch q).range : Set Four) :=
    (fderiv ℝ completePatch q).range.closed_of_finiteDimensional
  exact (LinearEquiv.ofBijective (quotientReading q ha).toLinearMap (quotientReading_bijective q ha)).toContinuousLinearEquiv

@[simp] theorem quotientEquiv_mk (q : Plane) (ha : aCoeff q≠0) (w : Four) :
    quotientEquiv q ha (Submodule.Quotient.mk w)=reading q w := rfl

theorem quotient_coordinates_actual (q : Plane) (ha : aCoeff q≠0) :
    ∃ E : Q q ≃L[ℝ] Plane,
      (∀ w, E (Submodule.Quotient.mk w)=reading q w) ∧
      E (Submodule.Quotient.mk e2)=(1,0) ∧
      E (Submodule.Quotient.mk e3)=(0,1) ∧
      E (Submodule.Quotient.mk e1)=sectionReading q := by
  refine ⟨quotientEquiv q ha,quotientEquiv_mk q ha,?_,?_,?_⟩
  · rw [quotientEquiv_mk]; exact reading_e2 q
  · rw [quotientEquiv_mk]; exact reading_e3 q
  · rw [quotientEquiv_mk]; exact reading_e1 q
end Poincare4D.ClosedBoundaryTwistPatch
