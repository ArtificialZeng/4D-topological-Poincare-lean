import ReservedUnitAvoidanceCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Classical
namespace Poincare4D.ActualReservedUnitPhysicalAvoidance

theorem actual_reserved_unit_physical_avoidance : reservedUnitPhysicalAvoidanceTarget :=
  reservedUnitPhysicalAvoidanceTarget_holds

theorem actual_reserved_unit_physical_avoidance_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    (family : ℂ → ℂ → X) (g : ℂ → X)
    (r R rho : ℝ) (_hr : 0<r) (_hrR : r<R) (_hrho : 0<rho)
    (_hfamily : Continuous (fun p : ball (0:ℂ) rho × ℂ => family p.1.val p.2))
    (_hzero : ∀ z∈closedBall (0:ℂ) 1, ∀ y∈closedBall (0:ℂ) R,
      family 0 z=g y → ‖y‖<r)
    (I : Type)
    (e : ∀ v : ball (0:ℂ) rho,
      I ≃ {p : ℂ × ℂ // p.1∈closedBall (0:ℂ) 1 ∧
        p.2∈closedBall (0:ℂ) r ∧ family v.val p.1=g p.2})
    (_hphysical : ∀ (v w : ball (0:ℂ) rho) (i j : I),
      family v.val (e v i).val.1=family w.val (e w j).val.1 → v=w)
    (y0 : ℂ) (_hy0 : y0∈closedBall (0:ℂ) R),
    ∃ eta : ℝ,0<eta ∧ eta<rho ∧
      ∀ v∈ball (0:ℂ) eta,v≠0 →
        ∀ z∈closedBall (0:ℂ) 1,family v z≠g y0 := actual_reserved_unit_physical_avoidance

end Poincare4D.ActualReservedUnitPhysicalAvoidance
#print axioms Poincare4D.ActualReservedUnitPhysicalAvoidance.actual_reserved_unit_physical_avoidance
#print axioms Poincare4D.ActualReservedUnitPhysicalAvoidance.actual_reserved_unit_physical_avoidance_literal
