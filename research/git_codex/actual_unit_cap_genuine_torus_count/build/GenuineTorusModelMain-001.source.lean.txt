import GenuineTorusModelCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapGenuineTorusCount
open Set Function Filter Metric Topology

theorem actual_unit_cap_genuine_torus_model_count : genuineTorusModelCountTarget :=
  genuineTorusModelCountTarget_holds

theorem actual_unit_cap_genuine_torus_model_count_literal :
  ∀ beta : ℂ, ‖beta‖=1 → beta.re=0 →
  ∃ delta : ℝ, 0<delta ∧
    ∀ epsilon : ℝ, |epsilon|<delta → ∀ m : ℤ,
      (modelTorusHits beta epsilon m).Finite ∧
      Nat.card (modelTorusHits beta epsilon m)=m.natAbs ∧
      ∀ q∈modelTorusHits beta epsilon m,
        1/4<q.1 ∧ q.1<3/4 ∧ 1/4<q.2 ∧ q.2<3/4 ∧
        (fderiv ℝ (torusReading beta epsilon m) q).IsInvertible := actual_unit_cap_genuine_torus_model_count

end Poincare4D.ActualUnitCapGenuineTorusCount
#print axioms Poincare4D.ActualUnitCapGenuineTorusCount.actual_unit_cap_genuine_torus_model_count
