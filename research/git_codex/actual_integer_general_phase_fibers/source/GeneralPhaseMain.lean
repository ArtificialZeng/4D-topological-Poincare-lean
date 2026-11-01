import GeneralPhaseEquiv

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIntegerGeneralPhaseFibers
open Set Function Filter Metric Topology
open ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip

theorem actual_integer_general_phase_fibre_count : generalPhaseFibreCountTarget :=
  generalPhaseFibreCountTarget_holds
theorem actual_integer_general_phase_fibre_equiv : generalPhaseFibreEquivTarget :=
  generalPhaseFibreEquivTarget_holds

theorem actual_integer_general_phase_fibre_count_literal :
    ∀ (m : ℤ) (phi : ℝ),0<phi → phi<2*Real.pi →
      (phaseClockFibre m phi).Finite ∧ Nat.card (phaseClockFibre m phi)=m.natAbs ∧
      ∀ u∈phaseClockFibre m phi,
        m≠0 ∧ (1/4 : ℝ)<u ∧ u<3/4 ∧ 0<deriv flatTime u :=
  actual_integer_general_phase_fibre_count

theorem actual_integer_general_phase_fibre_equiv_literal :
    ∀ (m : ℤ) (phi : ℝ),0<phi → phi<2*Real.pi →
      ∃ e : Fin m.natAbs ≃ phaseClockFibre m phi,
        ∀ i : Fin m.natAbs,
          flatTime (e i).val=
            if 0<m then ((i.val : ℝ)+phi/(2*Real.pi))/(m : ℝ)
            else ((i.val : ℝ)+1-phi/(2*Real.pi))/(-(m : ℝ)) :=
  actual_integer_general_phase_fibre_equiv
end Poincare4D.ActualIntegerGeneralPhaseFibers
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.actual_integer_general_phase_fibre_count
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.actual_integer_general_phase_fibre_equiv
