import CurvedGlobalMain
import FrequencyFinite

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIntegerGeneralPhaseFibers
open Set Function Filter Metric Topology
open ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip

def phaseClockFibre (m : ℤ) (phi : ℝ) : Set ℝ :=
  {u | u∈Icc (0 : ℝ) 1 ∧ Circle.exp (angle_m m u)=Circle.exp phi}

def signedPhaseClock (m : ℤ) (phi : ℝ) (i : Fin m.natAbs) : ℝ :=
  if 0<m then ((i.val : ℝ)+phi/(2*Real.pi))/(m : ℝ)
  else ((i.val : ℝ)+1-phi/(2*Real.pi))/(-(m : ℝ))

def generalPhaseFibreCountTarget : Prop :=
  ∀ (m : ℤ) (phi : ℝ),0<phi → phi<2*Real.pi →
    (phaseClockFibre m phi).Finite ∧
    Nat.card (phaseClockFibre m phi)=m.natAbs ∧
    ∀ u∈phaseClockFibre m phi,
      m≠0 ∧ (1/4 : ℝ)<u ∧ u<3/4 ∧ 0<deriv flatTime u

def generalPhaseFibreEquivTarget : Prop :=
  ∀ (m : ℤ) (phi : ℝ),0<phi → phi<2*Real.pi →
    ∃ e : Fin m.natAbs ≃ phaseClockFibre m phi,
      ∀ i : Fin m.natAbs,
        flatTime (e i).val=
          if 0<m then ((i.val : ℝ)+phi/(2*Real.pi))/(m : ℝ)
          else ((i.val : ℝ)+1-phi/(2*Real.pi))/(-(m : ℝ))
end Poincare4D.ActualIntegerGeneralPhaseFibers
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.generalPhaseFibreCountTarget
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.generalPhaseFibreEquivTarget
