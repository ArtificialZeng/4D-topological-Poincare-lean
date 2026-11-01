import GeneralPhaseIndex

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIntegerGeneralPhaseFibers
open Set Function Filter Metric Topology
open ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip

def clockParameter (m : ℤ) {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (i : Fin m.natAbs) : Ioo (0 : ℝ) 1 :=
  ⟨signedPhaseClock m phi i,signed_clock_bounds m hp hpt i⟩

/-- A true source coordinate is constructed by the real interval IVT inverse. -/
def fibrePoint (m : ℤ) {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (i : Fin m.natAbs) : phaseClockFibre m phi :=
  let s := clockParameter m hp hpt i
  ⟨clockInverse s,⟨⟨by have h:=(clockInverse_spec s).1; linarith,
    by have h:=(clockInverse_spec s).2.1; linarith⟩,
    (circle_phase_level m phi (clockInverse s)).mpr ⟨signedLevel m i,by
      rw [(clockInverse_spec s).2.2.1]
      exact signed_clock_level m phi i⟩⟩⟩

theorem fibrePoint_clock (m : ℤ) {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (i : Fin m.natAbs) : flatTime (fibrePoint m hp hpt i).val=signedPhaseClock m phi i :=
  (clockInverse_spec (clockParameter m hp hpt i)).2.2.1

theorem fibrePoint_index (m : ℤ) {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (x : phaseClockFibre m phi) : fibrePoint m hp hpt (fibreIndex m hp hpt x)=x := by
  apply Subtype.ext
  change clockInverse (clockParameter m hp hpt (fibreIndex m hp hpt x))=x.val
  apply Eq.symm
  apply (clockInverse_spec (clockParameter m hp hpt (fibreIndex m hp hpt x))).2.2.2
  exact (fibre_index_clock m hp hpt x).symm

theorem index_fibrePoint (m : ℤ) {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi)
    (i : Fin m.natAbs) : fibreIndex m hp hpt (fibrePoint m hp hpt i)=i := by
  apply signed_level_injective m
  rw [fibre_index_level]
  change ⌊(m : ℝ)*flatTime (fibrePoint m hp hpt i).val⌋=signedLevel m i
  apply Int.floor_eq_iff.mpr
  rw [fibrePoint_clock,signed_clock_level]
  have hf := phase_fraction_bounds hp hpt
  exact ⟨by linarith,by linarith⟩

def phaseClockEquiv (m : ℤ) {phi : ℝ} (hp : 0<phi) (hpt : phi<2*Real.pi) :
    Fin m.natAbs ≃ phaseClockFibre m phi where
  toFun := fibrePoint m hp hpt
  invFun := fibreIndex m hp hpt
  left_inv := index_fibrePoint m hp hpt
  right_inv := fibrePoint_index m hp hpt

theorem generalPhaseFibreEquivTarget_holds : generalPhaseFibreEquivTarget := by
  intro m phi hp hpt
  exact ⟨phaseClockEquiv m hp hpt,fibrePoint_clock m hp hpt⟩

theorem generalPhaseFibreCountTarget_holds : generalPhaseFibreCountTarget := by
  intro m phi hp hpt
  let e := phaseClockEquiv m hp hpt
  have : Finite (phaseClockFibre m phi) := Finite.of_equiv (Fin m.natAbs) e
  refine ⟨Set.toFinite _,?_,?_⟩
  · calc
      Nat.card (phaseClockFibre m phi)=Nat.card (Fin m.natAbs) := Nat.card_congr e.symm
      _=m.natAbs := Nat.card_fin _
  · intro u hu
    exact general_phase_inner m hp hpt hu.2
end Poincare4D.ActualIntegerGeneralPhaseFibers
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.generalPhaseFibreEquivTarget_holds
#print axioms Poincare4D.ActualIntegerGeneralPhaseFibers.generalPhaseFibreCountTarget_holds
