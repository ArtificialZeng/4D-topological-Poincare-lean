import ActualWhiteheadPeripheralMarks

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Real Topology
open scoped unitInterval
open BingShrinking.Whitehead (locθ₀)

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

def commonLongitudePhase (t : unitInterval) : Real.Angle :=
  locθ₀ + ((2 * π * (t : ℝ) : ℝ) : Real.Angle)

theorem continuous_commonLongitudePhase : Continuous commonLongitudePhase :=
  continuous_const.add (Real.Angle.continuous_coe.comp (continuous_const.mul continuous_subtype_val))

@[simp] theorem commonLongitudePhase_zero : commonLongitudePhase 0 = locθ₀ := by
  simp [commonLongitudePhase]

@[simp] theorem commonLongitudePhase_one : commonLongitudePhase 1 = locθ₀ := by
  simp [commonLongitudePhase]

/-- The positive longitude loop of the actual phase torus at the shared mark. -/
def innerLongitudeGenerator : Path innerPeripheralPhaseBase innerPeripheralPhaseBase where
  toFun t := (commonLongitudePhase t,meridianPhase 0)
  continuous_toFun := continuous_commonLongitudePhase.prodMk continuous_const
  source' := Prod.ext commonLongitudePhase_zero rfl
  target' := Prod.ext commonLongitudePhase_one rfl

/-- The positive normal meridian loop at the very same source mark. -/
def innerMeridianGenerator : Path innerPeripheralPhaseBase innerPeripheralPhaseBase where
  toFun t := (locθ₀,meridianPhase t)
  continuous_toFun := continuous_const.prodMk continuous_meridianPhase
  source' := rfl
  target' := Prod.ext rfl meridianPhase_endpoints

def phaseLiftedInnerBoundary (b : Bool) : C(Real.Angle × Real.Angle,prototypeLiftedExterior b) :=
  (liftedInnerBoundary b).comp ⟨originalInnerPhaseHomeomorph,originalInnerPhaseHomeomorph.continuous⟩

end Poincare4D.ActualDesignDatum
