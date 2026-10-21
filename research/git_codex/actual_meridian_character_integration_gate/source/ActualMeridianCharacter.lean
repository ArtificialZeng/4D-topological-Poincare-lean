import ActualMeridianDetector

/-! An actual fundamental-group character of the original punctured boundary,
computed on its actual meridian. Circle pi1 is reused from Mathlib. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.PreferredFramingTraceObligation
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing FramingInvariant unitInterval
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev MeridianGroup (s : Bool) :=
  FundamentalGroup (Exterior (oneSign s)) (peripheralBase (oneSign s))

def meridianElement (s : Bool) : MeridianGroup s :=
  FundamentalGroup.fromPath ⟦meridianLoop (oneSign s)⟧

theorem basedDetectorAngle_map_meridian (s : Bool) :
    FundamentalGroup.mapOfEq (basedDetectorAngle s) (basedDetectorAngle_base s)
      (meridianElement s) = FundamentalGroup.fromPath ⟦baseCircleLoop⟧ := by
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath ⟦meridianDetectedLoop s⟧ = _
  rw [meridianDetectedLoop_eq_standard]

/-- Constructed from the actual normalized global detector and Mathlib's
native p=1 winding isomorphism; no detector or degree is an input. -/
def meridianCharacter (s : Bool) : MeridianGroup s →* Multiplicative ℤ :=
  (AddCircle.windingNumberIso (0 : loopCircle)).toMonoidHom.comp
    (FundamentalGroup.mapOfEq (basedDetectorAngle s) (basedDetectorAngle_base s))

/-- The character detects the actual meridian with positive value ONE. -/
theorem meridianCharacter_meridian (s : Bool) :
    meridianCharacter s (meridianElement s) = Multiplicative.ofAdd (1 : ℤ) := by
  change AddCircle.windingNumberIso (0 : loopCircle)
    (FundamentalGroup.mapOfEq (basedDetectorAngle s) (basedDetectorAngle_base s)
      (meridianElement s)) = _
  rw [basedDetectorAngle_map_meridian]
  have h : AddCircle.windingNumber
      (FundamentalGroup.fromPath ⟦baseCircleLoop⟧) = (1 : ℤ) :=
    AddCircle.windingNumber_zsmulLoop (p:=1) 0 1
  exact congrArg Multiplicative.ofAdd h

theorem meridianCharacter_zpow (s : Bool) (j : ℤ) :
    meridianCharacter s ((meridianElement s)^j) = Multiplicative.ofAdd j := by
  rw [map_zpow,meridianCharacter_meridian]
  change Multiplicative.ofAdd (j • (1 : ℤ)) = Multiplicative.ofAdd j
  simp

/-- The genuine meridian has infinite order in pi1 of the actual original
boundary with its outer core deleted, for BOTH original plumbing signs. -/
theorem meridian_zpow_injective (s : Bool) :
    Function.Injective (fun j : ℤ => (meridianElement s)^j) := by
  intro j k h
  have he := congrArg (meridianCharacter s) h
  rw [meridianCharacter_zpow,meridianCharacter_zpow] at he
  exact congrArg Multiplicative.toAdd he

theorem meridian_zpow_eq_one_iff (s : Bool) (j : ℤ) :
    (meridianElement s)^j = 1 ↔ j = 0 := by
  constructor
  · intro h
    apply meridian_zpow_injective s
    simpa using h
  · rintro rfl
    simp

end Poincare4D.PreferredFramingTraceObligation
