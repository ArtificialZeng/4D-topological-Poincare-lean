import DepthTubes
import DesignTree

/-! One-level comparison only. The existing four-dimensional childD is projected
by forgetting its free real level. Its projected closed tube, with the exact
source framing/gauge reparameterization, is the actual standard child tube.
No ambient conjugacy of all depths or transfer of shrinking is asserted. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualStandardPrototypeBridge
open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualMultiChildFramed
open Poincare4D.ActualDepthDesign
open Poincare4D.CassonDesignRealization.ArbitraryFinite
open Poincare4D.BingShrinking.Whitehead

/-- The literal zero-level input of the old four-dimensional prototype. -/
def prototypeInput (a : Parameters) : Ambient := (a.1, (0, (a.2 : ℂ)))

theorem prototypeInput_mem (a : Parameters) : prototypeInput a ∈ solidTorus 2 := by
  change ‖((0 : ℝ), (a.2 : ℂ))‖ ≤ 2
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  exact mem_closedBall_zero_iff.1 a.2.2

/-- The old strand shift changes the free level, while its full projected
closed disk parameters remain exactly the old tubeChart parameters. -/
theorem childD_projection (b : Bool) (a : Parameters) :
    ((childD (lvlC b) (prototypeInput a)).1,
      (childD (lvlC b) (prototypeInput a)).2.2) =
      tubeChart (a.1, (a.2 : ℂ)) := by
  rw [childD_apply, shiftMap_apply_of_mem (child₀D_mem_localTube b (prototypeInput_mem a)),
    child₀D_apply]
  rfl

def prototypePoint (s b : Bool) (a : Parameters) : Ambient :=
  signMap s (childD (lvlC b) (prototypeInput a))

theorem prototypePoint_mem (s b : Bool) (a : Parameters) :
    prototypePoint s b a ∈ solidTorus 2 :=
  signMap_mem_solidTorus s (childD_mem_solidTorus b (prototypeInput_mem a))

theorem prototype_snd_mem (s b : Bool) (a : Parameters) :
    (prototypePoint s b a).2.2 ∈ closedBall (0 : ℂ) 2 :=
  mem_closedBall_zero_iff.2 ((norm_snd_snd_le (p := prototypePoint s b a)).trans (prototypePoint_mem s b a))

/-- Projection of the original signed childD, with its complete closed disk. -/
def prototypeParameter (s b : Bool) (a : Parameters) : Parameters :=
  ((prototypePoint s b a).1, ⟨(prototypePoint s b a).2.2, prototype_snd_mem s b a⟩)

theorem prototypeParameter_eq_raw (s b : Bool) (a : Parameters) :
    prototypeParameter s b a = signedTubeParam s a := by
  have hp := childD_projection b a
  apply Prod.ext
  · change (signMap s (childD (lvlC b) (prototypeInput a))).1 = (tubeChart (a.1, (a.2 : ℂ))).1
    rw [signMap_fst]
    exact congrArg Prod.fst hp
  · apply Subtype.ext
    cases s
    · exact congrArg Prod.snd hp
    · exact congrArg (starRingEnd ℂ) (congrArg Prod.snd hp)

/-- The source reparameterization already used in signedTubeParam₀.
This is a parameter formula, not a new phase homeomorphism construction. -/
def inputTwist (a : Parameters) : Parameters :=
  (a.1, ⟨(a.1.toCircle : ℂ) ^ 2 * (a.2 : ℂ), by
    rw [mem_closedBall_zero_iff, norm_twist]
    exact mem_closedBall_zero_iff.1 a.2.2⟩)

/-- An explicit inverse witness, needed only for the complete range equality. -/
def inputUntwist (a : Parameters) : Parameters :=
  (a.1, ⟨(a.2 : ℂ) / (a.1.toCircle : ℂ) ^ 2, by
    rw [mem_closedBall_zero_iff, norm_div, norm_pow, Circle.norm_coe, one_pow, div_one]
    exact mem_closedBall_zero_iff.1 a.2.2⟩)

theorem inputTwist_inputUntwist (a : Parameters) : inputTwist (inputUntwist a) = a := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (a.1.toCircle : ℂ) ^ 2 * ((a.2 : ℂ) / (a.1.toCircle : ℂ) ^ 2) = (a.2 : ℂ)
    field_simp [pow_ne_zero 2 (Circle.coe_ne_zero a.1.toCircle)]

theorem parameterGauge_involutive (rL rN : Bool) (a : Parameters) :
    parameterGauge rL rN (parameterGauge rL rN a) = a := by
  cases rL <;> cases rN <;> simp [parameterGauge]

theorem corrected_eq_prototype (s b : Bool) (a : Parameters) :
    signedTubeParam₀ s a = prototypeParameter s b (inputTwist a) := by
  rw [prototypeParameter_eq_raw]
  rfl

/-- Exact input for the corrected actual gauge rL=true, rN=original sign. -/
def correctedInput (s : Bool) (a : Parameters) : Parameters :=
  inputTwist (parameterGauge true s a)

def inverseInput (s : Bool) (a : Parameters) : Parameters :=
  parameterGauge true s (inputUntwist a)

theorem correctedInput_inverseInput (s : Bool) (a : Parameters) :
    correctedInput s (inverseInput s a) = a := by
  unfold correctedInput inverseInput
  rw [parameterGauge_involutive, inputTwist_inputUntwist]

/-- The original targetBlock/phase placement, applied to the old childD
projection rather than to the corrected actual target definition. -/
def placedPrototype {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (b : Bool) (a : Parameters) : CompactHandle n :=
  targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
    (cofaceParam 1 (prototypeParameter (xor (sign k) true) b a)))

theorem stdPattern_coface_placed {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (b : Bool) (a : Parameters) :
    cofaceParam n (stdPattern sign k a) =
      placedPrototype sign k b (correctedInput (sign k) a) := by
  rw [cofaceParam_patternStd]
  change targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
      (cofaceParam 1 (signedTubeParam₀ (xor (sign k) true) (parameterGauge true (sign k) a)))) =
    targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
      (cofaceParam 1 (prototypeParameter (xor (sign k) true) b (inputTwist (parameterGauge true (sign k) a)))))
  rw [corrected_eq_prototype]

/-- Terminal point formula: the existing actual stdPattern and the existing
four-dimensional childD both occur literally, retaining sign, gauge, source
framing twist, target block phase and complete closed transverse parameter. -/
theorem stdPattern_childD_point {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (b : Bool) (a : Parameters) :
    cofaceParam n (stdPattern sign k a) =
      let q := signMap (xor (sign k) true)
        (childD (lvlC b) (prototypeInput (correctedInput (sign k) a)))
      targetBlock k (phaseDiskHomeomorph (innerPhaseExtension sign k)
        (cofaceParam 1 (q.1, ⟨q.2.2,
          prototype_snd_mem (xor (sign k) true) b (correctedInput (sign k) a)⟩))) :=
  stdPattern_coface_placed sign k b a

/-- Entire one-level tube ranges agree after the exact existing placement.
The two old Bool levels have the same projection; this is not an injective
four-dimensional carrier identification. -/
theorem range_stdPattern_coface_eq_prototype {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (b : Bool) :
    range (fun a => cofaceParam n (stdPattern sign k a)) = range (placedPrototype sign k b) := by
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨correctedInput (sign k) a, (stdPattern_coface_placed sign k b a).symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨inverseInput (sign k) a, ?_⟩
    change cofaceParam n (stdPattern sign k (inverseInput (sign k) a)) = placedPrototype sign k b a
    rw [stdPattern_coface_placed, correctedInput_inverseInput]

end Poincare4D.ActualStandardPrototypeBridge

