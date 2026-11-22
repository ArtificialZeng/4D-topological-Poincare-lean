import B7SharedEndLoops
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Shared

open B7PositiveRoot B7PositiveFaceCover B7Based
open FiniteBranchingPlumbingTower (LevelTree)

variable (Q : LevelTree) (k : Kinks Q) (base : OutsidePoint Q)

def nativeLeftInFace : Path (roofObject Q k false) (roofObject Q k true) :=
  (roofNativeUWhisker Q k).map (includeU Q k).continuous

def nativeRightInFace : Path (roofObject Q k false) (roofObject Q k true) :=
  (verticalVPath Q k).map continuous_subtype_val

theorem native_return_formula :
    roofReturnPath Q k = (nativeRightInFace Q k).trans (nativeLeftInFace Q k).symm := rfl

theorem endWhisker_true :
    endWhisker Q k base true = (sharedWhisker Q k base).trans (nativeLeftInFace Q k) :=
  Path.map_trans _ _ (includeU Q k).continuous

def rightWhisker (e : Bool) : Path (sharedPoint Q base) (roofObject Q k e) :=
  match e with
  | false => sharedWhisker Q k base
  | true => (sharedWhisker Q k base).trans (nativeRightInFace Q k)

def endLoopInFace (e : Bool) (p : PhaseLoop Q k e) :
    Path (roofObject Q k e) (roofObject Q k e) :=
  (phaseLoopU Q k e p).map (includeU Q k).continuous

def sharedRightLoop (e : Bool) (p : PhaseLoop Q k e) : Path (sharedPoint Q base) (sharedPoint Q base) :=
  (rightWhisker Q k base e).trans ((endLoopInFace Q k e p).trans (rightWhisker Q k base e).symm)

theorem sharedPhase_fromEnd (e : Bool) (p : PhaseLoop Q k e) :
    loopClass (sharedPhaseLoop Q k base e p) =
      pull (endWhisker Q k base e) (loopClass (endLoopInFace Q k e p)) := by
  change FundamentalGroup.map (includeU Q k) (outsideInU Q k base)
    (loopClass ((endWhiskerU Q k base e).trans
      ((phaseLoopU Q k e p).trans (endWhiskerU Q k base e).symm))) = _
  rw [← pull_loop,pull_map]
  rfl

theorem native_track_difference :
    whiskerDifference (rightWhisker Q k base true) (endWhisker Q k base true) =
      loopClass (sharedReturnPath Q k base) := by
  rw [endWhisker_true]
  let a := pathArrow (sharedWhisker Q k base)
  let u := pathArrow (nativeLeftInFace Q k)
  let v := pathArrow (nativeRightInFace Q k)
  apply End.ext
  change (a ≫ v) ≫ Groupoid.inv (a ≫ u) =
    a ≫ (v ≫ Groupoid.inv u) ≫ Groupoid.inv a
  simp [Groupoid.inv_eq_inv]

theorem shared_false_right_word (p : PhaseLoop Q k false) :
    commonPresentation Q k base (loopClass (sharedRightLoop Q k base false p)) =
      phaseLeftWord Q k false p := by
  change commonPresentation Q k base
    (loopClass ((rightWhisker Q k base false).trans
      ((endLoopInFace Q k false p).trans (rightWhisker Q k base false).symm))) = _
  rw [← pull_loop]
  change commonPresentation Q k base (pull (endWhisker Q k base false)
    (loopClass (endLoopInFace Q k false p))) = _
  rw [← sharedPhase_fromEnd]
  exact shared_phase_word Q k base false p

theorem shared_true_right_conjugacy (p : PhaseLoop Q k true) :
    commonPresentation Q k base (loopClass (sharedRightLoop Q k base true p)) =
      (stableWord (leftEndMap Q k true) (rightRelator Q k))⁻¹ *
      phaseLeftWord Q k true p * stableWord (leftEndMap Q k true) (rightRelator Q k) := by
  change commonPresentation Q k base
    (loopClass ((rightWhisker Q k base true).trans
      ((endLoopInFace Q k true p).trans (rightWhisker Q k base true).symm))) = _
  rw [← pull_loop, pull_differ (rightWhisker Q k base true) (endWhisker Q k base true),
    native_track_difference, ← sharedPhase_fromEnd, map_mul, map_mul, map_inv,
    shared_stable_word, shared_phase_word]

theorem shared_true_right_word (p : PhaseLoop Q k true) :
    commonPresentation Q k base (loopClass (sharedRightLoop Q k base true p)) =
      leftWord (leftEndMap Q k true) (rightRelator Q k) (rightRelator Q k (overlapLoopClass Q k true p)) := by
  rw [shared_true_right_conjugacy]
  have h := wordRelations_internal (leftEndMap Q k true) (rightRelator Q k)
    (overlapLoopClass Q k true p)
  change phaseLeftWord Q k true p =
    stableWord (leftEndMap Q k true) (rightRelator Q k) *
      leftWord (leftEndMap Q k true) (rightRelator Q k) (rightRelator Q k (overlapLoopClass Q k true p)) *
      (stableWord (leftEndMap Q k true) (rightRelator Q k))⁻¹ at h
  rw [h]
  simp [mul_assoc]

/-- One full turn, starting at the supplied genuine phase. -/
def phaseTurn (z : Phase) : Path z z := by
  let w : Circle := z
  let f : I → Circle := fun t => w * Circle.exp ((2 * Real.pi) * (t : ℝ))
  have hf : Continuous f := continuous_const.mul (Circle.exp.continuous.comp
    (continuous_const.mul continuous_subtype_val))
  refine {toFun := f, continuous_toFun := hf, source' := ?_, target' := ?_}
  · change w * Circle.exp ((2 * Real.pi) * 0) = w
    simp
  · change w * Circle.exp ((2 * Real.pi) * 1) = w
    simp

def firstPhaseTurn (e : Bool) : PhaseLoop Q k e :=
  (phaseTurn (markPhase Q k e).1).prod (Path.refl (markPhase Q k e).2)

def secondPhaseTurn (e : Bool) : PhaseLoop Q k e :=
  (Path.refl (markPhase Q k e).1).prod (phaseTurn (markPhase Q k e).2)

theorem both_phase_turn_words (e : Bool) :
    commonPresentation Q k base (loopClass (sharedPhaseLoop Q k base e (firstPhaseTurn Q k e))) =
      phaseLeftWord Q k e (firstPhaseTurn Q k e) ∧
    commonPresentation Q k base (loopClass (sharedPhaseLoop Q k base e (secondPhaseTurn Q k e))) =
      phaseLeftWord Q k e (secondPhaseTurn Q k e) :=
  ⟨shared_phase_word Q k base e _,shared_phase_word Q k base e _⟩

theorem both_true_turn_conjugacies :
    let t := stableWord (leftEndMap Q k true) (rightRelator Q k)
    commonPresentation Q k base (loopClass (sharedRightLoop Q k base true (firstPhaseTurn Q k true))) =
      t⁻¹ * phaseLeftWord Q k true (firstPhaseTurn Q k true) * t ∧
    commonPresentation Q k base (loopClass (sharedRightLoop Q k base true (secondPhaseTurn Q k true))) =
      t⁻¹ * phaseLeftWord Q k true (secondPhaseTurn Q k true) * t :=
  ⟨shared_true_right_conjugacy Q k base _,shared_true_right_conjugacy Q k base _⟩

theorem crossPort_right_phase_word (j : Kinks Q) (p : PhaseLoop Q j true) :
    commonPresentation Q k base (loopClass (sharedRightLoop Q j base true p)) =
      crossPortWords Q k base j
        ((stableWord (leftEndMap Q j true) (rightRelator Q j))⁻¹ *
          phaseLeftWord Q j true p * stableWord (leftEndMap Q j true) (rightRelator Q j)) := by
  rw [← shared_true_right_conjugacy Q j base p,crossPortWords_common]

theorem crossPortWords_cocycle (j l : Kinks Q) (w : ActualWords Q l) :
    crossPortWords Q k base j (crossPortWords Q j base l w) = crossPortWords Q k base l w := by
  obtain ⟨g,rfl⟩ := (commonPresentation Q l base).surjective w
  rw [crossPortWords_common,crossPortWords_common,crossPortWords_common]

end Poincare4D.B7Shared
