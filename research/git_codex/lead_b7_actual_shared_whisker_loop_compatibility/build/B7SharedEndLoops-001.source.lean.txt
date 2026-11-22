import B7SharedOutsideWhiskers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Topology unitInterval
open scoped ContinuousMap
open DifferentialGeometry.Topology.VanKampen
namespace Poincare4D.B7Shared

open B7PositiveRoot B7PositiveFaceCover B7Based
open B7Roof (sign rootBlock)
open FiniteBranchingPlumbingTower (LevelTree)

variable (Q : LevelTree) (k : Kinks Q)

def sliceW (e : Bool) : C(TorusPhases,spaceW Q k) :=
  ⟨fun q => wRead Q k (q,wTime e),
    (wRead Q k).continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem sliceW_mark (e : Bool) :
    sliceW Q k e (markPhase Q k e) = wMark Q k e := wRead_mark Q k e

abbrev PhaseLoop (e : Bool) := Path (markPhase Q k e) (markPhase Q k e)

def phaseLoopW (e : Bool) (p : PhaseLoop Q k e) : Path (wMark Q k e) (wMark Q k e) :=
  (p.map (sliceW Q k e).continuous).cast (sliceW_mark Q k e).symm (sliceW_mark Q k e).symm

def overlapLoopClass (e : Bool) (p : PhaseLoop Q k e) : End (pW Q k e) :=
  End.of (selectedClass (phaseLoopW Q k e p))

def phaseLoopU (e : Bool) (p : PhaseLoop Q k e) : Path (uMark Q k e) (uMark Q k e) :=
  (phaseLoopW Q k e p).map (interToLeft (roofU Q k) (roofV Q k)).continuous

theorem sliceW_into_U (e : Bool) (q : TorusPhases) :
    interToLeft (roofU Q k) (roofV Q k) (sliceW Q k e q) = leftSlice Q k e q := by
  apply Subtype.ext
  exact (leftSlice_coord Q k e q).symm

theorem phaseLoopU_apply (e : Bool) (p : PhaseLoop Q k e) (t : I) :
    phaseLoopU Q k e p t = leftSlice Q k e (p t) := sliceW_into_U Q k e (p t)

theorem retracted_phaseLoopU (e : Bool) (p : PhaseLoop Q k e) (t : I) :
    (leftRetract Q k (phaseLoopU Q k e p t)).val.val =
      rootBlock Q (FiniteKinkPlumbing.outsideInclusion (sign Q)
        (FiniteKinkPorts.outsidePort
          ⟨(k,e),rimPortToTorus (verticalEndPort (sign Q k) e (p t))⟩)) := by
  rw [phaseLoopU_apply]
  exact leftRetract_signed_loop Q k e p t

def phaseLoopAtFalseU (e : Bool) (p : PhaseLoop Q k e) : Path (uMark Q k false) (uMark Q k false) :=
  match e with
  | false => phaseLoopU Q k false p
  | true => (roofNativeUWhisker Q k).trans ((phaseLoopU Q k true p).trans (roofNativeUWhisker Q k).symm)

private theorem leftEnd_false_value (f : End (pW Q k false)) :
    forgetVertex (pL Q k false) (leftEndMap Q k false f) =
      FundamentalGroup.map (interToLeft (roofU Q k) (roofV Q k)) (wMark Q k false)
        (forgetVertex (pW Q k false) f) := by
  change forgetVertex (pL Q k false) (normalized (leftTrack Q k) ((wL Q k).map f.asHom)) = _
  rw [normalized_base _ (TwoPoints.track_false _ _)]
  rfl

private theorem leftEnd_true_value (f : End (pW Q k true)) :
    forgetVertex (pL Q k false) (leftEndMap Q k true f) =
      pull (roofNativeUWhisker Q k)
        (FundamentalGroup.map (interToLeft (roofU Q k) (roofV Q k)) (wMark Q k true)
          (forgetVertex (pW Q k true) f)) := by
  have h : leftTrack Q k (pL Q k true) = uArrow Q k := TwoPoints.track_true _ _
  let g : pL Q k true ⟶ pL Q k true := (wL Q k).map f.asHom
  change forgetVertex (pL Q k false) (normalized (leftTrack Q k) g) = _
  simp only [normalized,h,← Groupoid.inv_eq_inv]
  rfl

theorem leftEnd_actual_loop (e : Bool) (p : PhaseLoop Q k e) :
    forgetVertex (pL Q k false) (leftEndMap Q k e (overlapLoopClass Q k e p)) =
      loopClass (phaseLoopAtFalseU Q k e p) := by
  cases e
  · rw [leftEnd_false_value]
    rfl
  · rw [leftEnd_true_value]
    exact pull_loop _ _

def phaseLoopAtFalse (e : Bool) (p : PhaseLoop Q k e) : Path (roofObject Q k false) (roofObject Q k false) :=
  (phaseLoopAtFalseU Q k e p).map (includeU Q k).continuous

abbrev phaseLeftWord (e : Bool) (p : PhaseLoop Q k e) : ActualWords Q k :=
  leftWord (leftEndMap Q k true) (rightRelator Q k) (leftEndMap Q k e (overlapLoopClass Q k e p))

theorem phaseWord_false_base (e : Bool) (p : PhaseLoop Q k e) :
    roofBasedPresentation Q k (loopClass (phaseLoopAtFalse Q k e p)) = phaseLeftWord Q k e p := by
  have h := congrArg (FundamentalGroup.map (includeU Q k) (uMark Q k false)) (leftEnd_actual_loop Q k e p)
  change forgetVertex (pX Q k false) (ambientLeft Q k (leftEndMap Q k e (overlapLoopClass Q k e p))) =
    loopClass (phaseLoopAtFalse Q k e p) at h
  rw [← h]
  change wordsRead Q k ((forgetVertex (pX Q k false)).symm
    (forgetVertex (pX Q k false) (ambientLeft Q k (leftEndMap Q k e (overlapLoopClass Q k e p))))) = _
  rw [MulEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (wordsRead_left Q k) _

variable (base : OutsidePoint Q)

def sharedPhaseLoopU (e : Bool) (p : PhaseLoop Q k e) :
    Path (outsideInU Q k base) (outsideInU Q k base) :=
  (endWhiskerU Q k base e).trans ((phaseLoopU Q k e p).trans (endWhiskerU Q k base e).symm)

def sharedPhaseLoop (e : Bool) (p : PhaseLoop Q k e) :
    Path (sharedPoint Q base) (sharedPoint Q base) :=
  (sharedPhaseLoopU Q k base e p).map (includeU Q k).continuous

theorem sharedPhaseLoopU_class (e : Bool) (p : PhaseLoop Q k e) :
    loopClass (sharedPhaseLoopU Q k base e p) =
      pull (sharedWhiskerU Q k base) (loopClass (phaseLoopAtFalseU Q k e p)) := by
  cases e
  · exact (pull_loop _ _).symm
  · change loopClass ((sharedWhiskerU Q k base).trans (roofNativeUWhisker Q k) |>.trans
      ((phaseLoopU Q k true p).trans ((sharedWhiskerU Q k base).trans (roofNativeUWhisker Q k)).symm)) = _
    rw [← pull_loop, pull_trans]
    exact congrArg (pull (sharedWhiskerU Q k base)) (pull_loop _ _)

theorem sharedPhaseLoop_class (e : Bool) (p : PhaseLoop Q k e) :
    loopClass (sharedPhaseLoop Q k base e p) =
      pull (sharedWhisker Q k base) (loopClass (phaseLoopAtFalse Q k e p)) := by
  change FundamentalGroup.map (includeU Q k) (outsideInU Q k base)
    (loopClass (sharedPhaseLoopU Q k base e p)) = _
  rw [sharedPhaseLoopU_class, pull_map]
  rfl

theorem shared_phase_word (e : Bool) (p : PhaseLoop Q k e) :
    commonPresentation Q k base (loopClass (sharedPhaseLoop Q k base e p)) = phaseLeftWord Q k e p := by
  rw [sharedPhaseLoop_class,commonPresentation_pull]
  exact phaseWord_false_base Q k e p

theorem crossPort_phase_word (j : Kinks Q) (e : Bool) (p : PhaseLoop Q j e) :
    commonPresentation Q k base (loopClass (sharedPhaseLoop Q j base e p)) =
      crossPortWords Q k base j (phaseLeftWord Q j e p) := by
  rw [← shared_phase_word Q j base e p, crossPortWords_common]

end Poincare4D.B7Shared
