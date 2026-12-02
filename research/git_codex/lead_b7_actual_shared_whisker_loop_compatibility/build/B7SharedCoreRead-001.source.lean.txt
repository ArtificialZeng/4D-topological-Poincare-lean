import B7SharedEndLoops

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Shared

open B7PositiveRoot B7PositiveFaceCover B7Based
open B7Roof (sign)
open FiniteBranchingPlumbingTower (LevelTree)

variable (Q : LevelTree) (k : Kinks Q) (p : OutsidePoint Q)

/-- The false-mark leg keeps the native phase pair while the selected
cylinder time runs from its false end to the actual false overlap mark. -/
theorem falseTrackU_coordinates (u : I) :
    (falseTrackU Q k u).val =
      H Q (atCylinder (sign Q) k
        (markPhase Q k false,blend u (endTime false) (objectTime false))) := rfl

theorem shared_outside_in_core : (outsideInU Q k p).val ∈ roofUCore Q k := by
  change (H Q).symm (H Q (outside (sign Q) p)) ∈ UCore (sign Q) k
  rw [Homeomorph.symm_apply_apply]
  exact Or.inl (mem_range_self p)

theorem shared_outside_fixed (u : I) :
    roofUMotion Q k (u,outsideInU Q k p) = outsideInU Q k p :=
  roofUMotion_fixed Q k u _ (shared_outside_in_core Q k p)

def retractIntoFace : C(spaceU Q k, spaceX Q) :=
  (includeU Q k).comp ((leftCoreIn Q k).comp (leftRetract Q k))

def selectedUMotionInFace : (includeU Q k).Homotopy (retractIntoFace Q k) where
  toFun := (includeU Q k).comp (roofUMotion Q k)
  continuous_toFun := (includeU Q k).continuous.comp (roofUMotion Q k).continuous
  map_zero_left x := congrArg (includeU Q k) (roofUMotion_zero Q k x)
  map_one_left _ := rfl

theorem shared_outside_retract :
    retractIntoFace Q k (outsideInU Q k p) = sharedPoint Q p :=
  congrArg (includeU Q k) (shared_outside_fixed Q k p 1)

def coreProjectedLoop (e : Bool) (l : PhaseLoop Q k e) :
    Path (sharedPoint Q p) (sharedPoint Q p) :=
  ((sharedPhaseLoopU Q k p e l).map (retractIntoFace Q k).continuous).cast
    (shared_outside_retract Q k p).symm (shared_outside_retract Q k p).symm

private theorem pull_of_constant {X : Type} [TopologicalSpace X] {x y : X} (h : y = x)
    (p : Path x y) (hp : ∀ t, p t = x) (l : Path y y) :
    pull p (loopClass l) = loopClass (l.cast h.symm h.symm) := by
  subst y
  have he : p = Path.refl x := Path.ext (funext hp)
  rw [he,pull_refl]
  rfl

theorem coreProjectedLoop_class (e : Bool) (l : PhaseLoop Q k e) :
    loopClass (sharedPhaseLoop Q k p e l) = loopClass (coreProjectedLoop Q k p e l) := by
  refine (pull_homotopy (selectedUMotionInFace Q k) (sharedPhaseLoopU Q k p e l)).trans ?_
  apply pull_of_constant (shared_outside_retract Q k p)
  intro u
  exact congrArg (includeU Q k) (shared_outside_fixed Q k p u)

theorem coreProjectedLoop_word (e : Bool) (l : PhaseLoop Q k e) :
    commonPresentation Q k p (loopClass (coreProjectedLoop Q k p e l)) =
      phaseLeftWord Q k e l := by
  rw [← coreProjectedLoop_class]
  exact shared_phase_word Q k p e l

end Poincare4D.B7Shared
