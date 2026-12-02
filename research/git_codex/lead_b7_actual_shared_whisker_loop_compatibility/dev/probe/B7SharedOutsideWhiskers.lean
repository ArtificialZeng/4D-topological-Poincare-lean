import B7ActualBasedPresentation
import B7WhiskerBaseChange

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology CategoryTheory unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Shared

open B7PositiveRoot B7PositiveFaceCover B7Based
open B7Roof (sign positiveFace)
open FiniteBranchingPlumbingTower (LevelTree rootVertex)

abbrev Kinks (Q : LevelTree) := Fin (Q.kinkCount 0 (rootVertex Q))
abbrev OutsidePoint (Q : LevelTree) := OutsideRim (Q.kinkCount 0 (rootVertex Q))

variable (Q : LevelTree) (k : Kinks Q)

/-- This outside point is independent of the selected cylinder. -/
def sharedPoint (p : OutsidePoint Q) : spaceX Q := H Q (outside (sign Q) p)

def outsideInU : C(OutsidePoint Q,spaceU Q k) :=
  ⟨fun p => roofUHomeo Q k (outsideU (sign Q) k p),
    (roofUHomeo Q k).continuous.comp (continuous_outsideU (sign Q) k)⟩

theorem outsideInU_value (p : OutsidePoint Q) :
    (outsideInU Q k p).val = sharedPoint Q p := rfl

def outsideProductPath (p : OutsidePoint Q) :
    Path p (outsideEnd k false nativeRimPort) :=
  (outsideRim_joined p (outsideEnd k false nativeRimPort)).somePath

def outsideLegU (p : OutsidePoint Q) :
    Path (outsideInU Q k p) (outsideInU Q k (outsideEnd k false nativeRimPort)) :=
  (outsideProductPath Q k p).map (outsideInU Q k).continuous

theorem outsideLegU_value (p : OutsidePoint Q) (t : I) :
    (outsideLegU Q k p t).val = sharedPoint Q (outsideProductPath Q k p t) := rfl

def falseTrackU : Path (outsideInU Q k (outsideEnd k false nativeRimPort)) (uMark Q k false) :=
  (nativePortTrack (sign Q) k false).map (roofUHomeo Q k).continuous

def sharedWhiskerU (p : OutsidePoint Q) :
    Path (outsideInU Q k p) (uMark Q k false) :=
  (outsideLegU Q k p).trans (falseTrackU Q k)

def endWhiskerU (p : OutsidePoint Q) (e : Bool) : Path (outsideInU Q k p) (uMark Q k e) :=
  match e with
  | false => sharedWhiskerU Q k p
  | true => (sharedWhiskerU Q k p).trans (roofNativeUWhisker Q k)

def includeU : C(spaceU Q k,spaceX Q) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def sharedWhisker (p : OutsidePoint Q) :
    Path (sharedPoint Q p) (roofObject Q k false) :=
  (sharedWhiskerU Q k p).map (includeU Q k).continuous

def endWhisker (p : OutsidePoint Q) (e : Bool) :
    Path (sharedPoint Q p) (roofObject Q k e) :=
  (endWhiskerU Q k p e).map (includeU Q k).continuous

def commonPresentation (p : OutsidePoint Q) :
    FundamentalGroup (spaceX Q) (sharedPoint Q p) ≃* ActualWords Q k :=
  (pull (sharedWhisker Q k p)).symm.trans (roofBasedPresentation Q k)

theorem commonPresentation_pull (p : OutsidePoint Q)
    (g : FundamentalGroup (spaceX Q) (roofObject Q k false)) :
    commonPresentation Q k p (pull (sharedWhisker Q k p) g) = roofBasedPresentation Q k g := by
  change roofBasedPresentation Q k ((pull (sharedWhisker Q k p)).symm
    (pull (sharedWhisker Q k p) g)) = _
  rw [MulEquiv.symm_apply_apply]

def sharedReturnPath (p : OutsidePoint Q) : Path (sharedPoint Q p) (sharedPoint Q p) :=
  (sharedWhisker Q k p).trans ((roofReturnPath Q k).trans (sharedWhisker Q k p).symm)

theorem shared_stable_word (p : OutsidePoint Q) :
    commonPresentation Q k p (loopClass (sharedReturnPath Q k p)) =
      stableWord (leftEndMap Q k true) (rightRelator Q k) := by
  change commonPresentation Q k p
    (loopClass ((sharedWhisker Q k p).trans ((roofReturnPath Q k).trans (sharedWhisker Q k p).symm))) = _
  rw [← pull_loop, commonPresentation_pull]
  exact roofBasedPresentation_return Q k

def betweenPorts (p : OutsidePoint Q) (j : Kinks Q) :
    Path (roofObject Q k false) (roofObject Q j false) :=
  (sharedWhisker Q k p).symm.trans (sharedWhisker Q j p)

theorem commonPresentation_cross (p : OutsidePoint Q) (j : Kinks Q)
    (g : FundamentalGroup (spaceX Q) (roofObject Q j false)) :
    commonPresentation Q k p (pull (sharedWhisker Q j p) g) =
      roofBasedPresentation Q k (pull (betweenPorts Q k p j) g) := by
  rw [betweenPorts,pull_trans]
  have h : pull (sharedWhisker Q k p)
      (pull (sharedWhisker Q k p).symm (pull (sharedWhisker Q j p) g)) =
      pull (sharedWhisker Q j p) g := pull_symm' _ _
  exact (congrArg (commonPresentation Q k p) h.symm).trans (commonPresentation_pull Q k p _)

def crossPortWords (p : OutsidePoint Q) (j : Kinks Q) :
    ActualWords Q j ≃* ActualWords Q k :=
  (roofBasedPresentation Q j).symm.trans
    ((pull (betweenPorts Q k p j)).trans (roofBasedPresentation Q k))

theorem crossPortWords_common (p : OutsidePoint Q) (j : Kinks Q)
    (g : FundamentalGroup (spaceX Q) (sharedPoint Q p)) :
    crossPortWords Q k p j (commonPresentation Q j p g) = commonPresentation Q k p g := by
  obtain ⟨g',rfl⟩ := (pull (sharedWhisker Q j p)).surjective g
  rw [commonPresentation_pull,commonPresentation_cross]
  change roofBasedPresentation Q k (pull (betweenPorts Q k p j)
    ((roofBasedPresentation Q j).symm (roofBasedPresentation Q j g'))) = _
  rw [MulEquiv.symm_apply_apply]

theorem crossPort_stable_word (p : OutsidePoint Q) (j : Kinks Q) :
    commonPresentation Q k p (loopClass (sharedReturnPath Q j p)) =
      crossPortWords Q k p j (stableWord (leftEndMap Q j true) (rightRelator Q j)) := by
  rw [← shared_stable_word Q j p,crossPortWords_common]

end Poincare4D.B7Shared
