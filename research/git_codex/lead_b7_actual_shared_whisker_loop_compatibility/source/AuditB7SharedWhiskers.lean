import B7SharedOtherCylinder
import B7SharedCoreRead
import B7SharedLegacyWhisker
import B7SharedAnnularLongitude

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7Shared

open B7PositiveRoot B7PositiveFaceCover B7Based B7AnnularAccess B7RestrictedRoof
open B7RoofCover (Radii fromUpperInput rootMarkedLongitudeLoop)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (GeometricTower)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (theorem41Strong)

section
variable (Q : LevelTree) (k j : Kinks Q) (p : OutsidePoint Q)
  (e : Bool) (l : PhaseLoop Q k e) (r : PhaseLoop Q k true)

#check (sharedWhiskerU Q k p : Path (outsideInU Q k p) (uMark Q k false))
#check (sharedWhisker Q k p : Path (sharedPoint Q p) (roofObject Q k false))
#check (commonPresentation Q k p : FundamentalGroup (spaceX Q) (sharedPoint Q p) ≃* ActualWords Q k)
#check (betweenPorts Q k p j : Path (roofObject Q k false) (roofObject Q j false))
#check (crossPortWords Q k p j : ActualWords Q j ≃* ActualWords Q k)
#check (crossPortWords_common Q k p j :
  ∀ g : FundamentalGroup (spaceX Q) (sharedPoint Q p),
    crossPortWords Q k p j (commonPresentation Q j p g) = commonPresentation Q k p g)
#check (shared_stable_word Q k p :
  commonPresentation Q k p (loopClass (sharedReturnPath Q k p)) =
    stableWord (leftEndMap Q k true) (rightRelator Q k))
#check (coreProjectedLoop_word Q k p e l :
  commonPresentation Q k p (loopClass (coreProjectedLoop Q k p e l)) = phaseLeftWord Q k e l)
#check (shared_true_right_conjugacy Q k p r :
  commonPresentation Q k p (loopClass (sharedRightLoop Q k p true r)) =
    (stableWord (leftEndMap Q k true) (rightRelator Q k))⁻¹ *
      phaseLeftWord Q k true r * stableWord (leftEndMap Q k true) (rightRelator Q k))
#check (shared_true_right_word Q k p r :
  commonPresentation Q k p (loopClass (sharedRightLoop Q k p true r)) =
    leftWord (leftEndMap Q k true) (rightRelator Q k)
      (rightRelator Q k (overlapLoopClass Q k true r)))
#check @outsideLegU_value
#check @falseTrackU_coordinates
#check @otherStable_is_leftWord
#check @otherPhase_is_leftWord
#check @native_track_difference
#check @retracted_phaseLoopU
#check @both_phase_turn_words
#check @both_true_turn_conjugacies
#check @crossPort_phase_word
#check @crossPort_right_phase_word
#check @crossPort_stable_word
#check @crossPortWords_cocycle
#check @oldExteriorLeg_mem
#check @radialFaceTrack_coords
#check @radialFaceSlide_coords
#check @annularEndpoint_joint
#check @oldFaceWhisker_is_old
#check @old_annular_word_at_original_port
#check @annularLongitude_after_slide
#check @annularLongitudeLoop_after_slide
#check @old_annular_longitude_word
#check @legacyBaseFace_eq
#check @legacyWhisker_conjugacy
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`B7WhiskerBaseChange,`B7SharedOutsideWhiskers,`B7SharedEndLoops,`B7SharedConjugacy,
    `B7SharedCoreRead,`B7SharedOtherCylinder,`B7SharedAnnularSlide,`B7SharedJointComparison,`B7SharedLegacyWhisker,
    `B7SharedAnnularLongitude]
  let mut owned := #[]
  for mod in modules do
    let some i := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[i]!.constNames
  for key in #[`sharedWhisker,`commonPresentation,`crossPortWords_cocycle,`crossPort_stable_word,
    `retracted_phaseLoopU,`both_true_turn_conjugacies,`otherStable_is_leftWord,`otherPhase_is_leftWord,`coreProjectedLoop_word,`oldFaceWhisker_is_old,
    `old_annular_word_at_original_port,`old_annular_longitude_word,`legacyWhisker_conjugacy] do
    unless owned.contains (`Poincare4D.B7Shared ++ key) do throwError "Missing owned terminal {key}"
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
      (Lean.Compiler.getImplementedBy? env n).isSome then throwError "Forbidden owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Unexpected axioms of {n}: {axs}"
  let suppliers := #[
    (`Poincare4D.B7Based.roofBasedPresentation,`B7ActualBasedPresentation),
    (`Poincare4D.B7Based.roofBasedPresentation_return,`B7ActualBasedPresentation),
    (`Poincare4D.B7PositiveRoot.roofPositiveFaceAdjunction,`B7RoofPositiveFaceAdjunction),
    (`Poincare4D.B7PositiveFaceCover.roofNativeUWhisker,`B7OriginalPositiveFaceCover),
    (`Poincare4D.B7PositiveFaceCover.roofUMotion_fixed,`B7OriginalPositiveFaceCover),
    (`Poincare4D.B7PositiveFaceCover.nativePortTrack,`B7PositiveFaceSelectedObjects),
    (`Poincare4D.B7PositiveFaceCover.outsideRim_joined,`B7OutsideBasePaths),
    (`Poincare4D.B7Based.leftRetract_signed_loop,`B7BasedLeftRetraction),
    (`Poincare4D.B7Based.verticalVPath,`B7BasedVerticalPaths),
    (`Poincare4D.B7AnnularAccess.oldRadialTrack,`B7AnnularOldRadial),
    (`Poincare4D.B7AnnularAccess.oldRadialTrack_coords,`B7AnnularOldRadial),
    (`Poincare4D.B7AnnularAccess.oldRadial_at_anchor,`B7AnnularOldRadial),
    (`Poincare4D.B7AnnularAccess.oldRootWhiskerViaAnnulus,`B7AnnularRoofComparison),
    (`Poincare4D.B7AnnularAccess.survivingOutsideFace,`B7AnnularLegs),
    (`Poincare4D.B7Roof.Deformation.pushedMeridian_eq,`B7ActualRoofRead),
    (`Poincare4D.B7RoofCover.commonRoofWhisker,`B7RoofVanKampen),
    (`Poincare4D.B7RoofCover.rootMarkedLongitude,`B7ActualParentLongitude),
    (`Poincare4D.B7RoofCover.rootMarkedLongitude_parent,`B7ActualParentLongitude)]
  for (n,mod) in suppliers do
    let some i := env.getModuleIdxFor? n | throwError "Missing supplier declaration {n}"
    unless env.header.moduleNames[i.toNat]! == mod do throwError "Wrong supplier for {n}, expected {mod}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag for {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axioms := axioms.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n,_) in suppliers do
    unless seen.contains n do throwError "Required proof dependency absent: {n}"
  if seen.contains `Poincare4D.B7RoofCover.portPushout then
    throwError "Connected port pushout in proof closure"
  unless allowed.all axioms.contains do throwError "Unexpected closure axiom set {axioms.toArray}"
  logInfo m!"B7_SHARED_WHISKERS_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"

#print axioms commonPresentation
#print axioms shared_stable_word
#print axioms crossPortWords_common
#print axioms both_true_turn_conjugacies
#print axioms coreProjectedLoop_word
#print axioms oldFaceWhisker_is_old
#print axioms old_annular_word_at_original_port
#print axioms old_annular_longitude_word
#print axioms legacyWhisker_conjugacy

end Poincare4D.B7Shared
