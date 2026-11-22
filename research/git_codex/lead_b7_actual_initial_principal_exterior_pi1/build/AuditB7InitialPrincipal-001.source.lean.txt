import B7InitialPrincipalKernel
import B7InitialMarkedRead
import B7InitialMeridian
import B7InitialOverlapImage

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

open Set Topology unitInterval
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal

#check @principalInclusion
#check @principal_track
#check @retractions_natural
#check @inclusions_natural
#check @principal_common
#check @pi1_natural
#check @restrictedRead_bijective
#check @oldRead_bijective
#check @principalPi1_injective_iff
#check @principalPi1_range_read
#check @firstLeft_inclusion
#check @firstLeft_longitude
#check @firstLeft_overlap_image
#check @firstLeft_old_relators_in_range
#check @compareFirstLeft_at_root
#check @facePi1_longitude_word
#check @tubeChart_coords
#check @exteriorTubeChart_coords
#check @tube_pi1_kernel
#check @normalMeridian_coords
#check @normalMeridian_killed_in_tube
#check @markedMeridian_killed_common
#check @principal_not_injective_of_markedMeridian
#check @cornerMotion_cells
#check @corner_inclusion_pi1_bijective
#check @fill_overlap
#check @fill_one
#check @exteriorToFace_surj_kernel
#check @facePi1_surj_kernel
#check @principalPi1_surjective
#check @facePi1_bijective_iff_phaseZero
#check @principalPi1_kernel_read
#check @principalPi1_bijective_iff_phaseZero

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[
    `B7InitialPrincipal,`B7InitialMarkedRead,`B7InitialMeridian,`B7InitialOverlapImage,`B7PrincipalTubes,
    `B7PrincipalTubeGroups,`B7PrincipalFillingAlgebra,`B7PrincipalKernelTransport,`B7PrincipalOpenUnion,
    `B7PrincipalFillCover,`B7PrincipalFillStep,`B7PrincipalCornerMotion,
    `B7PrincipalCorner,`B7InitialPrincipalKernel]
  let mut owned := #[]
  for mod in modules do
    let some i := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[i]!.constNames
  for key in #[`principal_track,`pi1_natural,`firstLeft_inclusion,`compareFirstLeft_at_root,
    `facePi1_longitude_word,`markedMeridian_killed_common,`principalPi1_surjective,
    `facePi1_surj_kernel,`principalPi1_kernel_read,`firstLeft_overlap_image] do
    unless owned.contains (`Poincare4D.B7InitialPrincipal ++ key) do
      throwError "Missing owned terminal {key}"
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
      (Lean.Compiler.getImplementedBy? env n).isSome then throwError "Forbidden owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Unexpected axioms of {n}: {axs}"
  let suppliers := #[
    (`Poincare4D.B7RestrictedRoof.principalRetraction,`B7RestrictedRoofRetractions),
    (`Poincare4D.B7RoofCover.principalRetraction,`B7RoofCoverRetractions),
    (`Poincare4D.B7Shared.sharedPoint_eq_oldOutside,`B7SharedAnnularSlide),
    (`Poincare4D.B7RestrictedPort.compareLeft,`B7RestrictedPortCompare),
    (`Poincare4D.B7Shared.old_annular_longitude_word,`B7SharedAnnularLongitude),
    (`Poincare4D.B7RestrictedPort.compareOverlap_longitude,`B7AnnularLongitudeLift),
    (`Poincare4D.B7AnnularAccess.removed_mark_inside,`B7AnnularRootPaths),
    (`Poincare4D.B7RestrictedRoof.zero_torus_outside_iff,`B7RestrictedRoofTrace)]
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
  logInfo m!"B7_INITIAL_PRINCIPAL_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"

#print axioms pi1_natural
#print axioms compareFirstLeft_at_root
#print axioms facePi1_longitude_word
#print axioms markedMeridian_killed_common
#print axioms facePi1_surj_kernel
#print axioms principalPi1_surjective
#print axioms facePi1_bijective_iff_phaseZero
#print axioms principalPi1_kernel_read
#print axioms principalPi1_bijective_iff_phaseZero
#print axioms firstLeft_overlap_image

end Poincare4D.B7InitialPrincipal
