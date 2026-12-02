import B7RoofTorusRead
import Lean

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
open Poincare4D B7RoofCover
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 (Stage)
open Row4Design (branchSet)
open B7Roof (roof positiveFace)
open B7Parent (NormalDisk zeroRead parentIn attach)
open DifferentialGeometry.Topology (loopCircle)
open DifferentialGeometry.Topology.VanKampen

#check (actualRoofCover :
  ∀ (Q : LevelTree) (J : Input Q), ∃ D : Radii J, Cover D ∧
    Nonempty (Retraction (principal D) (positiveFace Q)) ∧
    (∀ a, Nonempty (Retraction (childOpen D a) (branchSet Q 2 a))) ∧
    (∀ a, Nonempty (Retraction (principal D ∩ childOpen D a) (torus Q a))))

section
variable {Q : LevelTree} {J : Input Q} (D : Radii J) (a : PortIndex Q 0)

#check (principal_rel_open D : IsOpen (Subtype.val ⁻¹' principal D : Set ↥(roof Q)))
#check (child_rel_open D a : IsOpen (Subtype.val ⁻¹' childOpen D a : Set ↥(roof Q)))
#check (exact_overlap D a : principal D ∩ childOpen D a = patch D a ∪ childStrip D a)
#check (face_branch_overlap D a : positiveFace Q ∩ branchSet Q 2 a = torus Q a)
#check (joint_mem_torus D a : B7UpperAccess.joint Q a ∈ torus Q a)

#check (depthMotion_coords D a :
  ∀ (u : I) (t : ℝ) (v : Height (D.h a)) (z : NormalDisk (seam Q a).val.delta),
    depthMotion D a (u,stripCoordinates D a ((t : loopCircle),v,z)) =
      (J.collar a).Γ (⟨t,(1-u.val)*v.val⟩,z.val))

#check (radialMotion_coords D a :
  ∀ (u : I) (t : ℝ) (z : NormalDisk (D.R a)),
    radialMotion D a (u,patchStageCoordinates D a ((t : loopCircle),z)) =
      zeroRead (J.collar a) (t,clampNormal (seam Q a).val.delta u z.val))

#check (markedTorus_parent a :
  ∀ p : FiniteKinkPorts.OuterTorus (seam Q a).val.count,
    (markedTorus a p).val = parentIn (seam Q a).val (attach (seam Q a).val p))

example (p : FiniteKinkPorts.OuterTorus (seam Q a).val.count) :
    (markedTorusHomeo a p).val = parentIn (seam Q a).val (attach (seam Q a).val p) :=
  markedTorus_parent a p

#check (joined_empty D : joinedPart D (∅ : Set (PortIndex Q 0)) = principal D)
#check (joined_univ D : joinedPart D (univ : Set (PortIndex Q 0)) = roof Q)

#check (portPushout D :
  ∀ (F : Set (PortIndex Q 0)) (a : PortIndex Q 0), a ∉ F →
    basedGroupSquareIsPushoutStatement (stepLeft D F a) (stepRight D F a)
      (stepAnchor D F a) (stepAnchor_mem D F a))

#check torus_legs D a
#check leftTorusPi1 D a
#check rightTorusPi1 D a
#check ambientToJointPi1
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7RoofCoverTarget, `B7RoofCoverGeometry, `B7RoofOpenCover,
      `B7RoofStripMotion, `B7RoofPatchMotion, `B7RoofCoverPasting,
      `B7RoofCoverRetractions, `B7RoofCoverConnected, `B7RoofVanKampen, `B7RoofTorusRead] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B7RoofCover
  for n in #[`actualOpenCoverTarget, `actualRoofCoverTarget, `actualRoofCover,
      `chooseRadii, `face_branch_overlap, `principal_rel_open, `child_rel_open, `exact_overlap,
      `principalRetraction, `childRetraction, `overlapRetraction, `joint_mem_torus,
      `depthMotion_coords, `radialMotion_coords, `portPushout, `torus_legs, `ambientToJointPi1,
      `leftTorusPi1, `rightTorusPi1] do
    unless owned.contains (ns ++ n) do throwError "Missing owned result {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axs}"
  let provenance := #[
    (`Poincare4D.B7Parent.exists_simultaneous_expanded_parentPatches, `B7ParentPatches),
    (`Poincare4D.B7Parent.isOpen_openPatch, `B7ParentPatches),
    (`Poincare4D.B7Parent.patchCoordinates, `B7ParentPatchCoordinates),
    (`Poincare4D.B7Parent.parentIn_attach, `B7ParentBoundary),
    (`Poincare4D.B7BBranch.gamma_mem_branch_iff, `B7BBranchStrip),
    (`Poincare4D.B7A.into_range, `B7AMap),
    (`Poincare4D.B7A.into_mem_region, `B7ASpines),
    (`Poincare4D.B7Roof.actualDeformation, `B7RoofDeformation),
    (`Poincare4D.B7Roof.Deformation.roofRead, `B7RoofBased),
    (`Poincare4D.B7UpperAccess.actualWitness, `B7ActualUpperAccess),
    (`DifferentialGeometry.Topology.VanKampen.fundamentalGroup_isPushout,
      `DifferentialGeometry.Topology.VanKampen.Based)]
  for (n, supplier) in provenance do
    let some i := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[i.toNat]! == supplier do
      throwError "Wrong source module for {n}, expected {supplier}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag in dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axs := axs.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in provenance do
    unless seen.contains n do throwError "Required dependency absent from closure: {n}"
  unless allowed.all axs.contains do throwError "Unexpected closure axiom set {axs.toArray}"
  logInfo m!"B7_ROOF_VANKAMPEN_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axs.toArray}"

#print axioms Poincare4D.B7RoofCover.actualRoofCover
#print axioms Poincare4D.B7RoofCover.portPushout
#print axioms Poincare4D.B7RoofCover.torus_legs
#print axioms Poincare4D.B7RoofCover.ambientToJointPi1
