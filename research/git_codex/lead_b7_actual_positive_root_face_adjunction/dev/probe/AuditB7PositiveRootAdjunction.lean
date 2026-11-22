import B7RoofPositiveFaceAdjunction
import B7PositiveBoundaryOverlap
import Lean

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology unitInterval
open Poincare4D B7PositiveRoot
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open B7Roof (sign rootBlock)
open B7RoofCover (Input Radii parentLongitudeParameter seam)
open B7Parent (parentIn attach)

section
variable (b e : Bool) (p : RimPort) (t : I)
variable {n : ℕ} (s : Fin n → Bool) (k : Fin n)

example : normalRadius = (1 : ℝ) / 8 ∧ portRadius = (1 : ℝ) / 4 := ⟨rfl,rfl⟩

example (x : KinkyPlumbing.Ambient) :
    rimTime x = (portRadius - ‖x.1‖ + ‖x.2‖ - normalRadius) / (2 * (portRadius - normalRadius)) := rfl

example :
    firstRadius t = normalRadius + max 0 (1 - 2 * (t : ℝ)) * (portRadius - normalRadius) ∧
    secondRadius t = normalRadius + max 0 (2 * (t : ℝ) - 1) * (portRadius - normalRadius) := ⟨rfl,rfl⟩

#check (signedLocalCylinder b : (Phase × Phase) × I ≃ₜ ↥(GlobalPlumbingBoundaryDefs.localBoundary b))
example (x : SignedBoundary b) :
    let y := KinkyPlumbing.closedRealization b (by norm_num [normalRadius, portRadius]) x.val
    let q := (signedLocalCylinder b).symm x
    ((q.1.1 : Plane), (q.1.2 : Plane), (q.2 : ℝ)) =
      (‖y.1‖⁻¹ • y.1, ‖y.2‖⁻¹ • y.2, rimTime y) := rfl
#check (signedLocalCylinder_coordinates b :
  ∀ x : TorusCylinder,
    KinkyPlumbing.closedRealization b (by norm_num [normalRadius, portRadius])
      (signedLocalCylinder b x).val =
      (firstRadius x.2 • (x.1.1 : Plane), secondRadius x.2 • (x.1.2 : Plane)))
#check (signedLocalCylinder_end b e p :
  (signedLocalCylinder b (cylinderEnd b e p)).val =
    GlobalSelfPlumbing.localPorts b (e, rimPortToTorus p))
#check (cylinderEnd_false b p :
  (((cylinderEnd b false p).1.1 : Plane), ((cylinderEnd b false p).1.2 : Plane),
    (cylinderEnd b false p).2) =
    (portRadius⁻¹ • (p.1 : Plane), normalRadius⁻¹ • (p.2 : Plane), (0 : I)))
#check (cylinderEnd_true b p :
  ((((cylinderEnd b true p).1.1 : Plane), ((cylinderEnd b true p).1.2 : Plane)),
    (cylinderEnd b true p).2) =
    (KinkyPlumbing.signedSwap b (portRadius⁻¹ • (p.1 : Plane), normalRadius⁻¹ • (p.2 : Plane)), (1 : I)))
#check (range_cylinderEnd b e : range (cylinderEnd b e) = {x : TorusCylinder | x.2 = endTime e})
#check (cell_eq_outside_iff s :
  ∀ c : BoundaryCells n, ∀ q : OutsideRim n,
    cellToPositive s c = outsideToPositive s q ↔
      ∃ a : BoundaryTrace n, attachCell s a = c ∧ attachOutside a = q)
#check (positiveBoundaryAdjunction s :
  AdjunctionSpace (attachCell s) (attachOutside (n := n)) ≃ₜ
    ↥(ActualReembeddingContract.positiveBoundary s))
#check (positiveBoundaryAdjunction_end s k e p :
  (positiveBoundaryAdjunction s
    (adjunctionCell (attachCell s) attachOutside ⟨k,cylinderEnd (s k) e p⟩)).val =
    FiniteKinkPlumbing.outsideInclusion s
      (FiniteKinkPorts.outsidePort ⟨(k,e),rimPortToTorus p⟩))
#check (positiveBoundaryZero :
  ∀ z : Fin 0 → Bool, (FiniteKinkPorts.Base 0 × sphere (0 : Plane) normalRadius) ≃ₜ
    ↥(ActualReembeddingContract.positiveBoundary z))
#check (cylinderOverlapHomeo s k :
  (Bool × RimPort) ≃ₜ
    ↥(range (fun x : TorusCylinder => cellToPositive s ⟨k,x⟩) ∩ range (outsideToPositive s)))
#check (overlap_pathComponent s k e p :
  pathComponent (cylinderOverlapHomeo s k (e,p)) =
    range (fun q : RimPort => cylinderOverlapHomeo s k (e,q)))

variable (Q : LevelTree) {J : Input Q} (D : Radii J) (a : PortIndex Q 0)
#check (roofPositiveFaceAdjunction Q : PositiveAdjunction (sign Q) ≃ₜ ↥(B7Roof.positiveFace Q))
#check (roofPositiveFaceAdjunction_apply Q :
  ∀ x : PositiveAdjunction (sign Q),
    (roofPositiveFaceAdjunction Q x).val = rootBlock Q (positiveBoundaryAdjunction (sign Q) x).val)
#check (longitudeInAdjunction_marked D a :
  ∀ θ : loopCircle, (roofPositiveFaceAdjunction Q (longitudeInAdjunction D a θ)).val =
    parentIn (seam Q a).val (attach (seam Q a).val (parentLongitudeParameter a θ)))
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7SignedRimCylinder, `B7PositiveBoundaryAdjunction, `B7PositiveBoundaryOverlap,
      `B7RoofPositiveFaceAdjunction] do
    let some i := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[i]!.constNames
  for key in #[`signedLocalCylinder_coordinates, `rimFromCylinder_to, `rimToCylinder_from,
      `signedLocalCylinder_end, `range_cylinderEnd, `positiveBoundaryAdjunction,
      `positiveBoundaryAdjunction_end, `positiveBoundaryZero, `cell_eq_outside_iff,
      `cylinderOverlapHomeo, `overlap_pathComponent, `roofPositiveFaceAdjunction,
      `longitudeInAdjunction_marked] do
    unless owned.contains (`Poincare4D.B7PositiveRoot ++ key) do throwError "Missing owned terminal {key}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden owned axiom dependency {n}: {axs}"
  let sources := #[
    (`Poincare4D.BlockSpineConstruction.localBoundary_iff_rim, `ActualLocalCylinder),
    (`Poincare4D.BlockSpineConstruction.positive_eq_model, `PositiveGeometry),
    (`Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph, `Poincare4D.KinkyPlumbing),
    (`Poincare4D.KinkyPlumbing.signedSwap_apply, `Poincare4D.KinkyPlumbing),
    (`Poincare4D.FiniteKinkPlumbing.port_coherence, `Poincare4D.FiniteKinkQuotient),
    (`DifferentialGeometry.Topology.adjunction_cell_eq_lower_iff, `DifferentialGeometry.Topology.Attachment.Basic),
    (`Poincare4D.B7Roof.rootBlock, `B7RoofTarget),
    (`Poincare4D.B7Roof.rootBlock_embedding, `B7RoofDeformation),
    (`Poincare4D.B7RoofCover.rootMarkedLongitude_parent, `B7ActualParentLongitude)]
  for (n, mod) in sources do
    let some i := env.getModuleIdxFor? n | throwError "Missing required supplier {n}"
    unless env.header.moduleNames[i.toNat]! == mod do
      throwError "Wrong source module for {n}, expected {mod}"
  let mut work := owned
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden dependency safety flag {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axs := axs.insert n
      work := work ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        work := work ++ value.getUsedConstants
      match ci with
      | .inductInfo v => work := work ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do work := work ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in sources do
    unless seen.contains n do throwError "Required proof dependency absent from closure: {n}"
  if seen.contains `Poincare4D.B7RoofCover.portPushout then
    throwError "Connected roof pushout occurs in the adjunction proof closure"
  unless allowed.all axs.contains do throwError "Unexpected closure axiom set {axs.toArray}"
  logInfo m!"B7_POSITIVE_ROOT_ADJUNCTION_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axs.toArray}"

#print axioms Poincare4D.B7PositiveRoot.signedLocalCylinder_end
#print axioms Poincare4D.B7PositiveRoot.positiveBoundaryAdjunction
#print axioms Poincare4D.B7PositiveRoot.positiveBoundaryZero
#print axioms Poincare4D.B7PositiveRoot.overlap_pathComponent
#print axioms Poincare4D.B7PositiveRoot.roofPositiveFaceAdjunction
#print axioms Poincare4D.B7PositiveRoot.longitudeInAdjunction_marked
