import B7OriginalPositiveFaceCover
import Lean

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval
open scoped ContinuousMap
open Poincare4D B7PositiveRoot B7PositiveFaceCover
open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open B7Roof (sign positiveFace rootBlock)
open DifferentialGeometry.Topology.VanKampen

section
variable {n : ℕ} (s : Fin n → Bool) (k : Fin n) (e : Bool)

#check (preimage_U s k :
  quotient s ⁻¹' U s k = Sum.inl '' {c | c.fst ≠ k ∨ (c.snd.2 : ℝ) < 2/5 ∨ 3/5 < (c.snd.2 : ℝ)} ∪ range Sum.inr)
#check (preimage_V s k :
  quotient s ⁻¹' V s k = Sum.inl '' {c | c.fst = k ∧ 1/5 < (c.snd.2 : ℝ) ∧ (c.snd.2 : ℝ) < 4/5})
#check (isOpen_U s k : IsOpen (U s k))
#check (isOpen_V s k : IsOpen (V s k))
#check (cover s k : U s k ∪ V s k = univ)
#check (VRead s k : (TorusPhases × ↥(band (1/5) (4/5))) ≃ₜ ↥(V s k))
#check (overlapRead s k false : (RimPort × ↥(band (1/5) (2/5))) ≃ₜ ↥(overlapPiece s k false))
#check (overlapRead s k true : (RimPort × ↥(band (3/5) (4/5))) ≃ₜ ↥(overlapPiece s k true))
#check (B7PositiveFaceCover.overlap_pathComponent s k e :
  ∀ p : RimPort × ↥(overlapBand e),
    pathComponent (overlapIntoW s k e p) = overlapPieceIn s k e)
example : (objectTime false : ℝ) = 3/10 ∧ (objectTime true : ℝ) = 7/10 := ⟨rfl,rfl⟩
example : object s k e =
    atCylinder s k ((cylinderEnd (s k) e nativeRimPort).1,objectTime e) := rfl
#check (nativeRimPort_original : rimPortToTorus nativeRimPort = GlobalPlumbingBoundaryLoop.markedPort)
#check (object_ne s k : object s k false ≠ object s k true)
#check (UMotion s k : C(I × ↥(U s k),↥(U s k)))
#check (VMotion s k : C(I × ↥(V s k),↥(V s k)))
#check (UMotion_zero s k : ∀ x, UMotion s k (0,x) = x)
#check (VMotion_zero s k : ∀ x, VMotion s k (0,x) = x)
#check (UMotion_one s k : ∀ x, (UMotion s k (1,x)).val ∈ range (outside s) ∪ cell s '' {c | c.1 ≠ k})
#check (VMotion_one s k : ∀ x, (VMotion s k (1,x)).val ∈ range (fun p : TorusPhases => atCylinder s k (p,midpoint)))
#check UMotion_fixed s k
#check VMotion_fixed s k
#check (push_one_overlap s k e :
  ∀ (p : RimPort) (t : ↥(overlapBand e)),
    push s k 1 (overlapRead s k e (p,t)).val = outside s (attachOutside ⟨(k,e),p⟩))
#check (nativeOutsideWhisker k :
  Path (outsideEnd k false nativeRimPort) (outsideEnd k true nativeRimPort))
#check (nativeOutsideWhisker_normal k :
  ∀ t : I, (nativeOutsideWhisker k t).2 = nativeRimPort.2)
#check (nativeUWhisker s k : Path (objectU s k false) (objectU s k true))
#check (nativeVWhisker s k : Path (objectV s k false) (objectV s k true))
#check (markedPushout s k :
  selectedGroupoidSquareIsPushoutStatement (range (object s k)) (U s k) (V s k))

variable (Q : LevelTree) (j : Fin (Q.kinkCount 0 (rootVertex Q)))
#check (roofFullPushout Q j : fullGroupoidSquareIsPushoutStatement (roofU Q j) (roofV Q j))
#check (roofMarkedPushout Q j :
  selectedGroupoidSquareIsPushoutStatement (roofMarks Q j) (roofU Q j) (roofV Q j))
#check (roofMarks_eq Q j : roofMarks Q j = range (roofObject Q j))
#check (roof_endMark Q j e :
  ∀ (p : RimPort) (t : ↥(overlapBand e)),
    (roofPositiveFaceAdjunction Q (push (sign Q) j 1 (overlapRead (sign Q) j e (p,t)).val)).val =
      rootBlock Q (FiniteKinkPlumbing.outsideInclusion (sign Q)
        (FiniteKinkPorts.outsidePort ⟨(j,e),rimPortToTorus p⟩)))
#check roof_preimage_U Q j
#check roof_preimage_V Q j
#check roofOverlap_pathComponent Q j
#check roofUMotion_one Q j
#check roofVMotion_one Q j
#check roofNativeUWhisker Q j
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7PositiveFaceOpenSets,`B7PositiveFaceReads,`B7PositiveFaceMotion,
      `B7OutsideBasePaths,`B7PositiveFaceGroupoid,`B7PositiveFaceSelectedObjects,`B7OriginalPositiveFaceCover] do
    let some i := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[i]!.constNames
  for n in #[`preimage_U,`preimage_V,`cover,`overlapRead,`overlap_pathComponent,`object_ne,
      `UMotion_fixed,`VMotion_fixed,`push_one_overlap,`outsideBase_joined,`nativeOutsideWhisker,
      `nativeUWhisker,`representative_U,`markedPushout,`roofMarkedPushout,`roof_endMark] do
    unless owned.contains (`Poincare4D.B7PositiveFaceCover ++ n) do
      throwError "Missing owned terminal {n}"
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axiom dependency {n}: {axs}"
  let suppliers := #[
    (`Poincare4D.B7PositiveRoot.signedLocalCylinder_end,`B7SignedRimCylinder),
    (`Poincare4D.B7PositiveRoot.range_cylinderEnd,`B7SignedRimCylinder),
    (`Poincare4D.B7PositiveRoot.cell_eq_outside_iff,`B7PositiveBoundaryAdjunction),
    (`Poincare4D.B7PositiveRoot.rimPort_pathConnected,`B7PositiveBoundaryOverlap),
    (`Poincare4D.B7PositiveRoot.roofPositiveFaceAdjunction,`B7RoofPositiveFaceAdjunction),
    (`Poincare4D.GlobalPlumbingBoundaryLoop.markedPort,`Poincare4D.GlobalPlumbingBoundaryLoop),
    (`Poincare4D.FiniteKinkPorts.outer_band_mem_base,`Poincare4D.FiniteKinkPorts),
    (`DifferentialGeometry.Topology.VanKampen.seifertVanKampen,`DifferentialGeometry.Topology.VanKampen.FullGroupoid),
    (`DifferentialGeometry.Topology.VanKampen.seifertVanKampenOn,`DifferentialGeometry.Topology.VanKampen.SelectedObjects)]
  for (n,mod) in suppliers do
    let some i := env.getModuleIdxFor? n | throwError "Missing required supplier {n}"
    unless env.header.moduleNames[i.toNat]! == mod do throwError "Wrong module for {n}, expected {mod}"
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
  for (n,_) in suppliers do
    unless seen.contains n do throwError "Required proof dependency absent from closure: {n}"
  if seen.contains `Poincare4D.B7RoofCover.portPushout then
    throwError "Connected roof port pushout occurs in the proof closure"
  unless allowed.all axs.contains do throwError "Unexpected closure axiom set {axs.toArray}"
  logInfo m!"B7_POSITIVE_FACE_COVER_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axs.toArray}"

#print axioms Poincare4D.B7PositiveFaceCover.overlap_pathComponent
#print axioms Poincare4D.B7PositiveFaceCover.push_one_overlap
#print axioms Poincare4D.B7PositiveFaceCover.outsideBase_joined
#print axioms Poincare4D.B7PositiveFaceCover.nativeUWhisker
#print axioms Poincare4D.B7PositiveFaceCover.roofFullPushout
#print axioms Poincare4D.B7PositiveFaceCover.roofMarkedPushout
