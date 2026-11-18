import ActualWhiteheadInnerPeripheralInjective
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Lean Elab Command Set Metric Real Topology Filter
open BingShrinking.Whitehead
open scoped unitInterval

local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"
  check ``angleFamilyLoop_winding_eq `ActualWhiteheadPeripheralWindingTools (← `(
    ∀ (F : C(unitInterval × unitInterval,Real.Angle))
      (periodic : ∀ s, F (s,1) = F (s,0)) (s t : unitInterval),
      angularLoopWinding (angleFamilyLoop F periodic s) =
        angularLoopWinding (angleFamilyLoop F periodic t)))
  check ``originalInnerPhaseHomeomorph_read `ActualWhiteheadPeripheralMarks (← `(
    ∀ q : Real.Angle × Real.Angle,
      originalInnerPhaseHomeomorph q = (q.1,originalMeridianNormal q.2)))
  check ``wholeInnerBoundary_meridian_read `ActualWhiteheadPeripheralMarks (← `(
    ∀ u : Real.Angle, wholeInnerBoundaryParameter (originalInnerPhaseHomeomorph (locθ₀,u)) =
      meridianMarkedParam u))
  check ``wholeInnerBoundary_longitude_read `ActualWhiteheadPeripheralMarks (← `(
    ∀ u : Real.Angle, wholeInnerBoundaryParameter (originalInnerPhaseHomeomorph (u,meridianPhase 0)) =
      longitudeParam (originalMeridianNormal (meridianPhase 0)) u))
  check ``ownCore_meridian_winding `ActualWhiteheadPeripheralMatrixReads (← `(
    ∀ b : Bool, angularLoopWinding (innerMeridianGenerator.map (ownCorePhaseDetector b).continuous) =
      if b then -1 else 1))
  check ``oldCore_meridian_winding_zero `ActualWhiteheadPeripheralMatrixReads (← `(
    ∀ b : Bool, angularLoopWinding (innerMeridianGenerator.map (oldCorePhaseDetector b).continuous) = 0))
  check ``oldCore_longitude_winding `ActualWhiteheadPeripheralMatrixReads (← `(
    ∀ b : Bool, angularLoopWinding (innerLongitudeGenerator.map (oldCorePhaseDetector b).continuous) =
      if b then 1 else -1))
  check ``innerPeripheral_generators `ActualWhiteheadPeripheralGroup (← `(
    ∀ a : FundamentalGroup (Real.Angle × Real.Angle) innerPeripheralPhaseBase,
      a = innerLongitudeClass ^ (firstPhaseWind innerPeripheralPhaseBase a).toAdd *
        innerMeridianClass ^ (secondPhaseWind innerPeripheralPhaseBase a).toAdd))
  check ``phaseLiftedInnerBoundary_pi1_injective `ActualWhiteheadInnerPeripheralInjective (← `(
    ∀ b : Bool,
      Function.Injective (FundamentalGroup.map (phaseLiftedInnerBoundary b) innerPeripheralPhaseBase)))
  check ``actualInnerBoundary_pi1_injective `ActualWhiteheadInnerPeripheralInjective (← `(
    ∀ b : Bool, Function.Injective (FundamentalGroup.map (actualInnerBoundary b)
      (originalInnerPhaseHomeomorph (locθ₀,meridianPhase 0)))))

  let owned := #[`ActualWhiteheadPeripheralWindingTools, `ActualWhiteheadPeripheralMarks,
    `ActualWhiteheadPeripheralLoops, `ActualWhiteheadPeripheralMatrixReads, `ActualWhiteheadPeripheralGroup,
    `ActualWhiteheadInnerPeripheralInjective]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  for (m,n) in #[
      (`ActualWhiteheadPeripheralLift, ``actualInnerBoundary_factors),
      (`ActualWhiteheadPeripheralLift, ``exteriorProjection_pi1_injective),
      (`ActualWhiteheadPeripheralLift, ``liftedInnerBoundary),
      (`ActualWhiteheadExteriorCoverDomain, ``liftedExterior_avoids_adjacentCore),
      (`ActualWhiteheadExteriorCoverDomain, ``liftedExterior_avoids_oldCore),
      (`ActualWhiteheadLiftedTube, ``continuousLiftedTube_avoids_oldCore),
      (`ActualWhiteheadLongitudeWinding, ``longitudeDetector_winding),
      (`ActualWhiteheadMeridianWinding, ``ownMeridianDetector_winding),
      (`ActualWhiteheadMeridianSlice, ``oldTubeLift_core),
      (`ActualWhiteheadSignedWinding, ``signedAngleDetector),
      (`Mathlib.Topology.Covering.FundamentalGroupCircle, ``AddCircle.windingNumberIso),
      (`Mathlib.Topology.Covering.FundamentalGroupCircle, ``AddCircle.windingNumber_eq_div)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualWhiteheadInnerPeripheralAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms oldCore_meridian_winding_zero
#print axioms phaseLiftedInnerBoundary_pi1_injective
#print axioms actualInnerBoundary_pi1_injective

end Poincare4D.ActualDesignDatum
