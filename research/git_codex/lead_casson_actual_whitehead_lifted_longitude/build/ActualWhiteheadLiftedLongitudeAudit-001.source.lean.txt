import ActualWhiteheadPrototypeExterior
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Lean Elab Command Set Metric Real Topology Filter
open BingShrinking.Whitehead
open ActualDesignOpenCharts (toPair)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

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
  check ``continuousLiftedTube_project `ActualWhiteheadLiftedTube (← `(
    ∀ (b : Bool) (p : Parameters), projectLift (continuousLiftedTube b p) = toPair (signedTubeParam₀ b p)))
  check ``continuousLiftedTube_core `ActualWhiteheadLiftedTube (← `(
    ∀ (b : Bool) (u : Real.Angle), continuousLiftedTube b (zeroTubeParam u) = adjacentSignedCore b u))
  check ``continuousLiftedTube_embedding `ActualWhiteheadLiftedTube (← `(
    ∀ b : Bool, IsClosedEmbedding (continuousLiftedTube b)))
  check ``continuousLiftedTube_disjoint_period `ActualWhiteheadLiftedTube (← `(
    ∀ b : Bool, Disjoint (range (continuousLiftedTube b)) (shiftPeriod '' range (continuousLiftedTube b))))
  check ``continuousLiftedTube_avoids_oldCore `ActualWhiteheadLiftedTube (← `(
    ∀ (b : Bool) (p : Parameters), continuousLiftedTube b p ∉ mirrorLift b '' (liftedSpan '' spanEdge)))
  check ``liftedLongitudeRadial_project `ActualWhiteheadLongitudeWinding (← `(
    ∀ (b : Bool) (w : LongitudeNormal) (t : unitInterval) (u : Real.Angle),
      projectLift (liftedLongitudeRadial b w (t,u)).val =
        toPair (signedTubeParam₀ b (tubeRadial (t,longitudeParam w u)))))
  check ``liftedLongitudeRadial_zero `ActualWhiteheadLongitudeWinding (← `(
    ∀ (b : Bool) (w : LongitudeNormal) (u : Real.Angle),
      (liftedLongitudeRadial b w (0,u)).val = adjacentSignedCore b u))
  check ``signedTube_mark_mem_exterior `ActualWhiteheadPrototypeExterior (← `(
    ∀ (b : Bool) (p : Parameters), ‖(p.2 : ℂ)‖ = 2 →
      signedTubeParam₀ b p ∈ (interior (range (signedTubeParam₀ b)))ᶜ))
  check ``liftedLongitude_projects_to_exterior `ActualWhiteheadPrototypeExterior (← `(
    ∀ (b : Bool) (w : LongitudeNormal) (t : unitInterval),
      projectLift (liftedLongitudeLoop b w t).val =
        toPair (prototypeExteriorLongitudeLoop b w t).val))
  check ``longitudeDetector_winding `ActualWhiteheadLongitudeWinding (← `(
    ∀ (b : Bool) (w : LongitudeNormal),
      AddCircle.windingNumber (FundamentalGroup.fromPath ⟦longitudeDetectorLoop b w⟧) =
        if b then 1 else -1))

  let owned := #[`ActualWhiteheadLiftedTube, `ActualWhiteheadLongitudeWinding,
    `ActualWhiteheadPrototypeExterior]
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
      (`ActualSignedCoface, ``signedTubeParam₀),
      (`ActualBoundaryPsi, ``ActualBoundaryPsi.continuous_signedTubeParam₀),
      (`ActualBoundaryPsi, ``ActualBoundaryPsi.injective_signedTubeParam₀),
      (`DesignOpenCharts, ``ActualDesignOpenCharts.toPair_signedTube),
      (`WhiteheadTube, ``tubeChart_mem_levelTube),
      (`LevelLoop, ``norm_snd_le_of_mem_levelTube),
      (`ActualWhiteheadAdjacentCut, ``adjacentAtTime_endpoints),
      (`ActualWhiteheadAdjacentPhase, ``adjacentRealPhase_lifts),
      (`ActualWhiteheadAdjacentPhase, ``adjacentRealPhase_endpoint),
      (`ActualWhiteheadSignedWinding, ``adjacentSignedCore_project),
      (`ActualWhiteheadSignedWinding, ``signedAngleDetector),
      (`Mathlib.Topology.Homotopy.Lifting, ``IsCoveringMap.liftHomotopy),
      (`Mathlib.Topology.Covering.FundamentalGroupCircle, ``AddCircle.windingNumber_eq_div)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualWhiteheadLiftedLongitudeAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms continuousLiftedTube_embedding
#print axioms continuousLiftedTube_avoids_oldCore
#print axioms liftedLongitude_projects_to_exterior
#print axioms longitudeDetector_winding

end Poincare4D.ActualDesignDatum
