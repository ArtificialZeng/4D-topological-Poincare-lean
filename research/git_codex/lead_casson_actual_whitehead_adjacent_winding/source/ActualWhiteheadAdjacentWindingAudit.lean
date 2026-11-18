import ActualWhiteheadSignedWinding
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Lean Elab Command Set Metric Real Topology Filter
open BingShrinking.Whitehead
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
  check ``projectLift_adjacentCore `ActualWhiteheadAdjacentCore (← `(
    ∀ u : Real.Angle, projectLift (adjacentCore u) = tubeChart (u,0)))
  check ``adjacentCore_range `ActualWhiteheadAdjacentCore (← `(
    range adjacentCore = shiftPeriod '' (liftedSpan '' spanEdge)))
  check ``adjacentCore_avoids_edge `ActualWhiteheadAdjacentCore (← `(
    ∀ u : Real.Angle, adjacentCore u ∉ liftedSpan '' spanEdge))
  check ``adjacentValue_on_cut_iff `ActualWhiteheadAdjacentCut (← `(
    ∀ t : unitInterval, adjacentValue t ∉ Complex.slitPlane ↔ t = adjacentMidTime))
  check ``adjacentValue_eventually_signs `ActualWhiteheadAdjacentCut (← `(
    ∀ᶠ t : unitInterval in 𝓝 adjacentMidTime,
      (((t : ℝ) < 1 / 2 → (adjacentValue t).im < 0) ∧
       (1 / 2 < (t : ℝ) → 0 < (adjacentValue t).im))))
  check ``adjacentRealPhase_lifts `ActualWhiteheadAdjacentPhase (← `(
    ∀ t : unitInterval, (adjacentRealPhase t : Real.Angle) = adjacentAngleValue t))
  check ``continuous_adjacentRealPhase `ActualWhiteheadAdjacentPhase (← `(
    Continuous adjacentRealPhase))
  check ``adjacentDetector_winding `ActualWhiteheadAdjacentPhase (← `(
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦adjacentDetectorLoop⟧) = -1))
  check ``adjacentSignedCore_project `ActualWhiteheadSignedWinding (← `(
    ∀ (b : Bool) (u : Real.Angle), projectLift (adjacentSignedCore b u) =
      let a : Parameters := (u,⟨0,mem_closedBall_self (by norm_num)⟩)
      ((signedTubeParam₀ b a).1,((signedTubeParam₀ b a).2 : ℂ))))
  check ``signedAdjacentDetector_winding `ActualWhiteheadSignedWinding (← `(
    ∀ b : Bool, AddCircle.windingNumber (FundamentalGroup.fromPath ⟦signedAdjacentDetectorLoop b⟧) =
      if b then 1 else -1))

  let owned := #[`ActualWhiteheadAdjacentCore, `ActualWhiteheadAdjacentCut,
    `ActualWhiteheadAdjacentPhase, `ActualWhiteheadSignedWinding]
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
      (`WhiteheadSpanningDisk, ``injOn_spanEdge),
      (`WhiteheadSpanningDisk, ``tubeChart_zero_hookB),
      (`WhiteheadSpanningDisk, ``clasp_lower_end),
      (`ActualWhiteheadLiftedClasp, ``liftedSpan_inter_nextEdge),
      (`ActualWhiteheadLiftedClasp, ``shiftedLeftHook_formula),
      (`ActualWhiteheadLiftDetector, ``liftDetector_zero_iff),
      (`ActualWhiteheadLiftDetector, ``normalizedLiftDetector),
      (`Mathlib.Topology.Covering.FundamentalGroupCircle, ``AddCircle.windingNumber_eq_div),
      (`DesignDatum, ``prototypeTube_holds)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualWhiteheadAdjacentWindingAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms adjacentDetector_winding
#print axioms signedAdjacentDetector_winding

end Poincare4D.ActualDesignDatum
