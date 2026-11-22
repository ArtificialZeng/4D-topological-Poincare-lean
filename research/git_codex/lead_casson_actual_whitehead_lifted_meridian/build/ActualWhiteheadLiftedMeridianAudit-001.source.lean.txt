import ActualWhiteheadMeridianWinding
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
  check ``oldTubeLift_project `ActualWhiteheadMeridianSlice (← `(
    ∀ (b : Bool) (p : Parameters), projectLift (oldTubeLift b p) = toPair (signedTubeParam₀ b p)))
  check ``oldTubeLift_loc `ActualWhiteheadMeridianSlice (← `(
    ∀ (b : Bool) (w : closedBall (0 : ℂ) 2),
      oldTubeLift b (locθ₀,w) =
        mirrorLift b (mI,lq + (wtr : ℂ) * ((locθ₀.toCircle : ℂ) ^ 2 * (w : ℂ)))))
  check ``oldTubeLift_avoids_ownCore `ActualWhiteheadMeridianSlice (← `(
    ∀ (b : Bool) (p : Parameters), (p.2 : ℂ) ≠ 0 →
      oldTubeLift b p ∉ mirrorLift b '' (liftedSpan '' spanEdge)))
  check ``meridianMarkedParam_norm `ActualWhiteheadMeridianDetector (← `(
    ∀ u : Real.Angle, ‖((meridianMarkedParam u).2 : ℂ)‖ = 2))
  check ``liftDetector_meridianRaw `ActualWhiteheadMeridianDetector (← `(
    ∀ u : Real.Angle,
      liftDetector (mI,lq + (wtr : ℂ) * ((2 : ℂ) * (u.toCircle : ℂ))) =
        (((1 + meridianRadius * u.cos) ^ 2 - 1 : ℝ) : ℂ) +
          ((meridianRadius * u.sin : ℝ) : ℂ) * Complex.I))
  check ``ownLiftedMeridianLoop_projects `ActualWhiteheadMeridianWinding (← `(
    ∀ (b : Bool) (t : unitInterval),
      projectLift (ownLiftedMeridianLoop b t).val =
        toPair (prototypeExteriorMeridianLoop b t).val))
  check ``meridianRawHomotopy_nonzero `ActualWhiteheadMeridianWinding (← `(
    ∀ p : unitInterval × unitInterval, meridianRawHomotopy p ≠ 0))
  check ``meridianRawHomotopy_fixed `ActualWhiteheadMeridianWinding (← `(
    ∀ s : unitInterval, meridianRawHomotopy (s,0) = meridianRawHomotopy (0,0)))
  check ``ownMeridianDetector_basedHomotopy `ActualWhiteheadMeridianWinding (← `(
    ∀ b : Bool, (ownMeridianDetectorLoop b).Homotopy (ownMeridianLinearLoop b)))
  check ``ownMeridianDetector_winding `ActualWhiteheadMeridianWinding (← `(
    ∀ b : Bool, AddCircle.windingNumber (FundamentalGroup.fromPath ⟦ownMeridianDetectorLoop b⟧) =
      if b then -1 else 1))

  let owned := #[`ActualWhiteheadMeridianSlice, `ActualWhiteheadMeridianDetector, `ActualWhiteheadMeridianWinding]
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
      (`ActualWhiteheadLiftedTube, ``continuousLiftedTube_project),
      (`ActualWhiteheadLiftedTube, ``continuousLiftedTube_core),
      (`ActualWhiteheadPrototypeExterior, ``signedTube_mark_mem_exterior),
      (`ActualWhiteheadAdjacentCore, ``capsuleEdgeCoordinates_apply),
      (`ActualWhiteheadSignedWinding, ``signedAngleDetector),
      (`WhiteheadSpanningDisk, ``tubeChart_zero_arcI),
      (`WhiteheadTube, ``tubeChart_locθ₀),
      (`WhiteheadTube, ``ΘI_mI),
      (`ActualWhiteheadLiftDetector, ``liftDetector_zero_iff),
      (`ActualBoundaryPsi, ``ActualBoundaryPsi.injective_signedTubeParam₀),
      (`Mathlib.Topology.Covering.FundamentalGroupCircle, ``AddCircle.windingNumber_eq_div)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualWhiteheadLiftedMeridianAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms oldTubeLift_loc
#print axioms ownMeridianDetector_basedHomotopy
#print axioms ownMeridianDetector_winding

end Poincare4D.ActualDesignDatum
