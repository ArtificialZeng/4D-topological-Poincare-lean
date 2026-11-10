import AngleShift
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.SliceUnclasp
  let W := `Poincare4D.BingShrinking.Whitehead
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`AngleShiftTarget, `AngleShift]
  let ownedNames : Array Name := Id.run do
    let mut acc : Array Name := #[]
    for i in [0:env.header.moduleNames.size] do
      if owned.contains env.header.moduleNames[i]! then
        acc := acc ++ env.header.moduleData[i]!.constNames
    return acc
  let mut count := 0
  for n in ownedNames do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
    count := count + 1
  let p := N ++ `angleShift_holds
  let some ci := env.find? p | throwError "Missing proof {p}"
  unless ci.type == mkConst (N ++ `angleShiftTarget) do throwError "{p} does not have the frozen target type"
  unless ownedNames.contains p do throwError "Owned enumeration misses the proof"
  let some tidx := env.getModuleIdxFor? (N ++ `angleShiftTarget) | throwError "Missing target"
  unless env.header.moduleNames[tidx.toNat]! == `AngleShiftTarget do throwError "Target not in the frozen module"
  for (n, m) in #[
      (W ++ `Ambient, `WhiteheadModel),
      (W ++ `localTube, `LocalLevelUnclasp),
      (W ++ `locθ₀, `LocalLevelUnclasp),
      (W ++ `levelTube, `LevelLoop),
      (W ++ `levelLoop, `LevelLoop),
      (W ++ `levelProj, `LevelStages),
      (N ++ `slice, `SliceUnclaspTarget),
      (N ++ `ramp, `SliceUnclasp),
      (N ++ `rampInv, `SliceUnclasp),
      (N ++ `three_lt_pi, `SliceUnclasp)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing consumed declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Consumed declaration replaced: {n} (module {env.header.moduleNames[idx.toNat]!})"
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let uses (a b : Name) : CommandElabM Unit := do
    let some b0 := body a | throwError "Missing body {a}"
    let mut acc := b0
    let mut todo := b0.filter (fun c => a.isPrefixOf c && c != a)
    let mut done : Array Name := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => a.isPrefixOf d && !done.contains d)
    unless acc.contains b do throwError "{a} does not consume {b}"
  uses (N ++ `angleShift_holds) (N ++ `pi_gt)
  uses (N ++ `angleShift_holds) (N ++ `angH)
  uses (N ++ `angleShift_holds) (N ++ `angShift_locθ₀)
  uses (N ++ `angleShift_holds) (N ++ `angShift_mem_levelTube_iff)
  uses (N ++ `angShift_mem_levelTube_iff) (N ++ `mem_levelTube_iff_of_far)
  uses (N ++ `angH) (N ++ `angShift)
  uses (N ++ `angShift) (N ++ `shiftL)
  uses (N ++ `shiftL) (N ++ `ramp)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "ANGLE_SHIFT_EXACT_FROZEN_TYPE_OWNED_STD3_PASS"

#print axioms Poincare4D.SliceUnclasp.angleShift_holds
