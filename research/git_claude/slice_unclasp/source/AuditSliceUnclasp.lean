import SliceUnclasp
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.SliceUnclasp
  let W := `Poincare4D.BingShrinking.Whitehead
  let B := `Poincare4D.BingShrinking
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SliceUnclaspTarget, `SliceUnclasp]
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
  for (p, t) in #[(N ++ `sliceMove_holds, N ++ `sliceMoveTarget), (N ++ `sliceStages_holds, N ++ `sliceStagesTarget)] do
    let some ci := env.find? p | throwError "Missing proof {p}"
    unless ci.type == mkConst t do throwError "{p} does not have the frozen target type"
    unless ownedNames.contains p do throwError "Owned enumeration misses the proof {p}"
    let some idx := env.getModuleIdxFor? t | throwError "Missing target {t}"
    unless env.header.moduleNames[idx.toNat]! == `SliceUnclaspTarget do throwError "Target {t} not in the frozen module"
  for (n, m) in #[
      (W ++ `Ambient, `WhiteheadModel),
      (W ++ `solidTorus, `WhiteheadModel),
      (W ++ `localTube, `LocalLevelUnclasp),
      (W ++ `locθ₀, `LocalLevelUnclasp),
      (W ++ `localLift, `LocalLevelUnclasp),
      (W ++ `localTwist, `LocalLevelUnclasp),
      (W ++ `boxNorm_localTwist_localLift_le, `LocalLevelUnclasp),
      (W ++ `circleContraction, `CircleContraction),
      (W ++ `cNorm_circleContraction, `CircleContraction),
      (W ++ `exists_iterate_profile_le_half, `MoveTools),
      (B ++ `ShrinksInside, `DefiningSequence),
      (B ++ `exists_homeomorph_of_pairwise_disjoint_supports, `BoxChartShrinking),
      (`OpenPartialHomeomorph.exists_transport', `StandardStages),
      (N ++ `slice, `SliceUnclaspTarget)] do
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
  uses (N ++ `sliceMove_holds) (W ++ `localLift)
  uses (N ++ `sliceMove_holds) (N ++ `sliceTwist)
  uses (N ++ `sliceMove_holds) (N ++ `angCIter)
  uses (N ++ `sliceMove_holds) (N ++ `sliceTwist_localLift)
  uses (N ++ `sliceMove_holds) (W ++ `boxNorm_localTwist_localLift_le)
  uses (N ++ `sliceMove_holds) (W ++ `exists_iterate_profile_le_half)
  uses (N ++ `angC) (N ++ `CC)
  uses (N ++ `CC) (W ++ `circleContraction)
  uses (N ++ `aN_angC) (W ++ `cNorm_circleContraction)
  uses (N ++ `sliceStages_holds) (N ++ `sliceMove_holds)
  uses (N ++ `sliceStages_holds) (`OpenPartialHomeomorph.exists_transport')
  uses (N ++ `sliceStages_holds) (B ++ `exists_homeomorph_of_pairwise_disjoint_supports)
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "SLICE_UNCLASP_EXACT_FROZEN_TYPES_OWNED_STD3_PASS"

#print axioms Poincare4D.SliceUnclasp.sliceMove_holds
#print axioms Poincare4D.SliceUnclasp.sliceStages_holds
