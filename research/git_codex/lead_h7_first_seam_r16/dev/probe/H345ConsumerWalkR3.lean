import H345AuditR2
import H345Sanity
import Lean
open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets := #[`Poincare4D.H2F.CompareTargetR2, `Poincare4D.H2F.compare2_ne_zero_of_two,
    `Poincare4D.H2F.compare3_ne_zero_of_three,
    `Poincare4D.H345.CharacteristicCompareLeaf, `Poincare4D.H345.H345CertificateR2.compare,
    `Poincare4D.H345.H345Certificate.characteristicCompare]
  let used (n : Name) (types : Bool) : Array Name :=
    match env.find? n with
    | none => #[]
    | some ci =>
      ((if types then ci.type.getUsedConstants else #[]) ++
        ((ci.value? true).map (fun e => e.getUsedConstants)).getD #[])
  let closure (root : Name) : Std.HashSet Name := Id.run do
    let mut todo := #[root]
    let mut seen : Std.HashSet Name := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      for d in used n true do
        if !seen.contains d then todo := todo.push d
    return seen
  for r in #[`Poincare4D.H345.poincare_of_all_named_leaves_R2,
      `Poincare4D.H3.h3b_of_jointR4,
      `Poincare4D.H345.H345CertificateR2.mk] do
    let ds := closure r
    let hits := targets.filter (fun n => ds.contains n)
    logInfo m!"{r}: {hits}"
  for mod in #[`H345Leaves, `H345LeavesR2, `H345CompareR2, `H345Sanity, `H345SanityR2, `H2FCompareR2] do
    let some i := env.header.moduleNames.idxOf? mod | throwError "Missing {mod}"
    for n in env.header.moduleData[i]!.constNames do
      let proof := targets.filter (fun h => (used n false).contains h)
      if !proof.isEmpty then logInfo m!"{mod} {n} value reads {proof}"
