import CorrectedSeamSmoothPieces
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let root := `Poincare4D.ActualCorrectedSeamSmoothPiecesProof.correctedSeamSmoothPiecesTarget_holds
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => pure ()
  let targets : Std.HashSet String := Std.HashSet.ofList ["adjunction_cell_eq_lower_iff", "adjunction_coherence",
    "adjunction_inclusions_cover", "corrected_coherence", "extension_agrees", "coordinateLift_periodicFamily",
    "isClosedEmbedding_outsideInclusion", "gamma_zero", "gamma_one", "twist_base", "translatedOutside",
    "isOpenEmbedding_oldMap", "periodicFamily_second_half"]
  for n in seen.toList do
    match n with
    | .str _ s => if targets.contains s then IO.println s!"{s}\t{n}\t{(env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!}"
    | _ => pure ()
  IO.println s!"CLOSURE {seen.size}"
