import CorrectedSeamSmoothPieces
open Lean Elab Command in
run_cmd do
  let env ← getEnv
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
  for s in ["adjunction_cell_eq_lower_iff", "adjunction_coherence", "adjunction_inclusions_cover", "corrected_coherence",
      "extension_agrees", "extension_contDiff", "cell_closed", "cell_convex", "cells_cover", "outsidePhysical_contDiff",
      "periodicFamily_first_half", "periodicFamily_second_half", "localPoint_realization", "coordinateLift_periodicFamily",
      "isOpenEmbedding_oldMap", "oldMap_local", "oldMap_outside", "translatedOutside", "commonPort", "actualMap",
      "isClosedEmbedding_outsideInclusion", "gamma_zero", "gamma_one", "twist_base", "twist_normal", "physical",
      "explicitAttachMap", "correctedMark", "markingTwist", "outerMark", "localInclusion", "outsideInclusion",
      "localPoint_formula", "outsideF_literal", "outsideF", "firstHalf", "seamPoint", "piece", "physicalMap",
      "childrenInclusion", "parentInclusion", "isClosedEmbedding_outsideInclusion", "injective_outsidePorts"] do
    for n in seen.toList do
      if n.getString! == s then IO.println s!"{s}\t{n}"
  IO.println s!"CLOSURE {seen.size}"
