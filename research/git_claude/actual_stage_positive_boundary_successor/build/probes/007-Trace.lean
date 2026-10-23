import StagePositiveSuccessorTarget
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let closure (root : Name) : Std.HashSet Name := Id.run do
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
    return seen
  let bad (s : Std.HashSet Name) : Nat := (s.toList.filter fun n =>
    ["egularNeighbo", "ollaring", "BrownCollar", "Transversality.exists"].any fun b => (n.toString.splitOn b).length > 1).length
  for r in [`Poincare4D.ActualStagePositiveSuccessorNext.stagePositiveSuccessorTarget,
            `Poincare4D.ActualStagePositiveSuccessorNext.oldPositiveCut,
            `Poincare4D.ActualStagePositiveSuccessorNext.newOpenMarks,
            `Poincare4D.ActualCorrectedInfiniteCasson.stageMap,
            `Poincare4D.ActualCorrectedInfiniteCasson.generated_prefixMap,
            `Poincare4D.ActualCorrectedInfiniteCasson.correctedFiniteRelationTarget_holds,
            `Poincare4D.ActualCorrectedInfiniteCasson.stageBlock,
            `Poincare4D.ActualStageSuccessorAdjunction.nextAttach,
            `Poincare4D.ActualFiniteStageMappingCylinder.positiveBoundary,
            `Poincare4D.ActualReembeddingContract.positiveBoundary,
            `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock] do
    let s := closure r
    liftIO <| IO.println s!"ROOT\t{r}\tclosure={s.size}\tflagged={bad s}"
  let viaNode := closure `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let viaMap := closure `Poincare4D.ActualCorrectedInfiniteCasson.stageMap
  let t := closure `Poincare4D.ActualStagePositiveSuccessorNext.stagePositiveSuccessorTarget
  let flagged := t.toList.filter fun n =>
    ["egularNeighbo", "ollaring", "BrownCollar", "Transversality.exists"].any fun b => (n.toString.splitOn b).length > 1
  liftIO <| IO.println s!"TARGET-FLAGGED\t{flagged.length}\tviaNode={(flagged.filter viaNode.contains).length}\tviaStageMap={(flagged.filter viaMap.contains).length}"
