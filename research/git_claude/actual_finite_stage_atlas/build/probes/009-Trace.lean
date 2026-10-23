import FiniteStageAtlas
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let closure (root : Name) : CommandElabM (Std.HashSet Name) := do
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
  let bad (s : Std.HashSet Name) : List Name := s.toList.filter fun n =>
    ["egularNeighbo", "ollaring", "BrownCollar", "Transversality.exists"].any fun b => (n.toString.splitOn b).length > 1
  for r in [`Poincare4D.ActualFiniteStageAtlasNext.finiteStageAtlasTarget,
            `Poincare4D.ActualCorrectedInfiniteCasson.Stage,
            `Poincare4D.ActualStageRetainedBoundary.retainedStageBoundary,
            `Poincare4D.ActualCorrectedInfiniteCasson.stageBlock,
            `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock,
            `Poincare4D.CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock,
            `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph,
            `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Complement,
            `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.block_not_mem_two_levels,
            `Poincare4D.CassonDesignRealization.ArbitraryTree.disjoint_regions,
            `Poincare4D.ActualCorrectedInfiniteCasson.isClosedEmbedding_stageBlock,
            `Poincare4D.ActualCorrectedInfiniteCasson.complete_corrected_seam,
            `Poincare4D.ActualStageRetainedBoundary.stageBlock_mem_iff,
            `Poincare4D.ActualFiniteStageOffSeam.offSeam_chart,
            `Poincare4D.ActualFiniteStageOffSeam.seam_mem_starOpenSet] do
    let s ← closure r
    let b := bad s
    liftIO <| IO.println s!"ROOT\t{r}\tclosure={s.size}\tflagged={b.length}"
  -- which direct constants of root's star proof pull it in
  let s ← closure `Poincare4D.ActualStageStarNeighborhood.starNeighborhoodTarget_holds
  let mods : Std.HashSet Name := s.toList.foldl (fun acc n => match env.getModuleIdxFor? n with
    | some i => if (env.header.moduleNames[i.toNat]!.toString.splitOn "ollar").length > 1 then acc.insert env.header.moduleNames[i.toNat]! else acc | none => acc) {}
  liftIO <| IO.println s!"COLLAR-MODULES\t{mods.toList}"
