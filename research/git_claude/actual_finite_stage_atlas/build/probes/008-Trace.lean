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
  for r in [`Poincare4D.ActualFiniteStageAtlasAssembly.finiteStageAssemblyTarget_holds,
            `Poincare4D.ActualStageStarNeighborhood.starNeighborhoodTarget_holds,
            `Poincare4D.ActualCorrectedFiniteAtlasProof.correctedFiniteAtlasTarget_holds,
            `Poincare4D.ActualStageRetainedBoundary.stageRetainedBoundaryTarget_holds] do
    let s ← closure r
    let b := bad s
    liftIO <| IO.println s!"ROOT\t{r}\tclosure={s.size}\tflagged={b.length}"
    for n in b do
      let m := match env.getModuleIdxFor? n with
        | some i => env.header.moduleNames[i.toNat]! | none => `here
      liftIO <| IO.println s!"  FLAG\t{n}\t{m}"
  -- which direct constants of root's star proof pull it in
  let s ← closure `Poincare4D.ActualStageStarNeighborhood.starNeighborhoodTarget_holds
  let mods : Std.HashSet Name := s.toList.foldl (fun acc n => match env.getModuleIdxFor? n with
    | some i => if (env.header.moduleNames[i.toNat]!.toString.splitOn "ollar").length > 1 then acc.insert env.header.moduleNames[i.toNat]! else acc | none => acc) {}
  liftIO <| IO.println s!"COLLAR-MODULES\t{mods.toList}"
