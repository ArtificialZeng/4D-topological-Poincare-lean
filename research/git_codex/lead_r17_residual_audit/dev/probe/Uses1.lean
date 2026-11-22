import H345MasterR4
/-! Probe (no receipt). Bounded search: does the proof/definition closure of ROOT (restricted to
non-library modules) contain TARGET?  FOUND / ABSENT (closure exhausted) / BUDGET (not decided). -/
open Lean Elab Command

def RAUu.isLib (m : Name) : Bool :=
  let r := m.getRoot
  r == `Mathlib || r == `Init || r == `Std || r == `Lean || r == `Batteries || r == `Aesop ||
  r == `Qq || r == `Plausible || r == `ProofWidgets || r == `LeanSearchClient || r == `ImportGraph ||
  r == `Lake || r == `DifferentialGeometry || r == `PoincareLib || r == `ClassifyingBundles

def RAUu.nexts (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | none => #[]
  | some ci =>
    let v := match ci with
      | .defnInfo d => d.value.getUsedConstants
      | .thmInfo d => d.value.getUsedConstants
      | .inductInfo d => d.ctors.toArray
      | .opaqueInfo d => d.value.getUsedConstants
      | _ => #[]
    ci.type.getUsedConstants ++ v

def RAUu.search (env : Environment) (target : Name) : Nat → Array Name → NameSet → Nat → String
  | 0, _, _, _ => "BUDGET(depth)"
  | fuel+1, work, seen, budget =>
    if work.isEmpty then s!"ABSENT (closure exhausted, {seen.size} constants)" else
    if seen.contains target then "FOUND" else
    if seen.size > budget then s!"BUDGET ({seen.size} constants visited)" else
    let (w', s') := work.foldl (fun (acc : Array Name × NameSet) n =>
      (RAUu.nexts env n).foldl (fun (a : Array Name × NameSet) m =>
        if a.2.contains m then a else
        match env.getModuleIdxFor? m with
        | some i => if RAUu.isLib env.header.moduleNames[i.toNat]! then a else (a.1.push m, a.2.insert m)
        | none => a) acc) (#[], seen)
    RAUu.search env target fuel w' s' budget

def RAUu.pairs : List (Name × Name) := [
  (`Poincare4D.TopChainTerminal.terminal_of_ownProduct,
   `Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition),
  (`Poincare4D.OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition,
   `Poincare4D.CountableBufferedAttachments.actualCountableHomeomorph),
  (`Poincare4D.H345.poincare_of_all_named_leaves_R4, `Poincare4D.TopChainTerminal.terminal_of_ownProduct),
  (`Poincare4D.H345.poincare_of_all_named_leaves_R4, `Poincare4D.TopChainTerminal.ownProduct_of_blockCharts),
  (`Poincare4D.TopChainTerminal.ownProduct_of_blockCharts, `Poincare4D.CompactBlockStage.actualBlockProductCore),
  (`Poincare4D.H345.poincare_of_all_named_leaves_R4, `Poincare4D.ProperExhaustionProduct.properExhaustionProductTarget_holds),
  (`Poincare4D.H345.poincare_of_all_named_leaves_R4, `Poincare4D.Section10H6.cancellationProductTarget_holds),
  (`Poincare4D.H345.poincare_of_all_named_leaves_R4, `Poincare4D.ActualFiniteSelfTransversality.finiteSelfTransversalityTarget_holds),
  (`Poincare4D.H345.poincare_of_all_named_leaves_R4, `Poincare4D.ActualFiniteTripleExclusion.finiteTripleExclusionTarget_holds),
  (`Poincare4D.H345.poincare_of_all_named_leaves_R4, `Poincare4D.CassonFiniteStandardPair.exists_actual_finite_marked_pair),
  (`Poincare4D.H345.poincare_of_all_named_leaves_R4, `Poincare4D.FiniteNormalTubeSeparation.exists_finite_separated_tube_radii)]

run_cmd do
  let env ← getEnv
  for (r, t) in RAUu.pairs do
    if !env.contains r then logInfo m!"{r} -> {t}: ROOT NOT IN ENV" else
    if !env.contains t then logInfo m!"{r} -> {t}: TARGET NOT IN ENV" else
    let res := RAUu.search env t 400 #[r] (NameSet.empty.insert r) 40000
    logInfo m!"{r} -> {t}: {res}"
