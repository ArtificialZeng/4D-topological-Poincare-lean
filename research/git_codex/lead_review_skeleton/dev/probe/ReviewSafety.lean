import Section10Skeleton
import Lean

/-!
Independent scratch replay of the author all-owned audit; not official evidence.
The original theorem is INCOMPLETE. Safety/std3 success does not validate the
DESIGN-OPEN predicates or prove any node. No constants follow this audit.
-/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`Section10Geometry, `Section10SkeletonTarget, `Section10Skeleton]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ ns
    unless found do throwError "Missing owned module {m}"
  if owned.isEmpty then throwError "Vacuous owned enumeration"
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy owned constant {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
  let ns := `Poincare4D.Section10Skeleton
  for short in #[`H1Target, `H2Target, `H3Target, `H4Target, `H5Target, `H6Target,
      `H7Target, `H8Target, `OwnH7Target, `OwnH8Target, `H9Target] do
    let n := ns ++ short
    unless owned.contains n do throwError "Node not enumerated {n}"
    let some ci := env.find? n | throwError "Missing node {n}"
    match ci with
    | .defnInfo _ => pure ()
    | _ => throwError "Node must be a definition, not a proof/axiom: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Node has no module {n}"
    let m := env.header.moduleNames[idx.toNat]!
    unless m == `Section10SkeletonTarget do throwError "Wrong node module {n}: {m}"
    logInfo m!"NODE {n} MODULE {m}\n{ci.type}"
  for short in #[`H7_to_H8, `ownH7_to_ownH8, `ownH8_to_H9, `ownH7_to_H9] do
    let n := ns ++ short
    unless owned.contains n do throwError "Link not enumerated {n}"
    let some ci := env.find? n | throwError "Missing link {n}"
    match ci with
    | .thmInfo _ => pure ()
    | _ => throwError "Link is not a theorem {n}"
  for (short, supplier) in #[
      (`H7_to_H8, `Poincare4D.CompactBlockStage.CompactBlockCharts.exhaustion),
      (`H7_to_H8, `Poincare4D.ProperExhaustionProduct.properExhaustionProductTarget_holds),
      (`ownH7_to_ownH8, `Poincare4D.TopChainTerminal.originalRealizationTerminal_holds),
      (`ownH8_to_H9, `Poincare4D.TopChainTerminal.originalRealizationTerminal_holds),
      (`ownH7_to_H9, ns ++ `ownH7_to_ownH8),
      (`ownH7_to_H9, ns ++ `ownH8_to_H9)] do
    let n := ns ++ short
    match env.find? n with
    | some (.thmInfo v) =>
        unless v.value.getUsedConstants.contains supplier do
          throwError "Link {n} does not use expected supplier {supplier}"
    | _ => throwError "Missing link body {n}"
  -- Pin the actual suppliers used by the concrete types and the last links.
  for (n, m) in #[
      (`Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization, `OriginalCountableMorseDecomposition),
      (`Poincare4D.Consumers.TowerIn, `TowerConsumer),
      (`Poincare4D.Consumers.HandleThrough, `TowerConsumer),
      (`Poincare4D.CompactBlockStage.CompactBlockCharts, `CompactBlockStageTarget),
      (`Poincare4D.CompactBlockStage.CompactBlockCharts.exhaustion, `CompactBlockStageCore),
      (`Poincare4D.ProperExhaustionProduct.properExhaustionProductTarget_holds, `ProperExhaustionProduct),
      (`Poincare4D.TopChainTerminal.OwnRealizationBlockCharts, `OriginalRealizationTerminalTarget),
      (`Poincare4D.TopChainTerminal.OwnRealizationProduct, `OriginalRealizationTerminalTarget),
      (`Poincare4D.TopChainTerminal.originalRealizationTerminal_holds, `OriginalRealizationTerminal)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Supplier rebound {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Supplier nonstandard axioms {n}: {axs}"
  liftIO <| IO.println s!"ALL_OWNED_COUNT {owned.size}"
  liftIO <| IO.println "SECTION10_CONDITIONAL_SKELETON_ALL_OWNED_SAFE_STD3_PASS"
  liftIO <| IO.println "DESIGN_OPEN_H1_H6; NO_NODE_PROVED; ORIGINAL_THEOREM_INCOMPLETE"

#print axioms Poincare4D.Section10Skeleton.H7_to_H8
#print axioms Poincare4D.Section10Skeleton.ownH7_to_ownH8
#print axioms Poincare4D.Section10Skeleton.ownH8_to_H9
#print axioms Poincare4D.Section10Skeleton.ownH7_to_H9
