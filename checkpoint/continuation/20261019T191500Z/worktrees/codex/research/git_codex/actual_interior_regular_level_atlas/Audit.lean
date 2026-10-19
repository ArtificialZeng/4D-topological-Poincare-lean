import ActualInteriorRegularLevel
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`InteriorEuclideanAtlas, `InteriorRestrictionAtlas,
    `InteriorRegularLevelAtlas, `ActualInteriorRegularLevel]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe declaration: {n}"
        if ci.isAxiom then throwError "Unexpected axiomatic declaration: {n}"
        count := count + 1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing owned mathematical source"
  if count < 30 then throwError "Unexpectedly small owned declaration set: {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.InteriorEuclideanAtlas.interiorOpen_boundaryless
#check @Poincare4D.InteriorEuclideanAtlas.interiorChartedSpace
#check @Poincare4D.ActualInteriorRegularLevel.levelChartedSpace
#check @Poincare4D.ActualInteriorRegularLevel.level_isManifold
#check @Poincare4D.ActualInteriorRegularLevel.literalLevelHomeomorph
#check @Poincare4D.ActualInteriorRegularLevel.natural_inclusion_smooth
#print axioms Poincare4D.ActualInteriorRegularLevel.levelChartedSpace
#print axioms Poincare4D.ActualInteriorRegularLevel.level_isManifold
#print axioms Poincare4D.ActualInteriorRegularLevel.natural_inclusion_smooth
