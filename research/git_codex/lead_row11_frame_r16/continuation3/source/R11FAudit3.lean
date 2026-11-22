import R11FAnnularGauge
import R11FChartPasting
import R11FInteriorObstruction
import R11FKAscending
import R11FLevelInterior
import R11FOpenComparison
import R11FProducer
import R11FProductInterior
import R11FReferenceGauge
import R11FRegularSheetGerm
import R11FRelativeProduct
import R11FRepairedProbe
import R11FWindingGauge
import R11FXAscender
import Lean

open Lean Elab Command

private def requireOwner (env : Environment) (name module : Name) : CommandElabM Unit := do
  let some idx := env.getModuleIdxFor? name | throwError "Declaration missing: {name}"
  unless env.header.moduleNames[idx.toNat]! == module do
    throwError "{name} must come from {module}"

private def requireBodyDependency (env : Environment) (name dependency : Name) : CommandElabM Unit := do
  let some decl := env.find? name | throwError "Declaration missing: {name}"
  let some body := decl.value? (allowOpaque := true) | throwError "Body missing: {name}"
  unless body.getUsedConstants.contains dependency do
    throwError "{name} must use {dependency}"

run_cmd do
  let env := (← getEnv).setExporting false
  let owners : Array Name := #[`R11FAnnularGauge,`R11FChartPasting,`R11FInteriorObstruction,`R11FKAscending,
    `R11FLevelInterior,`R11FOpenComparison,`R11FProducer,`R11FProductInterior,
    `R11FReferenceGauge,`R11FRegularSheetGerm,`R11FRelativeProduct,`R11FRepairedProbe,
    `R11FWindingGauge,`R11FXAscender]
  let known : Array Name := #[`Classical.choice,`Quot.sound,`propext]
  let mut roots : Array Name := #[]
  for owner in owners do
    let some idx := env.header.moduleNames.idxOf? owner | throwError "Module missing: {owner}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "No declarations in {owner}"
    for name in names do
      let some ci := env.find? name | throwError "Owned declaration missing: {name}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Disallowed owned declaration: {name}"
    roots := roots ++ names
    liftIO <| IO.println s!"MODULE {owner} {names.size}"
  for (name, owner) in #[
    (`Poincare4D.R11F.relativeGaugeExtension_iff_homotopic,`R11FAnnularGauge),
    (`Poincare4D.R11F.CompatibleCharts.paste,`R11FChartPasting),
    (`Poincare4D.R11F.wallModel_no_chart_on_disk,`R11FInteriorObstruction),
    (`Poincare4D.R11F.canonicalX_middle_germs_of_regular_interior,`R11FKAscending),
    (`Poincare4D.R11F.interior_of_open_standard_chart,`R11FLevelInterior),
    (`Poincare4D.R11F.actualOpenComparison,`R11FOpenComparison),
    (`Poincare4D.R11F.canonical_active_h5_of_relative_products,`R11FProducer),
    (`Poincare4D.R11F.RelativeProductAtlas.open_center_product,`R11FProductInterior),
    (`Poincare4D.R11F.ReferenceCornerGerm.reflectNormal,`R11FReferenceGauge),
    (`Poincare4D.R11F.singleSheetGerm_of_regularEmbedding,`R11FRegularSheetGerm),
    (`Poincare4D.R11F.markedProductFitOfAtlas,`R11FRelativeProduct),
    (`Poincare4D.R11F.repaired_h5_empty_of_odd_B_connecting,`R11FRepairedProbe),
    (`Poincare4D.R11F.relativeGaugeExtension_iff_winding,`R11FWindingGauge),
    (`Poincare4D.R11F.canonicalX_open_germs_iff_middle,`R11FXAscender)] do
    requireOwner env name owner
  requireBodyDependency env `Poincare4D.R11F.canonical_h5_of_relative_products
    `Poincare4D.R11F.canonical_h5_of_leaves
  requireBodyDependency env `Poincare4D.R11F.markedProductFitOfAtlas
    `Poincare4D.R11F.RelativeProductAtlas.adapted
  requireBodyDependency env `Poincare4D.R11F.repaired_h5_empty_of_odd_B_connecting
    `Poincare4D.R11F.repaired_h5_empty_of_forward_trapped_plus
  let mut pending := roots.toList
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Closure constant missing: {name}"
      pending := ci.type.getUsedConstants.toList ++ pending
      if let some val := ci.value? (allowOpaque := true) then
        pending := val.getUsedConstants.toList ++ pending
      match ci with
      | .inductInfo v => pending := v.all ++ v.ctors ++ pending
      | .recInfo v =>
        for rule in v.rules do
          pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
      | .axiomInfo _ =>
        unless known.contains name do throwError "Disallowed closure axiom: {name}"
        axioms := axioms.insert name
      | _ => pure ()
  liftIO <| IO.println s!"OWNED {roots.size}; CLOSURE {seen.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "R11F_CONTINUATION3_THROWING_PASS"
