import DifferentialGeometry.Topology.PiecewiseLinear.BallInterior
import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed
import DifferentialGeometry.Topology.PiecewiseLinear.BallStarring
import DifferentialGeometry.Topology.PiecewiseLinear.ConePairExtension
import DifferentialGeometry.Topology.PiecewiseLinear.ConeSphereBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCells
import DifferentialGeometry.Topology.PiecewiseLinear.StarSubdivision
import Lean.Util.CollectAxioms
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ModPkgExt

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`DifferentialGeometry.Topology.PiecewiseLinear.BallInterior,`DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed,`DifferentialGeometry.Topology.PiecewiseLinear.BallStarring,`DifferentialGeometry.Topology.PiecewiseLinear.ConePairExtension,`DifferentialGeometry.Topology.PiecewiseLinear.ConeSphereBoundary,`DifferentialGeometry.Topology.PiecewiseLinear.DerivedNeighborhoodCells,`DifferentialGeometry.Topology.PiecewiseLinear.StarSubdivision]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
  for _h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if targets.contains m then
      liftIO <| IO.println ("PACKAGE\t" ++ (Json.mkObj [
        ("module",toJson m.toString),
        ("package",toJson (env.getModulePackageByIdx? i))]).compress)
      let filename ← findOLean m
      let (md, region) ← liftIO <| readModuleData filename
      let extkeys := md.entries.map fun e => e.1.toString
      unless extkeys.contains "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt" do throwError "Package extension key absent {m}: {extkeys}"
      liftIO <| IO.println ("MODULEDATA\t" ++ (Json.mkObj [
        ("module",toJson m.toString),("isModule",toJson md.isModule),
        ("imports",toJson (reprStr md.imports)),
        ("constNames",toJson (md.constNames.map Name.toString)),
        ("extraConstNames",toJson (md.extraConstNames.map Name.toString)),
        ("extension_sizes",toJson (md.entries.map fun e => (e.1.toString,e.2.size)))]).compress)
      let normalized := { md with entries := md.entries.filter (fun e => e.1.toString != "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt") }
      liftIO <| saveModuleData (System.FilePath.mk "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/parallel_codex/lashof_canonical_reference_bridge/evidence/normalized-native" / (m.toString ++ ".olean")) m normalized
      let _ := region
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if targets.contains m then
        let ib := Lean.Compiler.getImplementedBy? env n
        let axs ← collectAxioms n
        liftIO <| IO.println ("DECL\t" ++ (Json.mkObj [
          ("module",toJson m.toString),("name",toJson n.toString),
          ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n)),
          ("level_params",toJson (ci.levelParams.map Name.toString)),
          ("type_hash",toJson ci.type.hash.toNat),("value_hash",toJson ((ci.value? true).map fun e => e.hash.toNat)),
          ("unsafe",toJson ci.isUnsafe),("partial",toJson ci.isPartial),
          ("own_axiom",toJson ci.isAxiom),("implemented_by",toJson (ib.map Name.toString)),
          ("axioms",toJson (axs.toList.map Name.toString))]).compress)
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || ib.isSome then throwError "Unsafe reference {n}"
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
