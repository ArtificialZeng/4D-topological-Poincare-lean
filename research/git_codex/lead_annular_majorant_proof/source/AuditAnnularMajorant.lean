import AnnularMajorant
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`LayerPasting, `MajorantComposition, `ScalarLayers,
    `CompactLayers, `CountableNullOpen, `DisjointPieces, `IdealAnnularFactors,
    `IdealNullFactorData, `IdealNullFactorsOpen, `FirstChangeCells,
    `FinitePiecePreservation, `FirstChangeWords, `WordPieces, `RestrictionGeometry,
    `WordCoreApprox, `FirstChangeSupports, `IdealFirstFactorOpen, `AnnularComposite,
    `ClosedExtension, `AmbientCoreAnnular, `AnnularMajorant]
  let mut names : Array Name := #[]
  for m in owned do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        names := names ++ ns
        liftIO <| IO.println s!"OWNED\t{m}\t{ns.size}"
    unless found do throwError "Missing owned module {m}"
  for (n, _) in env.constants.toList do
    if (env.getModuleIdxFor? n).isNone && !names.contains n then
      names := names.push n
  for n in names do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
  let proof := `Poincare4D.IdealHandleModel.annularMajorant_holds
  let target := `Poincare4D.IdealHandleModel.annularMajorantTarget
  let some ci := env.find? proof | throwError "Missing endpoint proof"
  unless ci.type == mkConst target do throwError "Endpoint type is not exactly the frozen constant"
  unless names.contains proof do throwError "Endpoint proof is not owned"
  let some idx := env.getModuleIdxFor? target | throwError "Missing frozen target"
  unless env.header.moduleNames[idx.toNat]! == `AnnularMajorantTarget do
    throwError "Frozen target came from the wrong module"
  let root := "/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_annular_majorant"
  let expected := root ++ "/objects/AnnularMajorantTarget.olean"
  let actual ← liftIO <| Lean.findOLean `AnnularMajorantTarget
  unless actual.toString == expected do throwError "Frozen target module shadowed: {actual}"
  for (p,h) in #[(root ++ "/source/AnnularMajorantTarget.lean",
      "df8dd3ed265f6ab607cc098efedcb197bd39c53e164da4724305bea3e89f57b5"),
      (expected,"f47cea0c76d9015a978334ee365140352bd92f4448f42981a8b44340f92cfa62")] do
    let o ← liftIO <| IO.Process.output {cmd := "/usr/bin/shasum",args := #["-a","256",p]}
    unless o.exitCode == 0 && o.stdout.startsWith (h ++ " ") do
      throwError "Frozen source/object hash mismatch: {p}"
  for (n,required) in #[( `Poincare4D.AnnularLayers.annular_for_model,
        #[`Poincare4D.AnnularLayers.ambientCore_annular, `Poincare4D.AnnularLayers.majorant_closed_extension]),
      (`Poincare4D.AnnularLayers.coreComposite_annular,
        #[`Poincare4D.AnnularLayers.stepOne_annular, `Poincare4D.AnnularLayers.stepTwo_annular,
          `Poincare4D.AnnularLayers.stepThree_annular]),
      (`Poincare4D.AnnularLayers.stepOne_annular,#[`Poincare4D.AnnularLayers.paste_compact_pieces]),
      (`Poincare4D.AnnularLayers.imageRestriction_countableNull,#[`Poincare4D.AnnularLayers.countableNull_open])] do
    let some (.thmInfo ti) := env.find? n | throwError "Missing construction theorem {n}"
    let used := ti.value.getUsedConstants
    for r in required do
      unless used.contains r do throwError "Construction theorem {n} does not consume {r}"
  liftIO <| IO.println s!"OWNED_TOTAL\t{names.size}"
  liftIO <| IO.println "ANNULAR_MAJORANT_EXACT_TYPE_ORIGIN_HASHES_ALL_OWNED_SAFE_STD3_PASS"

#print axioms Poincare4D.IdealHandleModel.annularMajorant_holds
