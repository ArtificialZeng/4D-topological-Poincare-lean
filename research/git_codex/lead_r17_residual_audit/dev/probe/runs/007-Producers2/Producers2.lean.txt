import H345MasterR4
/-! Probe (no receipt). For each consumer input C of the frames, every constant (theorem or def)
in a project module whose CONCLUSION (type after all binders) mentions C. Writes dev/producers.tsv. -/
open Lean Elab Command

def RAUq.isLib (m : Name) : Bool :=
  let r := m.getRoot
  r == `Mathlib || r == `Init || r == `Std || r == `Lean || r == `Batteries || r == `Aesop ||
  r == `Qq || r == `Plausible || r == `ProofWidgets || r == `LeanSearchClient || r == `ImportGraph ||
  r == `Lake

def RAUq.consumers : List Name := [
  `Poincare4D.H2R5PortBridge.RawMiddle, `Poincare4D.H345.R2.CassonExtensionLeaf,
  `Poincare4D.H345.R2.H4Read, `Poincare4D.H345.R4.H4BoundaryPhaseReads,
  `Poincare4D.H345.R4.H4WhitneyFramingLeaf, `Poincare4D.H345.R4.SelectedPhases,
  `Poincare4D.H345.R4.H5GeometryLeaf, `Poincare4D.H345.R4.ExportChecks,
  `Poincare4D.H2R5Port.ThreadingRequestR3, `Poincare4D.ThreadingContract.FramedTower,
  `Poincare4D.R10F.Corrected.FramedTower, `Poincare4D.R10F.Corrected.MarkedStageChoice,
  `Poincare4D.R10F.SourceChoice, `Poincare4D.R11F.CoreShadowInput, `Poincare4D.R11F.RelativePhaseRead,
  `Poincare4D.H345.H1LeavesR22, `Poincare4D.H2F.VerifiedFrameR2, `Poincare4D.H2F.C3TargetR2,
  `Poincare4D.H2F.FrameDataR2, `Poincare4D.H2F.AnchoredOutput, `Poincare4D.H3.PackageR3,
  `Poincare4D.H3X.PackageAtR5, `Poincare4D.H345.H2Read,
  `Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization,
  `Poincare4D.TopChainTerminal.OwnRealizationBlockCharts, `Poincare4D.TopChainTerminal.OwnRealizationProduct,
  `Poincare4D.H345.R4.oneChunkExchangeTarget, `Poincare4D.H345.R4.ExchangedChunk,
  `Poincare4D.Section10H6.cancellationProductTarget, `Poincare4D.H345.R4.H67LeavesR4,
  `Poincare4D.H345.R4.OwnH67LeavesR4, `Poincare4D.H7S.H7TargetR3, `Poincare4D.H2F.B2Target, `Poincare4D.H2F.B3aTargetR2,
  `Poincare4D.H2F.B3bTargetR2, `Poincare4D.H2F.C1Target, `Poincare4D.H2F.C2Target, `Poincare4D.H2F.D1TargetR2,
  `Poincare4D.H2F.D2Target, `Poincare4D.CompactBlockStage.ActualCompactBlockCharts]

run_cmd do
  let env ← getEnv
  let cs := RAUq.consumers.filter fun c => env.contains c
  let missing := RAUq.consumers.filter fun c => !env.contains c
  let mut hits : Std.HashMap Name (Array String) := {}
  let mods := env.header.moduleNames
  for idx in [0:mods.size] do
    let m := mods[idx]!
    if RAUq.isLib m || m.getRoot == `DifferentialGeometry || m.getRoot == `PoincareLib then continue
    let md := env.header.moduleData[idx]!
    for n in md.constNames do
      if n.isInternal then continue
      let some ci := env.find? n | continue
      match ci with
      | .ctorInfo _ | .recInfo _ | .inductInfo _ | .quotInfo _ => continue
      | _ => pure ()
      let used := ci.type.getForallBody.getUsedConstants
      for c in cs do
        if used.contains c && !(c.isPrefixOf n) then
          let k := match ci with | .thmInfo _ => "thm" | .defnInfo _ => "def" | _ => "other"
          hits := hits.insert c ((hits.getD c #[]).push s!"{k}\t{n}\t{m}")
  let mut lines : Array String := #[]
  for c in cs do
    let hs := hits.getD c #[]
    lines := lines.push s!"## {c}\t{hs.size}"
    lines := lines ++ hs
  IO.FS.writeFile "../producers.tsv" (String.intercalate "\n" lines.toList ++ "\n")
  logInfo m!"missing consumers: {missing}"
  logInfo m!"{cs.map fun c => (c, (hits.getD c #[]).size)}"
