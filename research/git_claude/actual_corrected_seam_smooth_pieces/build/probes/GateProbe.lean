import CorrectedSeamSmoothPieces
import CorrectedSeamSmoothPiecesRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`CorrectedSeamSmoothPiecesTarget` and `CorrectedSeamSmoothPiecesRaw`, the proof `CorrectedSeamSmoothPieces`, and this
gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or an imported module of root's
differential-rank scope (`BoundaryPiece*`), interior smooth atlas, collar or boundary-layer scopes. Root's SEALED
parent pieces `BoundarySmoothPieces*` must be imported.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen `piece`, `physicalMap`, `outsideF`, `outsideF_literal` and `seamPoint`;
  - root's `cell_closed`/`cell_convex`/`cells_cover`/`extension_contDiff`/`extension_agrees`/
    `outsidePhysical_contDiff`;
  - the original `explicitAttachMap`, `corrected_coherence`, `childrenInclusion` and `parentInclusion`;
  - the finite tube transfer `coordinateLift_periodicFamily`, `isOpenEmbedding_oldMap`, `oldMap_local`/`_outside`,
    `actualMap`, `commonPort`, `translatedOutside`, `localInclusion`, `outsideInclusion` and its closed embedding;
  - the adjunction port lemmas;
  - my sealed `periodicFamily_first_half`/`_second_half`, `localPoint_realization`, `twist_base`/`_normal`, `physical`;
  - `correctedMark`, `markingTwist`, `outerMark`, `gamma_zero` and `gamma_one`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: Kirby zero framing, a full Stage PS atlas, differential rank, general position, 4.3, DET. -/

#print axioms Poincare4D.ActualCorrectedSeamSmoothPiecesProof.correctedSeamSmoothPiecesTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCorrectedSeamSmoothPiecesGate
open Poincare4D.ActualCorrectedSeamSmoothPiecesNext
open Poincare4D.ActualCorrectedSeamSmoothPiecesProof (correctedSeamSmoothPiecesTarget_holds)

example : correctedSeamSmoothPiecesTarget := correctedSeamSmoothPiecesTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_correctedSeamSmoothPieces : correctedSeamSmoothPiecesTarget := correctedSeamSmoothPiecesTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw correctedSeamSmoothPiecesTarget_holds

end Poincare4D.ActualCorrectedSeamSmoothPiecesGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CorrectedSeamSmoothPiecesTarget, `CorrectedSeamSmoothPiecesRaw,
    `CorrectedSeamSmoothPieces, `GateCorrectedSeamSmoothPieces]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateCorrectedSeamSmoothPieces
    if owned.contains moduleName then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard dependency set for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      count := count + 1
      if isPrivateName n then privCount := privCount + 1
      if n.isInternalDetail then genCount := genCount + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  -- the TRANSITIVE constant closure of the producer
  let root := `Poincare4D.ActualCorrectedSeamSmoothPiecesProof.correctedSeamSmoothPiecesTarget_holds
  unless env.contains root do throwError "Missing producer"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[root]
  let mut implBy : Nat := 0
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        -- the kernel already rejects unsafe constants in theorems; `implemented_by` there is core compiler data
        if ci.isUnsafe then throwError "Unsafe constant in the producer closure: {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then implBy := implBy + 1
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => throwError "Unknown constant in the producer closure: {n}"
  -- root's sealed parent pieces ARE imported; its differential-rank (immersion) scope, interior smooth atlas, collar
  -- and boundary-layer scopes are NOT
  for m in moduleNames do
    if (m.toString.splitOn "BoundaryPiece").length > 1 || (m.toString.splitOn "InteriorSmooth").length > 1 ||
        (m.toString.splitOn "PositiveStageCollar").length > 1 || (m.toString.splitOn "StageBoundaryLayers").length > 1 then
      throwError "Unexpectedly imported root module: {m}"
  for m in [`BoundaryPieceImmersionMain, `BoundaryPieceImmersionTarget, `BoundaryPieceCoordinates,
      `BoundaryPieceRadial, `AuditBoundaryPieceImmersion, `FiniteInteriorSmoothMain, `PositiveStageCollarMain] do
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  for m in [`BoundarySmoothPiecesMain, `BoundarySmoothPiecesMaps, `BoundarySmoothPiecesCells,
      `BoundarySmoothPiecesTarget] do
    unless moduleNames.contains m do throwError "Root's sealed parent piece module not imported: {m}"
    liftIO <| IO.println s!"IMPORTED-SEALED\t{m}"
  let required : Array Name := #[`Poincare4D.ActualCorrectedSeamSmoothPiecesNext.piece,
    `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.physicalMap,
    `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.outsideF,
    `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.outsideF_literal,
    `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.seamPoint,
    `Poincare4D.ActualPeriodicBoundarySmoothPieces.cell_closed,
    `Poincare4D.ActualPeriodicBoundarySmoothPieces.cell_convex,
    `Poincare4D.ActualPeriodicBoundarySmoothPieces.cells_cover,
    `Poincare4D.ActualPeriodicBoundarySmoothPieces.extension_contDiff,
    `Poincare4D.ActualPeriodicBoundarySmoothPieces.extension_agrees,
    `Poincare4D.ActualPeriodicBoundarySmoothPieces.outsidePhysical_contDiff,
    `Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
    `Poincare4D.CoreFramedTubeBridge.corrected_coherence,
    `Poincare4D.CoreFramedTubeBridge.childrenInclusion,
    `Poincare4D.CoreFramedTubeBridge.parentInclusion,
    `Poincare4D.ExplicitFiniteGeneratorTubes.coordinateLift_periodicFamily,
    `Poincare4D.FiniteKinkGeneratorTubes.isOpenEmbedding_oldMap,
    `Poincare4D.FiniteKinkGeneratorTubes.oldMap_local,
    `Poincare4D.FiniteKinkGeneratorTubes.oldMap_outside,
    `Poincare4D.FiniteKinkGeneratorTubes.actualMap,
    `Poincare4D.FiniteKinkGeneratorTubes.commonPort,
    `Poincare4D.FiniteKinkGeneratorTubes.translatedOutside,
    `Poincare4D.FiniteKinkPlumbing.localInclusion,
    `Poincare4D.FiniteKinkPlumbing.outsideInclusion,
    `Poincare4D.FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion,
    `Poincare4D.GlobalSelfPlumbing.isClosedEmbedding_outsideInclusion,
    `DifferentialGeometry.Topology.adjunction_cell_eq_lower_iff,
    `DifferentialGeometry.Topology.adjunction_coherence,
    `DifferentialGeometry.Topology.Manifold.Attachment.adjunction_inclusions_cover,
    `Poincare4D.ActualSeamCornerLocusProof.periodicFamily_first_half,
    `Poincare4D.ActualSeamCornerLocusProof.periodicFamily_second_half,
    `Poincare4D.ActualSeamCornerLocusProof.localPoint_realization,
    `Poincare4D.ActualCorrectedMarkSmoothLiftProof.twist_base,
    `Poincare4D.ActualCorrectedMarkSmoothLiftProof.twist_normal,
    `Poincare4D.ActualCorrectedMarkSmoothLiftNext.physical,
    `Poincare4D.FiniteCorrectedOuterMark.correctedMark,
    `Poincare4D.FiniteCorrectedOuterMark.markingTwist,
    `Poincare4D.FiniteKinkPorts.outerMark,
    `Poincare4D.BoundaryPeriodicOutside.gamma_zero,
    `Poincare4D.BoundaryPeriodicOutside.gamma_one]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\t{r}"
  -- collaring-type names: allowed ONLY through the canonical original tree realization `nodeBlock`
  let suspicious (n : Name) : Bool :=
    ["egularNeighbo", "ollaring", "BrownCollar", "Transversality.exists"].any fun b => (n.toString.splitOn b).length > 1
  let closureOf (r : Name) : Std.HashSet Name := Id.run do
    let mut s : Std.HashSet Name := {}
    let mut st : Array Name := #[r]
    while !st.isEmpty do
      let n := st.back!
      st := st.pop
      unless s.contains n do
        s := s.insert n
        match env.find? n with
        | some ci =>
          let vals : Array Expr := match ci with
            | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
          for e in vals.push ci.type do
            for m in e.getUsedConstants do
              unless s.contains m do st := st.push m
        | none => pure ()
    return s
  let viaNode0 := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut tgtUp : Nat := 0
  for n in (closureOf `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.correctedSeamSmoothPiecesTarget).toList do
    if suspicious n then
      unless viaNode0.contains n do
        throwError "Collaring-type name in the frozen target NOT via canonical nodeBlock: {n}"
      tgtUp := tgtUp + 1
  liftIO <| IO.println s!"TARGET-COLLARING\t{tgtUp}\tall via canonical nodeBlock"
  let viaNode := closureOf `Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock
  let mut upstream : Nat := 0
  for n in seen.toList do
    if suspicious n then
      unless viaNode.contains n do throwError "Collaring-type name NOT via canonical nodeBlock: {n}"
      upstream := upstream + 1
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateCorrectedSeamSmoothPieces
    if owned.contains moduleName then
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | .opaqueInfo v => #[v.value] | _ => #[]
      for e in vals.push ci.type do
        for m in e.getUsedConstants do
          if suspicious m then throwError "Owned declaration {n} references a collaring-type name directly: {m}"
  liftIO <| IO.println s!"COLLARING-UPSTREAM\t{upstream}\tall via canonical nodeBlock; owned direct refs: 0"
  liftIO <| IO.println s!"CLOSURE\t{seen.size}\tcore-implemented_by\t{implBy}"
  liftIO <| IO.println s!"COUNT\t{count}\tprivate\t{privCount}\tgenerated\t{genCount}"
  liftIO <| IO.println s!"STD3\t{allowed}"
