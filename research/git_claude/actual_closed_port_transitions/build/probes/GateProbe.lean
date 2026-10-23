import ClosedPortTransitions
import ClosedPortTransitionsRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CLOSED-PORT-TRANSITIONS.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ClosedPortTransitionsTarget` and `ClosedPortTransitionsRaw`, the proof `ClosedPortTransitions`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- an imported module of root's seam-rank, concave-collar, boundary-piece immersion, interior smooth atlas, collar or
  boundary-layer scopes.

My sealed `CorrectedSeamSmoothPieces*` and root's sealed `BoundarySmoothPieces*` must be imported.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the frozen `portTransition`, `portTransitionInv` and `portPair`;
  - my sealed `piece`, `physicalMap`, `outsideF`, `seamPoint`, `firstHalf`, `local_clause` and `outside_clause`, plus
    root's `cells_cover`;
  - the canonical `localChange`, `localChange_involutive`/`det_localChange`, `closedRealization`, `signedSwap`,
    `localPorts`, `locals_eq_outside_iff`, `localInclusion`/`outsideInclusion`, `outsidePort`, `center` and
    `adjunction_coherence`;
  - `center_formula`, `blockCenter`, `gamma_one`/`gamma_zero`, `norm_direction`, `AddCircle.coe_period` and
    `explicitAttachMap`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: full Stage PS, generator-disk general position, K4, DET, the theorem. -/

#print axioms Poincare4D.ActualClosedPortTransitionsProof.closedPortTransitionsTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualClosedPortTransitionsGate
open Poincare4D.ActualClosedPortTransitionsNext
open Poincare4D.ActualClosedPortTransitionsProof (closedPortTransitionsTarget_holds)

example : closedPortTransitionsTarget := closedPortTransitionsTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_closedPortTransitions : closedPortTransitionsTarget := closedPortTransitionsTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw closedPortTransitionsTarget_holds

end Poincare4D.ActualClosedPortTransitionsGate

/-! ## The audit, run LAST so it also covers every declaration of this gate -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ClosedPortTransitionsTarget, `ClosedPortTransitionsRaw,
    `ClosedPortTransitions, `GateClosedPortTransitions]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => `GateClosedPortTransitions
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
  let root := `Poincare4D.ActualClosedPortTransitionsProof.closedPortTransitionsTarget_holds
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
  -- my sealed seam modules and root's sealed parent pieces ARE imported; root's seam-rank, concave-collar,
  -- boundary-piece immersion, interior smooth atlas, collar and boundary-layer scopes are NOT
  for m in moduleNames do
    if (m.toString.splitOn "SeamImmersion").length > 1 || (m.toString.splitOn "SeamParameters").length > 1 ||
        (m.toString.splitOn "SeamParentImmersion").length > 1 || (m.toString.splitOn "SeamChildImmersion").length > 1 ||
        (m.toString.splitOn "Concave").length > 1 || (m.toString.splitOn "BoundaryPiece").length > 1 ||
        (m.toString.splitOn "InteriorSmooth").length > 1 || (m.toString.splitOn "PositiveStageCollar").length > 1 ||
        (m.toString.splitOn "StageBoundaryLayers").length > 1 then
      throwError "Unexpectedly imported root module: {m}"
  for m in [`CorrectedSeamImmersionMain, `SeamParameters, `SeamParentImmersion, `SeamChildImmersion,
      `FiniteConcaveCollarMain, `ConcaveGeometry, `ConcaveParameters, `BoundaryPieceImmersionMain,
      `FiniteInteriorSmoothMain, `PositiveStageCollarMain] do
    liftIO <| IO.println s!"NOT-IMPORTED\t{m}"
  for m in [`CorrectedSeamSmoothPieces, `CorrectedSeamSmoothPiecesTarget, `BoundarySmoothPiecesMain,
      `BoundarySmoothPiecesMaps, `BoundarySmoothPiecesCells, `BoundarySmoothPiecesTarget] do
    unless moduleNames.contains m do throwError "Sealed supplier module not imported: {m}"
    liftIO <| IO.println s!"IMPORTED-SEALED\t{m}"
  let required : Array Name := #[`Poincare4D.ActualClosedPortTransitionsNext.portTransition,
    `Poincare4D.ActualClosedPortTransitionsNext.portTransitionInv,
    `Poincare4D.ActualClosedPortTransitionsNext.portPair,
    `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.piece,
    `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.physicalMap,
    `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.outsideF,
    `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.seamPoint,
    `Poincare4D.ActualCorrectedSeamSmoothPiecesNext.firstHalf,
    `Poincare4D.ActualCorrectedSeamSmoothPiecesProof.local_clause,
    `Poincare4D.ActualCorrectedSeamSmoothPiecesProof.outside_clause,
    `Poincare4D.ActualPeriodicBoundarySmoothPieces.cells_cover,
    `Poincare4D.PlumbingOrientationTransitions.localChange,
    `Poincare4D.PlumbingOrientationTransitions.localChange_involutive,
    `Poincare4D.PlumbingOrientationTransitions.det_localChange,
    `Poincare4D.KinkyPlumbing.closedRealization,
    `Poincare4D.KinkyPlumbing.signedSwap,
    `Poincare4D.GlobalSelfPlumbing.localPorts,
    `Poincare4D.FiniteKinkPlumbing.locals_eq_outside_iff,
    `Poincare4D.FiniteKinkPlumbing.localInclusion,
    `Poincare4D.FiniteKinkPlumbing.outsideInclusion,
    `Poincare4D.FiniteKinkPorts.outsidePort,
    `Poincare4D.FiniteKinkPorts.center,
    `DifferentialGeometry.Topology.adjunction_coherence,
    `Poincare4D.FiniteKinkGeneratorTubes.center_formula,
    `Poincare4D.FiniteKinkGeneratorTubes.blockCenter,
    `Poincare4D.BoundaryPeriodicOutside.gamma_one,
    `Poincare4D.BoundaryPeriodicOutside.gamma_zero,
    `Poincare4D.BoundaryPeriodicOutside.norm_direction,
    `AddCircle.coe_period,
    `Poincare4D.CoreFramedTubeBridge.explicitAttachMap]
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
  for n in (closureOf `Poincare4D.ActualClosedPortTransitionsNext.closedPortTransitionsTarget).toList do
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
      | none => `GateClosedPortTransitions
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
