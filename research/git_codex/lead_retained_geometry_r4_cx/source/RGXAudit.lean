import RGXActual
import RGXAdapters
import RGXSanity
import RGXLocalCollar
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Poincare4D.PlacementContractR4
open Lean Elab Command Set Topology
open scoped Manifold ContDiff ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (GeometricTower SBDefiningData AdmissibleCollar)
open CoreCassonTarget (NoTerminalVertices)
open ActualSBDefining (actualSBDefiningData)
open ActualStableStage (definingData)

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let cwd ← liftIO IO.currentDir
  let root := if cwd.fileName == some "probe" then cwd / ".." / ".." else cwd
  for (manifest, expected) in #[
    ("STATEMENT_FREEZE.sha256", "cd95fc536c316fd184e44848785ef523de903b6ce4d2218788b49231ea95ff2b  source/RGXStatements.lean\n"),
    ("REDUCTION_FREEZE.sha256", "bdcc432fc2a7c1190b1a33a980130d5dacce4f427483570347ece12e57a2467a  source/RGXActual.lean\n")] do
    unless (← liftIO <| IO.FS.readFile (root / manifest)) == expected do
      throwError "Changed manifest {manifest}"
    let result ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", manifest], cwd := some root }
    unless result.exitCode == 0 do
      throwError "Failed freeze verification {manifest}: {result.stdout} {result.stderr}"

  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"

  check ``RetainedGeometryR4.regular_eq `RGXStatements (← `(
    ∀ {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometryR4 D),
      R.regular = (D.q '' D.limitSet)ᶜ))
  check ``sourceTheorem51TargetR4 `RGXStatements (← `(Prop))
  check ``collarLiftTargetR4 `RGXStatements (← `(
    ∀ {Q : LevelTree} {G : GeometricTower Q 5} {cut : ℝ},
      AdmissibleCollar Q cut → SourcePlacementR4 G → Prop))
  check ``controlledSBPlacementTargetR4 `RGXStatements (← `(Prop))
  check ``SourcePlacementR4.smooth_regular `RGXStatements (← `(
    ∀ {Q : LevelTree} {G : GeometricTower Q 5} (S : SourcePlacementR4 G),
      letI := S.geometry.regularCharts
      letI := G.smoothStage.charts
      PlacementContractR3.SmoothEmbedding4 (fun x : S.geometry.regular => S.intoTower x.val)))
  check ``retainedGeometryR4_explicit `RGXActual (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T),
      Nonempty (RetainedGeometryR4 (definingData T hT))))
  check ``CertifiedOffLimitCompatibility `RGXActual (← `(
    ∀ {T : LevelTree}, NoTerminalVertices T → Prop))
  check ``retainedGeometryR4_actual_of_compatibility `RGXActual (← `(
    ∀ {T : LevelTree} (hT : NoTerminalVertices T), CertifiedOffLimitCompatibility hT →
      Nonempty (RetainedGeometryR4 (actualSBDefiningData T hT))))
  check ``PlacementContractR3.SBDefiningData.toR1 `RGXAdapters (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T),
      RawDefiningComparison D → PlacementContract.SBDefiningData T))
  check ``SourcePlacementR4.toR2 `RGXAdapters (← `(
    ∀ {Q : LevelTree} {G : GeometricTower Q 5} (S : SourcePlacementR4 G)
      {G₂ : PlacementContractR2.GeometricTower Q 5},
      RawSourceComparison S G₂ → OffLimitIsIntrinsic S.defining → PlacementContractR2.SourcePlacement G₂))
  check ``SBDefiningData.toR1_q `RGXAdapters (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T) (B : RawDefiningComparison D), (D.toR1 B).q = D.q))
  check ``SBDefiningData.toR1_positiveFrontier `RGXAdapters (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T) (B : RawDefiningComparison D),
      (D.toR1 B).positiveFrontier = D.positiveFrontier))
  check ``geometricAssociationProducerTargetR4_iff `RGXAdapters (← `(
    ∀ {Q : LevelTree} {G : GeometricTower Q 5} (S : SourcePlacementR4 G)
      {G₂ : PlacementContractR2.GeometricTower Q 5}
      (B : RawSourceComparison S G₂) (h : OffLimitIsIntrinsic S.defining),
      geometricAssociationProducerTargetR4 S B h ↔
        JointAssociation.geometricAssociationProducerTarget (S.toR2 B h)))
  check ``compact_frontier_singletonR4 `RGXAdapters (← `(
    ∀ {Q : LevelTree} {G : GeometricTower Q 5} (S : SourcePlacementR4 G)
      (A : RawDefiningComparison S.defining)
      (B : ActualBetaDesign.BetaPresentation (S.defining.toR1 A))
      {x y : S.defining.K}, x ∈ S.defining.positiveFrontier → B.compactQ x = B.compactQ y → x = y))
  check ``offLimit_isOpen `RGXSanity (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T), IsOpen ((D.q '' D.limitSet)ᶜ)))
  check ``retained_subset_offLimit `RGXSanity (← `(
    ∀ {T : LevelTree} (D : SBDefiningData T), D.Retained ⊆ (D.q '' D.limitSet)ᶜ))
  check ``RetainedGeometryR4.isOpen_regular `RGXSanity (← `(
    ∀ {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometryR4 D), IsOpen R.regular))
  check ``RetainedGeometryR4.retained_subset_regular `RGXSanity (← `(
    ∀ {T : LevelTree} {D : SBDefiningData T} (R : RetainedGeometryR4 D), D.Retained ⊆ R.regular))

  check ``localCollarTargetR4_holds `RGXLocalCollar (← `(
    ∀ (Q : LevelTree) (G : GeometricTower Q 5) (S : SourcePlacementR4 G)
      (_R : SourceRootChartR4 S), ∃ cut : ℝ, ∃ C : AdmissibleCollar Q cut, Nonempty (CollarLiftR4 C S)))

  -- Compare fields against the compiled R3 constructors, including dependency order.
  let revisions : Array (Name × Name) := #[
    (``PlacementContractR3.RetainedGeometry, ``RetainedGeometryR4),
    (``PlacementContractR3.SourcePlacement, ``SourcePlacementR4),
    (``PlacementContractR3.CollarLift, ``CollarLiftR4),
    (``PlacementContractR3.ControlledSBPlacement, ``ControlledSBPlacementR4)]
  let reviseName (n : Name) : Option Name :=
    match revisions.find? (fun pair => pair.1 == n) with
    | some pair => some pair.2
    | none =>
      match n with
      | .str parent field =>
        (revisions.find? (fun pair => pair.1 == parent)).map fun pair => .str pair.2 field
      | _ => none
  let revise (e : Expr) : Expr := e.replace fun x =>
    match x with
    | .const n ls => (reviseName n).map fun n' => .const n' ls
    | .proj n i e => (reviseName n).map fun n' => .proj n' i e
    | _ => none
  for (r3, r4) in revisions do
    let some old := env.find? (r3 ++ `mk) | throwError "Missing R3 constructor {r3}"
    let some new := env.find? (r4 ++ `mk) | throwError "Missing R4 constructor {r4}"
    liftTermElabM <| Meta.forallTelescope old.type fun oldArgs oldResult =>
      Meta.forallTelescope new.type fun newArgs newResult => do
        unless oldArgs.size == newArgs.size do throwError "Changed field count for {r4}"
        let mut exceptions := 0
        for i in [:oldArgs.size] do
          let a ← oldArgs[i]!.fvarId!.getDecl
          let b ← newArgs[i]!.fvarId!.getDecl
          unless a.userName == b.userName && a.binderInfo == b.binderInfo do
            throwError "Changed binder {a.userName} in {r4}"
          if r4 == ``RetainedGeometryR4 && a.userName == `regular_eq then
            exceptions := exceptions + 1
          else
            unless ← Meta.isDefEq (revise (a.type.replaceFVars oldArgs newArgs)) b.type do
              throwError "Changed field type {a.userName} in {r4}"
        unless exceptions == (if r4 == ``RetainedGeometryR4 then 1 else 0) do
          throwError "Incorrect equality exception count for {r4}"
        unless ← Meta.isDefEq (revise (oldResult.replaceFVars oldArgs newArgs)) newResult do
          throwError "Changed constructor result {r4}"
    logInfo m!"R3_FIELD_COMPARISON_PASS {r4}"

  liftTermElabM do
    let assertDefEq (a b : TSyntax `term) : TermElabM Unit := do
      let ta ← Term.elabTerm a none
      let tb ← Term.elabTerm b none
      Term.synthesizeSyntheticMVarsNoPostponing
      unless ← Meta.isDefEq (← instantiateMVars ta) (← instantiateMVars tb) do
        throwError "Frozen definition body mismatch for {a}"
    assertDefEq (← `(sourceTheorem51TargetR4)) (← `(
      ∀ (Q : LevelTree) (G : GeometricTower Q 5), Nonempty (SourcePlacementR4 G)))
    assertDefEq (← `(controlledSBPlacementTargetR4)) (← `(
      ∀ (Q : LevelTree) (G : GeometricTower Q 5), ∃ cut : ℝ,
        ∃ C : AdmissibleCollar Q cut, Nonempty (ControlledSBPlacementR4 G C)))
    assertDefEq (← `(@collarLiftTargetR4)) (← `(
      fun {Q : LevelTree} {G : GeometricTower Q 5} {cut : ℝ}
        (C : AdmissibleCollar Q cut) (S : SourcePlacementR4 G) => Nonempty (CollarLiftR4 C S)))

  let mut roots : Array Name := #[]
  for m in #[`RGXStatements, `RGXActual, `RGXAdapters, `RGXSanity, `RGXLocalCollar] do
    let some idx := env.getModuleIdx? m | throwError "Missing audited module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing imported data {m}"
    if data.constNames.isEmpty then throwError "No declarations in audited module {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Origin mismatch for {n}"
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Disallowed owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Disallowed closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  logInfo m!"RGX_AUDIT_PASS owned={roots.size} closure={seen.size} axioms={axioms.toArray}"

end Poincare4D.PlacementContractR4
