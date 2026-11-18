import WhiteheadBoundaryLoopProducer
import Lean

namespace Poincare4D.ActualDesignDatum

open Lean Elab Command
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped Topology

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let localModule := `WhiteheadBoundaryLoopProducer
  let producer := `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.Moise252Producer
  let check (n m : Name) (expected : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some info := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let e ← Term.elabType expected
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq e info.type) do
      throwError "Exact type mismatch for {n}: {info.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"
  check ``boundaryLoop252_eq_moise252 localModule (← `(BoundaryLoop252 = Moise252))
  check ``actualWhiteheadBoundaryLoop252 localModule (← `(BoundaryLoop252))
  check ``moise252 producer (← `(Moise252))
  check ``BoundaryLoop252 `WhiteheadBoundaryPL (← `(Prop))
  check ``actualOuterCompression_of_triangulation localModule (← `(
    ∀ (b : Bool) (T : WhiteheadExteriorTriangulation b),
      (¬ Function.Injective (FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase)) →
        ∃ d : C(closedDisk, prototypeExterior b), IsActualOuterCompression b T d))
  let some ownedIdx := env.getModuleIdx? localModule | throwError "Missing consumer"
  let some owned := env.header.moduleData[ownedIdx.toNat]? | throwError "Missing consumer data"
  unless owned.constNames.size == 3 do
    throwError "Unexpected consumer declaration count {owned.constNames.size}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := owned.constNames
  let mut seen : Std.HashSet Name := {}
  let mut origins : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some info := env.find? n | throwError "Unresolved closure declaration {n}"
      if let some i := env.getModuleIdxFor? n then
        origins := origins.insert env.header.moduleNames[i.toNat]!
      if info.isUnsafe || info.isPartial then
        throwError "Rejected closure declaration {n}"
      if info.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match info with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push info.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  for (n, m) in #[
      (``moise252, producer),
      (``BoundaryLoop252, `WhiteheadBoundaryPL),
      (``actualOuterCompression_of_not_injective, `WhiteheadOuterCompression),
      (``moise252_of_lemmaTwoOrientable,
        `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.CoverReductionOrientableProducer),
      (``descentStepOrientableStatement,
        `DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.DescentStepOrientable),
      (``generalPositionInDoubleBuffered,
        `DifferentialGeometry.Topology.PiecewiseLinear.GeneralPositionInDouble)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Consumer closure misses pinned supplier {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  for m in origins.toArray.qsort Name.quickLt do
    logInfo m!"CLOSURE_MODULE {m}"
  logInfo m!"WHITEHEAD_BOUNDARY_LOOP_AUDIT_PASS owned={owned.constNames.size} closure={seen.size} modules={origins.size} axioms={axioms.toList}"

#print axioms actualWhiteheadBoundaryLoop252
#print axioms actualOuterCompression_of_triangulation

end Poincare4D.ActualDesignDatum
