import LocalAdmissibleCollar
import Lean

open Set Metric Topology
open Poincare4D.LocalCollar Poincare4D.PlacementContractR3
open Poincare4D.FiniteBranchingPlumbingTower Poincare4D.GlobalSelfPlumbing
open Poincare4D.ThreadingContract

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`LocalCollarTarget, `StandardRootChart,
    `RootChartRoom, `LocalAdmissibleCollar]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        roots := roots ++ ns
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  if roots.isEmpty then throwError "VACUOUS_AUDIT"
  for n in roots do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_CONSTANT {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "NONSTD3_OWNED {n}: {axioms}"
  liftTermElabM do
    let some (.defnInfo target) := env.find? ``localCollarTarget |
      throwError "MISSING_FROZEN_TARGET"
    unless target.type == mkSort Level.zero do throwError "TARGET_NOT_PROP"
    let expectedMain ← Lean.Elab.Term.elabType (← `(∀ (Q : LevelTree)
      (G : GeometricTower Q 5) (S : SourcePlacement G) (_R : SourceRootChart S),
      ∃ cut : ℝ, ∃ C : AdmissibleCollar Q cut, Nonempty (CollarLift C S)))
    unless ← Lean.Meta.isDefEq target.value expectedMain do throwError "CHANGED_TARGET_STATEMENT"
    let some (.thmInfo terminal) := env.find? ``localCollarTarget_holds |
      throwError "MISSING_TERMINAL_THEOREM"
    unless ← Lean.Meta.isDefEq terminal.type (mkConst ``localCollarTarget) do
      throwError "WRONG_TERMINAL_TYPE"
    let expectedModel ← Lean.Elab.Term.elabType (← `(∀ Q : LevelTree,
      RoundedRootChart Q (FullHandle Q) {z | ‖(z.2 : ℂ)‖ = normalRadius}
        (standardMark (Poincare4D.CoreCassonTarget.rootKinks Q))))
    let expectedCollar ← Lean.Elab.Term.elabType (← `(∀ {Q : LevelTree}
      {G : GeometricTower Q 5} {S : SourcePlacement G} (R : SourceRootChart S),
      AdmissibleCollar Q R.cut))
    let expectedLift ← Lean.Elab.Term.elabType (← `(∀ {Q : LevelTree}
      {G : GeometricTower Q 5} {S : SourcePlacement G} (R : SourceRootChart S),
      CollarLift R.admissible S))
    let expectedControlled ← Lean.Elab.Term.elabType (← `(∀ {Q : LevelTree}
      {G : GeometricTower Q 5} {S : SourcePlacement G} (R : SourceRootChart S),
      ControlledSBPlacement G R.admissible))
    let expectedClosed ← Lean.Elab.Term.elabType (← `(∀ {Q : LevelTree}
      {G : GeometricTower Q 5} {S : SourcePlacement G} (R : SourceRootChart S)
      (z : ClosedCollar Q R.closedCut),
      S.intoTower (R.lift.closedCollar z) = R.admissible.closedFrame z))
    let expectedRestriction ← Lean.Elab.Term.elabType (← `(∀ {Q : LevelTree}
      {G : GeometricTower Q 5} {S : SourcePlacement G} (R : SourceRootChart S)
      (x : OpenCollar Q R.cut), (R.lift.collar x).val =
        R.lift.closedCollar (collarRestriction Q R.closedCut R.cut R.cut_bounds.2.1 x)))
    for (n, expected) in #[(``standardRootChart, expectedModel),
        (``SourceRootChart.admissible, expectedCollar), (``SourceRootChart.lift, expectedLift),
        (``SourceRootChart.controlled, expectedControlled),
        (``SourceRootChart.closed_lift_eq, expectedClosed),
        (``SourceRootChart.restriction_lift_eq, expectedRestriction)] do
      let some ci := env.find? n | throwError "MISSING_EXACT_TYPE_ROOT {n}"
      unless ← Lean.Meta.isDefEq ci.type expected do throwError "WRONG_EXACT_TYPE {n}"
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut ax : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if roots.contains n && (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "IMPLEMENTED_BY_OWNED_ROOT {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "NONSTD3_CLOSURE_AXIOM {n}"
        ax := ax.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  liftIO <| IO.println s!"LOCAL_COLLAR_EXACT_TYPES_OWNED_SAFE_STD3_PASS roots={roots.size}"
  liftIO <| IO.println s!"LOCAL_COLLAR_UNKNOWN_CLOSURE_PASS constants={seen.size} axioms={ax.size}"
  for n in allowed do
    if ax.contains n then liftIO <| IO.println s!"CLOSURE_AXIOM {n}"

#print axioms Poincare4D.LocalCollar.localCollarTarget_holds
#print axioms Poincare4D.LocalCollar.standardRootChart_inhabited
