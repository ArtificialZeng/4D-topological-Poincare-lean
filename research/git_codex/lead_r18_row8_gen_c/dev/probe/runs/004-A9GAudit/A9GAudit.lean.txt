import A9GDisjoint
import A9GCrossingsBased
import A9GInhabitants
import Lean

set_option autoImplicit false

/-! ### Axiom prints of T1, T2, universal/degenerate witnesses, and graded clauses (a)–(d) -/

#print axioms Poincare4D.A9G.generalCollarGeometryR2
#print axioms Poincare4D.A9G.multiPortGeometryR2
#print axioms Poincare4D.A9G.multiPortPos_ne_multiPortNeg
#print axioms Poincare4D.A9G.multiPort_opposite_signs
#print axioms Poincare4D.A9G.everyPortTreeGeometryR2
#print axioms Poincare4D.A9G.zeroTwoGeometryR2
#print axioms Poincare4D.A9G.zeroTwo_counts
#print axioms Poincare4D.A9G.collarCore_disjoint
#print axioms Poincare4D.A9G.joinedTorus_disjoint_collarCore
#print axioms Poincare4D.A9G.collarCore_normalCrossings_general
#print axioms Poincare4D.A9G.collarCore_based
#print axioms Poincare4D.A9G.complement_pathConnected_general

/-! ### Owned-module and transitive-closure constant audit + exact syntactic gate-type check -/

open Lean Elab Command Meta in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`A9GDisjoint, `A9GCrossingsBased, `A9GInhabitants]
  let moduleNames := env.header.moduleNames

  -- 1. Check exact syntactic type of T1 (`generalCollarGeometryR2`) derived from `unaryCollarGeometryR2`
  let uCi := (env.find? ``Poincare4D.A9Y.unaryCollarGeometryR2).get!
  let gCi := (env.find? ``Poincare4D.A9G.generalCollarGeometryR2).get!
  match uCi.type with
  | .forallE n0 t0 (.forallE n1 t1 (.forallE n2 t2 (.forallE n3 t3
      (.forallE _ _ (.forallE _ _ (.forallE _ _ rest _) _) _) bi3) bi2) bi1) bi0 =>
    if rest.hasLooseBVar 0 || rest.hasLooseBVar 1 || rest.hasLooseBVar 2 then
      throwError "Unexpected dependency on hport/k₀/hk"
    let expected := Expr.forallE n0 t0 (.forallE n1 t1 (.forallE n2 t2 (.forallE n3 t3
      (rest.lowerLooseBVars 3 3) bi3) bi2) bi1) bi0
    unless expected == gCi.type do
      throwError "Syntactic type mismatch!\nExpected:\n{expected}\nActual:\n{gCi.type}"
    liftIO <| IO.println "GATE_TYPE_EXACT: Poincare4D.A9G.generalCollarGeometryR2 == stripped(Poincare4D.A9Y.unaryCollarGeometryR2)"
  | _ => throwError "Unexpected binder shape on unaryCollarGeometryR2"

  -- 2. Audit every declaration (including private and generated) in all owned modules
  let mut counts : Std.HashMap Name Nat := {}
  let mut totalOwned : Nat := 0
  for (n, ci) in env.constants.toList do
    let modName? := match env.getModuleIdxFor? n with
      | some idx => some moduleNames[idx.toNat]!
      | none => none
    if let some modName := modName? then
      if owned.contains modName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do
          throwError "Forbidden axiom in {modName}.{n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy in {modName}.{n}"
        if ci.isAxiom then
          throwError "Owned axiom declaration in {modName}.{n}"
        if n.toString.endsWith "_unsafe_rec" then
          throwError "Forbidden _unsafe_rec constant in {modName}: {n}"
        totalOwned := totalOwned + 1
        counts := counts.insert modName (counts.getD modName 0 + 1)
  for modName in owned do
    let c := counts.getD modName 0
    if c == 0 then throwError "No declarations found in owned module {modName}"
    liftIO <| IO.println s!"OWNED_MODULE\t{modName}\t{c} constants OK"

  -- 3. Walk transitive constant closure of all gate roots and graded lemmas
  let roots : Array Name := #[
    ``Poincare4D.A9G.generalCollarGeometryR2,
    ``Poincare4D.A9G.multiPortGeometryR2,
    ``Poincare4D.A9G.everyPortTreeGeometryR2,
    ``Poincare4D.A9G.zeroTwoGeometryR2,
    ``Poincare4D.A9G.collarCore_disjoint,
    ``Poincare4D.A9G.joinedTorus_disjoint_collarCore,
    ``Poincare4D.A9G.collarCore_normalCrossings_general,
    ``Poincare4D.A9G.collarCore_based]
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        if ci.isUnsafe then throwError "Unsafe constant in closure: {n}"
        let vals : Array Expr := match ci with
          | .thmInfo v => #[v.value]
          | .defnInfo v => #[v.value]
          | .opaqueInfo v => #[v.value]
          | _ => #[]
        for e in vals.push ci.type do
          for m in e.getUsedConstants do
            unless seen.contains m do stack := stack.push m
      | none => throwError "Missing constant in closure: {n}"
  liftIO <| IO.println s!"AUDIT_SUMMARY\towned={totalOwned}\tclosure={seen.size}\tstd3={allowed}"
