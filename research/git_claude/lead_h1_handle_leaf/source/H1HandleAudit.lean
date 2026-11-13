import H1HandleSanity
import Lean

/-! LEAD-CL-H1-HANDLE throwing audit. Exact types of the proved reductions; frozen statements are
definitions/structures; open statements have no proof under the usual names; the constant
closure of every owned declaration is walked and an unknown constant or a nonstandard axiom throws. -/
open scoped Manifold ContDiff in
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "unresolved expected type: {n}"
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do throwError "exact type mismatch: {n}"
    check `Poincare4D.H1.Handle.handleNeatTarget_subtract_of_attach
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P},
        Poincare4D.H1.Handle.handleNeatTarget U .attach →
          Poincare4D.H1.Handle.handleNeatTarget U .subtract))
    for (n, k, g) in [(`Poincare4D.H1.Handle.improveTarget_one_of, 1, `Poincare4D.H1.Handle.i2Geometry),
        (`Poincare4D.H1.Handle.improveTarget_two_of, 2, `Poincare4D.H1.Handle.i3Geometry),
        (`Poincare4D.H1.Handle.improveTarget_three_of, 3, `Poincare4D.H1.Handle.i4Geometry),
        (`Poincare4D.H1.Handle.improveTarget_four_of, 4, `Poincare4D.H1.Handle.i5Geometry)] do
      let kq := Syntax.mkNumLit (toString k)
      let gq := mkIdent g
      check n (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
        Poincare4D.H1.Handle.handleNeatTarget U .attach → $gq R → Poincare4D.H1.improveTarget R $kq))
    check `Poincare4D.H1.Handle.improveTargets_of_handle
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
        Poincare4D.H1.Handle.handleNeatTarget U .attach → Poincare4D.H1.improveTarget R 0 →
        Poincare4D.H1.Handle.i2Geometry R → Poincare4D.H1.Handle.i3Geometry R →
        Poincare4D.H1.Handle.i4Geometry R → Poincare4D.H1.Handle.i5Geometry R →
        ∀ k, k < 5 → Poincare4D.H1.improveTarget R k))
    check `Poincare4D.H1.Handle.Sanity.noSupportVariant_false
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (mode : Poincare4D.H1.Handle.Mode) (X : Set (Poincare4D.Section10Skeleton.W U))
        (N : Poincare4D.H1.NeatFrontier U X), Poincare4D.H1.Handle.HandleSite X N mode →
          ¬ Poincare4D.H1.Handle.Sanity.noSupportVariant U mode))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`H1HandleTarget,`H1HandleReduce,`H1HandleSanity]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for n in #[`Poincare4D.H1.Handle.handleNeatTarget, `Poincare4D.H1.Handle.AfterBatch,
      `Poincare4D.H1.Handle.improvementGeometry, `Poincare4D.H1.Handle.i2Geometry,
      `Poincare4D.H1.Handle.i3Geometry, `Poincare4D.H1.Handle.i4Geometry,
      `Poincare4D.H1.Handle.i5Geometry, `Poincare4D.H1.Handle.StratRetract,
      `Poincare4D.H1.Handle.trace, `Poincare4D.H1.Handle.stratumSet,
      `Poincare4D.H1.Handle.Transverse, `Poincare4D.H1.Handle.coreSide] do
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
  for n in #[`Poincare4D.H1.Handle.HandleSite, `Poincare4D.H1.Handle.HandleResult,
      `Poincare4D.H1.Handle.Cocore, `Poincare4D.H1.Handle.Mode, `Poincare4D.H1.Handle.Stratum] do
    match env.find? n with
    | some (.inductInfo _) => pure ()
    | _ => throwError "Frozen record is not an inductive: {n}"
  for n in #[`Poincare4D.H1.Handle.handleNeatTarget_holds, `Poincare4D.H1.Handle.handleNeatTarget_attach_holds,
      `Poincare4D.H1.Handle.i2Geometry_holds, `Poincare4D.H1.Handle.i3Geometry_holds,
      `Poincare4D.H1.Handle.i4Geometry_holds, `Poincare4D.H1.Handle.i5Geometry_holds,
      `Poincare4D.H1.improveTarget_one_holds, `Poincare4D.H1.improveTarget_two_holds] do
    if (env.find? n).isSome then throwError "Unexpected proof of an open statement: {n}"
  liftIO <| IO.println "FROZEN_DEFINITIONS_AND_OPEN_STATUS PASS"
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if ownedModules.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned declaration rejected: {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Owned axioms rejected: {n}: {axs}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
  for m in ownedModules do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      let some ci := env.find? name | throwError "Unknown constant in closure of {root}: {name}"
      unless seen.contains name do
        seen := seen.insert name
        pending := ci.type.getUsedConstants.toList ++ pending
        if let some value := ci.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
        match ci with
        | .inductInfo v => pending := v.all ++ v.ctors ++ pending
        | .ctorInfo v => pending := v.induct :: pending
        | .recInfo v =>
          pending := v.all ++ pending
          for rule in v.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .axiomInfo _ =>
          unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
          axioms := axioms.insert name
        | _ => pure ()
  liftIO <| IO.println s!"CLOSURE_CONSTANTS {seen.size}; ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS"

#print axioms Poincare4D.H1.Handle.handleNeatTarget_subtract_of_attach
#print axioms Poincare4D.H1.Handle.improveTarget_of_geometry
#print axioms Poincare4D.H1.Handle.improveTargets_of_handle
#print axioms Poincare4D.H1.Handle.Sanity.handleNeatTarget_empty
#print axioms Poincare4D.H1.Handle.Sanity.noSupportVariant_false
