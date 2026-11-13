import H1HandleReduceR21
import Lean

/-! LEAD-CL-H1-HANDLE revision-2.1 throwing audit. Exact types of the proved reductions; frozen statements are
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
    let H := `Poincare4D.H1.Handle
    check (H ++ `handleModelExistsTargetR21_of_split)
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}, Poincare4D.H1.Handle.handleCollarTarget U → Poincare4D.H1.Handle.handleTubularTarget U →
          Poincare4D.H1.Handle.handleNormalFormTarget U → Poincare4D.H1.Handle.handleModelExistsTargetR21 U))
    check (H ++ `handleNeatTargetR2_attach_of_splitR21)
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}, Poincare4D.H1.Handle.handleModelExistsTargetR21 U → Poincare4D.H1.Handle.handleNeatModelTargetR21 U →
          Poincare4D.H1.Handle.modelRetractTarget → Poincare4D.H1.Handle.handleGlueTarget U → Poincare4D.H1.Handle.handleNeatTargetR2 U .attach))
    check (H ++ `improveTarget_three_of_R21)
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P} (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
          Poincare4D.H1.Handle.stagesMeetFrontier R → Poincare4D.H1.Handle.i4GeometryR21 R → Poincare4D.H1.improveTarget R 3))
    check (H ++ `improveTarget_three_of_WR21)
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P} (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
          Poincare4D.H1.Handle.handleNeatTargetR2 U .attach → Poincare4D.H1.Handle.stagesMeetFrontier R → Poincare4D.H1.Handle.i4GeometryWR21 R →
          Poincare4D.H1.improveTarget R 3))
    check (H ++ `improveTargets_of_splitR21)
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P} (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
          Poincare4D.H1.improveTarget R 0 → Poincare4D.H1.Handle.handleCollarTarget U → Poincare4D.H1.Handle.handleTubularTarget U →
          Poincare4D.H1.Handle.handleNormalFormTarget U → Poincare4D.H1.Handle.handleNeatModelTargetR21 U → Poincare4D.H1.Handle.modelRetractTarget →
          Poincare4D.H1.Handle.handleGlueTarget U → Poincare4D.H1.Handle.i2GeometryW R → Poincare4D.H1.Handle.i3GeometryW R → Poincare4D.H1.Handle.i4GeometryWR21 R →
          Poincare4D.H1.Handle.i5GeometryW R → Poincare4D.H1.Handle.stagesMeetFrontier R → ∀ k, k < 5 → Poincare4D.H1.improveTarget R k))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`H1HandleTargetR21,`H1HandleReduceR21]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let defs : Array Name := #[`muSlopeCited, `HandleModelR21.tail, `handleModelExistsTargetR21,
      `handleNeatModelTargetR21, `handleCollarTarget, `handleTubularTarget, `handleNormalFormTarget,
      `minusSide, `ComponentsMeetFrontier, `improvementGeometryIf, `i4GeometryR21, `i4GeometryWR21,
      `stagesMeetFrontier]
  for n in defs do
    match env.find? (`Poincare4D.H1.Handle ++ n) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
  for n in #[`HandleModelR21, `CollarData, `TubeData] do
    match env.find? (`Poincare4D.H1.Handle ++ n) with
    | some (.inductInfo _) => pure ()
    | _ => throwError "Frozen record is not an inductive: {n}"
  for n in #[`handleCollarTarget_holds, `handleTubularTarget_holds, `handleNormalFormTarget_holds,
      `handleModelExistsTargetR21_holds, `handleNeatModelTargetR21_holds, `i4GeometryR21_holds,
      `i4GeometryWR21_holds, `stagesMeetFrontier_holds, `muSlopeCited_holds] do
    if (env.find? (`Poincare4D.H1.Handle ++ n)).isSome then
      throwError "Unexpected proof of an open statement: {n}"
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

#print axioms Poincare4D.H1.Handle.improveTargets_of_splitR21
#print axioms Poincare4D.H1.Handle.improveTarget_three_of_R21
#print axioms Poincare4D.H1.Handle.handleModelExistsTargetR21_of_split
