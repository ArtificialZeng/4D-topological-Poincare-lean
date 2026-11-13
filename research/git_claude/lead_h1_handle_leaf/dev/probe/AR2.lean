import H1HandleSanityR2
import Lean

/-! LEAD-CL-H1-HANDLE revision-2 throwing audit. Exact types of the proved reductions; frozen statements are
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
    check (H ++ `handleNeatTargetR2_subtract_of_attach)
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P},
        Poincare4D.H1.Handle.handleNeatTargetR2 U .attach →
          Poincare4D.H1.Handle.handleNeatTargetR2 U .subtract))
    check (H ++ `handleNeatTargetR2_attach_of_split)
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P},
        Poincare4D.H1.Handle.handleModelExistsTarget U → Poincare4D.H1.Handle.handleNeatModelTarget U →
        Poincare4D.H1.Handle.modelRetractTarget → Poincare4D.H1.Handle.handleGlueTarget U →
          Poincare4D.H1.Handle.handleNeatTargetR2 U .attach))
    for (n, w, k, g, gw) in [(`improveTarget_one_of_R2, `improveTarget_one_of_W, 1, `i2GeometryR2, `i2GeometryW),
        (`improveTarget_two_of_R2, `improveTarget_two_of_W, 2, `i3GeometryR2, `i3GeometryW),
        (`improveTarget_three_of_R2, `improveTarget_three_of_W, 3, `i4GeometryR2, `i4GeometryW),
        (`improveTarget_four_of_R2, `improveTarget_four_of_W, 4, `i5GeometryR2, `i5GeometryW)] do
      let kq := Syntax.mkNumLit (toString k)
      let gq := mkIdent (H ++ g)
      let gwq := mkIdent (H ++ gw)
      check (H ++ n) (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
        $gq R → Poincare4D.H1.improveTarget R $kq))
      check (H ++ w) (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
        Poincare4D.H1.Handle.handleNeatTargetR2 U .attach → $gwq R → Poincare4D.H1.improveTarget R $kq))
    check (H ++ `improveTargets_of_split)
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
        Poincare4D.H1.improveTarget R 0 →
        Poincare4D.H1.Handle.handleModelExistsTarget U → Poincare4D.H1.Handle.handleNeatModelTarget U →
        Poincare4D.H1.Handle.modelRetractTarget → Poincare4D.H1.Handle.handleGlueTarget U →
        Poincare4D.H1.Handle.i2GeometryW R → Poincare4D.H1.Handle.i3GeometryW R →
        Poincare4D.H1.Handle.i4GeometryW R → Poincare4D.H1.Handle.i5GeometryW R →
        ∀ k, k < 5 → Poincare4D.H1.improveTarget R k))
    check `Poincare4D.H1.Handle.SanityR2.noSupportVariantR2_false
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (mode : Poincare4D.H1.Handle.Mode) (X : Set (Poincare4D.Section10Skeleton.W U))
        (N : Poincare4D.H1.NeatFrontier U X), Poincare4D.H1.Handle.HandleSiteR2 X N mode →
          ¬ Poincare4D.H1.Handle.SanityR2.noSupportVariantR2 U mode))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`H1HandleTargetR2,`H1HandleReduceR2,`H1HandleSanityR2]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let defs : Array Name := #[`handleNeatTargetR2, `AfterBatchR2, `AfterBatchW, `stepR2, `stepW,
      `iterProg, `seqProg, `i2GeometryR2, `i3GeometryR2, `i4GeometryR2, `i5GeometryR2, `i2GeometryW,
      `i3GeometryW, `i4GeometryW, `i5GeometryW, `coreDom, `attachArc, `coreFace, `CoreStratum,
      `NotTangent, `FaceTransverse, `cocoreDom, `CocoreStratum, `modelDomain, `modelFace, `modelRegion,
      `mu0, `mu1, `beta, `modelTrace, `modelCore, `modelCocore, `HandleModel.tail,
      `handleModelExistsTarget, `handleNeatModelTarget, `ModelRetract, `modelRetractTarget,
      `handleGlueTarget]
  for n in defs do
    match env.find? (`Poincare4D.H1.Handle ++ n) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
  for n in #[`HandleSiteR2, `HandleResultR2, `CocoreR2, `HandleModel, `Placement, `Side] do
    match env.find? (`Poincare4D.H1.Handle ++ n) with
    | some (.inductInfo _) => pure ()
    | _ => throwError "Frozen record is not an inductive: {n}"
  for n in #[`handleNeatTargetR2_holds, `handleModelExistsTarget_holds, `handleNeatModelTarget_holds,
      `modelRetractTarget_holds, `handleGlueTarget_holds, `i2GeometryR2_holds, `i3GeometryR2_holds,
      `i4GeometryR2_holds, `i5GeometryR2_holds, `i2GeometryW_holds, `i4GeometryW_holds] do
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

#print axioms Poincare4D.H1.Handle.handleNeatTargetR2_subtract_of_attach
#print axioms Poincare4D.H1.Handle.improveTargets_of_split
#print axioms Poincare4D.H1.Handle.improveTargets_of_R2
#print axioms Poincare4D.H1.Handle.SanityR2.not_afterBatchR2_of_isEmpty
