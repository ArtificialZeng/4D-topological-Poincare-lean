import H1Assembly
import H1Sanity
import H1NeatPiece
import Lean

/-! LEAD-CL-H1-DESIGN throwing audit. Exact types of the proved reductions, frozen
statements are definitions, open statements have no proof, and the constant closure
of every owned declaration is walked; an unknown constant throws. -/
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
    check `Poincare4D.H1.h1Target_of_subtargets
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
        (∀ k, k < 5 → Poincare4D.H1.improveTarget R k) → Poincare4D.H1.neatPieceTarget U →
          Poincare4D.H1.H1Target R))
    check `Poincare4D.H1.h1Target_of_leaves
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
        (∀ k, k < 5 → Poincare4D.H1.improveTarget R k) → Poincare4D.H1.neatLevelTarget U →
          Poincare4D.H1.H1Target R))
    check `Poincare4D.H1.h1TargetR3_of_h1Target
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        {R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U},
        Poincare4D.H1.H1Target R →
        ∀ D : Poincare4D.Section10SkeletonR3.RemainingGeometryR3 R,
          (∀ E, Poincare4D.H1.protectedExchanges R E → D.protected_exchanges E) →
          Poincare4D.Section10SkeletonR3.H1TargetR3 R D))
    check `Poincare4D.H1.protectedTails_nonempty
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
        Nonempty (Poincare4D.H1.ProtectedTails R)))
    check `Poincare4D.H1.Sanity.trivialEndsVariant_false
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
        ¬ Poincare4D.H1.Sanity.trivialEndsVariant R))
    check `Poincare4D.H1.Sanity.constantProvenanceVariant_false
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
        ¬ Poincare4D.H1.Sanity.constantProvenanceVariant R))
    check `Poincare4D.H1.Sanity.trivialOutputVariant_false
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
        [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
        (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
        ¬ Poincare4D.H1.Sanity.trivialOutputVariant R))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name :=
    #[`H1Target,`H1Band,`H1Thinning,`H1Stage0,`H1Assembly,`H1Sanity,`H1NeatPiece]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  -- Frozen statements must be definitions, never theorems, axioms or opaque constants.
  for n in #[`Poincare4D.H1.H1Target, `Poincare4D.H1.improveTarget,
      `Poincare4D.H1.neatPieceTarget, `Poincare4D.H1.neatLevelTarget,
      `Poincare4D.H1.protectedExchanges,
      `Poincare4D.H1.InvUpTo, `Poincare4D.H1.originalTail, `Poincare4D.H1.band] do
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
  for n in #[`Poincare4D.H1.BandProvenance, `Poincare4D.H1.NeatFrontier,
      `Poincare4D.H1.ProtectedTails, `Poincare4D.H1.LocalImprovement,
      `Poincare4D.H1.H1Output] do
    match env.find? n with
    | some (.inductInfo _) => pure ()
    | _ => throwError "Frozen record is not a structure: {n}"
  -- The open statements must not have acquired a proof under the usual names.
  for n in #[`Poincare4D.H1.H1Target_holds, `Poincare4D.H1.h1Target_holds,
      `Poincare4D.H1.improveTarget_holds, `Poincare4D.H1.neatPieceTarget_holds,
      `Poincare4D.H1.neatLevelTarget_holds] do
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
  liftIO <| IO.println s!"AUDIT_MODULE_CONSTANTS {counts.getD env.mainModule 0}"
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

#print axioms Poincare4D.H1.h1Target_of_subtargets
#print axioms Poincare4D.H1.h1Target_of_leaves
#print axioms Poincare4D.H1.h1Target_iff
#print axioms Poincare4D.H1.h1TargetR3_of_h1Target
#print axioms Poincare4D.H1.LocalImprovement.thin_cumulative
#print axioms Poincare4D.H1.BandProvenance.control
#print axioms Poincare4D.H1.stage0
#print axioms Poincare4D.H1.Sanity.trivialEndsVariant_false
#print axioms Poincare4D.H1.Sanity.constantProvenanceVariant_false
#print axioms Poincare4D.H1.Sanity.trivialOutputVariant_false
