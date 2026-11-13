import H6CModelFinish
import Lean
open Set Function Topology TopologicalSpace
open Poincare4D.Section10H6 Poincare4D.Section10Skeleton Poincare4D.ProperCobordism
/-! Throwing exact-type, owned safety/std3, and explicit unknown-rejecting closure audit. -/
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      let actual ← Meta.inferType (← Meta.mkConstWithFreshMVarLevels n)
      unless ← Meta.isDefEq actual expected do throwError "exact type mismatch: {n}"
    check `Poincare4D.Section10H6.pairModelStatement_holds
      (← `(Poincare4D.Section10H6.PairModelStatement))
    check `Poincare4D.Section10H6.cancellationProductTarget_holds
      (← `(Poincare4D.Section10H6.cancellationProductTarget))
    check `Poincare4D.Section10H6.cancellationProduct_of_pairModel
      (← `(Poincare4D.Section10H6.PairModelStatement → Poincare4D.Section10H6.cancellationProductTarget))
    check `Poincare4D.Section10H6.pairHomeomorph
      (← `(∀ {P : Type} [TopologicalSpace P] {U : Opens P} [T2Space P]
        {Z : RelTriad U} (D : CancellingPresentation Z) (k : Fin D.three),
        Quotient (pairSetoid D k) ≃ₜ pairCarrier D k))
    check `Poincare4D.Section10H6.absorbLenses
      (← `(∀ {X ι : Type} [TopologicalSpace X] [Fintype ι]
        (E : ι → Set X) (τ : ∀ i, C(E i,ℝ))
        (hE : ∀ i, IsClosed (E i))
        (hd : Pairwise (fun i j => Disjoint (E i) (E j)))
        (hn : ∀ i x, 0 ≤ τ i x)
        (hz : ∀ i (x : E i), x.val ∈ frontier (E i) → τ i x = 0),
        lensesUnion E τ ≃ₜ X × unitInterval))
    check `Poincare4D.Section10H6.coneSphereHomeomorph
      (← `(∀ (h : S2 ≃ₜ S2) (s₀ : S2), DifferentialGeometry.Topology.Disk 3 ≃ₜ DifferentialGeometry.Topology.Disk 3))
    check `Poincare4D.Section10H6.TameSpherePair.change
      (← `(∀ A B : TameSpherePair, S2 ≃ₜ S2))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name :=
    #[`H6CPair,`H6CLens,`H6CPairModel,`H6CAssemble,`H6CModelNormalize,`H6CModelCone,`H6CModelTransport,`H6CModelReference,`H6CModelPatches,`H6CModelPair,
      `H6CModelQuotient,`H6CModelLens,`H6CModelFinish]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for n in #[`Poincare4D.Section10H6.PairModelStatement,
      `Poincare4D.Section10H6.cancellationProductTarget] do
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
  for n in #[`Poincare4D.Section10H6.pairModelStatement_holds,
      `Poincare4D.Section10H6.cancellationProductTarget_holds] do
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Resolution must be a proved theorem: {n}"
  liftIO <| IO.println "FROZEN_C2_AND_CANCELLATION_RESOLVED PASS"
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
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
  -- The single closure walk below checks all transitive axioms for every owned root.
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

