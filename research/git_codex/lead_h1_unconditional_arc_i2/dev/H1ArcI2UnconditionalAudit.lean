import H1ArcI2Unconditional
import Lean

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.H1I2.UnconditionalAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open ARCTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let roots := #[``arcSiteLeaf_holds, ``i2GeometryW_holds, ``i2GeometryR2_holds]
  let owners : Array (Name × Name) := #[
    (``arcSiteLeaf_holds, `H1ArcI2Unconditional),
    (``i2GeometryW_holds, `H1ArcI2Unconditional),
    (``i2GeometryR2_holds, `H1ArcI2Unconditional),
    (``ArcSiteLeaf, `H1I2Statements),
    (``Realizes, `H1I2Statements),
    (``ConnectorTarget, `ARCTransportStatements),
    (``AssemblyTarget, `ARCTransportStatements),
    (``connectorTarget_holds, `ARCActualConnector),
    (``assemblyTarget_holds, `ARCAssembly),
    (``arcSiteLeaf_of_connector_assembly, `ARCEndpointPreparation),
    (``i2GeometryW_of_arc, `H1I2Nov18Main),
    (``i2GeometryW, `H1HandleTargetR2),
    (``i2GeometryR2, `H1HandleTargetR2),
    (``handleNeatTargetR2_holds, `HNFCFinal),
    (``seqR2_of_seqW, `H1HandleReduceR2),
    (``improvementGeometry_mono, `H1HandleReduceR2)]
  for (n, m) in owners do
    let some idx := env.getModuleIdxFor? n | throwError "Missing import identity for {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Wrong import owner for {n}: expected {m}"
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      let ci ← getConstInfo n
      unless ← isDefEq ci.type expected do
        throwError "Exact type mismatch for {n}: {ci.type}"
      match ci with
      | .thmInfo _ => pure ()
      | _ => throwError "Expected theorem {n}"
    check ``arcSiteLeaf_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        ∀ (X : Set (W U)) (N : NeatFrontier U X) (A : ArcRequest X),
          ∃ S : HandleSiteR2 X N .attach, S.k = 1 ∧ S.placement = A.placement ∧
            S.disk ⊆ A.support ∧ S.core '' attachArc S.placement S.k = {A.source, A.target}))
    check ``i2GeometryW_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
          InvUpTo 1 n X → X ⊆ {x | R.inputs.level (m+d) < R.function x} →
          ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
            ∃ b, h ≤ b ∧ ∃ L, iterProg
              (fun B X' N' Q => ∃ mode, AfterBatchW mode (fun _ k => k = 1) B X' N' Q)
              L (band R m b) X N (fun Y _ => InvUpTo 2 n Y)))
    check ``i2GeometryR2_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
          InvUpTo 1 n X → X ⊆ {x | R.inputs.level (m+d) < R.function x} →
          ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
            ∃ b, h ≤ b ∧ ∃ L, iterProg
              (fun B X' N' Q => ∃ mode, AfterBatchR2 mode (fun _ k => k = 1) B X' N' Q)
              L (band R m b) X N (fun Y _ => InvUpTo 2 n Y)))
    check ``arcSiteLeaf_of_connector_assembly
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        ConnectorTarget U → AssemblyTarget U → ArcSiteLeaf U))
    check ``i2GeometryW_of_arc
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ArcSiteLeaf U → i2GeometryW R))
    check ``handleNeatTargetR2_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        ∀ (mode : Mode) (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ)
          (S : Fin j → HandleSiteR2 X N mode),
          Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
          ∀ O : Set (W U), IsOpen O → (∀ i, (S i).disk ⊆ O) →
            Nonempty (HandleResultR2 X N mode S O)))
    let value (n : Name) : TermElabM Expr := do
      let some e := (env.find? n).bind (·.value? (allowOpaque := true))
        | throwError "Missing proof body for {n}"
      pure e
    let app (n : Name) (e : Expr) (context : Array Expr) (extra : Nat) : TermElabM (Array Expr) := do
      lambdaTelescope e fun eta body => do
        let args := body.getAppArgs
        let bound := context.size + extra
        unless body.getAppFn.isConstOf n && args.size == bound + eta.size &&
            args.extract 0 context.size == context && args.extract bound args.size == eta do
          throwError "Wrong proof application of {n}: {e}"
        pure (args.extract 0 bound)
    lambdaTelescope (← value ``arcSiteLeaf_holds) fun xs body => do
      let args ← app ``arcSiteLeaf_of_connector_assembly body xs 2
      let _ ← app ``connectorTarget_holds args[xs.size]! xs 0
      discard <| app ``assemblyTarget_holds args[xs.size+1]! xs 0
    lambdaTelescope (← value ``i2GeometryW_holds) fun xs body => do
      let args ← app ``i2GeometryW_of_arc body xs 1
      discard <| app ``arcSiteLeaf_holds args[xs.size]! (xs.extract 0 (xs.size-1)) 0
    lambdaTelescope (← value ``i2GeometryR2_holds) fun xs body => do
      let context := xs.extract 0 (xs.size-1)
      let args ← app ``improvementGeometry_mono body xs 5
      let seq ← app ``seqR2_of_seqW args[args.size-2]! context 2
      let neat ← app ``handleNeatTargetR2_holds seq[context.size]! context 1
      unless neat.back!.isConstOf ``Mode.attach && seq.back!.isConstOf ``i2Allowed do
        throwError "Wrong mode or allowed dimensions for weak-to-strong I2"
      discard <| app ``i2GeometryW_holds args.back! xs 0
  logInfo "H1 Arc/I2 exact expanded targets, same-realization proof applications and import owners PASS"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Std.HashSet Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut coreRuntimeOverrides : Array (Name × Name) := #[]
  for root in roots do
    let before := seen.size
    let mut pending := [root]
    while let name :: rest := pending do
      pending := rest
      unless seen.contains name do
        let some ci := env.find? name | throwError "Unresolved dependency {name} of {root}"
        if ci.isUnsafe || ci.isPartial then
          throwError "Unsafe or partial dependency {name} of {root}"
        -- Code generator metadata does not enter the kernel expression graph.
        -- Check the original declaration below and permit this metadata only in Init.
        if let some impl := Lean.Compiler.getImplementedBy? env name then
          let some idx := env.getModuleIdxFor? name
            | throwError "Unowned implementation override {name} → {impl}"
          let owner := env.header.moduleNames[idx.toNat]!
          unless owner.toString.startsWith "Init." do
            throwError "Non-Init implementation override {name} → {impl} in {owner}"
          coreRuntimeOverrides := coreRuntimeOverrides.push (name, impl)
        seen := seen.insert name
        pending := ci.type.getUsedConstants.toList ++ pending
        if let some v := ci.value? (allowOpaque := true) then
          pending := v.getUsedConstants.toList ++ pending
        match ci with
        | .inductInfo v => pending := v.all ++ v.ctors ++ pending
        | .ctorInfo v => pending := v.induct :: pending
        | .recInfo v =>
          pending := v.all ++ pending
          for rule in v.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .axiomInfo _ =>
          unless allowed.contains name do
            throwError "Nonstandard transitive axiom {name} of {root}"
          axioms := axioms.insert name
        | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
          unless (ci.value? (allowOpaque := true)).isSome do
            throwError "Unavailable dependency value for {name} of {root}"
        | _ => pure ()
    logInfo m!"ROOT {root} new dependencies={seen.size-before}"
  for (name, impl) in coreRuntimeOverrides do
    if seen.contains impl then
      throwError "Runtime override {impl} cited as a kernel dependency of {name}"
  logInfo m!"Init-only runtime overrides outside the kernel closure: {coreRuntimeOverrides}"
  unless axioms.size == allowed.size do
    throwError "Unexpected transitive axiom set {axioms.toArray}"
  logInfo m!"H1 ARC I2 FULL SAFETY PASS roots={roots.size} closure={seen.size} axioms={axioms.toArray}"

#print axioms arcSiteLeaf_holds
#print axioms i2GeometryW_holds
#print axioms i2GeometryR2_holds

end Poincare4D.H1.Handle.H1I2.UnconditionalAudit
