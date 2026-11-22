import I2CClosure
import Lean

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.H1I2.R16Audit

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport ARCTransport

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners := #[
    (``connectorTarget_holds, `ARCActualConnector),
    (``assemblyTarget_holds, `ARCAssembly),
    (``arcSiteLeaf_holds, `H1ArcI2Unconditional),
    (``i2GeometryW_holds, `H1ArcI2Unconditional),
    (``R16.arcSiteLeaf_holds, `I2CClosure),
    (``R16.i2GeometryW_holds, `I2CClosure)]
  for (n, owner) in owners do
    let some idx := env.getModuleIdxFor? n
      | throwError "Missing module identity for {n}"
    unless env.header.moduleNames[idx.toNat]! == owner do
      throwError "Expected {n} from {owner}, found {env.header.moduleNames[idx.toNat]!}"
  liftTermElabM do
    let check (names : Array Name) (type : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm type none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected signature"
      for n in names do
        let .thmInfo info ← getConstInfo n | throwError "Expected theorem {n}"
        unless ← isDefEq info.type expected do
          throwError "Exact type mismatch for {n}"
    check #[``connectorTarget_holds]
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}, ConnectorTarget U))
    check #[``assemblyTarget_holds]
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}, AssemblyTarget U))
    check #[``arcSiteLeaf_holds, ``R16.arcSiteLeaf_holds]
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
        ∀ (X : Set (W U)) (N : NeatFrontier U X) (A : ArcRequest X),
          ∃ S : HandleSiteR2 X N .attach, S.k = 1 ∧ S.placement = A.placement ∧
            S.disk ⊆ A.support ∧ S.core '' attachArc S.placement S.k = {A.source, A.target}))
    check #[``i2GeometryW_holds, ``R16.i2GeometryW_holds]
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
          InvUpTo 1 n X → X ⊆ {x | R.inputs.level (m+d) < R.function x} →
          ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
            ∃ b, h ≤ b ∧ ∃ L, iterProg
              (fun B X' N' Q => ∃ mode, AfterBatchW mode (fun _ k => k = 1) B X' N' Q)
              L (band R m b) X N (fun Y _ => InvUpTo 2 n Y)))
  logInfo "I2C exact signatures and theorem owners verified"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Std.HashSet Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut runtimeOverrides : Array (Name × Name) := #[]
  for (root, _) in owners do
    let before := seen.size
    let mut pending := [root]
    while let name :: rest := pending do
      pending := rest
      unless seen.contains name do
        let some ci := env.find? name
          | throwError "Missing kernel dependency {name} of {root}"
        if ci.isUnsafe || ci.isPartial then
          throwError "Unsafe or partial dependency {name} of {root}"
        if let some impl := Lean.Compiler.getImplementedBy? env name then
          let some idx := env.getModuleIdxFor? name
            | throwError "Missing runtime override owner for {name}"
          let owner := env.header.moduleNames[idx.toNat]!
          unless owner.toString.startsWith "Init." do
            throwError "Unexpected runtime override {name} → {impl} from {owner}"
          runtimeOverrides := runtimeOverrides.push (name, impl)
        seen := seen.insert name
        pending := ci.type.getUsedConstants.toList ++ pending
        if let some value := ci.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
        match ci with
        | .axiomInfo _ =>
          unless allowed.contains name do
            throwError "Nonstandard axiom {name} in the closure of {root}"
          axioms := axioms.insert name
        | .inductInfo info => pending := info.all ++ info.ctors ++ pending
        | .ctorInfo info => pending := info.induct :: pending
        | .recInfo info =>
          pending := info.all ++ pending
          for rule in info.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
          unless (ci.value? (allowOpaque := true)).isSome do
            throwError "Missing kernel value for {name}"
        | _ => pure ()
    logInfo m!"I2C root {root}, new dependencies {seen.size - before}"
  for (name, impl) in runtimeOverrides do
    if seen.contains impl then
      throwError "Runtime override of {name} enters the kernel closure as {impl}"
  unless allowed.all (fun name => axioms.contains name) do
    throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"I2C CLOSURE PASS, {seen.size} constants, axioms {axioms.toArray}"

#print axioms R16.arcSiteLeaf_holds
#print axioms R16.i2GeometryW_holds

end Poincare4D.H1.Handle.H1I2.R16Audit
