import HMNeatR2Bridge
import Lean

/-! Exact frozen HA2a and full R2.1 HA1, with the conditional R2 bridge. Failed HMSlope is excluded.
The shared closure walk checks every owned root's transitive axioms. -/
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.HM.Audit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type: {n}"
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do throwError "Exact type mismatch: {n}"
    check `Poincare4D.H1.Handle.HM.modelRetract_core
      (← `(∀ (p : Poincare4D.H1.Handle.Placement) (k : ℕ),
        Poincare4D.H1.Handle.ModelRetract (Poincare4D.H1.Handle.modelFace p k)
          (Poincare4D.H1.Handle.modelTrace p k)
          ((Poincare4D.H1.Handle.modelTrace p k ∩ {w | Poincare4D.H1.Handle.mu0 w = 0}) ∪
            Poincare4D.H1.Handle.modelCore p k)))
    check `Poincare4D.H1.Handle.HM.core_subset_trace
      (← `(∀ (p : Poincare4D.H1.Handle.Placement) (k : ℕ),
        Poincare4D.H1.Handle.modelCore p k ⊆ Poincare4D.H1.Handle.modelTrace p k))
    check `Poincare4D.H1.Handle.HM.cocore_subset_trace
      (← `(∀ (p : Poincare4D.H1.Handle.Placement) (k : ℕ),
        Poincare4D.H1.Handle.modelCocore p k ⊆ Poincare4D.H1.Handle.modelTrace p k))
    check `Poincare4D.H1.Handle.HM.modelRetractTarget_holds
      (← `(Poincare4D.H1.Handle.modelRetractTarget))
    check `Poincare4D.H1.Handle.HM.modelRetract_cocore
      (← `(∀ (p : Placement) (k : ℕ), ModelRetract (modelFace p k) (modelTrace p k)
        ((modelTrace p k ∩ {w | mu1 w = 0}) ∪ modelCocore p k)))
    check `Poincare4D.H1.Handle.HM.model_tail_isClosed
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
        {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
        (M : HandleModel X N S O), IsClosed M.tail))
    check `Poincare4D.H1.Handle.HM.mu1_regular
      (← `(∀ {k : ℕ} (w : MS k), mu1 w = 0 → fderiv ℝ mu1 w ≠ 0))
    check `Poincare4D.H1.Handle.HM.mu1_face_regular
      (← `(∀ {k : ℕ} (p : Placement) (w : MS k), w ∈ modelFace p k → mu1 w = 0 →
        ∃ (c : ℝ → MS k) (d : ℝ), c 1 = w ∧ (∀ t, c t ∈ modelFace p k) ∧
          HasDerivAt (fun t => mu1 (c t)) d 1 ∧ d ≠ 0))
    check `Poincare4D.H1.Handle.HM.model_local_defining_of_inverse
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
        {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
        (M : HandleModel X N S O), HasSmoothModelInverse M → ∀ i : Fin j,
        ∃ f : W U → ℝ,
          ContMDiffOn nativeModel 𝓘(ℝ) ∞ f (M.chart i '' modelOpen (S i).placement (S i).k) ∧
          ∀ y ∈ M.chart i '' modelOpen (S i).placement (S i).k, (y ∈ M.tail ↔ 0 ≤ f y)))
    check `Poincare4D.H1.Handle.handleNeatModelTargetR21_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] (U : Opens P), handleNeatModelTargetR21 U))
    check `Poincare4D.H1.Handle.handleNeatModelTargetR21_holds
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] (U : Opens P),
        ∀ (X : Set (W U)) (N : NeatFrontier U X) (j : ℕ)
          (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U)) (M : HandleModelR21 X N S O),
          IsClosed M.tail ∧ Nonempty (NeatFrontier U M.tail)))
    check `Poincare4D.H1.Handle.patchedDefining_neat
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
        {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
        (M : HandleModelR21 X N S O), NeatFrontier U M.tail))
    check `Poincare4D.H1.Handle.handleNeatModelTarget_of_model_inverses
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] (U : Opens P),
        R2ModelInverseProvider U → handleNeatModelTarget U))
    let expected ← Term.elabTerm (← `(∀ (p : Poincare4D.H1.Handle.Placement) (k : ℕ),
      1 ≤ k → k ≤ 2 →
      Poincare4D.H1.Handle.ModelRetract (Poincare4D.H1.Handle.modelFace p k)
        (Poincare4D.H1.Handle.modelTrace p k)
        ((Poincare4D.H1.Handle.modelTrace p k ∩ {w | Poincare4D.H1.Handle.mu0 w = 0}) ∪
          Poincare4D.H1.Handle.modelCore p k) ∧
      Poincare4D.H1.Handle.ModelRetract (Poincare4D.H1.Handle.modelFace p k)
        (Poincare4D.H1.Handle.modelTrace p k)
        ((Poincare4D.H1.Handle.modelTrace p k ∩ {w | Poincare4D.H1.Handle.mu1 w = 0}) ∪
          Poincare4D.H1.Handle.modelCocore p k))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasMVar then throwError "Unresolved frozen target expression"
    let info ← getConstInfo `Poincare4D.H1.Handle.modelRetractTarget
    let some value := info.value? | throwError "Missing frozen target definition"
    unless ← Meta.isDefEq value expected do throwError "Frozen HA2a statement mismatch"
  liftIO <| IO.println "EXACT_HA2A_HA1_R21_AND_CONDITIONAL_R2_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`HMNeatClosed, `HMNeatR21, `HMNeatR21Blend, `HMNeatR21Ends, `HMNeatR21Global, `HMNeatR21Local, `HMNeatR21Patch, `HMNeatR21Set, `HMNeatR21Transition, `HMNeatR21Witness, `HMNeatR2Bridge, `HMNeatRegular, `HMNeatTransfer, `HMRetract, `HMRetract2, `HMRoot]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if ownedModules.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned declaration rejected: {n}"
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

#print axioms Poincare4D.H1.Handle.HM.modelRetractTarget_holds
#print axioms Poincare4D.H1.Handle.handleNeatModelTargetR21_holds
#print axioms Poincare4D.H1.Handle.handleNeatModelTarget_of_model_inverses
end Poincare4D.H1.Handle.HM.Audit
