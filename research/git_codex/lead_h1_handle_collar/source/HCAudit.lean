import HCFlow
import Lean
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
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
    check `Poincare4D.H1.Handle.hc_compact_neighbourhood
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
        (S : Fin j → HandleSiteR2 X N .attach) {O : Set (W U)}, IsOpen O →
        (∀ i, (S i).disk ⊆ O) → ∃ G : Set (W U), IsOpen G ∧ IsCompact (closure G) ∧
          (∀ i, (S i).disk ⊆ G) ∧ closure G ⊆ O))
    check `Poincare4D.H1.Handle.hc_compact_level_band
      (← `(∀ {A : Type*} [TopologicalSpace A] {K R : Set A}, IsCompact K → IsOpen R →
        ∀ {f : A → ℝ}, Continuous f → ∀ {c : ℝ}, K ∩ {w | f w = c} ⊆ R →
          ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ K, |f w - c| < ε → w ∈ R))
    check `Poincare4D.H1.Handle.handleCollarTarget_holds_of_compactLevelCollars
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P},
        hcCompactLevelCollarsTarget U → handleCollarTarget U))
    check `Poincare4D.H1.Handle.hc_uniform_capped_flow
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
        (V : (w : W U) → TangentSpace nativeModel w),
        ContMDiff nativeModel nativeModel.tangent ∞
          (fun w => (⟨w, V w⟩ : TangentBundle nativeModel (W U))) →
        NativeFlow.TangentToEnds U V → IsCompact (tsupport V) →
        ∀ K : Set (W U), IsCompact K →
        ∃ R : Set (W U), IsOpen R ∧ K ⊆ R ∧ ∃ ε : ℝ, 0 < ε ∧
          ∃ F : W U × ℝ → W U,
          ContMDiffOn (nativeModel.prod 𝓘(ℝ)) nativeModel ∞ F (R ×ˢ Ioo (-ε) ε) ∧
          (∀ w, F (w,0) = w) ∧
          (∀ w t (e : Side), F (w,t) ∈ sideSet U e ↔ w ∈ sideSet U e) ∧
          (∀ w, IsMIntegralCurve (fun t => F (w,t)) V) ∧
          (∀ w s t, F (w,t+s) = F (F (w,s),t))))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`HCCompact, `HCUniform, `HCCollar, `HCFlow]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  match env.find? `Poincare4D.H1.Handle.handleCollarTarget with
  | some (.defnInfo _) => pure ()
  | _ => throwError "Frozen target changed"
  match env.find? `Poincare4D.H1.Handle.hcCompactLevelCollarsTarget with
  | some (.defnInfo _) => pure ()
  | _ => throwError "Analytic supplier is not an explicit definition"
  if (env.find? `Poincare4D.H1.Handle.hcCompactLevelCollarsTarget_holds).isSome then
    throwError "Unexpected unconditional analytic supplier proof"
  if (env.find? `Poincare4D.H1.Handle.handleCollarTarget_holds).isSome then
    throwError "Unexpected unconditional collar proof"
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

end Poincare4D.H1.Handle
