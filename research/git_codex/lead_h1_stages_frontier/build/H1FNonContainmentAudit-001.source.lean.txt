import H1FNonContainment
import Lean

/-! Throwing exact-type, owned-safety, and transitive-axiom audit. -/
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1F.NonContainmentAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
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
    check `Poincare4D.H1.Handle.H1F.stagesMeetFrontier_of_sides
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (∀ (T : ProtectedTails R) (m : ℕ), 0 < m →
          ¬ sideSet U (minusSide m) ⊆ T.tail m) → stagesMeetFrontier R))
    check `Poincare4D.H1.Handle.H1F.stagesMeetFrontier_of_lowPoints
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (∀ (T : ProtectedTails R) (m : ℕ), 0 < m →
          ∃ w ∈ sideSet U (minusSide m), R.function w ≤ R.inputs.level (T.provenance.lo m)) →
        stagesMeetFrontier R))
    check `Poincare4D.H1.Handle.H1F.stagesMeetFrontier_of_initialLowPoints
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (∀ s : Side, ∃ w ∈ sideSet U s, R.function w ≤ R.inputs.level 0) →
        stagesMeetFrontier R))
    check `Poincare4D.H1.Handle.H1F.componentsMeetFrontier_of_side
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
        (s : Side) {X : Set (W U)}, IsClosed X → (¬ sideSet U s ⊆ X) →
        ComponentsMeetFrontier U s X))
    check `Poincare4D.H1.Handle.H1F.bottom_preconnected
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, OriginalRealization U → PreconnectedSpace P))
    check `Poincare4D.H1.Handle.H1F.top_preconnected
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, OriginalRealization U → PreconnectedSpace U))
    check `Poincare4D.H1.Handle.H1F.sideNonContainment_of_sideSublevelAnchors
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ((∃ u : U, R.top_function u ≤ R.inputs.level 3) ∧
         (∃ p : P, R.bottom_function p ≤ R.inputs.level 6)) → SideNonContainment R))
    check `Poincare4D.H1.Handle.H1F.stagesMeetFrontier_of_sideSublevelAnchors
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ((∃ u : U, R.top_function u ≤ R.inputs.level 3) ∧
         (∃ p : P, R.bottom_function p ≤ R.inputs.level 6)) → stagesMeetFrontier R))
    check `Poincare4D.H1.Handle.H1F.sideNonContainment_of_initialExhaustionMeetsSides
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (((R.original_exhaustion 0 : Set (W U)) ∩ sideSet U .top).Nonempty ∧
         ((R.original_exhaustion 0 : Set (W U)) ∩ sideSet U .bottom).Nonempty) →
        SideNonContainment R))
    check `Poincare4D.H1.Handle.H1F.tail_subset_superlevel
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
        (T : ProtectedTails R) {m : ℕ}, 0 < m →
        T.tail m ⊆ {w | R.inputs.level (T.provenance.lo m) < R.function w}))
    check `Poincare4D.H1.Handle.H1F.three_mul_le_lo
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
        (T : ProtectedTails R) (m : ℕ), 3 * m ≤ T.provenance.lo m))
    check `Poincare4D.H1.Handle.H1F.sideNonContainment_requires_topBelowFour
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        SideNonContainment R → ∃ u : U, R.top_function u < R.inputs.level 4))
    check `Poincare4D.H1.Handle.H1F.sideNonContainment_requires_bottomBelowSeven
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        SideNonContainment R → ∃ p : P, R.bottom_function p < R.inputs.level 7))
    check `Poincare4D.H1.Handle.H1F.not_sideNonContainment_of_fourthLevel_le_negThree
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        R.inputs.level 4 ≤ -3 → ¬ SideNonContainment R))
    check `Poincare4D.H1.Handle.H1F.eventual_sideNonContainment
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ∃ N : ℕ, ∀ (T : ProtectedTails R) (m : ℕ), N ≤ m → 0 < m →
          ¬ sideSet U (minusSide m) ⊆ T.tail m))
  let env ← getEnv
  let ownedModules : Array Name := #[`H1FTopology, `H1FStages, `H1FNonContainment]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let finalRoots : Array Name := #[`H1F.component_meets_frontier,
    `H1F.image_component_meets_frontier,
    `Poincare4D.H1.Handle.H1F.stagesMeetFrontier_of_sides,
    `Poincare4D.H1.Handle.H1F.stagesMeetFrontier_of_lowPoints,
    `Poincare4D.H1.Handle.H1F.stagesMeetFrontier_of_initialLowPoints,
    `Poincare4D.H1.Handle.H1F.sideNonContainment_of_sideSublevelAnchors,
    `Poincare4D.H1.Handle.H1F.stagesMeetFrontier_of_sideSublevelAnchors,
    `Poincare4D.H1.Handle.H1F.sideNonContainment_of_initialExhaustionMeetsSides,
    `Poincare4D.H1.Handle.H1F.not_sideNonContainment_of_fourthLevel_le_negThree,
    `Poincare4D.H1.Handle.H1F.eventual_sideNonContainment]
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
  for n in finalRoots do
    unless roots.contains n do throwError "Missing final root: {n}"
  if (env.find? `Poincare4D.H1.Handle.H1F.stagesMeetFrontier_holds).isSome then
    throwError "Unexpected unconditional theorem"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      let some ci := env.find? name | throwError "Unknown dependency of {root}: {name}"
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
  liftIO <| IO.println "H1F_C3_AUDIT_EXACT_TYPES_OWNED_SAFE_STD3_PASS"
end Poincare4D.H1.Handle.H1F.NonContainmentAudit
