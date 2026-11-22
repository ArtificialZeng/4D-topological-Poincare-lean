import H1FCMain
import Lean

set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.H1FC.Audit

open OriginalCountableMorseDecomposition
open Poincare4D.H1.Handle.H1F

/-- Check the frozen definition itself at a fixed index. -/
example {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U) :
    H1Target R = Nonempty (H1Output R) := rfl

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let requireOrigin (n moduleName : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? n | throwError "Missing imported declaration: {n}"
    let actual := env.header.moduleNames[idx.toNat]!
    unless actual == moduleName do
      throwError "Unexpected origin for {n}: {actual}, expected {moduleName}"
  requireOrigin `Poincare4D.H1.H1Target `H1Target
  requireOrigin `Poincare4D.H1.H1Output `H1Target
  requireOrigin `Poincare4D.H1.Handle.H1I2.R16.i2GeometryW_holds `I2CClosure
  requireOrigin `Poincare4D.H1.neatLevelTarget_holds `H1NeatLevel

  let checked ← liftTermElabM do
    let check (n m : Name) (stx : TSyntax `term) : TermElabM (Name × Name) := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      let info ← getConstInfo n
      unless ← Meta.withReducible (Meta.isDefEq info.type expected) do
        throwError "Type mismatch for {n}: {info.type}, expected {expected}"
      pure (n, m)

    let producer ← check
      `Poincare4D.H1.Handle.H1F.exists_anchored_original_countable_morse_decomposition
      `H1FAnchoredRealization
      (← `(∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
        (h : M ≃ₕ Sphere4) (p : M),
        ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
          let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
          ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
            let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
            ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
              InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R))

    let consumer ← check
      `Poincare4D.H1.Handle.H1F.improveTargets_of_geometry_for_anchoredOriginalRealization
      `H1FAnchoredRealization
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (seed : OriginalRealization U),
        let R := anchoredOriginalRealization seed
        i2GeometryW R → i3GeometryW R → i4GeometryWR21 R → i5GeometryW R →
          ∀ k, k < 5 → improveTarget R k))

    let improvements ← check `Poincare4D.H1.Handle.H1FC.h1Improve_of_i3_i4_i5 `H1FCMain
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (seed : OriginalRealization U),
        let R := anchoredOriginalRealization seed
        i3GeometryW R → i4GeometryWR21 R → i5GeometryW R →
          ∀ k, k < 5 → improveTarget R k))

    let h1 ← check `Poincare4D.H1.Handle.H1FC.h1Target_of_i3_i4_i5 `H1FCMain
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (seed : OriginalRealization U),
        let R := anchoredOriginalRealization seed
        i3GeometryW R → i4GeometryWR21 R → i5GeometryW R → H1Target R))

    let fixed ← check
      `Poincare4D.H1.Handle.H1FC.h1Target_of_i3_i4_i5_of_stagesMeetFrontier `H1FCMain
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        i3GeometryW R → i4GeometryWR21 R → i5GeometryW R →
          stagesMeetFrontier R → H1Target R))

    let distinct ← check
      `Poincare4D.H1.Handle.H1FC.anchored_ne_of_not_stagesMeetFrontier `H1FCMain
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ¬ stagesMeetFrontier R → anchoredOriginalRealization R ≠ R))

    let obstruction ← check
      `Poincare4D.H1.Handle.H1FC.not_stagesMeetFrontier_of_topStrictlyAboveFour `H1FCMain
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (∀ u : U, R.inputs.level 4 < R.top_function u) → ¬ stagesMeetFrontier R))

    let chosen ← check
      `Poincare4D.H1.Handle.H1FC.exists_anchored_h1Target_of_i3_i4_i5 `H1FCMain
      (← `(∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
        (h : M ≃ₕ Sphere4) (p : M),
        ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
          let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
          ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
            let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
            ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
              InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧
                (i3GeometryW R → i4GeometryWR21 R → i5GeometryW R → H1Target R)))
    pure #[producer, consumer, improvements, h1, fixed, distinct, obstruction, chosen]

  for (n, m) in checked do
    requireOrigin n m
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Expected a theorem: {n}"

  let some mainIdx := env.getModuleIdxFor? `Poincare4D.H1.Handle.H1FC.h1Improve_of_i3_i4_i5
    | throwError "Missing H1FCMain"
  let owned := env.header.moduleData[mainIdx.toNat]!.constNames
  let mut auditNames : Array Name := #[]
  for (name, _) in env.constants.toList do
    if (env.getModuleIdxFor? name).isNone then
      auditNames := auditNames.push name
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in owned ++ auditNames do
    let some info := env.find? name | throwError "Missing owned declaration: {name}"
    if info.isAxiom || info.isUnsafe || info.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Rejected owned declaration: {name}"

  let mut pending := checked.map Prod.fst ++ owned ++ auditNames
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Missing closure declaration: {name}"
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in proof closure: {name}"
    pending := pending ++ info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstants
    match info with
    | .inductInfo ind => pending := pending ++ ind.all.toArray ++ ind.ctors.toArray
    | .ctorInfo ctor => pending := pending.push ctor.induct
    | .recInfo rec =>
      pending := pending ++ rec.all.toArray
      for rule in rec.rules do
        pending := (pending.push rule.ctor) ++ rule.rhs.getUsedConstants
    | .axiomInfo _ =>
      unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
      axioms := axioms.insert name
    | _ => pure ()

  unless allowed.all axioms.contains do
    throwError "Unexpected closure axiom set: {axioms.toArray}"
  liftIO <| IO.println (s!"H1FC_AUDIT_PASS exact_types={checked.size} " ++
    s!"main_declarations={owned.size} closure_constants={seen.size} axioms={axioms.toArray}")

end Poincare4D.H1.Handle.H1FC.Audit
