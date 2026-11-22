import H1FAnchoredRealization
import OriginalRealizationTerminalTarget
import Lean

/-! Check the exported types and walk every declaration in the fresh module's
transitive dependency closure, rejecting nonstandard axioms. -/

set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.H1F.AuditAnchored

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport TopChainTerminal

section TerminalTypes

variable {M : Type} [TopologicalSpace M] [T2Space M] [baseChart : ChartedSpace Euclidean4 M]
  (p : M) [c : ChartedSpace Euclidean4 ({p}ᶜ : Set M)]
  [hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M)]
  (U : Opens ({p}ᶜ : Set M))

include baseChart

/-- The original product callback accepts the anchored realization at the
same puncture, smooth structure, open cap and capped cylinder. -/
theorem anchored_product_callback (h : M ≃ₕ Sphere4) (R : OriginalRealization U)
    (solve : OwnRealizationProduct) :
    Nonempty (CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ ({p}ᶜ : Set M) × unitInterval) :=
  solve M h p c hc U (anchoredOriginalRealization R)

/-- The original compact block charts callback likewise accepts it. -/
theorem anchored_blockCharts_callback (h : M ≃ₕ Sphere4) (R : OriginalRealization U)
    (solve : OwnRealizationBlockCharts) :
    CompactBlockStage.ActualCompactBlockCharts p U :=
  solve M h p c hc U (anchoredOriginalRealization R)

end TerminalTypes

open Lean Elab Command in
run_cmd do
  let checked ← liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Name := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type: {n}"
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do
        throwError "Exact type mismatch for {n}: {info.type} versus {expected}"
      pure n
    let mut checked : Array Name := #[]
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U), OriginalRealization U)))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_exhaustion_shift
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ∃ k : ℕ, ∀ n, (anchoredOriginalRealization R).original_exhaustion n =
          R.original_exhaustion (k + n))))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_zero_contains_side_points
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ∃ u : U, bottom (U : Set P) u.val ∈ (anchoredOriginalRealization R).original_exhaustion 0 ∧
          top (U : Set P) u ∈ (anchoredOriginalRealization R).original_exhaustion 0)))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_initialExhaustionMeetsSides
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (((anchoredOriginalRealization R).original_exhaustion 0 : Set (W U)) ∩ sideSet U .top).Nonempty ∧
        (((anchoredOriginalRealization R).original_exhaustion 0 : Set (W U)) ∩ sideSet U .bottom).Nonempty)))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_stagesMeetFrontier
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ∀ (T : ProtectedTails (anchoredOriginalRealization R)) (m : ℕ), 0 < m →
          ComponentsMeetFrontier U (minusSide m) (T.tail m))))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.exists_anchoredOriginalRealization
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        ∃ R' : OriginalRealization U, InitialExhaustionMeetsSides R' ∧ stagesMeetFrontier R')))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_function
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (anchoredOriginalRealization R).function = R.function)))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_bottom_function
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (anchoredOriginalRealization R).bottom_function = R.bottom_function)))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_top_function
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (anchoredOriginalRealization R).top_function = R.top_function)))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_bottom_retraction
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (anchoredOriginalRealization R).bottom_retraction = R.bottom_retraction)))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_top_retraction
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (anchoredOriginalRealization R).top_retraction = R.top_retraction)))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_bottom_deformation
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (anchoredOriginalRealization R).bottom_deformation = R.bottom_deformation)))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_top_deformation
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (anchoredOriginalRealization R).top_deformation = R.top_deformation)))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization_data
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        (anchoredOriginalRealization R).data = R.data)))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.exists_anchored_original_countable_morse_decomposition
      (← `(∀ {M : Type}
        [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
        (h : M ≃ₕ Sphere4) (p : M),
        ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
          let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
          ∃ hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M),
            let : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set M) := hc
            ∃ U : Opens ({p}ᶜ : Set M), ∃ R' : OriginalRealization U,
              InitialExhaustionMeetsSides R' ∧ stagesMeetFrontier R')))
    checked := checked.push (← check `Poincare4D.H1.Handle.H1F.improveTargets_of_geometry_for_anchoredOriginalRealization
      (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        let R' := anchoredOriginalRealization R
        i2GeometryW R' → i3GeometryW R' → i4GeometryWR21 R' → i5GeometryW R' →
          ∀ k, k < 5 → improveTarget R' k)))
    pure checked

  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for (name, info) in env.constants.toList do
    let mod := match env.getModuleIdxFor? name with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if mod == `H1FAnchoredRealization || mod == env.mainModule then
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Owned declaration rejected: {name}"
      roots := roots.push name
  for name in checked ++ #[`Poincare4D.H1.Handle.H1F.AuditAnchored.anchored_product_callback,
      `Poincare4D.H1.Handle.H1F.AuditAnchored.anchored_blockCharts_callback] do
    unless roots.contains name do throwError "Missing owned theorem: {name}"

  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      unless seen.contains name do
        seen := seen.insert name
        let some info := env.find? name | throwError "Unknown dependency of {root}: {name}"
        pending := info.type.getUsedConstants.toList ++ pending
        if let some value := info.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
        match info with
        | .inductInfo val => pending := val.all ++ val.ctors ++ pending
        | .ctorInfo val => pending := val.induct :: pending
        | .recInfo val =>
          pending := val.all ++ pending
          for rule in val.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .axiomInfo _ =>
          unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
          axioms := axioms.insert name
        | _ => pure ()

  liftIO <| IO.println (s!"H1F_ANCHORED_AUDIT_PASS exact_types={checked.size} " ++
    s!"owned_declarations={roots.size} closure_constants={seen.size} axioms={axioms.toArray}")

end Poincare4D.H1.Handle.H1F.AuditAnchored
