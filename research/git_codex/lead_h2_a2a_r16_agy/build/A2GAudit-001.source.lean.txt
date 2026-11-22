import A2GInterface
import Lean

/-!
# Throwing audit for LEAD-R16-AGY-H2-A2A

Verifies:
1. Exact frozen types and module origins of `BoundaryCollar`, `SlabLayout`, `SlabPushR2`,
   `A2TargetR2`, `anchoredOriginalRealization`, and `exists_anchored_original_countable_morse_decomposition`.
2. Zero extra hypotheses on `cappedBoundaryCollar` and exact target types on
   `realizationBoundaryCollar`, `anchoredA2bInterface`, and `exists_anchored_a2a_collar`.
3. No axioms, `sorryAx`, `unsafe`, `partial`, or `implemented_by` in any `A2G*` module, and
   only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in the transitive closure.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2G
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open H1.Handle.H1F (anchoredOriginalRealization)

section TypeChecks
variable {P : Type} [TopologicalSpace P]

example (U : Opens P) : BoundaryCollar U := cappedBoundaryCollar U
example (U : Opens P) : Nonempty (BoundaryCollar U) := exists_cappedBoundaryCollar U

variable [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ, Euclidean4) ∞ P]

example {U : Opens P} (R : OriginalRealization U) : BoundaryCollar U :=
  realizationBoundaryCollar R

example {U : Opens P} (R : OriginalRealization U) :
    IsClosedEmbedding (realizationBoundaryCollar R).map :=
  realizationBoundaryCollar_isClosedEmbedding R

example {U : Opens P} (seed : OriginalRealization U) :
    A2bCollarInterface (anchoredOriginalRealization seed) :=
  anchoredA2bInterface seed

example {U : Opens P} {seed : OriginalRealization U} {O : AnchoredOutput seed}
    (w : Windows O) :
    A2bFromCollarTarget w (anchoredA2bInterface seed) =
      (∃ (L : Layout w) (S : SlabLayout L) (E : ∀ i, SlabPushR2 S i),
        S.collar = (anchoredA2bInterface seed).collar ∧ A2TargetR2 L S E) := rfl

end TypeChecks

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`A2GTransition, `A2GSimpleCollar, `A2GCollarTopology,
    `A2GCollarSmooth, `A2GRealizationTubes, `A2GRealizationCollar, `A2GInterface]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let origin (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong origin for {n}: {env.header.moduleNames[i.toNat]!}, expected {m}"
  origin `Poincare4D.H2R5.BoundaryCollar `H2R5TargetR21
  origin `Poincare4D.H2R5.CarvedSlab `H2R5TargetR21
  origin `Poincare4D.H2F.SlabLayout `H2FData
  origin `Poincare4D.H2F.SlabPushR2 `H2FCollarsR2
  origin `Poincare4D.H2F.A2TargetR2 `H2FStatementsR2
  origin `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization `H1FAnchoredRealization
  origin `Poincare4D.H1.Handle.H1F.exists_anchored_original_countable_morse_decomposition
    `H1FAnchoredRealization
  origin `Poincare4D.A2G.cappedBoundaryCollar `A2GSimpleCollar
  origin `Poincare4D.A2G.realizationBoundaryCollar `A2GRealizationCollar
  origin `Poincare4D.A2G.anchoredA2bInterface `A2GInterface
  origin `Poincare4D.A2G.exists_anchored_a2a_collar `A2GInterface
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[i]!.constNames
    if ns.isEmpty then throwError "Missing declarations for {m}"
    owned := owned ++ ns
  for n in owned do
    let some ci := env.find? n | throwError "Missing A2G constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden A2G declaration {n}"
  let mut todo := owned
  let mut done : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | throwError "Unknown A2G closure constant {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard A2G axiom {n}"
      axs := axs.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless done.contains c do todo := todo.push c
  for n in #[`Poincare4D.A2G.cappedBoundaryCollar,
      `Poincare4D.A2G.exists_cappedBoundaryCollar,
      `Poincare4D.A2G.realizationBoundaryCollar,
      `Poincare4D.A2G.realizationBoundaryCollar_isClosedEmbedding,
      `Poincare4D.A2G.realizationBoundaryCollar_bottom_smooth,
      `Poincare4D.A2G.realizationBoundaryCollar_top_smooth,
      `Poincare4D.A2G.realizationBoundaryCollar_bottom_immersion,
      `Poincare4D.A2G.realizationBoundaryCollar_top_immersion,
      `Poincare4D.A2G.realizationBoundaryCollar_level_bottom,
      `Poincare4D.A2G.realizationBoundaryCollar_level_top,
      `Poincare4D.A2G.anchoredA2bInterface,
      `Poincare4D.A2G.exists_anchored_a2a_collar] do
    let dep ← collectAxioms n
    unless dep.all allowed.contains do throwError "{n} has nonstandard axioms {dep}"
  logInfo m!"A2G AUDIT PASS: {owned.size} owned declarations, {done.size} resolved constants, axioms {axs}"

end Poincare4D.A2G
