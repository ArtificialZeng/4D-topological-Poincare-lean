import H2FSanityR2
import H2FCompareR2
import Lean

set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition H2R5
open H1.Handle.H1F (anchoredOriginalRealization)
open B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}

example (seed : OriginalRealization U) (labels : Diagram106Labels) :
    H2LeavesR2 seed labels → H2TargetR21 (anchoredOriginalRealization seed) :=
  h2Target_of_leaves_R2 seed labels

example (O : AnchoredOutput seed) :
    H2TargetR21At O =
      (∃ B : BlueprintR21 O, classToTailTargetR21 B ∧ chunkMorseProvenanceTargetR21 B) := rfl

example (O : AnchoredOutput seed) : ¬ H2LeavesAt O := not_old_h2LeavesAt O

example {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}
    {M : MorsePresentation S} (p : Crit S) (hp : Index S p = 2 ∨ Index S p = 3) :
    ¬ (B3aTarget M ∧ B3bTarget M) :=
  fun h => not_old_b3b_of_critical p hp h.2

example {O : AnchoredOutput seed} (B : BlueprintR21 O) :
    C3TargetR2 B = classToTailTargetR21 B := rfl

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`H2FRefutations,`H2FCollarsR2,`H2FDiagramR2,`H2FStatementsR2,
    `H2FFrameR2,`H2FCompareR2,`H2FSanityR2]
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let origin (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong origin for {n}: {env.header.moduleNames[i.toNat]!}, expected {m}"
  origin `Poincare4D.H2R5.H2TargetR21 `H2R5TargetR21
  origin `Poincare4D.H2F.C2Target `H2FStatements
  origin `Poincare4D.H2F.D2Target `H2FStatements
  origin `Poincare4D.H2F.B1Target `H2FStatements
  origin `Poincare4D.H2F.B3bTarget `H2FStatements
  origin `Poincare4D.H2F.not_old_h2LeavesAt `H2FRefutations
  origin `Poincare4D.H2F.not_old_b3b_of_critical `H2FRefutations
  origin `Poincare4D.H2F.Diagram106Labels `H2FDiagramR2
  origin `Poincare4D.H2F.C3TargetR2 `H2FStatementsR2
  origin `Poincare4D.H2F.h2Target_of_leaves_R2 `H2FFrameR2
  origin `Poincare4D.H3.JointExportR4 `H3TargetR4
  origin `Poincare4D.H2F.CompareTargetR2 `H2FCompareR2
  origin `Poincare4D.H2F.compare3_ne_zero_of_three `H2FCompareR2
  origin `Poincare4D.H2F.compare2_ne_zero_of_two `H2FCompareR2
  origin `Poincare4D.H2F.raw_cover_of_consecutiveR2 `H2FSanityR2
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[i]!.constNames
    if ns.isEmpty then throwError "Missing declarations for {m}"
    owned := owned ++ ns
  for n in owned do
    let some ci := env.find? n | throwError "Missing R2 constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden R2 declaration {n}"
  let mut todo := owned
  let mut done : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | throwError "Unknown R2 closure constant {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard R2 axiom {n}"
      axs := axs.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless done.contains c do todo := todo.push c
  for n in #[`Poincare4D.H2F.h2Target_of_leaves_R2, `Poincare4D.H2F.not_old_h2LeavesAt,
      `Poincare4D.H2F.not_old_b3b_of_critical, `Poincare4D.H2F.compare3_ne_zero_of_three,
      `Poincare4D.H2F.compare2_ne_zero_of_two] do
    let dep ← collectAxioms n
    unless dep.all allowed.contains do throwError "{n} has nonstandard axioms {dep}"
  logInfo m!"H2F R2 AUDIT PASS: {owned.size} owned declarations, {done.size} resolved constants, axioms {axs}"

end Poincare4D.H2F
