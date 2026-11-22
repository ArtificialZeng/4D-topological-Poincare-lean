import H2FSanity
import Lean

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H1.Handle
open H1.Handle.H1F (anchoredOriginalRealization)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

-- Elaborate against the actual frozen constants at precisely the lead's index.
example (seed : OriginalRealization U) :
    H2Leaves seed → H2TargetR21 (anchoredOriginalRealization seed) :=
  h2Target_of_leaves seed

example (seed : OriginalRealization U) (O : AnchoredOutput seed) :
    H2TargetR21At O =
      (∃ B : BlueprintR21 O, classToTailTargetR21 B ∧ chunkMorseProvenanceTargetR21 B) := rfl

example (seed : OriginalRealization U) :
    H2TargetR21 (anchoredOriginalRealization seed) =
      (∀ O : AnchoredOutput seed, H2TargetR21At O) := rfl

example (seed : OriginalRealization U) :
    i3GeometryW (anchoredOriginalRealization seed) →
    i4GeometryWR21 (anchoredOriginalRealization seed) →
    i5GeometryW (anchoredOriginalRealization seed) →
    H2Leaves seed → ∃ O : AnchoredOutput seed, H2TargetR21At O :=
  h1_h2_of_leaves seed

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`H2FData, `H2FMorseData, `H2FStatements, `H2FExport, `H2FFrame, `H2FSanity]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let origin (n m : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Wrong origin for {n}: expected {m}, saw {env.header.moduleNames[idx.toNat]!}"
  origin `Poincare4D.H2R5.H2TargetR21 `H2R5TargetR21
  origin `Poincare4D.H2R5.H2TargetR21At `H2R5TargetR21
  origin `Poincare4D.H1.H1Output `H1Target
  origin `Poincare4D.H1.Handle.H1F.anchoredOriginalRealization `H1FAnchoredRealization
  origin `Poincare4D.B2S.AdmissibleInput `B2CStatementsR2
  origin `Poincare4D.B2S.b2R2_of_leaves `B2CStatementsR2
  origin `Poincare4D.B2S.literal_b2s4 `B2SLiteralLocalBirth
  origin `Poincare4D.B2S.b2s5_holds `B2S5LiteralAssembly
  origin `Poincare4D.H2.C2Algebra.kernelBasisTarget_holds `C2AMain
  origin `Poincare4D.H1.Handle.H1FC.h1Target_of_i3_i4_i5 `H1FCMain
  origin `Poincare4D.H2R5.classToTailTargetR21_of_literal `H2R5LemmasR21
  origin `Poincare4D.H2F.h2Target_of_leaves `H2FFrame
  for n in #[`Poincare4D.H2F.A1Target, `Poincare4D.H2F.A2PushOff, `Poincare4D.H2F.B1Target,
      `Poincare4D.H2F.B2Target, `Poincare4D.H2F.B3aTarget, `Poincare4D.H2F.B3bTarget,
      `Poincare4D.H2F.C1Target, `Poincare4D.H2F.C2Target, `Poincare4D.H2F.D1Target,
      `Poincare4D.H2F.D2Target, `Poincare4D.H2F.E2Target] do
    origin n `H2FStatements

  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing worker module {m}"
    let decls := env.header.moduleData[i]!.constNames
    if decls.isEmpty then throwError "No declarations found for {m}"
    owned := owned ++ decls
  for n in owned do
    let some ci := env.find? n | throwError "Missing worker constant {n}"
    if ci.isAxiom then throwError "Worker axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe, partial or implementedBy worker declaration {n}"

  -- One closure walk covers every declaration, including witnessed data
  -- structures and generated projections. Unknown names fail the build.
  let mut done : Std.HashSet Name := {}
  let mut todo := owned
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | throwError "Unknown constant in H2F closure: {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard axiom in H2F closure: {n}"
      axioms := axioms.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless done.contains c do todo := todo.push c

  let root := `Poincare4D.H2F.h2Target_of_leaves
  let rootAxioms ← collectAxioms root
  unless rootAxioms.all allowed.contains do throwError "{root} uses {rootAxioms}"
  logInfo m!"H2F AUDIT PASS: {owned.size} owned declarations, {done.size} resolved constants, axioms {axioms}; root {rootAxioms}"

end Poincare4D.H2F
