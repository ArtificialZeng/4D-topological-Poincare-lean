import H2FB3ModelGateR3
import H2FProductVacuityR3
import Lean

set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition H2R5
open H1.Handle.H1F (anchoredOriginalRealization)
open B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

example (seed : OriginalRealization U) (labels : Diagram106Labels)
    (windows : ∀ O : AnchoredOutput seed, Windows O)
    (layouts : ∀ O, Layout (windows O)) (slabs : ∀ O, SlabLayout (layouts O))
    (pushes : ∀ O i, SlabPushR2 (slabs O) i) :
    H2LeavesR3 seed labels windows layouts slabs pushes →
      H2TargetR21 (anchoredOriginalRealization seed) :=
  h2Target_of_leaves_R3 seed labels windows layouts slabs pushes

example {seed : OriginalRealization U} (O : AnchoredOutput seed) :
    H2TargetR21At O =
      (∃ B : BlueprintR21 O, classToTailTargetR21 B ∧ chunkMorseProvenanceTargetR21 B) := rfl

example {Z : RelTriad U} {A : RoundedInput Z} {S : MorseState A.boundaryData}
    (M : MorsePresentationR2 S) : B3aTargetR3 M = B3aTargetR2 M := rfl

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`H2FHuntB3R3, `H2FHuntLabelsR3, `H2FDiagramR3, `H2FStatementsR3,
    `H2FFrameR3, `H2FReadoutsR3, `H2FSanityR3, `H2FB3ModelGateR3, `H2FProductVacuityR3]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let origin (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong origin for {n}: {env.header.moduleNames[i.toNat]!}, expected {m}"
  origin `Poincare4D.H2R5.H2TargetR21 `H2R5TargetR21
  origin `Poincare4D.H2F.B3aTargetR2 `H2FStatementsR2
  origin `Poincare4D.H2F.B3bTargetR3 `H2FStatementsR3
  origin `Poincare4D.H2F.HuntR3.b3a_b3b_forces_disjoint_traces `H2FHuntB3R3
  origin `Poincare4D.H2F.HuntR3.degenerate_labels_inherited_empty `H2FHuntLabelsR3
  origin `Poincare4D.H2F.LabelsAdmissible `H2FDiagramR3
  origin `Poincare4D.H2F.E2IncidenceR3 `H2FDiagramR3
  origin `Poincare4D.H2F.FrameChecksR3 `H2FStatementsR3
  origin `Poincare4D.H2F.h2Target_of_leaves_R3 `H2FFrameR3
  origin `Poincare4D.H2F.frame_h3_hypotheses_R3 `H2FReadoutsR3
  origin `Poincare4D.H2F.e2_footprint0_carved_model_R3 `H2FSanityR3
  origin `Poincare4D.H2F.joint_B3_model_requires_positive_R51_R3 `H2FB3ModelGateR3
  origin `Poincare4D.H2F.isEmpty_rounded_productInput_for_B3_R3 `H2FProductVacuityR3
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[i]!.constNames
    if ns.isEmpty then throwError "Missing declarations for {m}"
    owned := owned ++ ns
  for n in owned do
    let some ci := env.find? n | throwError "Missing R3 constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden R3 declaration {n}"
  let mut todo := owned
  let mut done : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | throwError "Unknown R3 closure constant {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard R3 axiom {n}"
      axs := axs.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless done.contains c do todo := todo.push c
  for n in #[`Poincare4D.H2F.h2Target_of_leaves_R3, `Poincare4D.H2F.h1_h2_of_leaves_R3,
      `Poincare4D.H2F.frame_h3_hypotheses_R3, `Poincare4D.H2F.frame_init_R3,
      `Poincare4D.H2F.labels_admissible_nonempty_R3, `Poincare4D.H2F.e2_footprint0_carved_model_R3,
      `Poincare4D.H2F.not_old_b3_R2_at_intersecting_traces,
      `Poincare4D.H2F.joint_B3_model_requires_positive_R51_R3,
      `Poincare4D.H2F.isEmpty_rounded_productInput_for_B3_R3] do
    let dep ← collectAxioms n
    unless dep.all allowed.contains do throwError "{n} has nonstandard axioms {dep}"
  logInfo m!"H2F R3 AUDIT PASS: {owned.size} owned declarations, {done.size} resolved constants, axioms {axs}"

end Poincare4D.H2F
