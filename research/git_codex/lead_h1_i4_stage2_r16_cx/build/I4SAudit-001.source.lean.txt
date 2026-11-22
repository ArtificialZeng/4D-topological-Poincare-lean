import Lean
import I4SAssembly
import I4SActualInput
import I4SSourceBandStage2
import I4SRelativeClassCounter
import I4SRankCounter
import I4SRelativeFilling
import I4SPairedSquare
import I4SFullBoundaryDisk

noncomputable section
set_option autoImplicit false
open Lean Elab Command TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology

def checkedCollar : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, I4NullLoopInteriorCollar U

def checkedBand : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
      I4BandRelPi1Leaf R

def checkedStage2Reduction : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
      I4Stage2ControlledGeneratorStep R → I4Stage2ArchFreeR23 R

def checkedAssembly : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
      I4Stage2ControlledGeneratorStep R → I4Stage1ArchFree R → i4GeometryWR22 R

run_cmd do
  let owned : Array Name := #[
    `I4SActualInput, `I4SArchPreserve, `I4SAssembly, `I4SBandPersistence, `I4SBandRelPi1,
    `I4SCollarFilling, `I4SCollarPaste, `I4SCompactBand, `I4SCompactRelative, `I4SDegenerate,
    `I4SDiskClass, `I4SFiniteControl, `I4SFullBoundaryDisk, `I4SInteriorCollar, `I4SInteriorPush, `I4SPathControl, `I4SPairedSquare,
    `I4SRankCounter, `I4SRankDrop, `I4SRelativeClassCounter, `I4SRelativeCounter,
    `I4SRelativeFilling, `I4SSiteKill, `I4SSourceBandStage2, `I4SStage2Reduction]
  let ns : Name := `Poincare4D.H1.Handle.I4S
  let pairs : Array (Name × Name) := (#[
    (`i4NullLoopInteriorCollar_holds, `checkedCollar),
    (`i4BandRelPi1Leaf_holds, `checkedBand),
    (`i4Stage2ArchFreeR23_of_controlled_generator_step, `checkedStage2Reduction),
    (`i4GeometryWR22_of_stage1_and_controlled_generator_step, `checkedAssembly)] : Array (Name × Name)).map
      (fun (t, s) => (ns ++ t, ns ++ s))
  liftTermElabM do
    for (target, spec) in pairs do
      let ci ← getConstInfo target
      match ci with
      | .thmInfo _ => pure ()
      | _ => throwError "Expected theorem {target}"
      let some ty := (← getConstInfo spec).value? | throwError "Missing exact specification {spec}"
      unless ← Meta.isDefEq ci.type ty do
        throwError "Exact type mismatch for {target}"
  let env := (← getEnv).setExporting false
  let expectedOpen : Array Name := #[
    `Poincare4D.H1.Handle.I4S.i4Stage2ArchFreeR23_holds,
    `Poincare4D.H1.Handle.I4S.i4GeometryWR22_of_stage1]
  for name in expectedOpen do
    if (env.find? name).isSome then
      throwError "Unexpected terminal declaration {name}"
  let mut roots : Array Name := pairs.map Prod.snd
  let mut seenModules : Std.HashSet Name := {}
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if owned.contains mod then
      let names := env.header.moduleData[i]!.constNames
      if names.isEmpty then throwError "Empty owned module {mod}"
      seenModules := seenModules.insert mod
      for name in names do roots := roots.push name
  for m in owned do
    unless seenModules.contains m do throwError "Missing owned module {m}"
  for name in roots do
    let some ci := env.find? name | throwError "Missing owned declaration {name}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || name.toString.endsWith "_unsafe_rec" ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Rejected owned declaration {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut stack := roots
  for _ in [:2000000] do
    if stack.isEmpty then break
    let name := stack.back!
    stack := stack.pop
    unless visited.contains name do
      let some decl := env.find? name | throwError "Missing reachable constant {name}"
      if decl.isUnsafe || decl.isPartial then throwError "Unsafe reachable constant {name}"
      visited := visited.insert name
      for ref in decl.type.getUsedConstants do
        unless visited.contains ref do stack := stack.push ref
      if let some v := decl.value? (allowOpaque := true) then
        for ref in v.getUsedConstants do
          unless visited.contains ref do stack := stack.push ref
      match decl with
      | .inductInfo v =>
        for ref in v.all do unless visited.contains ref do stack := stack.push ref
        for ref in v.ctors do unless visited.contains ref do stack := stack.push ref
      | .ctorInfo v =>
        unless visited.contains v.induct do stack := stack.push v.induct
      | .recInfo v =>
        for ref in v.all do unless visited.contains ref do stack := stack.push ref
        for rule in v.rules do
          unless visited.contains rule.ctor do stack := stack.push rule.ctor
          for ref in rule.rhs.getUsedConstants do
            unless visited.contains ref do stack := stack.push ref
      | .axiomInfo _ =>
        unless allowed.contains name do throwError "Nonstandard reachable axiom {name}"
        axioms := axioms.insert name
      | _ => pure ()
  unless stack.isEmpty do throwError "Audit exhausted its structural fuel"
  logInfo m!"EXACT_TYPES PASS, OPEN_STATUS PASS, OWNED_MODULES {seenModules.size}"
  logInfo m!"SAFE_DECLARATIONS PASS, REACHABLE {visited.size}, AXIOMS {axioms.toArray}"

#print axioms i4NullLoopInteriorCollar_holds
#print axioms i4BandRelPi1Leaf_holds
#print axioms single_interior_site_kills_filling_class
#print axioms relative_class_has_full_boundary_disk_of_r23_tail
#print axioms controlled_generator_step_of_source_band_disk
#print axioms i4Stage2ArchFreeR23_of_controlled_generator_step
#print axioms i4GeometryWR22_of_stage1_and_controlled_generator_step

end Poincare4D.H1.Handle.I4S
