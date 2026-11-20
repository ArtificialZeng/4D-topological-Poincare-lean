import I4CAssembly
import Lean

/-!
# LEAD-R16-AGY-H1-I4 throwing audit (`I4CAudit`)

Verifies:
1. Exact types of all proved reductions, unconditional leaves, and compiled obstruction theorems
   (via `Meta.isDefEq` against explicit kernel-elaborated specifications).
2. Frozen leaf statements are definitions and open leaves have no `*_holds` proof.
3. Full transitive constant closure of every declaration in all 12 owned `I4C*` modules:
   no axioms, `unsafe`, `partial`, `implemented_by`, or unknown constants; all transitive
   axioms strictly within `[propext, Classical.choice, Quot.sound]`.
-/
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I4CAuditSpec

attribute [local instance] Poincare4D.CappedBoundary.cappedChartedSpace
  Poincare4D.CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace

def T_i4GeometryWR21_of_leaves : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
    [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
    (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
    Poincare4D.H1.Handle.I4C.I4CollarExcisionTail U →
    Poincare4D.H1.Handle.I4C.I4CollarExcisionCompact U →
    Poincare4D.H1.Handle.I4C.I4TripleCommensurability R →
    Poincare4D.H1.Handle.I4C.I4CompactH1FG U →
    Poincare4D.H1.Handle.I4C.I4CompactSideH0FG U →
    Poincare4D.H1.Handle.I4C.I4SubtractionExcision U →
    Poincare4D.H1.Handle.I4C.I4TraceH1Zero U →
    Poincare4D.H1.Handle.I4C.I4GeneratorBatch R →
    Poincare4D.H1.Handle.I4C.I4PreservesInv123 R →
    Poincare4D.H1.Handle.i4GeometryWR21 R

def T_i4CollarExcisionTail_holds : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
    [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P},
    Poincare4D.H1.Handle.I4C.I4CollarExcisionTail U

def T_i4CollarExcisionCompact_holds : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
    [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P},
    Poincare4D.H1.Handle.I4C.I4CollarExcisionCompact U

def T_i4TripleCommensurability_holds : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
    [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
    (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
    Poincare4D.H1.Handle.I4C.I4TripleCommensurability R

def T_i4SubtractionExcision_holds : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
    [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P},
    Poincare4D.H1.Handle.I4C.I4SubtractionExcision U

def T_i4CompactSideH0FG_holds : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
    [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P},
    Poincare4D.H1.Handle.I4C.I4CompactSideH0FG U

def T_i4FiniteGenH2_of_compactH1FG : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
    [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
    (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
    Poincare4D.H1.Handle.I4C.I4CompactH1FG U → Poincare4D.H1.Handle.I4C.I4FiniteGenH2 R

def T_i4GeometryWR21_of_remaining_leaves : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
    [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
    (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
    Poincare4D.H1.Handle.I4C.I4CompactH1FG U →
    Poincare4D.H1.Handle.I4C.I4TraceH1Zero U →
    Poincare4D.H1.Handle.I4C.I4GeneratorBatch R →
    Poincare4D.H1.Handle.I4C.I4PreservesInv123 R →
    Poincare4D.H1.Handle.i4GeometryWR21 R

def T_improveTarget_three_of_remaining_leaves : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
    [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
    (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U),
    Poincare4D.H1.Handle.stagesMeetFrontier R →
    Poincare4D.H1.Handle.I4C.I4CompactH1FG U →
    Poincare4D.H1.Handle.I4C.I4TraceH1Zero U →
    Poincare4D.H1.Handle.I4C.I4GeneratorBatch R →
    Poincare4D.H1.Handle.I4C.I4PreservesInv123 R →
    Poincare4D.H1.improveTarget R 3

def T_not_seqProg_i4Allowed_of_clopen_obstruction : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Poincare4D.Euclidean4 P]
    [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
    (R : Poincare4D.OriginalCountableMorseDecomposition.OriginalRealization U)
    {m n b : ℕ}, 0 < n → ∀ {X : Set (Poincare4D.Section10Skeleton.W U)}
    (N : Poincare4D.H1.NeatFrontier U X),
    {x | R.inputs.level b ≤ R.function x} ⊆ X →
    ∀ {C : Set (Poincare4D.Section10Skeleton.W U)} (hC_sub : C ⊆ frontier X)
    (hC_clopen : IsClopen {x : frontier X | x.val ∈ C})
    (hC_int : C ⊆ Poincare4D.H1.Handle.interiorStratum U),
    (∃ x : DifferentialGeometry.Topology.integralRelativeHomology 2
        (Poincare4D.H1.Handle.I4C.minusBoundary n X),
      Poincare4D.H1.Handle.I4C.clopenObstructionMap
        (Poincare4D.H1.Handle.I4C.clopen_in_minusBoundary R
          (Poincare4D.H1.Handle.neat_isClosed N) hC_sub hC_clopen hC_int) x ≠ 0) →
    ¬ Poincare4D.H1.Handle.seqProg
        (Poincare4D.H1.Handle.stepW Poincare4D.H1.Handle.i4Allowed)
        (Poincare4D.H1.band R m b) X N (fun Y _ => Poincare4D.H1.InvUpTo 4 n Y)

end Poincare4D.H1.Handle.I4CAuditSpec

open Lean Elab Command in
run_cmd do
  let I := `Poincare4D.H1.Handle.I4C
  let S := `Poincare4D.H1.Handle.I4CAuditSpec
  let pairs : Array (Name × Name) := #[
    (I ++ `i4GeometryWR21_of_leaves, S ++ `T_i4GeometryWR21_of_leaves),
    (I ++ `i4CollarExcisionTail_holds, S ++ `T_i4CollarExcisionTail_holds),
    (I ++ `i4CollarExcisionCompact_holds, S ++ `T_i4CollarExcisionCompact_holds),
    (I ++ `i4TripleCommensurability_holds, S ++ `T_i4TripleCommensurability_holds),
    (I ++ `i4SubtractionExcision_holds, S ++ `T_i4SubtractionExcision_holds),
    (I ++ `i4CompactSideH0FG_holds, S ++ `T_i4CompactSideH0FG_holds),
    (I ++ `i4FiniteGenH2_of_compactH1FG, S ++ `T_i4FiniteGenH2_of_compactH1FG),
    (I ++ `i4GeometryWR21_of_remaining_leaves, S ++ `T_i4GeometryWR21_of_remaining_leaves),
    (I ++ `improveTarget_three_of_remaining_leaves, S ++ `T_improveTarget_three_of_remaining_leaves),
    (I ++ `not_seqProg_i4Allowed_of_clopen_obstruction, S ++ `T_not_seqProg_i4Allowed_of_clopen_obstruction)]
  liftTermElabM do
    for (thm, spec) in pairs do
      let ci ← getConstInfo thm
      match ci with
      | .thmInfo _ => pure ()
      | _ => throwError "Expected theorem declaration: {thm}"
      let sci ← getConstInfo spec
      let some expected := sci.value? | throwError "Missing spec body: {spec}"
      unless ← Meta.isDefEq ci.type expected do
        throwError "Exact type mismatch for {thm}"
  logInfo "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[
    `I4CStatements, `I4CTriple, `I4CReduction, `I4CBridge, `I4CCollarHomotopy,
    `I4CCollarExcision, `I4CSubExcision, `I4CClopenH1, `I4CAttachArc,
    `I4CObstruction, `I4CCompactSideH0, `I4CAssembly]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`I4CollarExcisionTail, `I4CollarExcisionCompact, `I4TripleCommensurability,
      `I4CompactH1FG, `I4CompactSideH0FG, `I4FiniteGenH2, `I4SubtractionExcision,
      `I4TraceH1Zero, `I4GeneratorBatch, `I4PreservesInv123] do
    match env.find? (I ++ n) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
  for n in #[`i4CompactH1FG_holds, `i4TraceH1Zero_holds, `i4GeneratorBatch_holds,
      `i4PreservesInv123_holds, `i4GeometryWR21_holds] do
    if (env.find? (I ++ n)).isSome then
      throwError "Unexpected proof of open leaf: {n}"
  logInfo "FROZEN_DEFINITIONS_AND_OPEN_STATUS PASS"
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if ownedModules.contains m then
      let md := env.header.moduleData[i]!
      for n in md.constNames do
        let some ci := env.find? n | throwError "Missing owned constant: {n}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
            (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned declaration rejected: {n}"
        roots := roots.push n
        counts := counts.insert m (counts.getD m 0 + 1)
  for m in ownedModules do
    let cnt := counts.getD m 0
    if cnt == 0 then throwError "Missing owned module: {m}"
    logInfo m!"MODULE {m} declarations={cnt}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut stack : Array Name := roots
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    unless seen.contains name do
      let some ci := env.find? name | throwError "Unknown constant in owned closure: {name}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe or partial transitive dependency: {name}"
      seen := seen.insert name
      for c in ci.type.getUsedConstants do
        unless seen.contains c do stack := stack.push c
      if let some value := ci.value? (allowOpaque := true) then
        for c in value.getUsedConstants do
          unless seen.contains c do stack := stack.push c
      match ci with
      | .inductInfo v =>
        for c in v.all do unless seen.contains c do stack := stack.push c
        for c in v.ctors do unless seen.contains c do stack := stack.push c
      | .ctorInfo v =>
        unless seen.contains v.induct do stack := stack.push v.induct
      | .recInfo v =>
        for c in v.all do unless seen.contains c do stack := stack.push c
        for rule in v.rules do
          unless seen.contains rule.ctor do stack := stack.push rule.ctor
          for c in rule.rhs.getUsedConstants do
            unless seen.contains c do stack := stack.push c
      | .axiomInfo _ =>
        unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
        axioms := axioms.insert name
      | _ => pure ()
  logInfo m!"CLOSURE_CONSTANTS {seen.size}; ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  logInfo "ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS"

#print axioms Poincare4D.H1.Handle.I4C.i4GeometryWR21_of_leaves
#print axioms Poincare4D.H1.Handle.I4C.i4CollarExcisionTail_holds
#print axioms Poincare4D.H1.Handle.I4C.i4CollarExcisionCompact_holds
#print axioms Poincare4D.H1.Handle.I4C.i4TripleCommensurability_holds
#print axioms Poincare4D.H1.Handle.I4C.i4SubtractionExcision_holds
#print axioms Poincare4D.H1.Handle.I4C.i4CompactSideH0FG_holds
#print axioms Poincare4D.H1.Handle.I4C.i4FiniteGenH2_of_compactH1FG
#print axioms Poincare4D.H1.Handle.I4C.i4GeometryWR21_of_remaining_leaves
#print axioms Poincare4D.H1.Handle.I4C.improveTarget_three_of_remaining_leaves
#print axioms Poincare4D.H1.Handle.I4C.not_seqProg_i4Allowed_of_clopen_obstruction
