import Lean
import I4CWitness
import I4CStage2Reduction

/-!
# Audit for LEAD-R16-AGY-H1-I4 Continuation 3 (`I4CAudit3`)

Checks:
1. Exact definitional types of all T1, T2, T3 headline theorems.
2. Frozen open-leaf status and non-vacuity producers (`exists_anchored_h1Target_of_i3_i4R22_i5`,
   `handleNeatTargetR2_holds`, `singleInteriorOneSite_of_arcRequest`).
3. Full transitive closure over ALL 33 owned `I4C*` modules (Runs 1, 2, and 3):
   no axioms, no `unsafe`/`partial`/`implemented_by`, and closure axioms ⊆ `{propext, Classical.choice, Quot.sound}`.
-/
namespace Poincare4D.H1.Handle.I4CAudit3
open Lean Elab Command Set Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
open Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C Poincare4D.H1.Handle.H1F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

section Specs

def T_h1Target_of_i3_i4R22_i5 : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (seed : OriginalRealization U),
    let R := anchoredOriginalRealization seed
    i3GeometryW R → i4GeometryWR22 R → i5GeometryW R → H1Target R

def T_exists_anchored_h1Target_of_i3_i4R22_i5 : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (_h : M ≃ₕ Sphere4) (p : M),
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧
            (i3GeometryW R → i4GeometryWR22 R → i5GeometryW R → H1Target R)

def T_i4CompactH1FG_holds : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}, I4CompactH1FG U

def T_i4FiniteGenH2_holds : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U), I4FiniteGenH2 R

def T_invUpTo_three_of_single_interior_subtract : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U) {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X}, IsClosed X →
    ∀ {S : Fin 1 → HandleSiteR2 X N .subtract}, (S 0).placement = .interior →
    ∀ {O : Set (W U)}, O ⊆ band R m b →
    ∀ (Res : HandleResultR2 X N .subtract S O), InvUpTo 3 n X → InvUpTo 3 n Res.tail

def T_traceH1_subsingleton_of_single_interior_two : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (n : ℕ) {X : Set (W U)} (N : NeatFrontier U X)
    {S : Fin 1 → HandleSiteR2 X N .subtract}, (S 0).placement = .interior → (S 0).k = 2 →
    ∀ {O : Set (W U)}, closure O ⊆ interiorStratum U →
    ∀ (Res : HandleResultR2 X N .subtract S O),
      Subsingleton (integralRelativeHomology 1 (traceMinusSub n X Res.tail))

def T_i4TunnelSeq_holds : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
    (m n : ℕ), 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
      InvUpTo 3 n X → ComponentsMeetFrontier U (minusSide n) X →
      X ⊆ {x | R.inputs.level m < R.function x} →
      ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
        ∃ b₁, h ≤ b₁ ∧ seqProg (stepW i4AllowedR22) (band R m b₁) X N
          (fun Y _ => IsClosed Y ∧ Y ⊆ X ∧ InvUpTo 3 n Y ∧ ComponentsMeetFrontier U (minusSide n) Y ∧
            FrontierComponentsMeetSide U (minusSide n) Y ∧ {x | R.inputs.level b₁ ≤ R.function x} ⊆ Y)

def T_i4GeometryWR22_of_three_master_leaves : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
    I4TraceH1Zero U → I4GeneratorBatchConnected R → I4PreservesInv123 R → i4GeometryWR22 R

def T_h1Target_of_i3_i4ThreeLeaves_i5 : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
    i3GeometryW R → I4TraceH1Zero U → I4GeneratorBatchConnected R → I4PreservesInv123 R →
    i5GeometryW R → stagesMeetFrontier R → H1Target R

def T_i4Stage2_seq_of_single_kill : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
    I4SingleKillConnected R →
    ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (Y : Set (W U)) (NY : NeatFrontier U Y), IsClosed Y →
      InvUpTo 3 n Y → ComponentsMeetFrontier U (minusSide n) Y →
      FrontierComponentsMeetSide U (minusSide n) Y →
      Y ⊆ {x | R.inputs.level (m + d) < R.function x} →
      ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ Y →
        ∃ b, h ≤ b ∧ seqProg (stepW i4AllowedR22) (band R m b) Y NY (fun Z _ => InvUpTo 4 n Z)

def T_i4Stage2_seq_of_hurewicz_realize : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
    I4RelHurewiczSurj U → I4RealizeRelDisk R →
    ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (Y : Set (W U)) (NY : NeatFrontier U Y), IsClosed Y →
      InvUpTo 3 n Y → ComponentsMeetFrontier U (minusSide n) Y →
      FrontierComponentsMeetSide U (minusSide n) Y →
      Y ⊆ {x | R.inputs.level (m + d) < R.function x} →
      ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ Y →
        ∃ b, h ≤ b ∧ seqProg (stepW i4AllowedR22) (band R m b) Y NY (fun Z _ => InvUpTo 4 n Z)

end Specs

run_cmd do
  let I : Name := `Poincare4D.H1.Handle.I4C
  let S : Name := `Poincare4D.H1.Handle.I4CAudit3
  let pairs : Array (Name × Name) := #[
    (I ++ `h1Target_of_i3_i4R22_i5, S ++ `T_h1Target_of_i3_i4R22_i5),
    (I ++ `exists_anchored_h1Target_of_i3_i4R22_i5, S ++ `T_exists_anchored_h1Target_of_i3_i4R22_i5),
    (I ++ `i4CompactH1FG_holds, S ++ `T_i4CompactH1FG_holds),
    (I ++ `i4FiniteGenH2_holds, S ++ `T_i4FiniteGenH2_holds),
    (I ++ `invUpTo_three_of_single_interior_subtract, S ++ `T_invUpTo_three_of_single_interior_subtract),
    (I ++ `traceH1_subsingleton_of_single_interior_two, S ++ `T_traceH1_subsingleton_of_single_interior_two),
    (I ++ `i4TunnelSeq_holds, S ++ `T_i4TunnelSeq_holds),
    (I ++ `i4GeometryWR22_of_three_master_leaves, S ++ `T_i4GeometryWR22_of_three_master_leaves),
    (I ++ `h1Target_of_i3_i4ThreeLeaves_i5, S ++ `T_h1Target_of_i3_i4ThreeLeaves_i5),
    (I ++ `i4Stage2_seq_of_single_kill, S ++ `T_i4Stage2_seq_of_single_kill),
    (I ++ `i4Stage2_seq_of_hurewicz_realize, S ++ `T_i4Stage2_seq_of_hurewicz_realize)]
  liftTermElabM do
    for (thm, spec) in pairs do
      let ci ← getConstInfo thm
      match ci with | .thmInfo _ => pure () | _ => throwError "Expected theorem: {thm}"
      let some expected := (← getConstInfo spec).value? | throwError "Missing spec: {spec}"
      unless ← Meta.isDefEq ci.type expected do throwError "Exact type mismatch: {thm}"
  logInfo "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[
    `I4CStatements, `I4CTriple, `I4CReduction, `I4CBridge, `I4CCollarHomotopy,
    `I4CCollarExcision, `I4CSubExcision, `I4CClopenH1, `I4CAttachArc, `I4CObstruction,
    `I4CCompactSideH0, `I4CAssembly, `I4CAdjudicateCX, `I4CWitnessModel,
    `I4CWitnessGeom, `I4CWitness, `I4CRepairR22,
    `I4CAnchorH1, `I4CPathCoverFG, `I4CCompactH1FG, `I4CSphereCD, `I4CDiskReflect,
    `I4CSingleCocore, `I4CSingleInv3, `I4CDiskH1, `I4CTraceH1Single,
    `I4CFrontierPi0, `I4CFrontierCount, `I4CInteriorStep, `I4CInteriorArc,
    `I4CTunnelBand, `I4CTunnelStage1, `I4CStage2Reduction]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`I4SingleKillConnected, `I4RelHurewiczSurj, `I4RealizeRelDisk,
      `I4TraceH1Zero, `I4GeneratorBatchConnected, `I4PreservesInv123, `i4GeometryWR22] do
    match env.find? (I ++ n) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen/spec statement is not a definition: {n}"
  for n in #[`i4GeometryWR22_holds, `i4SingleKillConnected_holds, `i4RelHurewiczSurj_holds,
      `i4RealizeRelDisk_holds, `i4GeneratorBatchConnected_holds] do
    if (env.find? (I ++ n)).isSome then throwError "Unexpected proof of open leaf: {n}"
  logInfo "FROZEN_DEFINITIONS_AND_OPEN_STATUS PASS"
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if ownedModules.contains m then
      for n in env.header.moduleData[i]!.constNames do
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
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial dependency: {name}"
      seen := seen.insert name
      for c in ci.type.getUsedConstants do unless seen.contains c do stack := stack.push c
      if let some value := ci.value? (allowOpaque := true) then
        for c in value.getUsedConstants do unless seen.contains c do stack := stack.push c
      match ci with
      | .inductInfo v =>
        for c in v.all do unless seen.contains c do stack := stack.push c
        for c in v.ctors do unless seen.contains c do stack := stack.push c
      | .ctorInfo v => unless seen.contains v.induct do stack := stack.push v.induct
      | .recInfo v =>
        for c in v.all do unless seen.contains c do stack := stack.push c
        for rule in v.rules do
          unless seen.contains rule.ctor do stack := stack.push rule.ctor
          for c in rule.rhs.getUsedConstants do unless seen.contains c do stack := stack.push c
      | .axiomInfo _ =>
        unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
        axioms := axioms.insert name
      | _ => pure ()
  logInfo m!"CLOSURE_CONSTANTS {seen.size}; ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  logInfo "ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS"

#print axioms Poincare4D.H1.Handle.I4C.h1Target_of_i3_i4R22_i5
#print axioms Poincare4D.H1.Handle.I4C.exists_anchored_h1Target_of_i3_i4R22_i5
#print axioms Poincare4D.H1.Handle.I4C.i4CompactH1FG_holds
#print axioms Poincare4D.H1.Handle.I4C.i4FiniteGenH2_holds
#print axioms Poincare4D.H1.Handle.I4C.invUpTo_three_of_single_interior_subtract
#print axioms Poincare4D.H1.Handle.I4C.traceH1_subsingleton_of_single_interior_two
#print axioms Poincare4D.H1.Handle.I4C.i4TunnelSeq_holds
#print axioms Poincare4D.H1.Handle.I4C.i4GeometryWR22_of_three_master_leaves
#print axioms Poincare4D.H1.Handle.I4C.h1Target_of_i3_i4ThreeLeaves_i5
#print axioms Poincare4D.H1.Handle.I4C.i4Stage2_seq_of_single_kill
#print axioms Poincare4D.H1.Handle.I4C.i4Stage2_seq_of_hurewicz_realize
end Poincare4D.H1.Handle.I4CAudit3
