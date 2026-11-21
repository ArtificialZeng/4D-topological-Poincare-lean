import Lean
import I4CWitness
import I4CStage2Reduction
import I4CReductionR23
import I4CSoupCan
import I4CH2ToFrontierH1

/-!
# Audit for LEAD-R16-AGY-H1-I4 Continuation 4 (`I4CAudit4`)

Checks:
1. Exact definitional types (`Meta.isDefEq`) of all 14 Continuation 4 headline theorems (T1 arch
   refutations + `I4RealizeRelDisk` decision + R23 reduction + non-vacuity, T2/T3 soup-can retract
   and unconditional degree-2-Hurewicz-free `H₁(frontier Y) ↠ H₂(Y, ∂⁻_n Y)` + loop representation).
2. Frozen R23 definitions and open-leaf status.
3. Full transitive closure across ALL 43 owned `I4C*` modules (Runs 1, 2, 3, and 4):
   no axioms, no `unsafe`/`partial`/`implemented_by`/`_unsafe_rec`, and closure axioms strictly
   ⊆ `{propext, Classical.choice, Quot.sound}`.
-/
namespace Poincare4D.H1.Handle.I4CAudit4
open Lean Elab Command Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
open Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C Poincare4D.H1.Handle.H1F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
open Poincare4D.CircleHomologyWinding.HurewiczCompat

section Specs

def T_not_i4GeneratorBatchConnected_of_archWitness : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
    ArchWitnessPacket R → ¬ I4GeneratorBatchConnected R

def T_not_i4RealizeRelDisk_of_archWitness : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
    ArchWitnessPacket R → ¬ I4RealizeRelDisk R

def T_not_i4SingleKillConnected_of_archWitness : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
    ArchWitnessPacket R → ¬ I4SingleKillConnected R

def T_i4GeometryWR22_of_stage1_stage2_R23 : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
    I4Stage1ArchFree R → I4BandRelPi1Leaf R → I4Stage2ArchFreeR23 R → i4GeometryWR22 R

def T_h1Target_of_i3_i4R23_i5 : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
    i3GeometryW R → I4Stage1ArchFree R → I4BandRelPi1Leaf R →
    I4Stage2ArchFreeR23 R → i5GeometryW R → stagesMeetFrontier R → H1Target R

def T_not_i4ArchFree_archTail : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (n : ℕ)
    {X_init : Set (W U)}, IsClosed X_init → (Φ : ProductChartInTail U X_init) →
    ¬ I4ArchFree (minusSide n) (archTail n Φ)

def T_exists_anchored_r23_realization : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (_h : M ≃ₕ Sphere4) (p : M),
    ∃ c : ChartedSpace Euclidean4 ({p}ᶜ : Set M),
      let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      ∃ hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M),
        let : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) := hc
        ∃ U : Opens ({p}ᶜ : Set M), ∃ R : OriginalRealization U,
          InitialExhaustionMeetsSides R ∧ stagesMeetFrontier R ∧
            (i3GeometryW R → I4Stage1ArchFree R → I4BandRelPi1Leaf R →
              I4Stage2ArchFreeR23 R → i5GeometryW R → H1Target R)

def T_h2_side_to_minusBoundary_eq_zero : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U) (n : ℕ)
    {Y : Set (W U)}, NeatFrontier U Y → IsCompact (compactCompl Y) →
    integralRelativeHomologyMap 2 (ContinuousMap.id Y)
      (show tailMinusSide n Y ⊆ minusBoundary n Y from fun y hy => Or.inr ⟨y.property, hy⟩) = 0

def T_h0_injective_of_ccMap_injective : Prop :=
  ∀ (k : ℕ) {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [LocallyPathConnectedSpace A] [LocallyPathConnectedSpace B]
    [Finite (ConnectedComponents A)],
    Nat.card (ConnectedComponents A) ≤ k →
    ∀ (f : C(A, B)), Injective (ccMap f) → Injective (integralSingularHomologyMap 0 f)

def T_h1_side_tail_subsingleton : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (n : ℕ) {Y : Set (W U)}
    [PathConnectedSpace Y], InvUpTo 3 n Y →
    Subsingleton (integralRelativeHomology 1 (tailMinusSide n Y))

def T_h2_minusBoundary_equiv_h1_frontier_rel_side : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U) (n : ℕ)
    {Y : Set (W U)}, NeatFrontier U Y → IsCompact (compactCompl Y) →
    [PathConnectedSpace Y] → InvUpTo 3 n Y →
    Nonempty (integralRelativeHomology 2 (minusBoundary n Y) ≃ₗ[ℤ]
      integralRelativeHomology 1 (frontierSideSub (minusSide n) Y))

def T_h1_frontier_surj_h2_of_archFree : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U) (n : ℕ)
    {Y : Set (W U)}, NeatFrontier U Y → IsCompact (compactCompl Y) →
    [PathConnectedSpace Y] → InvUpTo 3 n Y → I4ArchFree (minusSide n) Y →
    ∃ Φ : integralSingularHomology 1 (frontier Y) →ₗ[ℤ] integralRelativeHomology 2 (minusBoundary n Y),
      Surjective Φ

def T_exists_loop_rep_h2_of_connected_frontier : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U) (n : ℕ)
    {Y : Set (W U)}, NeatFrontier U Y → IsCompact (compactCompl Y) →
    [PathConnectedSpace Y] → InvUpTo 3 n Y → I4ArchFree (minusSide n) Y →
    Subsingleton (ConnectedComponents (frontier Y)) → (x₀ : frontier Y) →
    ∃ Φ : integralSingularHomology 1 (frontier Y) →ₗ[ℤ] integralRelativeHomology 2 (minusBoundary n Y),
      ∀ α : integralRelativeHomology 2 (minusBoundary n Y),
        ∃ γ : Path x₀ x₀, Φ (integralLoopHomologyClass γ) = α

def T_simplyConnectedSpace_sphere_disk3 : Prop :=
  SimplyConnectedSpace (sphere (0 : Disk 3) 1)

end Specs

run_cmd do
  let I : Name := `Poincare4D.H1.Handle.I4C
  let S : Name := `Poincare4D.H1.Handle.I4CAudit4
  let pairs : Array (Name × Name) := #[
    (I ++ `not_i4GeneratorBatchConnected_of_archWitness, S ++ `T_not_i4GeneratorBatchConnected_of_archWitness),
    (I ++ `not_i4RealizeRelDisk_of_archWitness, S ++ `T_not_i4RealizeRelDisk_of_archWitness),
    (I ++ `not_i4SingleKillConnected_of_archWitness, S ++ `T_not_i4SingleKillConnected_of_archWitness),
    (I ++ `i4GeometryWR22_of_stage1_stage2_R23, S ++ `T_i4GeometryWR22_of_stage1_stage2_R23),
    (I ++ `h1Target_of_i3_i4R23_i5, S ++ `T_h1Target_of_i3_i4R23_i5),
    (I ++ `not_i4ArchFree_archTail, S ++ `T_not_i4ArchFree_archTail),
    (I ++ `exists_anchored_r23_realization, S ++ `T_exists_anchored_r23_realization),
    (I ++ `h2_side_to_minusBoundary_eq_zero, S ++ `T_h2_side_to_minusBoundary_eq_zero),
    (I ++ `h0_injective_of_ccMap_injective, S ++ `T_h0_injective_of_ccMap_injective),
    (I ++ `h1_side_tail_subsingleton, S ++ `T_h1_side_tail_subsingleton),
    (I ++ `h2_minusBoundary_equiv_h1_frontier_rel_side, S ++ `T_h2_minusBoundary_equiv_h1_frontier_rel_side),
    (I ++ `h1_frontier_surj_h2_of_archFree, S ++ `T_h1_frontier_surj_h2_of_archFree),
    (I ++ `exists_loop_rep_h2_of_connected_frontier, S ++ `T_exists_loop_rep_h2_of_connected_frontier),
    (I ++ `simplyConnectedSpace_sphere_disk3, S ++ `T_simplyConnectedSpace_sphere_disk3)]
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
    `I4CTunnelBand, `I4CTunnelStage1, `I4CStage2Reduction,
    `I4CArchCore, `I4CArchGeneral, `I4CArchPoly, `I4CArchDisk, `I4CArchObstruction,
    `I4CStatementsR23, `I4CReductionR23, `I4CSoupCan, `I4CH0Injective, `I4CH2ToFrontierH1]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`I4ArchFree, `H2GenBound, `BandRelPi1From, `I4Stage1ArchFree,
      `I4SingleMovePreservesInv3, `I4BandRelPi1Leaf, `I4Stage2ArchFreeR23,
      `I4NullLoopInteriorCollar, `ArchWitnessPacket, `i4GeometryWR22] do
    match env.find? (I ++ n) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen/spec statement is not a definition: {n}"
  for n in #[`i4GeometryWR22_holds, `i4Stage1ArchFree_holds, `i4BandRelPi1Leaf_holds,
      `i4Stage2ArchFreeR23_holds, `i4NullLoopInteriorCollar_holds] do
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
            (Lean.Compiler.getImplementedBy? env n).isSome ||
            n.toString.endsWith "_unsafe_rec" then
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

#print axioms Poincare4D.H1.Handle.I4C.not_i4GeneratorBatchConnected_of_archWitness
#print axioms Poincare4D.H1.Handle.I4C.not_i4RealizeRelDisk_of_archWitness
#print axioms Poincare4D.H1.Handle.I4C.not_i4SingleKillConnected_of_archWitness
#print axioms Poincare4D.H1.Handle.I4C.i4GeometryWR22_of_stage1_stage2_R23
#print axioms Poincare4D.H1.Handle.I4C.h1Target_of_i3_i4R23_i5
#print axioms Poincare4D.H1.Handle.I4C.not_i4ArchFree_archTail
#print axioms Poincare4D.H1.Handle.I4C.exists_anchored_r23_realization
#print axioms Poincare4D.H1.Handle.I4C.h2_side_to_minusBoundary_eq_zero
#print axioms Poincare4D.H1.Handle.I4C.h0_injective_of_ccMap_injective
#print axioms Poincare4D.H1.Handle.I4C.h1_side_tail_subsingleton
#print axioms Poincare4D.H1.Handle.I4C.h2_minusBoundary_equiv_h1_frontier_rel_side
#print axioms Poincare4D.H1.Handle.I4C.h1_frontier_surj_h2_of_archFree
#print axioms Poincare4D.H1.Handle.I4C.exists_loop_rep_h2_of_connected_frontier
#print axioms Poincare4D.H1.Handle.I4C.simplyConnectedSpace_sphere_disk3
end Poincare4D.H1.Handle.I4CAudit4
