import Lean
import I4CWitness
import I4CStage2Reduction
import I4CReductionR23
import I4CSoupCan
import I4CH2ToFrontierH1
import I4CIntOneH2
import I4CBandHelpers

/-!
# Audit for LEAD-R16-AGY-H1-I4 Continuation 5 (`I4CAudit5`)

Checks:
1. Exact definitional types (`Meta.isDefEq`) of all 12 Continuation 5 headline theorems:
   T1 (`i4SingleMovePreservesInv3_holds`, `invUpTo_three_of_single_half_one_subtract`) and
   all built Stage 1.5 building blocks (`frontierSide_locallyPathConnected`,
   `frontierSide_finite_components`, `single_half_one_h2_iso`, `h2GenBound_of_single_half_one`,
   `h2GenBound_of_single_interior_one`, `singleHalfOneSite_of_arcRequest`,
   `frontierSide_card_lt_of_single_half_one_connect`, `frontierComponentsMeetSide_of_single_half_one`,
   `band_side_joined_of_single_half_one`, `bandRelPi1From_of_single_interior`).
2. Frozen R23 definitions and open-leaf status (`I4Stage1ArchFree` remains open as the single
   Stage 1.5 residue; `I4BandRelPi1Leaf`, `I4Stage2ArchFreeR23`, `I4NullLoopInteriorCollar`,
   `i4GeometryWR22` remain open).
3. Full transitive closure across ALL 55 owned `I4C*` modules (Runs 1–5):
   no axioms, no `unsafe`/`partial`/`implemented_by`/`_unsafe_rec`, and closure axioms strictly
   ⊆ `{propext, Classical.choice, Quot.sound}`.
-/
namespace Poincare4D.H1.Handle.I4CAudit5
set_option linter.unusedVariables false
open Lean Elab Command Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
open Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C Poincare4D.H1.Handle.H1F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

section Specs

def T_i4SingleMovePreservesInv3_holds : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
    I4SingleMovePreservesInv3 R

def T_invUpTo_three_of_single_half_one_subtract : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
    {m n b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}, IsClosed X →
    ∀ {S : Fin 1 → HandleSiteR2 X N .subtract} {s₀ : Side},
      (S 0).placement = .half s₀ → (S 0).k = 1 →
      ∀ {O : Set (W U)}, O ⊆ band R m b →
      ∀ (Res : HandleResultR2 X N .subtract S O), InvUpTo 3 n X → InvUpTo 3 n Res.tail

def T_frontierSide_locallyPathConnected : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)},
    NeatFrontier U X → ∀ s : Side, LocallyPathConnectedSpace (frontierSide s X)

def T_frontierSide_finite_components : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)},
    NeatFrontier U X → ∀ s : Side, IsCompact (frontier X) →
      Finite (ConnectedComponents (frontierSide s X))

def T_single_half_one_h2_iso : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (n : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) {S : Fin 1 → HandleSiteR2 X N .subtract},
    (S 0).placement = .half (minusSide n) → (S 0).k = 1 →
    ∀ {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O),
      IsCompact (frontier Res.tail) →
      Nonempty (integralRelativeHomology 2 (minusBoundary n X) ≃ₗ[ℤ]
        integralRelativeHomology 2 (minusBoundary n Res.tail))

def T_h2GenBound_of_single_half_one : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (n r : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) {S : Fin 1 → HandleSiteR2 X N .subtract},
    (S 0).placement = .half (minusSide n) → (S 0).k = 1 →
    ∀ {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O),
      IsCompact (frontier Res.tail) → H2GenBound n r X → H2GenBound n r Res.tail

def T_h2GenBound_of_single_interior_one : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (n r : ℕ) {X : Set (W U)}
    (N : NeatFrontier U X) {S : Fin 1 → HandleSiteR2 X N .subtract},
    (S 0).placement = .interior → (S 0).k = 1 →
    ∀ {O : Set (W U)}, closure O ⊆ interiorStratum U →
    ∀ (Res : HandleResultR2 X N .subtract S O),
      IsCompact (frontier Res.tail) → H2GenBound n r X → H2GenBound n (r + 2) Res.tail

def T_singleHalfOneSite_of_arcRequest : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {X : Set (W U)}
    (N : NeatFrontier U X) {s : Side} (A : H1I2.ArcRequest {x | N.ρ x ≤ N.c}),
    A.placement = .half s →
    ∃ S : HandleSiteR2 X N .subtract, S.k = 1 ∧ S.placement = .half s ∧ S.disk ⊆ A.support ∧
      ∃ (haF : A.source ∈ frontierSide s X) (hbF : A.target ∈ frontierSide s X),
        Joined (⟨A.source, Or.inl haF⟩ : (frontierSide s X ∪ S.disk : Set (W U))) ⟨A.target, Or.inl hbF⟩

def T_frontierSide_card_lt_of_single_half_one_connect : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {X : Set (W U)}
    (N : NeatFrontier U X), IsCompact (frontier X) →
    ∀ {S : Fin 1 → HandleSiteR2 X N .subtract}, (S 0).placement = .half s → (S 0).k = 1 →
    ∀ {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O), IsCompact (frontier Res.tail) →
    ∀ {a b : frontierSide s X}, ConnectedComponents.mk a ≠ ConnectedComponents.mk b →
      Joined (⟨a.val, Or.inl a.property⟩ : (frontierSide s X ∪ (S 0).disk : Set (W U))) ⟨b.val, Or.inl b.property⟩ →
      Nat.card (ConnectedComponents (frontierSide s Res.tail)) < Nat.card (ConnectedComponents (frontierSide s X))

def T_frontierComponentsMeetSide_of_single_half_one : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {X : Set (W U)}
    (N : NeatFrontier U X) {S : Fin 1 → HandleSiteR2 X N .subtract},
    (S 0).placement = .half s → (S 0).k = 1 →
    ∀ {O : Set (W U)} (Res : HandleResultR2 X N .subtract S O),
      FrontierComponentsMeetSide U s X → FrontierComponentsMeetSide U s Res.tail

def T_band_side_joined_of_single_half_one : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {X B : Set (W U)}
    (N : NeatFrontier U X), IsOpen B → frontier X ⊆ B →
    (∀ a b : frontierSide s X, JoinedIn (X ∩ sideSet U s ∩ B) a.val b.val) →
    ∀ {S : Fin 1 → HandleSiteR2 X N .subtract}, (S 0).placement = .half s → (S 0).k = 1 →
    ∀ {O : Set (W U)}, closure O ⊆ B →
    ∀ (Res : HandleResultR2 X N .subtract S O),
      frontier Res.tail ⊆ B ∧
        ∀ a b : frontierSide s Res.tail, JoinedIn (Res.tail ∩ sideSet U s ∩ B) a.val b.val

def T_bandRelPi1From_of_single_interior : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {X B₁ B₂ : Set (W U)}
    (N : NeatFrontier U X), IsOpen B₂ → frontier X ⊆ B₁ → BandRelPi1From s B₁ B₂ X →
    ∀ {S : Fin 1 → HandleSiteR2 X N .subtract}, (S 0).placement = .interior →
    ∀ {O : Set (W U)}, closure O ⊆ B₁ → O ⊆ interiorStratum U →
    ∀ (Res : HandleResultR2 X N .subtract S O), BandRelPi1From s B₁ B₂ Res.tail

end Specs

run_cmd do
  let I : Name := `Poincare4D.H1.Handle.I4C
  let S : Name := `Poincare4D.H1.Handle.I4CAudit5
  let pairs : Array (Name × Name) := #[
    (I ++ `i4SingleMovePreservesInv3_holds, S ++ `T_i4SingleMovePreservesInv3_holds),
    (I ++ `invUpTo_three_of_single_half_one_subtract, S ++ `T_invUpTo_three_of_single_half_one_subtract),
    (I ++ `frontierSide_locallyPathConnected, S ++ `T_frontierSide_locallyPathConnected),
    (I ++ `frontierSide_finite_components, S ++ `T_frontierSide_finite_components),
    (I ++ `single_half_one_h2_iso, S ++ `T_single_half_one_h2_iso),
    (I ++ `h2GenBound_of_single_half_one, S ++ `T_h2GenBound_of_single_half_one),
    (I ++ `h2GenBound_of_single_interior_one, S ++ `T_h2GenBound_of_single_interior_one),
    (I ++ `singleHalfOneSite_of_arcRequest, S ++ `T_singleHalfOneSite_of_arcRequest),
    (I ++ `frontierSide_card_lt_of_single_half_one_connect, S ++ `T_frontierSide_card_lt_of_single_half_one_connect),
    (I ++ `frontierComponentsMeetSide_of_single_half_one, S ++ `T_frontierComponentsMeetSide_of_single_half_one),
    (I ++ `band_side_joined_of_single_half_one, S ++ `T_band_side_joined_of_single_half_one),
    (I ++ `bandRelPi1From_of_single_interior, S ++ `T_bandRelPi1From_of_single_interior)]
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
    `I4CStatementsR23, `I4CReductionR23, `I4CSoupCan, `I4CH0Injective, `I4CH2ToFrontierH1,
    `I4CPunctBall1, `I4CDiskLift, `I4CSingleHalfInv3, `I4CHalfH2Iso, `I4CDisk1H1, `I4CIntOneH2,
    `I4CHalfCollar, `I4CHalfArc, `I4CHalfPi0, `I4CHalfMeetSide, `I4CBandSideJoin, `I4CBandHelpers]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`I4ArchFree, `H2GenBound, `BandRelPi1From, `I4Stage1ArchFree,
      `I4SingleMovePreservesInv3, `I4BandRelPi1Leaf, `I4Stage2ArchFreeR23,
      `I4NullLoopInteriorCollar, `i4GeometryWR22] do
    match env.find? (I ++ n) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen/spec statement is not a definition: {n}"
  for n in #[`i4Stage1ArchFree_holds, `i4GeometryWR22_holds, `i4BandRelPi1Leaf_holds,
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

#print axioms Poincare4D.H1.Handle.I4C.i4SingleMovePreservesInv3_holds
#print axioms Poincare4D.H1.Handle.I4C.invUpTo_three_of_single_half_one_subtract
#print axioms Poincare4D.H1.Handle.I4C.single_half_one_h2_iso
#print axioms Poincare4D.H1.Handle.I4C.h2GenBound_of_single_half_one
#print axioms Poincare4D.H1.Handle.I4C.h2GenBound_of_single_interior_one
#print axioms Poincare4D.H1.Handle.I4C.singleHalfOneSite_of_arcRequest
#print axioms Poincare4D.H1.Handle.I4C.frontierSide_card_lt_of_single_half_one_connect
#print axioms Poincare4D.H1.Handle.I4C.frontierComponentsMeetSide_of_single_half_one
#print axioms Poincare4D.H1.Handle.I4C.band_side_joined_of_single_half_one
#print axioms Poincare4D.H1.Handle.I4C.bandRelPi1From_of_single_interior
end Poincare4D.H1.Handle.I4CAudit5
