import H2PFaceMapsR2
import H2PChamberPi1R2
import Lean

noncomputable section
set_option autoImplicit false

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2N

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport H2K B2S B1X DifferentialGeometry.Topology

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

#print axioms Poincare4D.H2N.faceMaps_on_jointR2
#print axioms Poincare4D.H2N.b1_on_jointR2_of
#print axioms Poincare4D.H2N.yplus_pi1Data_iff_chamber
#print axioms Poincare4D.H2N.qplus_pi1Data_iff_chamber
#print axioms Poincare4D.H2N.ySlabMarksR2_pi1Data
#print axioms Poincare4D.H2N.qSlabMarksR2_pi1Data
#print axioms Poincare4D.H2N.slabTriadR2_pi1Data
#print axioms Poincare4D.H2N.pi1Data_disjointTriadUnion

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (t : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm t none
      unless ← Meta.isDefEq (← getConstInfo n).type expected do
        throwError "Exact type mismatch for {n}"
    -- Verify T1, (b), and (c) target statements elaborate cleanly without modification:
    let _ ← Term.elabTerm (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
        ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I)) none
    let _ ← Term.elabTerm (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ),
        Pi1Data ((jointLayoutR2 O B X).Yplus i))) none
    let _ ← Term.elabTerm (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ),
        Pi1Data ((jointLayoutR2 O B X).Qplus i))) none
    -- Verify exact frozen types of (a), (d), and chamber reductions:
    check `Poincare4D.H2N.faceMaps_on_jointR2 (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ),
        Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i))))
    check `Poincare4D.H2N.b1_on_jointR2_of (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
        (hf : ∀ i, Nonempty (SlabFaceMapsR2 (jointPushR2 O B X i)))
        (hy : ∀ i, Pi1Data ((jointLayoutR2 O B X).Yplus i))
        (hq : ∀ i, Pi1Data ((jointLayoutR2 O B X).Qplus i)),
        ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I))
    check `Poincare4D.H2N.yplus_pi1Data_iff_chamber (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ),
        Pi1Data ((jointLayoutR2 O B X).Yplus i) ↔ Pi1Data (yChamber O i)))
    check `Poincare4D.H2N.qplus_pi1Data_iff_chamber (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
        (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ),
        Pi1Data ((jointLayoutR2 O B X).Qplus i) ↔ Pi1Data (qChamber O i)))
  let env := (← getEnv).setExporting false
  let origin (n m : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? n | throwError "Missing constant {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Unexpected origin for {n}"
  origin `Poincare4D.H2F.B1TargetR2 `H2FStatementsR2
  origin `Poincare4D.H2F.SlabFaceMapsR2 `H2FCollarsR2
  origin `Poincare4D.H2F.SlabPushR2 `H2FCollarsR2
  origin `Poincare4D.B2S.Pi1Data `B2SData
  origin `Poincare4D.H2N.jointLayoutR2 `H2NA2R2
  origin `Poincare4D.H2N.jointPushR2 `H2NA2R2
  origin `Poincare4D.H2N.a2_on_jointR2 `H2NA2R2
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let modules := #[`H2PFaceMapsR2, `H2PChamberPi1R2]
  let mut owned : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Missing owned declarations for {m}"
    owned := owned ++ names
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome ||
        n.toString.endsWith "_unsafe_rec" then
      throwError "Forbidden owned declaration {n}"
  let mut todo := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Unknown dependency {n}"
    if ci.isUnsafe then
      throwError "Unsafe transitive dependency {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard axiom {n}"
      axioms := axioms.push n
    let body := match ci with
      | .defnInfo v => v.value.getUsedConstants
      | .thmInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    for c in ci.type.getUsedConstants ++ body do
      unless seen.contains c do todo := todo.push c
  logInfo m!"H2P AUDIT PASS: {owned.size} owned declarations across {modules.size} modules, {seen.size} resolved constants, axioms {axioms}"

end Poincare4D.H2N
