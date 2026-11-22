import A3RActualLocal
import A3RResidual
import Lean

set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open NativeComparisonTransport DifferentialGeometry.Topology
open B2S A2X
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command Meta in
elab "a3r_check_type " decl:ident " : " expected:term : command => do
  liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo decl
    let actual := (← getConstInfo name).type
    let t ← Term.elabType expected
    Term.synthesizeSyntheticMVarsNoPostponing
    let t ← instantiateMVars t
    if t.hasMVar then
      throwError "Unresolved metavariables in expected type of {name}"
    unless ← isDefEq actual t do
      throwError "Wrong type for {name}: {actual}, expected {t}"

a3r_check_type chamfer_local :
  ∀ {ε : ℝ}, 0 < ε →
    ContDiff ℝ ∞ (chamfer ε) ∧
    (∀ p, fderiv ℝ (chamfer ε) p (1,1) = 1) ∧
    chamfer ε (0,0) < 0 ∧
    (∀ p, 0 ≤ chamfer ε p → 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
    (∀ p, (2 * ε ≤ p.1 ∨ 2 * ε ≤ p.2) → (0 ≤ chamfer ε p ↔ 0 ≤ p.1 ∧ 0 ≤ p.2)) ∧
    (∀ p, ε ≤ |p.1 - p.2| → chamfer ε p = min p.1 p.2)

a3r_check_type round_raw_shell_with_atlas :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) {n m : ℕ}, n < m →
    ∀ (G : Set (W U)), IsOpen G → rawRidge O n m ⊆ G →
    ∃ ε > (0 : ℝ),
      Nonempty (UnroundedShell (rawChamferCarrier O n m ε) (∅ : Set (W U))) ∧
      rawChamferCarrier O n m ε ⊆ O.ends.raw.tail n \ interior (O.ends.raw.tail m) ∧
      (O.ends.raw.tail n \ interior (O.ends.raw.tail m)) \ G ⊆ rawChamferCarrier O n m ε ∧
      Disjoint (rawRidge O n m) (rawChamferCarrier O n m ε) ∧
      ContMDiff nativeModel 𝓘(ℝ) ∞ (rawChamfer O n m ε) ∧
      (∀ x, rawChamfer O n m ε x = 0 →
        ¬ Morse.IsCriticalPointAt nativeModel (rawChamfer O n m ε) x)

a3r_check_type actualQplus_no_roundedInput :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    {O : AnchoredOutput seed} {w : Windows O} (h : E1SelectionR2 w),
    IsEmpty (RoundedInput ((a2Layout h).Qplus 0))

a3r_check_type actualA2_no_A3_frontier :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    {O : AnchoredOutput seed} {w : Windows O} (h : E1SelectionR2 w),
    ¬ frontier ((a2Layout h).Qplus 0).carrier ⊆ ((a2Layout h).Qplus 0).boundary

a3r_check_type actualQplus_no_banded_prescription :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    {O : AnchoredOutput seed} {w : Windows O} (h : E1SelectionR2 w),
    IsEmpty (Σ D : BoundaryData ((a2Layout h).Qplus 0), AdmissibleInputR3 D)

a3r_check_type a3Target_of_protected_bands :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    {O : AnchoredOutput seed} {w : Windows O} (L : Layout w)
    (Y : ∀ i, RoundedInput (L.Yplus i)) (Q : ∀ i, RoundedInput (L.Qplus i))
    {GY : ∀ i, A3ProductGerm (L.Yplus i)} {GQ : ∀ i, A3ProductGerm (L.Qplus i)},
    (∀ i, A3ProtectedBands (GY i)) → (∀ i, A3ProtectedBands (GQ i)) → A3Target L Y Q

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`A3RChamfer,`A3RChartChamfer,`A3RPatch,`A3RCutDepth,`A3RPhysicalDepth,
    `A3RRawShell,`A3RNativeTrim,`A3RTrimAtlas,`A3RActualLocal,`A3RMarkObstruction,
    `A3RA2Seam,`A3RA2Frontier,`A3RProtectedBands,`A3RResidual]
  let origin (name moduleName : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? name | throwError "Missing {name}"
    unless env.header.moduleNames[idx.toNat]! == moduleName do
      throwError "Wrong origin for {name}, expected {moduleName}"
  origin `Poincare4D.H2F.A3Target `H2FStatements
  origin `Poincare4D.H2F.RoundedInput `H2FData
  origin `Poincare4D.H2F.A2TargetR2 `H2FStatementsR2
  origin `Poincare4D.A2X.actualA2_holds `A2XActual
  origin `Poincare4D.B2S.AdmissibleInputR3.low_fiber `B2CStatementsR3
  origin `Poincare4D.B2S.AdmissibleInputR3.high_fiber `B2CStatementsR3
  origin `Poincare4D.B2S.AdmissibleInputR3.side_fiber `B2CStatementsR3
  origin `Poincare4D.H2F.chamfer_at_actual_ridge `A3RActualLocal
  origin `Poincare4D.H2F.round_raw_shell_with_atlas `A3RTrimAtlas
  origin `Poincare4D.H2F.actualQplus_no_roundedInput `A3RA2Seam
  origin `Poincare4D.H2F.actualA2_no_A3_frontier `A3RA2Frontier
  origin `Poincare4D.H2F.roundedInput_of_protected_bands `A3RProtectedBands
  origin `Poincare4D.H2F.a3Target_of_protected_bands `A3RResidual
  let mut owned : Array Name := #[]
  for m in modules do
    let some j := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[j]!.constNames
    if ns.isEmpty then throwError "No declarations in {m}"
    owned := owned ++ ns
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do
      throwError "{n} uses disallowed axioms {axs}"
  logInfo m!"A3R AUDIT PASS, {owned.size} declarations with allowed axioms only"

end Poincare4D.H2F
