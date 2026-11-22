import H2KMarkAtlasResidual
import H2KMarkAwayClearance
import H2KMarkChamberCharts
import H2KMarkContactDifferential
import H2KMarkFitZero
import H2KMarkFootprintDepth
import H2KMarkFootprintObstruction
import H2KMarkIndoorChart
import H2KMarkModels
import H2KMarkOffSupport
import H2KMarkPlanar
import H2KMarkPlanarRegular
import H2KMarkRawAtlas
import H2KMarkRawCaps
import H2KMarkRawMiddle
import H2KMarkRelevel
import H2KMarkRepairWitness
import H2KMarkRidgeAtlas
import H2KMarkRidgeRead
import H2KMarkSlabBaseGerms
import H2KMarkSlabComponents
import H2KMarkSlabMiddle
import H2KMarkSlabObstruction
import H2KMarkSlabProductRead
import H2KMarkSlitRegular
import H2KMarkSubmersion
import H2KMarkTouchingContact
import H2KMarkTouchingFootprints
import H2KMarkWallResidents
import Lean

set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L H2J A2X NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command Meta in
elab "h2km_check_type " decl:ident " : " expected:term : command => do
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

h2km_check_type a2_on_joint :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
    A2TargetR2 (jointLayout O B X) (jointSlabs O B X) (jointPush O B X)

h2km_check_type a3_on_joint_with_inputs :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (Y : ∀ i, RoundedInput ((jointLayout O B X).Yplus i))
    (Q : ∀ i, RoundedInput ((jointLayout O B X).Qplus i)),
    A3Target (jointLayout O B X) Y Q

h2km_check_type joint_zero_q_bevel_charts :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
    let j : Bool × CutRole := (false,.middle)
    let J := chosenBox O 0 j (joint_zero_middle_positive O)
    ∀ p ∈ ({(0,J.radius),(J.radius,0)} : Set MarkPlane),
      ∃ x : ((jointLayout O B X).Qplus 0).carrier,
        (J.depths.cut x.val,ridgeDepth O 0 j.1 x.val) = p ∧ HasMarkChart x

h2km_check_type zero_fit_allows_singular_away_slab :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed),
    ∃ D : SharpFittedPatches (canonicalWindows O) 0,
      ∃ x ∈ frontier (awaySlabOfFit O D), x ∉ cylinderBoundary U ∧
        ∀ F : W U → ℝ, ContMDiffAt nativeModel 𝓘(ℝ) ∞ F x → F x = 0 →
          (∀ᶠ y in 𝓝 x, y ∈ awaySlabOfFit O D → 0 ≤ F y) → mvfderiv nativeModel F x = 0

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[
    `H2KMarkAtlasResidual,
    `H2KMarkAwayClearance,
    `H2KMarkChamberCharts,
    `H2KMarkContactDifferential,
    `H2KMarkFitZero,
    `H2KMarkFootprintDepth,
    `H2KMarkFootprintObstruction,
    `H2KMarkIndoorChart,
    `H2KMarkModels,
    `H2KMarkOffSupport,
    `H2KMarkPlanar,
    `H2KMarkPlanarRegular,
    `H2KMarkRawAtlas,
    `H2KMarkRawCaps,
    `H2KMarkRawMiddle,
    `H2KMarkRelevel,
    `H2KMarkRepairWitness,
    `H2KMarkRidgeAtlas,
    `H2KMarkRidgeRead,
    `H2KMarkSlabBaseGerms,
    `H2KMarkSlabComponents,
    `H2KMarkSlabMiddle,
    `H2KMarkSlabObstruction,
    `H2KMarkSlabProductRead,
    `H2KMarkSlitRegular,
    `H2KMarkSubmersion,
    `H2KMarkTouchingContact,
    `H2KMarkTouchingFootprints,
    `H2KMarkWallResidents
  ]
  let origin (name moduleName : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? name | throwError "Missing {name}"
    unless env.header.moduleNames[idx.toNat]! == moduleName do
      throwError "Wrong origin for {name}, expected {moduleName}"
  origin `Poincare4D.H2F.A2TargetR2 `H2FStatementsR2
  origin `Poincare4D.H2F.A3Target `H2FStatements
  origin `Poincare4D.H2F.RoundedInput `H2FData
  origin `Poincare4D.B2S.StandaloneR3b.AdmissibleInputR3 `B2CStatementsR3b
  origin `Poincare4D.H2K.jointLayout `H2KJointLayout
  origin `Poincare4D.H2K.jointSlabs `H2KJointLayout
  origin `Poincare4D.H2K.jointPush `H2KJointLayout
  origin `Poincare4D.H2K.JointMarkSupply `H2KStatements
  origin `Poincare4D.H2K.joint_zero_q_bevel_charts `H2KMarkRidgeAtlas
  origin `Poincare4D.H2K.zero_fit_allows_singular_away_base `H2KMarkFootprintObstruction
  origin `Poincare4D.H2K.zero_fit_allows_singular_away_slab `H2KMarkSlabObstruction
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut count : Nat := 0
  for m in modules do
    let some j := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[j]!.constNames
    if ns.isEmpty then throwError "No declarations in {m}"
    for n in ns do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome ||
          (n.toString.splitOn "_unsafe_rec").length != 1 then
        throwError "Forbidden declaration {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "{n} uses disallowed axioms {axs}"
      count := count + 1
  logInfo m!"H2K MARKS AUDIT PASS, {count} declarations with allowed axioms only"

end Poincare4D.H2K
