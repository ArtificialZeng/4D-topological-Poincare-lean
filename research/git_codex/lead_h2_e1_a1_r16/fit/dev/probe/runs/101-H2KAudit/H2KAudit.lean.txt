import H2KA2
import H2KActualBoxes
import H2KAxisFields
import H2KAxisFlow
import H2KAxisSlice
import H2KBandMarks
import H2KBevel
import H2KBevelGerm
import H2KBevelMarks
import H2KChamberMarks
import H2KCompose
import H2KCropCover
import H2KCutModels
import H2KDepthRank
import H2KEndRead
import H2KFlowBox
import H2KFootprints
import H2KFrontierBase
import H2KGerms
import H2KJointFrontier
import H2KJointLayout
import H2KJointSeeds
import H2KMarkImage
import H2KMotionTopology
import H2KProductFlow
import H2KProfileChoice
import H2KProfileLift
import H2KRawFaces
import H2KRawMotions
import H2KRidgeDepth
import H2KRidgeSupports
import H2KRidges
import H2KRoundedAdapter
import H2KSlabGeometry
import H2KSlabSeeds
import H2KSlitGerms
import H2KSmoothPositive
import H2KSmoothSlit
import H2KSmoothSqueeze
import H2KSqueezeInterior
import H2KStatements
import H2KStripParam
import H2KTrack
import H2KTriadUnion
import H2KZeroRidge
import Lean

set_option autoImplicit false
open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L B2S A2X A2XFit NativeComparisonTransport DifferentialGeometry.Topology
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command Meta in
elab "h2k_check_type " decl:ident " : " expected:term : command => do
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

h2k_check_type a2_on_joint :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
    A2TargetR2 (jointLayout O B X) (jointSlabs O B X) (jointPush O B X)

h2k_check_type joint_frontier_marked :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (i : ℕ),
    frontier ((jointLayout O B X).Yplus i).carrier ⊆ ((jointLayout O B X).Yplus i).boundary ∧
      frontier ((jointLayout O B X).Qplus i).carrier ⊆ ((jointLayout O B X).Qplus i).boundary

h2k_check_type a3_on_joint_with_inputs :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (Y : ∀ i, RoundedInput ((jointLayout O B X).Yplus i))
    (Q : ∀ i, RoundedInput ((jointLayout O B X).Qplus i)),
    A3Target (jointLayout O B X) Y Q

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[
    `H2KA2,`H2KActualBoxes,`H2KAxisFields,`H2KAxisFlow,
    `H2KAxisSlice,`H2KBandMarks,`H2KBevel,`H2KBevelGerm,
    `H2KBevelMarks,`H2KChamberMarks,`H2KCompose,`H2KCropCover,
    `H2KCutModels,`H2KDepthRank,`H2KEndRead,`H2KFlowBox,
    `H2KFootprints,`H2KFrontierBase,`H2KGerms,`H2KJointFrontier,
    `H2KJointLayout,`H2KJointSeeds,`H2KMarkImage,`H2KMotionTopology,
    `H2KProductFlow,`H2KProfileChoice,`H2KProfileLift,`H2KRawFaces,
    `H2KRawMotions,`H2KRidgeDepth,`H2KRidgeSupports,`H2KRidges,
    `H2KRoundedAdapter,`H2KSlabGeometry,`H2KSlabSeeds,`H2KSlitGerms,
    `H2KSmoothPositive,`H2KSmoothSlit,`H2KSmoothSqueeze,`H2KSqueezeInterior,
    `H2KStatements,`H2KStripParam,`H2KTrack,`H2KTriadUnion,
    `H2KZeroRidge
  ]
  let origin (name moduleName : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? name | throwError "Missing {name}"
    unless env.header.moduleNames[idx.toNat]! == moduleName do
      throwError "Wrong origin for {name}, expected {moduleName}"
  origin `Poincare4D.H2F.A2TargetR2 `H2FStatementsR2
  origin `Poincare4D.H2F.A3Target `H2FStatements
  origin `Poincare4D.H2F.RoundedInput `H2FData
  origin `Poincare4D.H2F.SlabPushR2 `H2FCollarsR2
  origin `Poincare4D.B2S.StandaloneR3b.AdmissibleInputR3.frontier_in `B2CStatementsR3b
  origin `Poincare4D.B2S.StandaloneR3b.AdmissibleInputR3.side_fiber `B2CStatementsR3b
  origin `Poincare4D.A2X.boundaryCollar `A2XCollar
  origin `Poincare4D.H2K.jointLayout `H2KJointLayout
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut count : Nat := 0
  for m in modules do
    let some j := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[j]!.constNames
    if ns.isEmpty then throwError "No declarations in {m}"
    for n in ns do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden declaration {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "{n} uses disallowed axioms {axs}"
      count := count + 1
  logInfo m!"H2K AUDIT PASS, {count} declarations with allowed axioms only"

end Poincare4D.H2K
