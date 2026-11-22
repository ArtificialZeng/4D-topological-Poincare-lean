import B2CJointRemainingSuppliesR3b
import B2CZeroOneWindowCompactness
import B2CZeroOneNativeBirthState
import B2CZeroOneProductPi1
import B2CPhysicalEndRestrictionR3b
import Lean

set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z} {A : AdmissibleInputR3 D}

example [SigmaCompactSpace (W U)] : B2CBandedSeedHeightR3b A → B2S1R3b A :=
  b2s1R3b_of_banded_seed_height

example [SecondCountableTopology P] :
    B2CSeparatedZeroOneIsolationSupplyR3b A → B2S3R3b A :=
  b2s3R3b_of_separated_supported_height

example : B2COrderedBandedTradeSupplyR3b A → B2S6R3b A :=
  b2s6R3b_of_ordered_banded_trade

example : B2S7R3b A := b2s7R3b_holds A

example : B2CReversedLowSuppliesR3b A → B2S8R3b A :=
  b2s8R3b_of_reversed_low_supplies

example [SecondCountableTopology P] : B2CLocalGeometricSuppliesR3b A → B2R3b A :=
  b2R3b_of_local_geometric_supplies

end Poincare4D.B2S.StandaloneR3b

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version {Lean.versionString}"
  let cwd ← IO.currentDir
  let workDir := if cwd.fileName == some "probe" then cwd / ".." / ".." else cwd
  let statementDir := workDir / ".."
  let digest := "3f4a5749abf04a6fe3366fa6d803b13348a2f2414e8805de5197b7308a5f9f49"
  let manifest := "STATEMENT_FREEZE_R3b.sha256"
  let statement := "source/B2CStatementsR3b.lean"
  let frozen ← IO.FS.readFile (statementDir / manifest)
  unless frozen == s!"{digest}  {statement}\n" do throwError "Unexpected R3b freeze manifest"
  let result ← IO.Process.output
    { cmd := "/usr/bin/shasum", args := #["-a","256","-c",manifest], cwd := some statementDir }
  unless result.exitCode == 0 do throwError "R3b freeze check failed: {result.stdout}{result.stderr}"
  let direct ← IO.FS.readBinFile (statementDir / statement)
  let mirror ← IO.FS.readBinFile (statementDir / "proof/source/B2CStandaloneStatementsR3b.lean")
  unless direct.data == mirror.data do throwError "R3b proof imports a different statement source"

  let env := (← getEnv).setExporting false
  let modules := #[
    `B2CZeroOneHessian, `B2CZeroOneNativeBirthState, `B2CZeroOneProductPi1,
    `B2CIsolatedZeroOneDataR3b, `B2CIsolatedZeroOneWindowR3b,
    `B2CZeroOneWindowCompactness, `B2CSupportedZeroOneHeightR3b, `B2CSeparatedIsolationSupplyR3b,
    `B2COrderedBandedTradeR3b, `B2CTradeCrossingR3b, `B2CReversedOrderingR3b, `B2CReversedLowR3b,
    `B2CBandedSeedHeightR3b, `B2CIntrinsicProjectedRoomR3b, `B2CIntrinsicCoreSeparationR3b,
    `B2CIntrinsicChartOrbitsR3b, `B2CLocalPhysicalEndsR3b, `B2CPhysicalEndRestrictionR3b,
    `B2CRemainingSuppliesR3b, `B2CJointRemainingSuppliesR3b]
  let mut roots : Array Name := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "No declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        match n with
        | .str _ "congr_simp" => pure ()
        | _ => throwError "Unexpected declaration owner {n}"
      let some ci := env.find? n | throwError "Unresolved declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
    roots := roots ++ data.constNames
  roots := roots ++ #[`Poincare4D.B2S.literal_b2s4, `Poincare4D.B2S.b2s5_holds]

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Array Name := #[]
  let mut pending := roots
  let mut visited : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless visited.contains n do
      visited := visited.insert n
      let some ci := env.find? n | throwError "Unresolved dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do
          pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  logInfo m!"B2CContinuation7AuditR3b checked freeze, {roots.size} roots and {visited.size} dependencies. Axioms {axioms}"
