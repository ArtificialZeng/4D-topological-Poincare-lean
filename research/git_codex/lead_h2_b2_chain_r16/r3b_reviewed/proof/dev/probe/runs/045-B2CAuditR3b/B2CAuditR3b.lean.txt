import B2CProductCancellationR3b
import B2CProductSidedStripR3b
import B2CLeafWitnessesR3b
import B2CPreparedZeroOneR3b
import B2CZeroOneOrbitR3b
import B2CIntrinsicOrderingR3b
import B2CProtectedBandCorrectedR3
import B2CProductBandCounterexamplesR3
import B2SLiteralLocalBirth
import B2S5LiteralAssembly
import Lean

set_option autoImplicit false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ (W productCapR2) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W productCapR2)
  infer_instance

example : B2S1R3b compactProductInputR3b :=
  ⟨productBandedSeedR3 (1/8) le_rfl (by norm_num)⟩
example : B2S2R3b compactProductInputR3b := product_b2s2R3b_holds
example : Nonempty (LocalBirth (Metric.ball (0 : E5) 1)) := local_birth_b2s4_exercisedR3b
example : ∃ _ : RadialDisk flatDiskInputR3b, Nonempty (AmbientCircle flatDiskInputR3b) :=
  disk_and_ambient_b2s5_exercisedR3b
example : ∃ S T : AdmissibleState compactProductInputR3b,
    (B2CInversions S.val).Nonempty ∧ ¬ Ordered S.val ∧
    Changes S.val T.val ∧ Ordered T.val ∧ Crit T.val = Crit S.val :=
  product_ordering_exercisedR3b
example : B2S4R3b := literal_b2s4
example : B2S5R3b := b2s5_holds

example :
    ∃ (S : AdmissibleState compactProductInputR3b) (C : NativePair S.val)
      (_ : OneCrossing C) (T : AdmissibleState compactProductInputR3b),
      B2CActiveStripBand compactProductInputR3b S.val C.strip ∧
      C.p ≠ C.q ∧ Crit S.val = {C.p,C.q} ∧
      Changes S.val T.val ∧ Crit T.val = Crit S.val \ {C.p,C.q} ∧ Crit T.val = ∅ :=
  exists_product_exercised_cancellationR3b

example :
    ∃ (c : Sphere4) (A : AdmissibleInputR3 (productSidedBoundaryR3b c (1/2)))
      (S : AdmissibleState A) (G : GradientLikeStrip fiveModel S.val.f (1/4) (3/4) ∅)
      (x : W productCapR2),
      B2CActiveStripBand A S.val G ∧ x ∈ A.side ∧
      x ∈ closure (productSidedBoundaryR3b c (1/2)).N ∩ productTriadR2.carrier ∧
      S.val.f x = 1/2 ∧ G.V x = S.val.V x :=
  exists_product_nonempty_active_sideR3b

example :
    ∃ D : BoundaryData productTriadR2, AdmissibleInput productTriadR2 D ∧
      Nonempty (MorseState D) ∧ ¬ B2S2 D ∧ IsEmpty (AdmissibleInputR3 D) := by
  obtain ⟨D,hA,hS,h2,hBad⟩ := old_band_counterexample_excludedR3
  exact ⟨D,hA,hS,h2,⟨fun A => hBad.false A.toPredecessor⟩⟩

example :
    ∃ (A : AdmissibleInputR3 productBoundaryR2) (S : MorseState productBoundaryR2),
      ¬ (∀ x ∈ Crit S, S.f x ∈ Ioo A.δ (1 - A.δ)) := by
  obtain ⟨A,S,h⟩ := exists_unbanded_product_stateR3
  exact ⟨A.toStandalone,S,h⟩

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z}

example (A : AdmissibleInputR3 D) : B2S7R3b A := b2s7R3b_holds A
example (A : AdmissibleInputR3 D) :
    B2CPreparedZeroOneCrossingSupplyR3b A → B2S3R3b A := b2s3R3b_of_prepared_zero_one_crossings
example (A : AdmissibleInputR3 D) [SecondCountableTopology P] :
    B2CIntrinsicEndSupplyR3b A → B2CIntrinsicSeparationSupplyR3b A → B2S2R3b A :=
  b2s2R3b_of_intrinsic_separation A

example (A : AdmissibleInputR3 D) :
    B2S1R3b A → B2S2R3b A → B2S3R3b A → B2S4R3b → B2S5R3b →
      B2S6R3b A → B2S7R3b A → B2S8R3b A → B2R3b A := b2R3b_of_leaves A

end Poincare4D.B2S.StandaloneR3b

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version {Lean.versionString}"
  let cwd ← IO.currentDir
  let proofDir := if cwd.fileName == some "probe" then cwd / ".." / ".." else cwd
  let statementDir := proofDir / ".."
  let digest := "3f4a5749abf04a6fe3366fa6d803b13348a2f2414e8805de5197b7308a5f9f49"
  let manifest := "STATEMENT_FREEZE_R3b.sha256"
  let statement := "source/B2CStatementsR3b.lean"
  let frozen ← IO.FS.readFile (statementDir / manifest)
  unless frozen == s!"{digest}  {statement}\n" do throwError "Unexpected R3b freeze manifest"
  let result ← IO.Process.output
    { cmd := "/usr/bin/shasum", args := #["-a","256","-c",manifest], cwd := some statementDir }
  unless result.exitCode == 0 do throwError "R3b freeze check failed: {result.stdout}{result.stderr}"
  let direct ← IO.FS.readBinFile (statementDir / statement)
  let mirror ← IO.FS.readBinFile (proofDir / "source/B2CStandaloneStatementsR3b.lean")
  unless direct.data == mirror.data do throwError "R3b proof imports a different statement source"

  let env := (← getEnv).setExporting false
  let modules := #[
    `B2CStandaloneStatementsR3b, `B2CStandaloneTransferR3b,
    `B2CSignedBirthFlowR3b, `B2CSignedBirthConfinementR3b, `B2CSignedBirthLimitR3b,
    `B2CMiddleCubicChartR3b, `B2CProductSectionParamR3b, `B2CProductCancellationR3b,
    `B2CProductSidedInputR3b, `B2CProductSidedStripR3b, `B2CLeafWitnessesR3b,
    `B2CZeroOnePreparationR3b, `B2CPreparedZeroOneR3b, `B2CZeroOneBridgeR3b, `B2CZeroOneOrbitR3b,
    `B2CIntrinsicPairWindowR3b, `B2CIntrinsicChartBackgroundR3b, `B2CIntrinsicStripFlowR3b,
    `B2CIntrinsicFlowRoomR3b, `B2CIntrinsicCutoffAssemblyR3b, `B2CIntrinsicOrderingR3b]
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
  roots := roots ++ #[`Poincare4D.B2S.literal_b2s4, `Poincare4D.B2S.b2s5_holds,
    `Poincare4D.B2S.old_band_counterexample_excludedR3, `Poincare4D.B2S.exists_unbanded_product_stateR3]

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
  logInfo m!"B2CAuditR3b checked freeze, {roots.size} roots and {visited.size} dependencies. Axioms {axioms}"
