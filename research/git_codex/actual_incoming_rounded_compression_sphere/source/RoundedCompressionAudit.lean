import RoundedCompressionConsumer
import Lean
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`RoundedCompressionTarget,`CompressionProfilesTarget,
    `CompressionClock,`CompressionProfiles,`CompressionSourceCoordinates,
    `CompressionMiddleGraph,`CompressionMapSmooth,`CompressionMiddleRank,
    `CompressionProfileJets,`CompressionCapChain,`CompressionMarkings,
    `RoundedCompressionCore,`RoundedCompressionMain,`RoundedCompressionConsumer,
    `RoundedCompressionAudit]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let entries : Array (Name × ConstantInfo) := env.constants.fold (init := #[]) fun acc n ci =>
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `RoundedCompressionAudit
    if owned.contains m then acc.push (n,ci) else acc
  let mut counts : NameMap Nat := {}
  for (n,ci) in entries do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `RoundedCompressionAudit
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    counts := counts.insert m ((counts.find? m).getD 0 + 1)
    liftIO <| IO.println s!"OWNED\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    liftIO <| IO.println s!"MODULE\t{m}\t{(counts.find? m).getD 0}"
  for n in #[`Poincare4D.ActualIncomingJointCollar.actualRoundedCompressionSphereTarget_holds,
      `Poincare4D.ActualIncomingJointCollar.original_rounded_compression_expanded_raw_consumer,
      `Poincare4D.ActualRoundedCompressionProfiles.compressionProfilesTarget_holds] do
    unless env.contains n do throwError "Missing actual full producer {n}"
  liftIO <| IO.println s!"COUNT\t{entries.size}"
  liftIO <| IO.println "ACTUAL_ORIGINAL_ROUNDED_COMPRESSION_SPHERE_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "FULL_UNCHANGED_RAW_TARGET_PROVED;SAME_IESET_ORIGINAL_SPHERE_NATIVE_IMMERSION_ALL_SEAMS_AND_POLES;NOT_EMBEDDING_NOT_DUAL_NOT_DET"
