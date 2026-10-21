import CassonPairReduction
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.CassonPairReductionTargets.cassonPairReductionTarget, `CassonPairReductionTarget),
    (`Poincare4D.CassonPairReductionTargets.CompactifiedBetaData, `CassonPairReductionTarget),
    (`Poincare4D.CoreCassonTarget.CandidatePairStandard, `CandidateTargets),
    (`Poincare4D.CoreCassonTarget.CandidateCassonSpace, `CandidateTargets),
    (`Poincare4D.CoreCassonTarget.attachingMap, `CandidateTargets),
    (`Poincare4D.CoreCassonTarget.standardAttachingMap, `CandidateTargets),
    (`Poincare4D.CountableSphereShrinking.exists_homeomorph_fixing_closed_of_finite_largeFiberValues,
      `CountableSphereShrinking)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed theorem replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CassonPairReductionTarget, `CassonPairReduction]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  let mut hasProof := false
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0+1)
        count := count+1
        if n == `Poincare4D.CassonPairReduction.cassonPairReduction then
          hasProof := true
  unless hasProof do throwError "Missing exact frozen-target proof"
  for modName in owned do
    let n := counts.getD modName 0
    if n==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "CASSON_PAIR_REDUCTION_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false

namespace Poincare4D.CassonPairReductionAudit

/-- Independent exact consumer: the frozen target, by name. -/
example : Poincare4D.CassonPairReductionTargets.cassonPairReductionTarget :=
  Poincare4D.CassonPairReduction.cassonPairReduction

/-- Independent exact consumer, fully unfolded to the raw pair statement on the ACTUAL candidate
Casson handle and the literal attaching maps of `CandidateTargets`. -/
theorem exact_original_raw_pair_reduction :
    ∀ T : Poincare4D.CoreCassonTarget.Tree,
      Poincare4D.CassonPairReductionTargets.CompactifiedBetaData T →
      ∃ h : ↥(Poincare4D.CoreCassonTarget.CandidateCassonSpace T) ≃ₜ
          Poincare4D.CoreCassonTarget.StandardOpenHandle T,
        h '' Set.range (Poincare4D.CoreCassonTarget.attachingMap T) =
          Set.range (Poincare4D.CoreCassonTarget.standardAttachingMap T) :=
  Poincare4D.CassonPairReduction.cassonPairReduction

end Poincare4D.CassonPairReductionAudit

#print axioms Poincare4D.CassonPairReduction.cassonPairReduction
#print axioms Poincare4D.CassonPairReductionAudit.exact_original_raw_pair_reduction
#check @Poincare4D.CassonPairReduction.cassonPairReduction
#print Poincare4D.CassonPairReductionTargets.cassonPairReductionTarget
#print Poincare4D.CoreCassonTarget.CandidatePairStandard
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.CassonPairReductionAudit.exact_original_raw_pair_reduction
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact original raw pair-reduction consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact original raw pair-reduction consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "CASSON_PAIR_REDUCTION_EXACT_ORIGINAL_RAW_CONSUMER_PASS"
