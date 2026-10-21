import GeometricControlContract
import ActualBlockPrefixProtection
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`GeometricControlContract, `ActualBlockPrefixProtection]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{axs}"
  for m in owned do
    let c := counts.getD m 0
    if c == 0 then throwError "Empty coverage: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.ActualGeometricControlContract in
section
#check @RawSixStage
#check @rawStageMap
#check @rawCoreAt
#check @rawSpineSet
#check @rawFirstFourCoreSet
#check @rawRootAttaching
#check @actualFirstFourCoreSet
#check @rootTraceRescale
#check @MarkedSBCandidateTarget
#check @MarkedSBCandidateExists
#check @RawCorrectedFullTraceQuestion
#check @extendSubtree_shallower_block
#check @FixesBlockPrefix
#check @extendSubtree_prefix
#check @extendSubtree_firstFour
#check @extendSubtree_firstFive
#check @extendSubtree_shallower_coreDisk
#check @extendSubtree_deeper_incomparable_block
#check @extendSubtree_shallower_incomparable_block
#print RawCorrectedFullTraceQuestion
#print MarkedSBCandidateTarget
end

#print axioms Poincare4D.ActualGeometricControlContract.RawCorrectedFullTraceQuestion
#print axioms Poincare4D.ActualGeometricControlContract.MarkedSBCandidateExists
#print axioms Poincare4D.ActualGeometricControlContract.extendSubtree_shallower_block
#print axioms Poincare4D.ActualGeometricControlContract.extendSubtree_prefix
#print axioms Poincare4D.ActualGeometricControlContract.extendSubtree_firstFour
#print axioms Poincare4D.ActualGeometricControlContract.extendSubtree_firstFive
#print axioms Poincare4D.ActualGeometricControlContract.extendSubtree_shallower_coreDisk
#print axioms Poincare4D.ActualGeometricControlContract.extendSubtree_deeper_incomparable_block
#print axioms Poincare4D.ActualGeometricControlContract.extendSubtree_shallower_incomparable_block
