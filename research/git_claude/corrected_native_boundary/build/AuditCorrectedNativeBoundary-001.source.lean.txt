import CorrectedNativeBoundary
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.CorrectedNativeBoundary.parentBoundaryTarget, `CorrectedNativeBoundaryTarget),
    (`Poincare4D.CorrectedNativeBoundary.compactBoundary, `CorrectedNativeBoundaryTarget),
    (`Poincare4D.CorrectedNativeBoundary.outgoingOpen, `CorrectedNativeBoundaryTarget),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.block,
      `Poincare4D.Freedman.Casson.TreeRealization.ActualFiniteCaps),
    (`Poincare4D.CassonDesignRealization.ArbitraryFinite.finitePair,
      `Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPair),
    (`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
      `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment),
    (`Poincare4D.FiniteKinkBoundary.boundarySet, `Poincare4D.FiniteKinkBoundaryDefs),
    (`Poincare4D.ActualMultiChildFramed.block_mem_boundary_iff, `ActualMultiChildInterface),
    (`Poincare4D.ActualFilledCutBallBoundary.lower_mem_filledBoundary_iff, `ActualFilledCutBallBoundary),
    (`Poincare4D.ActualFilledCutBallBoundary.homeomorph_mem_bidiskBoundary_iff, `ActualFilledCutBallBoundary),
    (`Poincare4D.CutFoldBoundaryHomeomorph.cutBall_boundary_iff, `Poincare4D.FoldBoundaryRecognition)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CorrectedNativeBoundaryTarget, `CorrectedNativeBoundary]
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
        if n == `Poincare4D.CorrectedNativeBoundary.parentBoundary then
          hasProof := true
  unless hasProof do throwError "Missing exact frozen-target proof"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "CORRECTED_NATIVE_BOUNDARY_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CorrectedNativeBoundaryAudit

example : Poincare4D.CorrectedNativeBoundary.parentBoundaryTarget :=
  Poincare4D.CorrectedNativeBoundary.parentBoundary

/-- Exact raw consumer, fully expanded:
- the literal norm predicate on `finitePair (parentIn p)`;
- the literal parent boundary;
- the literal explicit zero-child attaching maps with normal norm `< normalRadius`. -/
theorem exact_raw_parent_boundary (n : ℕ) (sign : Fin n → Bool)
    (p : Poincare4D.FiniteKinkPlumbing.Space sign) :
    (‖((Poincare4D.CassonDesignRealization.ArbitraryFinite.finitePair sign
          (Poincare4D.CassonDesignRealization.ArbitraryFinite.parentIn sign p)).1 : ℂ)‖ =
        Poincare4D.FiniteKinkPorts.outerRadius n ∨
      ‖((Poincare4D.CassonDesignRealization.ArbitraryFinite.finitePair sign
          (Poincare4D.CassonDesignRealization.ArbitraryFinite.parentIn sign p)).2 : ℂ)‖ =
        Poincare4D.GlobalSelfPlumbing.normalRadius) ↔
    p ∈ Poincare4D.FiniteKinkBoundary.boundarySet sign ∧
      ∀ (k : Fin n) (a : Poincare4D.FiniteKinkPorts.OuterTorus 0),
        ‖(a.2 : ℂ)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius →
          Poincare4D.CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0) k a ≠ p := by
  have h := Poincare4D.CorrectedNativeBoundary.parentBoundary n sign p
  have ho : p ∉ Poincare4D.CorrectedNativeBoundary.outgoingOpen sign ↔
      ∀ (k : Fin n) (a : Poincare4D.FiniteKinkPorts.OuterTorus 0),
        ‖(a.2 : ℂ)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius →
          Poincare4D.CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0) k a ≠ p := by
    constructor
    · intro hp k a ha he
      exact hp (Set.mem_iUnion.mpr ⟨k, a, ha, he⟩)
    · intro hall hp
      obtain ⟨k, a, ha, he⟩ := Set.mem_iUnion.mp hp
      exact hall k a ha he
  rw [← ho]
  exact h

end Poincare4D.CorrectedNativeBoundaryAudit

#print axioms Poincare4D.CorrectedNativeBoundary.parentBoundary
#print axioms Poincare4D.CorrectedNativeBoundaryAudit.exact_raw_parent_boundary
#check @Poincare4D.CorrectedNativeBoundaryAudit.exact_raw_parent_boundary
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.CorrectedNativeBoundaryAudit.exact_raw_parent_boundary
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact raw parent-boundary consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw parent-boundary consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "CORRECTED_NATIVE_BOUNDARY_EXACT_RAW_CONSUMER_PASS"
