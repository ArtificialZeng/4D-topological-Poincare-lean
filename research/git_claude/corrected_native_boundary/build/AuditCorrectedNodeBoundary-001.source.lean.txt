import CorrectedNodeBoundary
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.CorrectedNativeBoundary.nodeBoundaryTarget, `CorrectedNodeBoundaryTarget),
    (`Poincare4D.CorrectedNativeBoundary.nodeKeptBoundary, `CorrectedNodeBoundaryTarget),
    (`Poincare4D.CorrectedNativeBoundary.incomingOpen, `CorrectedNodeBoundaryTarget),
    (`Poincare4D.CorrectedNativeBoundary.parentBoundaryTarget, `CorrectedNativeBoundaryTarget),
    (`Poincare4D.CorrectedNativeBoundary.parentBoundary, `CorrectedNativeBoundary),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.nodeBlock,
      `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.nodeEmbedding,
      `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions),
    (`Poincare4D.ActualBoundaryTrace.nodeEmbedding_mem_boundary_iff, `NodeBoundaryTrace),
    (`Poincare4D.ActualBoundaryTrace.cap_mem_boundary_iff, `CapBoundaryTrace)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CorrectedNativeBoundaryTarget, `CorrectedNativeBoundary,
    `CorrectedNodeBoundaryTarget, `CorrectedNodeBoundary]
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
        if n == `Poincare4D.CorrectedNativeBoundary.nodeBoundary then
          hasProof := true
  unless hasProof do throwError "Missing exact frozen node-target proof"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "CORRECTED_NODE_BOUNDARY_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CorrectedNodeBoundaryAudit

example : Poincare4D.CorrectedNativeBoundary.nodeBoundaryTarget :=
  Poincare4D.CorrectedNativeBoundary.nodeBoundary

/-- Exact raw consumer, fully expanded on the original node maps:
- the literal norm predicate on `nodeEmbedding T d v (finitePair (parentIn p))`;
- the literal parent boundary;
- the literal explicit zero-child attaching maps;
- for `d ≠ 0`, the literal corrected outer marking of the node. -/
theorem exact_raw_node_boundary (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree) (d : ℕ)
    (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T d)
    (p : Poincare4D.FiniteKinkPlumbing.Space (T.sign d v)) :
    (‖((Poincare4D.CassonDesignRealization.ArbitraryTree.nodeEmbedding T d v
          (Poincare4D.CassonDesignRealization.ArbitraryFinite.finitePair (T.sign d v)
            (Poincare4D.CassonDesignRealization.ArbitraryFinite.parentIn (T.sign d v) p))).1 : ℂ)‖ =
        Poincare4D.FiniteKinkPorts.outerRadius
          (T.kinkCount 0 (Poincare4D.FiniteBranchingPlumbingTower.rootVertex T)) ∨
      ‖((Poincare4D.CassonDesignRealization.ArbitraryTree.nodeEmbedding T d v
          (Poincare4D.CassonDesignRealization.ArbitraryFinite.finitePair (T.sign d v)
            (Poincare4D.CassonDesignRealization.ArbitraryFinite.parentIn (T.sign d v) p))).2 : ℂ)‖ =
        Poincare4D.GlobalSelfPlumbing.normalRadius) ↔
    p ∈ Poincare4D.FiniteKinkBoundary.boundarySet (T.sign d v) ∧
      (∀ (k : Fin (T.kinkCount d v)) (a : Poincare4D.FiniteKinkPorts.OuterTorus 0),
        ‖(a.2 : ℂ)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius →
          Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign d v) (fun _ => 0) k a ≠ p) ∧
      (d ≠ 0 → ∀ a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount d v),
        ‖(a.2 : ℂ)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius →
          Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign d v) a ≠ p) := by
  have h := Poincare4D.CorrectedNativeBoundary.nodeBoundary T d v p
  have ho : p ∉ Poincare4D.CorrectedNativeBoundary.outgoingOpen (T.sign d v) ↔
      ∀ (k : Fin (T.kinkCount d v)) (a : Poincare4D.FiniteKinkPorts.OuterTorus 0),
        ‖(a.2 : ℂ)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius →
          Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign d v) (fun _ => 0) k a ≠ p := by
    constructor
    · intro hp k a ha he
      exact hp (Set.mem_iUnion.mpr ⟨k, a, ha, he⟩)
    · intro hall hp
      obtain ⟨k, a, ha, he⟩ := Set.mem_iUnion.mp hp
      exact hall k a ha he
  have hi : p ∉ Poincare4D.CorrectedNativeBoundary.incomingOpen (T.sign d v) ↔
      ∀ a : Poincare4D.FiniteKinkPorts.OuterTorus (T.kinkCount d v),
        ‖(a.2 : ℂ)‖ < Poincare4D.GlobalSelfPlumbing.normalRadius →
          Poincare4D.FiniteCorrectedOuterMark.correctedMark (T.sign d v) a ≠ p := by
    constructor
    · intro hp a ha he
      exact hp ⟨a, ha, he⟩
    · rintro hall ⟨a, ha, he⟩
      exact hall a ha he
  refine h.trans ?_
  change (_ ∧ _ ∧ _) ↔ _
  rw [ho, hi]

end Poincare4D.CorrectedNodeBoundaryAudit

#print axioms Poincare4D.CorrectedNativeBoundary.nodeBoundary
#print axioms Poincare4D.CorrectedNodeBoundaryAudit.exact_raw_node_boundary
#check @Poincare4D.CorrectedNodeBoundaryAudit.exact_raw_node_boundary
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.CorrectedNodeBoundaryAudit.exact_raw_node_boundary
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact raw node-boundary consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw node-boundary consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "CORRECTED_NODE_BOUNDARY_EXACT_RAW_CONSUMER_PASS"
