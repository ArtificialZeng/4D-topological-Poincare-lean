import CorrectedNodeUnion
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.CorrectedNativeBoundary.blockUnionBoundaryTarget, `CorrectedNodeUnionTarget),
    (`Poincare4D.CorrectedNativeBoundary.correctedPhysicalBoundary, `CorrectedNodeUnionTarget),
    (`Poincare4D.CorrectedNativeBoundary.nodeBoundaryTarget, `CorrectedNodeBoundaryTarget),
    (`Poincare4D.CorrectedNativeBoundary.parentBoundaryTarget, `CorrectedNativeBoundaryTarget),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CorrectedNativeBoundaryTarget, `CorrectedNativeBoundary,
    `CorrectedNodeBoundaryTarget, `CorrectedNodeBoundary, `CorrectedNodeUnionTarget, `CorrectedNodeUnion]
  let required : Array Name := #[`Poincare4D.CorrectedNativeBoundary.parentBoundary,
    `Poincare4D.CorrectedNativeBoundary.nodeBoundary, `Poincare4D.CorrectedNativeBoundary.blockUnionBoundary]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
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
  for n in required do
    unless env.contains n do throwError "Missing required proof: {n}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "CORRECTED_NATIVE_BOUNDARY_CP123_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.CorrectedNodeUnionAudit

example : Poincare4D.CorrectedNativeBoundary.parentBoundaryTarget :=
  Poincare4D.CorrectedNativeBoundary.parentBoundary
example : Poincare4D.CorrectedNativeBoundary.nodeBoundaryTarget :=
  Poincare4D.CorrectedNativeBoundary.nodeBoundary
example : Poincare4D.CorrectedNativeBoundary.blockUnionBoundaryTarget :=
  Poincare4D.CorrectedNativeBoundary.blockUnionBoundary

/-- Exact raw consumer: a point of the EXISTING corrected BlockUnion has its literal root-handle
coordinates on the literal product boundary iff it is the `blockIn` image of an original node point
in that node's kept boundary. -/
theorem exact_raw_blockUnion_boundary (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree)
    (x : Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion T) :
    (‖(((Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T x).val).1 : ℂ)‖ =
        Poincare4D.FiniteKinkPorts.outerRadius
          (T.kinkCount 0 (Poincare4D.FiniteBranchingPlumbingTower.rootVertex T)) ∨
      ‖(((Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph T x).val).2 : ℂ)‖ =
        Poincare4D.GlobalSelfPlumbing.normalRadius) ↔
    ∃ (d : ℕ) (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T d)
      (p : Poincare4D.FiniteKinkPlumbing.Space (T.sign d v)),
      p ∈ Poincare4D.CorrectedNativeBoundary.nodeKeptBoundary T d v ∧
        Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T d v p = x := by
  have h := (Set.ext_iff.mp (Poincare4D.CorrectedNativeBoundary.blockUnionBoundary T) x).symm
  refine h.trans ?_
  constructor
  · intro hx
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hd
    obtain ⟨p, hp, he⟩ := hv
    exact ⟨d, v, p, hp, he⟩
  · rintro ⟨d, v, p, hp, he⟩
    exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨v, p, hp, he⟩⟩

end Poincare4D.CorrectedNodeUnionAudit

#print axioms Poincare4D.CorrectedNativeBoundary.blockUnionBoundary
#print axioms Poincare4D.CorrectedNativeBoundary.rootOuter_mem_correctedPhysicalBoundary
#print axioms Poincare4D.CorrectedNodeUnionAudit.exact_raw_blockUnion_boundary
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.CorrectedNodeUnionAudit.exact_raw_blockUnion_boundary
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact raw BlockUnion consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw BlockUnion consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "CORRECTED_NODE_UNION_EXACT_RAW_CONSUMER_PASS"
