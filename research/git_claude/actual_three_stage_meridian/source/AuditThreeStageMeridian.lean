import ThreeStageMeridian
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageMeridian.cp1Target, `ThreeStageMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.lowSpine, `ThreeStageMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.threeStagePrefix, `ThreeStageMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.meridianPoint, `ThreeStageMeridianTarget),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient),
    (`Poincare4D.FiniteKinkCore.coreDisk, `Poincare4D.FiniteKinkCore),
    (`Poincare4D.FiniteKinkRetraction.homotopyFun, `Poincare4D.FiniteKinkRetraction),
    (`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
      `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ThreeStageMeridianTarget, `ThreeStageMeridian]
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
        if n == `Poincare4D.ThreeStageMeridian.cp1 then
          hasProof := true
  unless hasProof do throwError "Missing exact CP1 proof"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "THREE_STAGE_MERIDIAN_CP1_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageMeridianAudit

open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)

example : Poincare4D.ThreeStageMeridian.cp1Target := Poincare4D.ThreeStageMeridian.cp1

/-- Exact raw consumer: on the ORIGINAL maps,
- the attachment track's top is the second-stage core boundary, and its bottom is a first-stage core
  point;
- the second-core meridian (normal radius `1/16` over base `2i`) avoids every depth-0 core point,
  every depth-1 core point and every attachment-track point. -/
theorem exact_raw_cp1 (T : Poincare4D.FiniteBranchingPlumbingTower.LevelTree) :
    (∀ (w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1)
        (z : Metric.sphere (0 : ℂ) (Poincare4D.FiniteKinkPorts.outerRadius (T.kinkCount 1 w))),
      blockIn T 0 (T.children 0 w).1
          (Poincare4D.FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w).1)
            (0, Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w).1)
              (fun _ => T.kinkCount 1 w) (T.children 0 w).2 (z, Poincare4D.GlobalPlumbingCore.normalZero))) =
        blockIn T 1 w (Poincare4D.FiniteKinkCore.coreDisk (T.sign 1 w)
          ⟨(z : ℂ), Metric.sphere_subset_closedBall z.2⟩) ∧
      ∃ c, blockIn T 0 (T.children 0 w).1
          (Poincare4D.FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w).1)
            (1, Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w).1)
              (fun _ => T.kinkCount 1 w) (T.children 0 w).2 (z, Poincare4D.GlobalPlumbingCore.normalZero))) =
        blockIn T 0 (T.children 0 w).1 (Poincare4D.FiniteKinkCore.coreDisk _ c)) ∧
    (∀ (v : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1) (z : Metric.sphere (0 : ℂ) 1),
      let M := blockIn T 1 v (Poincare4D.FiniteKinkPlumbing.outsideInclusion (T.sign 1 v)
        (Poincare4D.ThreeStageMeridian.meridianOutside (T.kinkCount 1 v) z))
      (M : _) = blockIn T 1 v (Poincare4D.FiniteKinkPlumbing.outsideInclusion (T.sign 1 v)
          (⟨2 * Complex.I, Poincare4D.ThreeStageMeridian.meridianBase_mem _⟩,
            ⟨(Poincare4D.GlobalSelfPlumbing.normalRadius / 2) • (z : ℂ),
              ((Poincare4D.ThreeStageMeridian.meridianOutside (T.kinkCount 1 v) z).2).2⟩)) ∧
      (∀ (u : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 0) c,
        blockIn T 0 u (Poincare4D.FiniteKinkCore.coreDisk _ c) ≠ M) ∧
      (∀ (v' : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1) c,
        blockIn T 1 v' (Poincare4D.FiniteKinkCore.coreDisk _ c) ≠ M) ∧
      (∀ (w : Poincare4D.FiniteBranchingPlumbingTower.Vertex T 1) (t : unitInterval)
          (z' : Metric.sphere (0 : ℂ) (Poincare4D.FiniteKinkPorts.outerRadius (T.kinkCount 1 w))),
        blockIn T 0 (T.children 0 w).1
          (Poincare4D.FiniteKinkRetraction.homotopyFun (T.sign 0 (T.children 0 w).1)
            (t, Poincare4D.CoreFramedTubeBridge.explicitAttachMap (T.sign 0 (T.children 0 w).1)
              (fun _ => T.kinkCount 1 w) (T.children 0 w).2 (z', Poincare4D.GlobalPlumbingCore.normalZero))) ≠ M)) := by
  obtain ⟨h0, h1, -, -, -, -, hm⟩ := Poincare4D.ThreeStageMeridian.cp1 T
  refine ⟨fun w z => ⟨h0 w z, ?_⟩, fun v z => ⟨rfl, ?_, ?_, ?_⟩⟩
  · obtain ⟨y, ⟨c, rfl⟩, hy⟩ := h1 w z
    exact ⟨c, hy.symm⟩
  · intro u c hc
    exact (hm v z).2 (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨u, _, ⟨c, rfl⟩, hc⟩)))
  · intro v' c hc
    exact (hm v z).2 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨v', _, ⟨c, rfl⟩, hc⟩)))
  · intro w t z' hc
    exact (hm v z).2 (Or.inr (Set.mem_iUnion.mpr ⟨w, (t, z'), hc⟩))

end Poincare4D.ThreeStageMeridianAudit

#print axioms Poincare4D.ThreeStageMeridian.cp1
#print axioms Poincare4D.ThreeStageMeridianAudit.exact_raw_cp1
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.ThreeStageMeridianAudit.exact_raw_cp1
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact raw CP1 consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact raw CP1 consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "THREE_STAGE_MERIDIAN_CP1_EXACT_RAW_CONSUMER_PASS"
