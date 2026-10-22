import SpineFaithful
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.ThreeStageMeridian.cp1Target, `ThreeStageMeridianTarget),
    (`Poincare4D.ThreeStageMeridian.cp1bTarget, `SpineFaithfulTarget),
    (`Poincare4D.ThreeStageMeridian.SpineModel, `SpineFaithfulTarget),
    (`Poincare4D.ThreeStageMeridian.spineGlue, `SpineFaithfulTarget),
    (`Poincare4D.ThreeStageMeridian.lemma41_meridian_filling_target, `MeridianFillingTarget),
    (`Poincare4D.ThreeStageMeridian.seamSlideTarget, `MeridianFillingTarget),
    (`Poincare4D.FiniteKinkRetraction.homotopyFun, `Poincare4D.FiniteKinkRetraction),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge,
      `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ThreeStageMeridianTarget, `ThreeStageMeridian,
    `MeridianFillingTarget, `MeridianFilling, `SpineFaithfulTarget, `SpineFaithful]
  let required : Array Name := #[`Poincare4D.ThreeStageMeridian.cp1,
    `Poincare4D.ThreeStageMeridian.cp1b,
    `Poincare4D.ThreeStageMeridian.track_injective,
    `Poincare4D.ThreeStageMeridian.spineHomeomorph,
    `Poincare4D.ThreeStageMeridian.seamSlide_holds]
  let target : Expr := mkConst `Poincare4D.ThreeStageMeridian.lemma41_meridian_filling_target
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.type == target then
          throwError "CP2 disk target claimed (not proved in this checkpoint): {n}"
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
  liftIO <| IO.println "CP2_DISK_TARGET_NOT_CLAIMED"
  liftIO <| IO.println "THREE_STAGE_MERIDIAN_CP1_CP1B_LEAF1_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.SpineFaithfulAudit

open Poincare4D.ThreeStageMeridian
open Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

example : cp1bTarget := cp1b

/-- Exact raw consumer. The actual low spine is homeomorphic to the standard two-stage spine model by a
map that is:
- the actual SDR track `attachCylinder` on every cylinder point;
- the identity on every root core point and every second-stage core point. -/
theorem exact_raw_spine (T : LevelTree) :
    ∃ e : SpineModel T ≃ₜ lowSpine T,
      (∀ (w : Vertex T 1) (p : unitInterval × ChildCircle T w),
        (e (Quot.mk _ (Sum.inl ⟨w, p⟩)) : BlockUnion T) = attachCylinder T w p) ∧
      (∀ r : rootCore T, (e (Quot.mk _ (Sum.inr (Sum.inl r))) : BlockUnion T) = r) ∧
      (∀ (w : Vertex T 1) (c : coreImage T 1 w),
        (e (Quot.mk _ (Sum.inr (Sum.inr ⟨w, c⟩))) : BlockUnion T) = c) :=
  ⟨spineHomeomorph T, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

/-- Exact raw consumer of joint injectivity before the bottom, in the `Σ w, I × S¹_w` form. -/
theorem exact_raw_joint_injective (T : LevelTree) :
    Set.InjOn (fun c : Cylinders T => attachCylinder T c.1 c.2)
      {c | ((c.2.1 : unitInterval) : ℝ) < 1} := by
  rintro ⟨w, t, z⟩ ht ⟨w', t', z'⟩ ht' h
  exact (cp1b T).1 w w' t t' z z' ht ht' h

end Poincare4D.SpineFaithfulAudit

#print axioms Poincare4D.ThreeStageMeridian.cp1b
#print axioms Poincare4D.SpineFaithfulAudit.exact_raw_spine
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for n in #[`Poincare4D.SpineFaithfulAudit.exact_raw_spine,
      `Poincare4D.SpineFaithfulAudit.exact_raw_joint_injective] do
    let some ci := env.find? n | throwError "Missing exact raw spine consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw spine consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "SPINE_FAITHFUL_EXACT_RAW_CONSUMER_PASS"
