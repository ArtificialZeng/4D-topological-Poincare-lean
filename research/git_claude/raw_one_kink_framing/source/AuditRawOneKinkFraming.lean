import RawOneKinkFraming
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n,m) in #[
    (`Poincare4D.RawOneKinkFramingTargets.rawOneKinkFillingMarkedTarget, `RawOneKinkFramingTarget),
    (`Poincare4D.CoreCassonTarget.FilledParent, `CandidateTargets),
    (`Poincare4D.CoreCassonTarget.CandidateFiniteCancellation, `CandidateTargets),
    (`Poincare4D.CoreCassonTarget.StandardCompactHandle, `CandidateTargets),
    (`Poincare4D.FiniteKinkActualChildren.attachMap, `Poincare4D.FiniteKinkChildrenAttachment),
    (`Poincare4D.BoundaryPeriodicTube.tube, `Poincare4D.BoundaryPeriodicTube),
    (`Poincare4D.BoundaryPeriodicTube.exists_closedDisk_tube, `Poincare4D.BoundaryPeriodicTube),
    (`Poincare4D.ExplicitPeriodicTube.tube, `Poincare4D.ExplicitPeriodicTube),
    (`Poincare4D.CoreFramedTubeBridge.CorrectedNext,
      `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment),
    (`Poincare4D.CassonDesignRealization.ArbitraryFinite.exists_actual_finite_marked_pair,
      `Poincare4D.Freedman.Casson.FiniteCancellation.FiniteMarkedPair)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/consumed declaration replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RawOneKinkFramingTarget, `RawOneKinkFraming]
  let required : Array Name := #[
    `Poincare4D.RawOneKinkFraming.oldTube_full_parameter_ambiguity,
    `Poincare4D.RawOneKinkFraming.explicitTube_twists_admissible,
    `Poincare4D.RawOneKinkFraming.candidateFiniteCancellation_of_comparison,
    `Poincare4D.RawOneKinkFraming.rawOneKinkFillingMarked_of_comparison,
    `Poincare4D.RawOneKinkFraming.raw_effective_legs_ne]
  let targetTy : Expr := mkConst `Poincare4D.RawOneKinkFramingTargets.rawOneKinkFillingMarkedTarget
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.type == targetTy then
          throwError "Frozen target claimed unconditionally (not allowed by this report): {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0+1)
        count := count+1
  for n in required do
    unless env.contains n do throwError "Missing required declaration: {n}"
  for modName in owned do
    let k := counts.getD modName 0
    if k==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{k}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "RAW_ONE_KINK_TARGET_NOT_CLAIMED_UNCONDITIONALLY"
  liftIO <| IO.println "RAW_ONE_KINK_FRAMING_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.RawOneKinkFramingAudit

open Set Metric Topology Function ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs

/-- Exact raw consumer (Core): the frozen target, fully unfolded on the RAW `Next`, from the named
comparison primitive at both signs. -/
theorem exact_raw_target_of_comparison
    (h : ∀ sign : Fin 1 → Bool, RawOneKinkFraming.OldExplicitAmbientComparison sign) :
    ∀ sign : Fin 1 → Bool,
      ∃ hh : Poincare4D.FiniteKinkActualChildren.Next sign (fun _ => 0) (fun _ => Fin.elim0) ≃ₜ
          (closedBall (0 : Plane) (Poincare4D.FiniteKinkPorts.outerRadius 1) ×
            closedBall (0 : Plane) normalRadius),
        ∀ a : Poincare4D.FiniteKinkPorts.OuterTorus 1,
          hh (Poincare4D.FiniteKinkActualChildren.parentInclusion sign
              (fun _ => 0) (fun _ => Fin.elim0)
              (Poincare4D.FiniteCorrectedOuterMark.correctedMark sign a)) =
            (⟨a.1.val, Metric.sphere_subset_closedBall a.1.property⟩, a.2) :=
  RawOneKinkFraming.rawOneKinkFillingMarked_of_comparison h

example : RawOneKinkFramingTargets.rawOneKinkFillingMarkedTarget ↔
    ∀ sign : Fin 1 → Bool, CoreCassonTarget.CandidateFiniteCancellation sign :=
  RawOneKinkFraming.rawOneKinkTarget_iff

/-- Exact raw ambiguity consumer: every integer twist of the ACTUAL chosen old tube satisfies the
literal body of `BoundaryPeriodicTube.exists_closedDisk_tube`, with identical image, and distinct
integers give distinct maps. -/
theorem exact_raw_old_tube_ambiguity (negative : Bool) :
    (∀ m : ℤ,
      let G := (BoundaryPeriodicTube.tube negative).comp
        (RawOneKinkFraming.twistMap _ (BoundaryPeriodicTube.radius_pos negative) m)
      (IsClosedEmbedding G ∧
        (∀ z, G (z, ⟨0, by simp [(BoundaryPeriodicTube.radius_pos negative).le]⟩) =
          BoundaryPeriodicFamily.coreCircle negative z) ∧
        IsOpenEmbedding (fun p : loopCircle × ball (0 : Plane) (BoundaryPeriodicTube.radius negative) =>
          G (p.1, ⟨p.2, ball_subset_closedBall p.2.2⟩))) ∧
      range G = range (BoundaryPeriodicTube.tube negative)) ∧
    Injective (fun m : ℤ => (BoundaryPeriodicTube.tube negative).comp
      (RawOneKinkFraming.twistMap _ (BoundaryPeriodicTube.radius_pos negative) m)) :=
  RawOneKinkFraming.oldTube_full_parameter_ambiguity negative

end Poincare4D.RawOneKinkFramingAudit

#print axioms Poincare4D.RawOneKinkFramingAudit.exact_raw_target_of_comparison
#print axioms Poincare4D.RawOneKinkFramingAudit.exact_raw_old_tube_ambiguity
#print axioms Poincare4D.RawOneKinkFraming.raw_effective_legs_ne
#check @Poincare4D.RawOneKinkFraming.candidateFiniteCancellation_of_comparison
#print Poincare4D.RawOneKinkFraming.OldExplicitAmbientComparison
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env := (← getEnv).setExporting false
  for n in #[`Poincare4D.RawOneKinkFramingAudit.exact_raw_target_of_comparison,
      `Poincare4D.RawOneKinkFramingAudit.exact_raw_old_tube_ambiguity] do
    let some ci := env.find? n | throwError "Missing exact raw consumer {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Invalid exact raw consumer {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms {n}: {axs}"
  liftIO <| IO.println "RAW_ONE_KINK_FRAMING_EXACT_RAW_CONSUMERS_PASS"
