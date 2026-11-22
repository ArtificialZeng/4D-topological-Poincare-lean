import B2SAtlasDiskSelfFinite
import Lean

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.AtlasBridge
open ManifoldRelativeImmersion (JFour)
open ActualControlledSelfTransversality (controlledSelfTransversality_raw)
open DifferentialGeometry.Topology.PartialDiffeomorph (extendedChart restrict)

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      let ci ← getConstInfo n
      unless ← Meta.isDefEq ci.type expected do
        throwError "Exact type mismatch for {n}: {ci.type}"
      match ci with
      | .thmInfo _ => pure ()
      | _ => throwError "Expected a theorem: {n}"
    check ``atlasBridge_holds
      (← `(∀ {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
        [IsManifold 𝓘(ℝ,E4) ∞ L],
        ∃ a : ChartedSpace (EuclideanHalfSpace 4) L,
          letI := a
          IsManifold (𝓡∂ 4) ∞ L ∧ (∀ x : L, (𝓡∂ 4).IsInteriorPoint x) ∧
          ∃ e : L ≃ₘ⟮𝓘(ℝ,E4),𝓡∂ 4⟯ L, ∀ x, e x = x ∧ e.symm x = x))
    check ``extChartAt_center_height
      (← `(∀ {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]
        [IsManifold 𝓘(ℝ,E4) ∞ L] (x : L),
        letI : ChartedSpace (EuclideanHalfSpace 4) L := halfSpaceCharted
        extChartAt (𝓡∂ 4) x x 0 = 1))
    check ``manifold_disk_self_finite_of_protected_annulus
      (← `(∀ {L : Type} [TopologicalSpace L] [T2Space L] [ChartedSpace E4 L]
        [IsManifold 𝓘(ℝ,E4) ∞ L] (D : DiskInput L) (g : ℂ → L),
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g →
        (∀ z : Circle, g z.val = D.F z.val) →
        g '' closedBall 0 1 ⊆ D.V \ D.A →
        (∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)) →
        ∀ {r : ℝ}, r < 1 → InjOn g {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1} →
        ∃ (G : ℂ → L) (C : Set ℂ), ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ G ∧
          (∀ z : Circle, G z.val = D.F z.val) ∧ G '' closedBall 0 1 ⊆ D.V \ D.A ∧
          (∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) G z)) ∧
          {zw : ℂ × ℂ | ‖zw.1‖ ≤ 1 ∧ ‖zw.2‖ ≤ 1 ∧ zw.1 ≠ zw.2 ∧ G zw.1 = G zw.2}.Finite ∧
          IsCompact C ∧ C ⊆ ball 0 r ∧ (∀ z ∉ C, G =ᶠ[𝓝 z] g)))
  let env := (← getEnv).setExporting false
  for (caller, suppliers) in #[
      (``translatedChart, #[``extendedChart]),
      (``positiveChart, #[``translatedChart, ``DifferentialGeometry.Topology.PartialDiffeomorph.restrict]),
      (``halfSpaceManifold, #[``isManifold_of_contDiffOn, ``transition_source, ``transition_read]),
      (``oldToHalf_smooth, #[``contMDiffAt_iff_target, ``extChartAt_read]),
      (``halfToOld_smooth, #[``contMDiffAt_extChartAt, ``extChartAt_read]),
      (``manifold_disk_self_finite_of_protected_annulus,
        #[``controlledSelfTransversality_raw, ``halfSpaceCharted, ``halfSpaceManifold,
          ``oldToHalf_smooth, ``halfToOld_smooth, ``mfderiv_comp])] do
    let some body := (env.find? caller).bind (·.value? (allowOpaque := true))
      | throwError "Missing body: {caller}"
    let constants := body.getUsedConstants
    for n in suppliers do
      unless constants.contains n do
        throwError "Missing direct supplier {n} in {caller}"
  logInfo "Exact types and original supplier applications verified"

  let owned : Array Name := #[`B2SAtlasTarget, `B2SAtlasLocalCharts, `B2SAtlasBridge, `B2SAtlasDiskSelfFinite]
  let mut counts : Std.HashMap Name Nat := {}
  let mut roots : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
            (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Rejected owned declaration: {n}"
        counts := counts.insert m (counts.getD m 0 + 1)
        roots := roots.push n
  for m in owned do
    let count := counts.getD m 0
    if count == 0 then throwError "Missing owned module: {m}"
    logInfo m!"OWNED_MODULE {m} declarations={count}"

  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Std.HashSet Name := {}
  let mut seen : Std.HashSet Name := {}
  let mut pending := roots.toList
  while !pending.isEmpty do
    let n := pending.head!
    pending := pending.tail!
    unless seen.contains n do
      let some ci := env.find? n | throwError "Unresolved dependency: {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial dependency: {n}"
      seen := seen.insert n
      pending := ci.type.getUsedConstants.toList ++ pending
      if let some value := ci.value? (allowOpaque := true) then
        pending := value.getUsedConstants.toList ++ pending
      match ci with
      | .inductInfo v => pending := v.all ++ v.ctors ++ pending
      | .ctorInfo v => pending := v.induct :: pending
      | .recInfo v =>
        pending := v.all ++ pending
        for rule in v.rules do
          pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "Unexpected transitive axiom: {n}"
        axioms := axioms.insert n
      | _ => pure ()
  logInfo m!"B2SAtlasAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toArray}"

#print axioms atlasBridge_holds
#print axioms manifold_disk_self_finite_of_protected_annulus

end Poincare4D.B2S.AtlasBridge
