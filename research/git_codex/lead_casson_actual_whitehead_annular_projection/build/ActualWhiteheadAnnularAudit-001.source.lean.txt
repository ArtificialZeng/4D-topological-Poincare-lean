import ActualWhiteheadAnnularMarkedCrossings
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualDesignDatum
open Lean Elab Command Set Metric Real Topology Filter
open BingShrinking.Whitehead
open ActualBoundaryPsi (injective_signedTubeParam₀ continuous_signedTubeParam₀)


run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"
  check ``original_annular_edge_eq_iff `ActualWhiteheadAnnularProjection (← `(
    ∀ {p q : ℝ × ℝ}, p ∈ spanEdge → q ∈ spanEdge →
      (annularProjection (spanMap p) = annularProjection (spanMap q) ↔
        p = q ∨ ∃ u : ℝ, (u = 1 ∨ u = -1) ∧
          ((p = (annularCrossPhase,u) ∧ q = (annularCrossPhase+2*π,u/2)) ∨
           (q = (annularCrossPhase,u) ∧ p = (annularCrossPhase+2*π,u/2))))))
  check ``original_annular_core_double_points `ActualWhiteheadAnnularCore (← `(
    ∀ b : Bool, {x : Real.Angle × ℝ | ∃ s t : Real.Angle, s ≠ t ∧
      annularProjectedCore b s = x ∧ annularProjectedCore b t = x} =
        {((annularCrossPhase : Real.Angle),1/8),
         ((annularCrossPhase : Real.Angle),(-1)/8)}))
  check ``original_annular_straight_source `ActualWhiteheadAnnularBranches (← `(
    ∀ (b : Bool) {u r : ℝ}, (u = 1 ∨ u = -1) → r ∈ Ioo (15/128 : ℝ) (1/8) →
      annularSignedCore b (annularStraightPhase u r : Real.Angle) =
        annularSignedEdge b (r,u)))
  check ``original_annular_hook_source `ActualWhiteheadAnnularBranches (← `(
    ∀ (b : Bool) {w : ℝ}, w ∈ Ioo (-(π/2)) (π/2) →
      annularSignedCore b (annularHookPhase w : Real.Angle) =
        annularSignedEdge b (spanB+spanCap (Real.sin w),Real.sin w)))
  check ``original_annular_core_exact_cross_fiber `ActualWhiteheadAnnularMarkedCrossings (← `(
    ∀ (b : Bool) {u : ℝ}, (u = 1 ∨ u = -1) → ∀ s : Real.Angle,
      annularProjectedCore b s = annularCrossPoint u ↔
        s = (annularStraightPhase u annularCrossPhase : Real.Angle) ∨
        s = (annularHookPhase (u*(π/6)) : Real.Angle)))
  check ``original_annular_core_exact_cross_depths `ActualWhiteheadAnnularMarkedCrossings (← `(
    ∀ (b : Bool) {u : ℝ}, (u = 1 ∨ u = -1) →
      ((annularSignedCore b (annularStraightPhase u annularCrossPhase : Real.Angle)).2).im =
        (if b then -u else u)/4 ∧
      ((annularSignedCore b (annularHookPhase (u*(π/6)) : Real.Angle)).2).im = 0))
  check ``original_annular_real_cross_derivatives `ActualWhiteheadAnnularMarkedCrossings (← `(
    ∀ (b : Bool) {u : ℝ}, (u = 1 ∨ u = -1) →
      let w := u*(π/6)
      HasDerivAt (fun r => annularReadToReal
        (annularProjectedCore b (annularStraightPhase u r : Real.Angle))) (1,0) annularCrossPhase ∧
      HasDerivAt (fun w => annularReadToReal
        (annularProjectedCore b (annularHookPhase w : Real.Angle)))
        (-spanD*Real.sin w,Real.cos w/4) w ∧
      0 < (1 : ℝ)*(Real.cos w/4) - 0*(-spanD*Real.sin w)))
  check ``original_annular_cross_preimage_order `ActualWhiteheadAnnularMarkedCrossings (← `(
    let r := annularCrossPhase
    sW4 < annularStraightPhase 1 r ∧
    annularStraightPhase 1 r < sW1 ∧
    sW1 < annularHookPhase (π/6) ∧
    annularHookPhase (π/6) < annularHookPhase (-(π/6)) ∧
    annularHookPhase (-(π/6)) < sW2 ∧
    sW2 < annularStraightPhase (-1) r ∧
    annularStraightPhase (-1) r < sW3 ∧
    sW3 < sW4+2*π))

  let owned := #[`ActualWhiteheadAnnularProjection, `ActualWhiteheadAnnularCore,
    `ActualWhiteheadAnnularBranches, `ActualWhiteheadAnnularMarkedCrossings]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  for (m,n) in #[
      (`WhiteheadSpanningDisk, ``spanDomain_bounds),
      (`WhiteheadSpanningDisk, ``tubeChart_zero_arcI),
      (`WhiteheadSpanningDisk, ``tubeChart_zero_arcIII),
      (`WhiteheadSpanningDisk, ``tubeChart_zero_hookA),
      (`WhiteheadTube, ``κH_mul_LH),
      (`ActualWhiteheadLiftedClasp, ``projected_liftedEdge_signed),
      (`ActualBoundaryPsi, ``injective_signedTubeParam₀),
      (`DesignDatum, ``prototypeTube_holds)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualWhiteheadAnnularAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms original_annular_core_exact_cross_fiber
#print axioms original_annular_real_cross_derivatives

end Poincare4D.ActualDesignDatum
