import B2SManifoldBoundaryRank
import Lean

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.ManifoldRank
open Lean Elab Command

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
  check ``boundaryRankTarget_holds `B2SManifoldBoundaryRank (← `(
    ∀ (L : Type) [TopologicalSpace L] [ChartedSpace E4 L]
      [IsManifold 𝓘(ℝ,E4) ∞ L] [T2Space L] [SecondCountableTopology L]
      (D : DiskInput L) (R : Set ℂ), IsOpen R → sphere (0 : ℂ) 1 ⊆ R →
      ∃ (G : ℂ → L) (U C : Set ℂ),
        ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ G ∧
        IsOpen U ∧ sphere (0 : ℂ) 1 ⊆ U ∧ U ⊆ R ∧
        IsCompact C ∧ C ⊆ R ∧
        (∀ z : Circle, G z.val = D.F z.val) ∧
        (∀ z ∉ C, G =ᶠ[𝓝 z] D.F) ∧
        G '' closedBall (0 : ℂ) 1 ⊆ D.V ∧
        G '' U ⊆ D.V \ D.A ∧
        (∀ z ∈ U, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) G z))))
  check ``exists_rank_patch `B2SManifoldRankPatch (← `(
    ∀ {L : Type} [TopologicalSpace L] [ChartedSpace E4 L] (D : DiskInput L) (p : NativeChart L),
      p.source ⊆ D.V \ D.A → ∀ {f : ℂ → L},
      Smooth f → EqOn f D.F (sphere (0 : ℂ) 1) → f '' closedBall (0 : ℂ) 1 ⊆ D.V →
      ∀ {R K A : Set ℂ}, IsOpen R → K ⊆ R →
      IsCompact K → K ⊆ sphere (0 : ℂ) 1 → MapsTo f K p.source →
      IsCompact A → (∀ z ∈ A, RankAt f z) →
      ∀ {ε : ℝ}, 0 < ε → Nonempty (RankPatch D p f K A R ε)))
  check ``rimMove_fderiv_circle `B2SManifoldRankSard (← `(
    ∀ {c : ℂ → E4}, ContDiff ℝ ∞ c → ∀ {ρ : ℂ → ℝ}, ContDiff ℝ ∞ ρ →
      ∀ (v : E4) {z : ℂ}, ‖z‖ = 1 → ∀ w : ℂ,
        fderiv ℝ (rimMove c ρ v) z w =
          fderiv ℝ c z w + (2 * ρ z * (star z * w).re) • v))

  let owned := #[`B2SManifoldRankTarget, `B2SManifoldRankSard, `B2SManifoldRankCharts,
    `B2SManifoldRankPatch, `B2SManifoldBoundaryRank]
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
      (`B2SLocalStatements, ``DiskInput.boundary_immersion),
      (`RelativeWhitneyFilling, ``Poincare4D.CoreReembedding.RelativeWhitneyFilling.exists_interior_cutoff),
      (`CompactParameterTube, ``Poincare4D.FiniteNativePatchFamily.compact_parameter_open_tube),
      (`DifferentialGeometry.Topology.Manifold.PartialDiffeomorph,
        ``DifferentialGeometry.Topology.PartialDiffeomorph.extendedChart),
      (`Mathlib.MeasureTheory.Function.Jacobian,
        ``MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero),
      (`Mathlib.Analysis.Normed.Module.FiniteDimension, ``ContinuousLinearMap.isOpen_injective)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for n in #[``Poincare4D.B2S.exists_euclidean_boundary_rank_disk,
      ``EuclideanNormalFillingInput, ``B2S5Extend] do
    if seen.contains n then throwError "Unexpected closure input {n}"
  logInfo m!"B2SManifoldRankAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms boundaryRankTarget_holds
#print axioms exists_rank_patch

end Poincare4D.B2S.ManifoldRank
