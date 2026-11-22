import B2STwoChartLocalization
import Lean

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable (X : OneCrossing C) {O : Set (W U)} (hO : IsOpen O)
  (hAO : closure (range X.gamma) ⊆ O)
  (hclear : closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N)
  {bp bq : ℝ} (hbp : 0 < bp) (hbq : 0 < bq)

#check (originalTwoChartLocalization_holds X hO hAO hclear hbp hbq :
  OriginalTwoChartLocalization X O bp bq)

example : ∃ (C' : NativePair S) (X' : OneCrossing C'),
    C'.p = C.p ∧ C'.q = C.q ∧ C'.a = C.a ∧ C'.b = C.b ∧ C'.tube = C.tube ∧
    range X'.gamma = range X.gamma ∧ X'.gamma 0 = X.gamma 0 ∧
    X'.gamma '' Ici 0 = X.gamma '' Ici 0 ∧ X'.gamma '' Iic 0 = X.gamma '' Iic 0 ∧
    ∃ R : OriginalSweptRoom X' (C'.b - C'.a),
      IsCompact (originalSweep C' (C'.b - C'.a) (closure R.O)) := by
  obtain ⟨_, _, _, _, _, _, F, X', _, _, _, _, _, _, _, _, _, hrays, hrange, hz, _, _, ⟨R⟩⟩ :=
    originalTwoChartLocalization_holds X hO hAO hclear hbp hbq
  have hf := crossing_gamma_eq_flow X'
  rw [hz] at hf
  have ho := crossing_gamma_eq_flow X
  refine ⟨_, X', rfl, rfl, rfl, rfl, rfl, hrange, hz, ?_, ?_,
    R, originalSweptRoom_support_compact R⟩
  · exact (congrArg (fun g : ℝ → W U => g '' Ici 0) hf).trans
      ((hrays _).1.trans (congrArg (fun g : ℝ → W U => g '' Ici 0) ho).symm)
  · exact (congrArg (fun g : ℝ → W U => g '' Iic 0) hf).trans
      ((hrays _).2.trans (congrArg (fun g : ℝ → W U => g '' Iic 0) ho).symm)

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2STwoChartTarget, `B2STwoChartScalar, `B2STwoChartFlow, `B2STwoChartLocalization] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let dg := `DifferentialGeometry.Topology.GradientLikeStrip
  let df := `DifferentialGeometry.Topology.ModelField
  let pos := `Poincare4D.NativeRelativeCriticalSwap.PositiveTimeChange.exists_native_reparam
  let flow := `Poincare4D.NativeRelativeCriticalSwap.exists_relative_gradient_flow
  let tr := `DifferentialGeometry.Topology.Morse.Rearrangement.Transversality
  let pinned := #[
    (ns ++ `NativePair, `B2SData), (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `crossing_closure_range, `B2SCollarCrossingOrbit),
    (ns ++ `exists_stripWidth_sweptRoom, `B2SSweptClearance),
    (dg ++ `shrink₂, tr), (dg ++ `shrink₂_r₀_p, tr), (dg ++ `shrink₂_r₀_q, tr),
    (dg ++ `shrink₂_V_of_notMem_half, tr), (dg ++ `pullback_shrunkV, tr),
    (df ++ `theta, `DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField),
    (pos, `NativePositiveTimeChange), (flow, `NativeRelativeGradientFlow)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `shrinkAt_field_eq_scalar, #[dg ++ `pullback_shrunkV]),
    (ns ++ `exists_original_reparam_flow, #[flow, pos]),
    (ns ++ `originalTwoChartLocalization_holds, #[dg ++ `shrink₂,
      dg ++ `shrink₂_r₀_p, dg ++ `shrink₂_r₀_q, dg ++ `shrink₂_V_of_notMem_half,
      ns ++ `shrink₂_field_eq_scalar, ns ++ `exists_original_reparam_flow,
      ns ++ `exists_stripWidth_sweptRoom])]
  for (n, deps) in direct do
    let some (.thmInfo ci) := env.find? n | throwError "Missing exact theorem {n}"
    for dep in deps do
      unless ci.value.getUsedConstants.contains dep do throwError "{n} does not directly use {dep}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axioms}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag in dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axioms := axioms.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in pinned do
    unless seen.contains n do throwError "Missing required dependency {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"B2S_TWO_CHART_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
