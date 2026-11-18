import B2SHeightMixedQuadratic
import Lean

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable (X : OneCrossing C) (B : OriginalCommonRegularTube X)
  {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma)
  (hspan : ∀ v ∈ (mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x).toLinearMap.ker,
    ∃ l ∈ oldHeightKernel S x, ∃ r ∈ oldHeightKernel S x,
      (transportedMixedDifferential B x l).1 = 0 ∧
        (transportedMixedDifferential B x r).2 = 0 ∧ l + r = v)

#check (B.unit_rate hx : dfV fiveModel S.f C.strip.V x = -1)
#check (heightMixed_deriv_bijective B hx hγ hspan :
  Bijective (mfderiv fiveModel 𝓘(ℝ,HeightMixedSpace C) (heightMixed B) x))

example : IsLocalDiffeomorphAt fiveModel 𝓘(ℝ,HeightMixedSpace C) ∞
    (fun y => (S.f y, lowerMixedRead B y, upperMixedRead B y)) x := by
  obtain ⟨I⟩ := exists_heightMixedLocalInverse B hx hγ hspan
  exact ⟨I.chart, I.mem_source, I.reads.symm⟩

variable (I : HeightMixedLocalInverse B x)
#check (I.reads : EqOn I.chart (fun y => (S.f y, lowerMixedRead B y, upperMixedRead B y)) I.chart.source)
#check (I.source_in_tube : I.chart.source ⊆ B.domain)

variable {s : ℝ} (hs : s ∈ Ioo B.cp B.cq)
#check (heightMixed_on_center B hs :
  heightMixed B (commonRegularMove C B.cp s (X.gamma B.lower.sectionData.τ)) = (s,0,0))
#check exists_heightMixed_neighborhood
#check exists_uniform_perp_control
#check exists_uniform_flow_patch

variable {K η : ℝ} (hK : 0 < K) (hη : 0 ≤ η) (hηK : η ≤ 1 / (4 * K ^ 2))
  (hc : ‖commonLowerPerp B x‖ ≤ K * ‖(lowerMixedRead B x,upperMixedRead B x)‖ ∧
    ‖commonUpperPerp B x‖ ≤ K * ‖(lowerMixedRead B x,upperMixedRead B x)‖)
#check (common_potential_gap B hK hη hηK hc :
  upperTransversePotential B.upper η x ≤ lowerTubePotential X B.lower.sectionData B.lower.tail η x -
    (‖lowerMixedRead B x‖ ^ 2 + ‖upperMixedRead B x‖ ^ 2) / 2)
#check exists_uniform_common_potential_gap

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SHeightMixedTarget, `B2SHeightMixedDifferential, `B2SHeightMixedInverse,
      `B2SHeightMixedOrbit, `B2SHeightMixedControl, `B2SHeightMixedUniform,
      `B2SHeightMixedQuadratic] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let pinned := #[
    (ns ++ `NativePair, `B2SData), (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `OriginalCommonRegularTube, `B2SCommonRegularTarget),
    (ns ++ `OriginalCommonRegularTube.unit_rate, `B2SCommonRegularRead),
    (ns ++ `OriginalCommonRegularTube.both_reads_smooth, `B2SCommonRegularRead),
    (ns ++ `OriginalCommonRegularTube.mixed_injective_of_transported_kernel_span, `B2SOriginalMixedSpan),
    (ns ++ `transportedMixedDifferential, `B2SOriginalMixedTarget),
    (ns ++ `oldHeightKernel, `B2SOriginalMixedTarget),
    (ns ++ `lowerTubePotential, `B2SOriginalLowerModelTube),
    (ns ++ `lowerPerp, `B2SLowerPotentialTarget),
    (ns ++ `lowerTube_coord_on_crossing, `B2SOriginalLowerAxialLocus),
    (ns ++ `upperTube_coord_on_crossing, `B2SProfileUpperPotential),
    (ns ++ `upperTransversePotential, `B2SProfileUpperPotential),
    (`ContDiffAt.toOpenPartialHomeomorph, `Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff),
    (`ContDiffAt.exists_lipschitzOnWith, `Mathlib.Analysis.Calculus.ContDiff.RCLike),
    (`PartialDiffeomorph.trans, `Mathlib.Geometry.Manifold.LocalDiffeomorph)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `heightMixed_deriv_injective, #[ns ++ `OriginalCommonRegularTube.mixed_injective_of_transported_kernel_span]),
    (ns ++ `exists_heightMixedLocalInverse, #[ns ++ `heightMixed_deriv_injective,
      ns ++ `OriginalLowerModelTube.chart, ns ++ `OriginalLowerModelTube.inverse_smooth,
      `PartialDiffeomorph.trans]),
    (ns ++ `heightMixed_and_perps_on_orbit, #[ns ++ `lowerTube_coord_on_crossing, ns ++ `upperTube_coord_on_crossing]),
    (ns ++ `exists_heightMixed_neighborhood, #[ns ++ `exists_heightMixedLocalInverse, ns ++ `heightMixed_on_center,
      `ContDiffAt.exists_lipschitzOnWith]),
    (ns ++ `exists_uniform_perp_control, #[ns ++ `exists_heightMixed_neighborhood]),
    (ns ++ `exists_uniform_common_potential_gap, #[ns ++ `exists_uniform_perp_control,
      ns ++ `exists_uniform_flow_patch, ns ++ `common_potential_gap])]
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
        for rule in v.rules do
          pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in pinned do
    unless seen.contains n do throwError "Missing required dependency {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"B2S_HEIGHT_MIXED_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
