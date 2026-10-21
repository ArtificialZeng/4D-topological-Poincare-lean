import NativeCompactGradientSlab
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000
set_option pp.proofs false

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.CompactGradientSlabSeed
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeCompactGradientSlab
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance seedFiveIsManifold
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} :
    IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The existing actual assembly consumer now needs only the honest raw
endpoint bounds. There is no compact-slab input in this seed. -/
theorem assembly_compact_seed
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
    {p q : CappedCylinder (U:Set P)}
    {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
    {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    (k : NativeCancelFieldAssembly.Parameters D F hp hq)
    (hleft : a≤k.middle.c₁-k.middle.η/2) (hright : k.middle.c₂+k.middle.η/2≤b) :
    IsCompact k.carrier ∧ IsCompact (tsupport k.field) := by
  have hslab := isCompact_heightSlab D k.hg hleft hright
  exact ⟨k.isCompact_carrier hslab,k.isCompact_tsupport_field hslab⟩
end Poincare4D.NativeRelativeCriticalSwap.CompactGradientSlabSeed

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Name := `NativeCompactGradientSlab
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == owned then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{owned}\t{n}\t{axs}"
  if count == 0 then throwError "Empty new-math coverage"
  let seedNames : Array Name := #[
    `Poincare4D.NativeRelativeCriticalSwap.CompactGradientSlabSeed.seedFiveIsManifold,
    `Poincare4D.NativeRelativeCriticalSwap.CompactGradientSlabSeed.assembly_compact_seed]
  for n in seedNames do
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard seed dependency {n}: {axs}"
    let some ci := env.find? n | throwError "Missing seed declaration: {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden seed declaration: {n}"
    liftIO <| IO.println s!"SEED_AUDIT\t{n}\t{axs}"
  liftIO <| IO.println s!"MODULE\t{owned}\t{count}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"SEED_COUNT\t{seedNames.size}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.NativeRelativeCriticalSwap.NativeCompactGradientSlab in
#check @heightStrip_subset_support_union_crit
open Poincare4D.NativeRelativeCriticalSwap.NativeCompactGradientSlab in
#check @isCompact_heightSlab_of_continuous
open Poincare4D.NativeRelativeCriticalSwap.NativeCompactGradientSlab in
#check @isCompact_heightSlab
#check @Poincare4D.NativeRelativeCriticalSwap.CompactGradientSlabSeed.assembly_compact_seed
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeCompactGradientSlab.isCompact_heightSlab
#print axioms Poincare4D.NativeRelativeCriticalSwap.CompactGradientSlabSeed.assembly_compact_seed
