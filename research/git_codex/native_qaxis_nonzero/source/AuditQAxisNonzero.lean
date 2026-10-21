import NativeQAxisNonzero
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000
set_option pp.proofs false
noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.QAxisExactExample
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts NativeCancelOutsideTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance exampleFiveIsManifold
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} :
    IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Literal exact target example, naming the existing k.field explicitly. -/
theorem exact_qaxis_example
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q)
    (C : CanonicalFullCancelConsts D F hp hq ε)
    (y : Fin 5→ℝ) (hy : morseNorm 5 y^2<3*ε)
    (hv : posPart (D.chart q hq).hk y=0) :
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    k.field ((D.chart q hq).χ y)≠0 :=
  NativeQAxisNonzero.nativeQAxisNonzeroTarget_holds D F hp hq hg hε hchart hlt C y hy hv
end Poincare4D.NativeRelativeCriticalSwap.QAxisExactExample

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`NativeQAxisNonzeroTarget,`NativeQAxisGeometry,`NativeQAxisNonzero]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut total := 0
  for moduleName in owned do
    let mut count := 0
    for (n,ci) in env.constants.toList do
      if let some idx := env.getModuleIdxFor? n then
        if env.header.moduleNames[idx.toNat]! == moduleName then
          let axs ← collectAxioms n
          unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
          if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
            throwError "Forbidden owned declaration {n}"
          count := count + 1
          liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{axs}"
    if count == 0 then throwError "Empty owned module {moduleName}"
    total := total + count
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{count}"
  let exampleNames : Array Name := #[
    `Poincare4D.NativeRelativeCriticalSwap.QAxisExactExample.exampleFiveIsManifold,
    `Poincare4D.NativeRelativeCriticalSwap.QAxisExactExample.exact_qaxis_example]
  for n in exampleNames do
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard example {n}: {axs}"
    let some ci := env.find? n | throwError "Missing exact example {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden exact example {n}"
    liftIO <| IO.println s!"EXAMPLE_AUDIT\t{n}\t{axs}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println s!"EXAMPLE_COUNT\t{exampleNames.size}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.NativeRelativeCriticalSwap.NativeQAxisNonzeroTargets in
#print nativeQAxisNonzeroTarget
open Poincare4D.NativeRelativeCriticalSwap.NativeQAxisGeometry in
#check @orientation_projection_iff
open Poincare4D.NativeRelativeCriticalSwap.NativeQAxisGeometry in
#check @q_level_ge_axis_end
open Poincare4D.NativeRelativeCriticalSwap.NativeQAxisNonzero in
#check @nativeQAxisNonzeroTarget_holds
#check @Poincare4D.NativeRelativeCriticalSwap.QAxisExactExample.exact_qaxis_example
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQAxisNonzero.nativeQAxisNonzeroTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.QAxisExactExample.exact_qaxis_example
