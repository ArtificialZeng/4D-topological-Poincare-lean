import NativePOuterMiddle
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativePOuterMiddle,`NativePOuterMiddleTarget]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        counts := counts.insert m (counts.getD m 0 + 1)
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for m in owned do
    let c := counts.getD m 0
    if c == 0 then throwError "Missing owned module coverage: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "DS201_ALL_OWNED_STD3_SAFETY_PASS"

#check @Poincare4D.NativeRelativeCriticalSwap.NativePOuterMiddleTargets.nativePOuterMiddleTarget_proof
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativePOuterMiddleTargets.nativePOuterMiddleTarget_proof

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativePOuterMiddleTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Exact target acceptance; no successful geometric premise can be added. -/
theorem exact_pouter_middle_example :
    nativePOuterMiddleTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativePOuterMiddleTarget_proof

/-- The actual raw outer-sphere point, height and physical middle carrier. -/
theorem raw_pouter_middle_example
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (y : Fin 5→ℝ)
    (hy : morseNorm 5 y=C.data.ρB) (hB : CancelModel.axialDefect C.e₁ y≤K.τ^2/4) :
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    g ((D.chart p hp).χ y)=k.middle.lo₂ ∧
      (D.chart p hp).χ y∈k.middle.carrier∩g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁ :=
  nativePOuterMiddleTarget_proof D F hg hp hq hε hchart hlt C K y hy hB
end Poincare4D.NativeRelativeCriticalSwap.NativePOuterMiddleTargets

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.NativePOuterMiddleTargets.nativePOuterMiddleTarget_proof,
    `Poincare4D.NativeRelativeCriticalSwap.NativePOuterMiddleTargets.exact_pouter_middle_example,
    `Poincare4D.NativeRelativeCriticalSwap.NativePOuterMiddleTargets.raw_pouter_middle_example] do
    let ci ← getConstInfo n
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad terminal axioms: {n}: {axs}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden terminal: {n}"
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    liftIO <| IO.println s!"EXACT_EXAMPLE_STD3_SAFETY\t{n}\t{axs}"
    liftIO <| IO.println s!"EXACT_RAW_TYPE\t{n}\n{ty}"
  liftIO <| IO.println "DS201_EXACT_POUTER_MIDDLE_PROOF"
  liftIO <| IO.println "DS201_ACTUAL_RAW_POINT_EXAMPLE_PASS"
