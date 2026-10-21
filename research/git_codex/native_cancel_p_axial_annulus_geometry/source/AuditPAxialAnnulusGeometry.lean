import NativePAxialAnnulusGeometry
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`NativePAxialAnnulusGeometryTarget,`NativePAxialAnnulusGeometry]
  let mut count := 0
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if owned.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        counts := counts.insert m (counts.getD m 0 + 1)
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{idx.toNat}\t{m}\t{n}\t{axs}"
  for m in owned do
    let c := counts.getD m 0
    if c == 0 then throwError "Missing owned coverage: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{c}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3_SAFETY\t{allowed}"

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.PAxialAnnulusGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Exact original raw target, without any success certificate. -/
theorem exact_target_acceptance :
    nativePAxialAnnulusGeometryTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) :=
  nativePAxialAnnulusGeometryTarget_holds

/-- A downstream consumer keeps its chosen rhoS and existing cutoff control.
No new radius is selected, and the actual inner sphere has positive dot. -/
theorem same_radius_inner_dot_acceptance
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (ρs : ℝ)
    (hAs : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB)
    (hcut : ∀ z : Fin 5→ℝ, morseNorm 5 z≤ρs →
      9/10≤CancelModel.ψp C.data.ρA C.data.ρB z)
    {y : Fin 5→ℝ} (hy : morseNorm 5 y=ρs)
    (hB : CancelModel.axialDefect C.e₁ y≤K.τ^2/4) :
    0<CancelModel.dot y (PChartFlowRates.actualPVelocity
      (GoodCancelConsts.parameters C K hg hε hchart hlt) y) :=
  ((nativePAxialAnnulusGeometryTarget_holds D F hg hp hq hε hchart hlt C K).2.2)
    ρs hAs hsB hcut y hy hB

end Poincare4D.NativeRelativeCriticalSwap.PAxialAnnulusGeometry

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for n in #[
    `Poincare4D.NativeRelativeCriticalSwap.PAxialAnnulusGeometry.nativePAxialAnnulusGeometryTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.PAxialAnnulusGeometry.exact_target_acceptance,
    `Poincare4D.NativeRelativeCriticalSwap.PAxialAnnulusGeometry.same_radius_inner_dot_acceptance] do
    let ci ← getConstInfo n
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard terminal axioms: {n}: {axs}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden terminal: {n}"
    let ty ← liftTermElabM <| Meta.ppExpr ci.type
    liftIO <| IO.println s!"EXACT_STD3_SAFETY\t{n}\t{axs}"
    liftIO <| IO.println s!"EXACT_TYPE\t{n}\n{ty}"
  liftIO <| IO.println "ACTUAL_P_AXIAL_ANNULUS_GEOMETRY_AND_SAME_RADIUS_INNER_DOT_ONLY"
