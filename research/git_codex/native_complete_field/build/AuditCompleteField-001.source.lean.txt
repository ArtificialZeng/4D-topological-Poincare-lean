import NativeCompleteField
import Lean

set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeCompleteField]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  let mut hasProof := false
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let modName := env.header.moduleNames[idx.toNat]!
      if owned.contains modName then
        if ci.isAxiom then throwError "Owned axiom: {n}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
        counts := counts.insert modName (counts.getD modName 0+1)
        count := count+1
        if n == `Poincare4D.NativeRelativeCriticalSwap.CompleteNativeField.exists_native_canonical_field_nonzero then
          hasProof := true
  unless hasProof do throwError "Missing raw actual complete nonzero field construction"
  for modName in owned do
    let n := counts.getD modName 0
    if n==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "ACTUAL_COMPLETE_NONZERO_FIELD_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CompleteNativeFieldAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeCancelFieldAssembly.Parameters NativePBallNonzeroTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ}
  (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q)
  (C : CanonicalFullCancelConsts D F hp hq ε)


theorem exactRawActualFieldPackage
    (hgood : F.nativeGoodPairAt ε p q hp hq) :
    ∃ C : CanonicalFullCancelConsts D F hp hq ε,
      let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
      ContMDiff fiveModel (fiveModel.prod 𝓘(ℝ,Fin 5→ℝ)) ∞
        (fun x => (⟨x,k.field x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) ∧
      IsCompact k.carrier ∧ IsCompact (tsupport k.field) ∧
      tsupport (fun x => k.field x-D.V x)⊆k.carrier ∧
      (∀ x∈k.carrier, nativeModel.IsInteriorPoint x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)), k.field x=D.V x) ∧
      (∀ x∉k.carrier, k.field x=D.V x) ∧
      (∀ x : CappedCylinder (U:Set P), g x∈Icc a b → k.field x≠0) :=
  CompleteNativeField.exists_native_canonical_field_nonzero D F hp hq hg hε hchart hlt hgood
end Poincare4D.NativeRelativeCriticalSwap.CompleteNativeFieldAudit
#print axioms Poincare4D.NativeRelativeCriticalSwap.CompleteNativeField.exists_native_canonical_field_nonzero
#print axioms Poincare4D.NativeRelativeCriticalSwap.CompleteNativeField.field_ne_zero
#print axioms Poincare4D.NativeRelativeCriticalSwap.CompleteNativeFieldAudit.exactRawActualFieldPackage
#check @Poincare4D.NativeRelativeCriticalSwap.CompleteNativeField.exists_native_canonical_field_nonzero
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.NativeRelativeCriticalSwap.CompleteNativeFieldAudit.exactRawActualFieldPackage
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact original target consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact target consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "ACTUAL_COMPLETE_NONZERO_FIELD_EXACT_RAW_CONSUMER_PASS"
