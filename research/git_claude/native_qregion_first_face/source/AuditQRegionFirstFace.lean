import NativeQRegionFirstFace
import Lean
set_option pp.maxSteps 100000
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  if env.header.moduleNames.contains `NativeQChartFlowODE then
    throwError "Failed DS196 main was imported"
  if env.header.moduleNames.contains `NativeQRegionGeometry then
    throwError "Failed/nonexistent DS199 main was imported"
  for (n,m) in #[
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFaceTargets.nativeQRegionFaceTarget, `NativeQRegionFaceTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQRegionGeometryTargets.qRegion, `NativeQRegionGeometryTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Original target/region replaced: {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeQRegionFaceTarget, `NativeQRegionFirstFace]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  let mut hasProof := false
  for (n,ci) in env.constants.toList do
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
        if n == `Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFace.nativeQRegionFaceTarget_holds then
          hasProof := true
  unless hasProof do throwError "Missing exact original first-face proof"
  for modName in owned do
    let n := counts.getD modName 0
    if n==0 then throwError "No audited declarations: {modName}"
    liftIO <| IO.println s!"MODULE\t{modName}\t{n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "NATIVE_QREGION_FIRST_FACE_ALL_OWNED_STD3_SAFETY_PASS"

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFaceAudit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open GoodCancelConsts NativeQRegionGeometryTargets

open NativeQRegionFaceTargets
theorem exact_original_raw_first_face [T2Space P] :
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : GoodCancelConsts.NativeGood C K hg hε hchart hlt),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    ∀ Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
      ∀ x∈NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt,
        ∃ t : ℝ, 0≤t ∧
          (∀ s∈Icc 0 t, Φ s x∈NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt) ∧
          (∀ s∈Ico 0 t, Φ s x∉qExitSet C K hg hε hchart hlt) ∧
          (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t x))=-(2*K.δ) ∨
            g (Φ t x)=k.middle.hi₁) :=
  NativeQRegionFirstFace.nativeQRegionFaceTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFaceAudit

#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFace.nativeQRegionFaceTarget_holds
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFaceAudit.exact_original_raw_first_face
#check @Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFaceAudit.exact_original_raw_first_face
#print Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFaceAudit.exact_original_raw_first_face
open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let n := `Poincare4D.NativeRelativeCriticalSwap.NativeQRegionFirstFaceAudit.exact_original_raw_first_face
  let env := (← getEnv).setExporting false
  let some ci := env.find? n | throwError "Missing exact original raw first-face consumer"
  if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Invalid exact original raw first-face consumer"
  let axs ← collectAxioms n
  unless axs.all allowed.contains do throwError "Nonstandard exact-consumer axioms: {axs}"
  liftIO <| IO.println "NATIVE_QREGION_FIRST_FACE_EXACT_ORIGINAL_RAW_CONSUMER_PASS"
