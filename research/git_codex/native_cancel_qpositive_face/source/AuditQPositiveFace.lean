import NativeQPositiveFaceFinal
import Lean

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceAudit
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


open GoodCancelConsts NativeQPositiveFaceTargets

theorem exact_original_raw_qPositive_face [T2Space P] :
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
      ∀ x∈qPositiveRegion C K hg hε hchart hlt,
        ∃ t : ℝ, 0≤t ∧
          (∀ s∈Icc 0 t, Φ s x∈NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt) ∧
          (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t x))=-(2*K.δ) ∨
            (g (Φ t x)=k.middle.hi₁ ∧
              Φ t x∈k.middle.carrier∩g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁ ∧
              Φ t x∈qPositiveRegion C K hg hε hchart hlt ∧
              qNormProductSq C ((D.chart q hq).χ.symm (Φ t x))≤
                qNormProductSq C ((D.chart q hq).χ.symm x)))

 :=
  NativeQPositiveFaceFinal.nativeQPositiveFaceTarget_holds

end Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeQPositiveFaceTarget, `NativeQPositiveFaceCore, `NativeQPositiveFaceFinal]
  let mustHave : Array Name := #[
    `Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceCore.nativeQPositiveFaceTarget_of_hiFaceSign,
    `Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceFinal.nativeQPositiveFaceTarget_holds,
    `Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceAudit.exact_original_raw_qPositive_face]
  for n in mustHave do
    unless (env.find? n).isSome do throwError "Missing exact consumer: {n}"
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditQPositiveFace
    let auditOwn := n.toString.startsWith "Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceAudit." ||
      n.toString.startsWith "_private.AuditQPositiveFace."
    if owned.contains modName || auditOwn then
      if ci.isAxiom then throwError "Owned axiom: {n}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
      liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
      counts := counts.insert modName (counts.getD modName 0+1)
      count := count+1
  for m in owned do
    let n := counts.getD m 0
    if n==0 then throwError "No audited declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{n}"
  -- The original q chart domain and frozen native Target must remain original.
  for (n,m) in #[
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQRegionGeometryTargets.qRegion,`NativeQRegionGeometryTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceTargets.nativeQPositiveFaceTarget,`NativeQPositiveFaceTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQHiFaceSignTargets.nativeQHiFaceSignTarget,`NativeQHiFaceSignTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODETargets.qAxialRate,`NativeQChartFlowODETarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Original declaration replaced: {n}"
  if env.header.moduleNames.contains `NativeQChartFlowODE || env.header.moduleNames.contains `NativeQRegionGeometry then
    throwError "Forbidden failed historical supplier imported"
  unless env.header.moduleNames.contains `NativeQHiFaceSign do
    throwError "Final failed to consume the real DS202 proof"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "LEAD004_QPOSITIVE_FACE_FINAL_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "LEAD004_QPOSITIVE_FACE_FINAL_EXACT_RAW_CONSUMER_PASS"
