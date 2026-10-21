import NativeQRegionExitTarget
import NativeQPositiveLyapunov
import NativeQAxisSignedVelocity
import FlowCompactLyapunov

/-! Actual qRegion Lyapunov consumer. The sole conditional geometry interface
is isolated here; the final raw target has no Hgeo and will consume its proof. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQRegionExitCore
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

open NativeQRegionExitTargets NativeQChartFlowODETargets

/-- Conditional core only: its EXACT geometry interface is the frozen DS199
producer. All actual normal-chart and two-Lyapunov obligations are discharged
for the fixed original C/K and the GIVEN same-field Phi, without rechoosing it. -/
theorem nativeQRegionExitTarget_of_geometry [T2Space P]
    (Hgeo : NativeQRegionGeometryTargets.nativeQRegionGeometryTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativeQRegionExitTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq hg ε hε hchart hlt C K G
  dsimp only
  intro Φ hcurve
  let CC : CanonicalFullCancelConsts D F hp hq ε := ⟨C,K⟩
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  let Q := NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt
  let L₁ : CappedCylinder (U:Set P)→ℝ := fun x=>‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x)‖^2
  let L₂ : CappedCylinder (U:Set P)→ℝ := fun x=>-(C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x))
  let Z : Set (CappedCylinder (U:Set P)) := {x | posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x)=0}
  have geo : NativeQRegionGeometry C K hg hε hchart hlt := Hgeo D F hp hq hg hε hchart hlt C K G
  have hball (x : CappedCylinder (U:Set P)) (hx : x∈Q) :
      x∈(D.chart q hq).χ '' {y | morseNorm 5 y^2<3*ε} := by
    obtain ⟨y,hy,hyx⟩ := hx
    exact ⟨y,geo.norm_sq_lt y hy,hyx⟩
  have hsymm : ContinuousOn (D.chart q hq).χ.symm Q := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := hball x hx
    have hyb : y∈Metric.ball (0:Fin 5→ℝ) (D.chart q hq).R' :=
      mem_ball_of_morseNorm_lt ((k.norm_lt_rm_of_sq_lt_three_ε hq hy).trans (D.rm_lt_R' q hq))
    exact ((D.chart q hq).mdifferentiableAt_symm ⟨y,hyb,hyx⟩).continuousAt.continuousWithinAt
  have hL₁ : ContinuousOn L₁ Q :=
    (((ModelField.posPartL (D.chart q hq).hk).continuous.comp_continuousOn hsymm).norm.pow 2)
  have hL₂ : ContinuousOn L₂ Q :=
    (continuousOn_const.mul ((CancelModel.continuous_uq (D.chart q hq).hk C.data.hkq).comp_continuousOn hsymm)).neg
  have hlohi : k.middle.lo₂<k.middle.hi₁ := by
    change g p+C.data.γ+bufferEta D hp hq ε/4<g q-C.data.ν-bufferEta D hp hq ε/4
    rw [C.gamma_eq,C.nu_eq]
    have hrp := (hchart p hp).1
    have hrq := (hchart q hq).1
    have hm := min_le_left (lowerEps D hp ε-(D.chart p hp).r₀^2/2)
      (upperEps D hq ε-(D.chart q hq).r₀^2/2)
    dsimp [bufferEta,lowerEps,upperEps] at *
    linarith
  apply FlowCompactLyapunov.exists_exit_of_lyapunov_pair Φ geo.isCompact_region hL₁ hL₂ (Z:=Z)
  · intro x hx
    have H := (NativeQPositiveLyapunovTargets.nativeQPositiveLyapunovTarget_proof
      D F hp hq hg hε hchart hlt CC).2 Φ hcurve x 0
      (by simpa only [Φ.map_zero_apply] using hball x hx)
    dsimp only at H
    simp only [Φ.map_zero_apply] at H
    refine ⟨_,H.2.1,H.1,?_⟩
    intro hz
    exact H.2.2.mp hz
  · intro x hx
    obtain ⟨z,hz,hzx⟩ := hx.1
    have hnorm : morseNorm 5 z^2<3*ε := geo.norm_sq_lt z hz
    have hsrc := (D.chart q hq).hsrc z
      ((k.norm_lt_rm_of_sq_lt_three_ε hq hnorm).le.trans (D.hrm q hq).2)
    have hsymmz : (D.chart q hq).χ.symm x=z := by
      rw [←hzx,(D.chart q hq).χ.left_inv hsrc]
    have hv : posPart (D.chart q hq).hk z=0 := by
      have H := hx.2
      change posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x)=0 at H
      rwa [hsymmz] at H
    have hlo : k.middle.lo₂≤g ((D.chart q hq).χ z) :=
      hlohi.le.trans (geo.axis_hi₁ z hz hv)
    have hs : C.σ*qAxialRate k z<0 :=
      NativeQAxisSignedVelocity.nativeQAxisSignedVelocityTarget_holds
        D F hp hq hg hε hchart hlt CC z hnorm hv hlo
    have H := NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds
      D F hp hq hg hε hchart hlt CC Φ hcurve x 0
      (by simpa only [Φ.map_zero_apply] using hball x hx.1)
    have hu := H.2.2
    dsimp only at hu
    simp only [Φ.map_zero_apply,hsymmz] at hu
    refine ⟨-(C.σ*qAxialRate k z),neg_pos.mpr hs,?_⟩
    exact (hu.const_mul C.σ).neg

#print axioms nativeQRegionExitTarget_of_geometry
end Poincare4D.NativeRelativeCriticalSwap.NativeQRegionExitCore
