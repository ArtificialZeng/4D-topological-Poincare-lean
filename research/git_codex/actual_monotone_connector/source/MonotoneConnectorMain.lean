import MonotoneConnectorNormalize

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.MonotoneConnectorMain
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets MonotoneConnectorTargets MonotoneConnectorArc MonotoneConnectorLocal InteriorCorridorField MonotoneConnectorField MonotoneConnectorNormalize InteriorCorridorFlow NativeFlow
open ActualGlobalSpatialFamilyField NativeRelativeCriticalSwap.NativeLocalRateCutoff
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- All intermediate signed times give original parameters in the same
closed interval, in either orientation. -/
theorem intermediate_parameter {a b s t r : ℝ} (hs : s∈Icc a b) (ht : t∈Icc a b)
    (hr : r∈uIcc 0 (t-s)) : s+r∈Icc a b := by
  rcases le_total s t with h | h
  · rw [uIcc_of_le (sub_nonneg.mpr h)] at hr
    constructor <;> linarith [hs.1,ht.2,hr.1,hr.2]
  · rw [uIcc_of_ge (sub_nonpos.mpr h)] at hr
    constructor <;> linarith [ht.1,hs.2,hr.1,hr.2]

/-- TRUE raw producer. Build on a slightly larger compact arc first, so
boundary-valid uniqueness applies to an OPEN time interval containing both
endpoints of the requested CLOSED interval. -/
theorem actualMonotoneConnectorTarget_holds :
    actualMonotoneConnectorTarget (P:=P) (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ O hO hInt hReg a b delta gamma hArc
  have hsub : Icc ((a-delta/2)-delta/2) ((b+delta/2)+delta/2)⊆Icc (a-delta) (b+delta) := by
    intro t ht
    constructor <;> linarith [ht.1,ht.2]
  have hArc' : MonotoneArc g O (a-delta/2) (b+delta/2) (delta/2) gamma := by
    obtain ⟨J,hJ,hIJ,hgamma⟩ := hArc.smoothNear
    exact {
      ordered := by linarith [hArc.ordered,hArc.margin]
      margin := half_pos hArc.margin
      smoothNear := ⟨J,hJ,hsub.trans hIJ,hgamma⟩
      inside := fun t ht=>hArc.inside t (hsub ht)
      height := fun t ht=>hArc.height t (hsub ht) }
  obtain ⟨A',hm⟩ := exists_prescribed_interior_field D₀ hO hInt hReg hArc'
  have hcentral : Icc a b⊆Ioo (a-delta/2) (b+delta/2) := by
    intro t ht
    constructor <;> linarith [hArc.margin,ht.1,ht.2]
  let A : InteriorField g (gamma '' Icc a b) O := {
    V := A'.V
    smooth := A'.smooth
    compact := A'.compact
    support := A'.support
    N := A'.N
    openN := A'.openN
    contains := by
      rintro x ⟨t,ht,rfl⟩
      exact A'.contains ⟨t,⟨(hcentral ht).1.le,(hcentral ht).2.le⟩,rfl⟩
    subset := A'.subset
    unitNative := A'.unitNative
    unitFive := A'.unitFive
    endOpen := A'.endOpen
    openEnd := A'.openEnd
    containsEnds := A'.containsEnds
    zeroEnds := A'.zeroEnds }
  obtain ⟨F⟩ := exists_complete_corridor_flow A
  have hcurve : IsMIntegralCurveOn gamma A.V (Ioo (a-delta/2) (b+delta/2)) := by
    intro t ht
    have htc : t∈Icc (a-delta/2) (b+delta/2) := ⟨ht.1.le,ht.2.le⟩
    have hd := ((arc_smoothAt hArc' htc).mdifferentiableAt (by simp)).hasMFDerivAt
    apply (hd.congr_mfderiv ?_).hasMFDerivWithinAt
    rw [show A.V (gamma t)=mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t (1:ℝ) from hm t htc]
    apply ContinuousLinearMap.ext
    intro r
    convert (mfderiv 𝓘(ℝ,ℝ) nativeModel gamma t).map_smul (r:ℝ) (1:ℝ) using 1 <;> first | rfl | simp only [smul_eq_mul,mul_one]
  have horbit : ∀ s∈Icc a b,∀ t∈Icc a b,F.flow (t-s) (gamma s)=gamma t := by
    intro s hs t ht
    have hf : IsMIntegralCurve (fun r=>F.flow (r-s) (gamma s)) A.V := by
      simpa only [Function.comp_def,sub_eq_add_neg] using (F.integral (gamma s)).comp_add (-s)
    exact (integralCurveOn_Ioo_eqOn (hcentral hs) (A.smooth.of_le (by simp))
      hcurve (hf.isMIntegralCurveOn _) (by rw [sub_self,F.initial]) (hcentral ht)).symm
  refine ⟨A,F,(fun t ht=>hm t ⟨(hcentral ht).1.le,(hcentral ht).2.le⟩),horbit,?_,?_⟩
  · intro s hs t ht r hr
    have hmid := intermediate_parameter hs ht hr
    refine ⟨hmid,?_⟩
    simpa only [add_sub_cancel_left] using horbit s hs (s+r) hmid
  · exact fun x hx t=>fixed_on_endOpen A F x hx t

#print axioms actualMonotoneConnectorTarget_holds
end Poincare4D.MonotoneConnectorMain
