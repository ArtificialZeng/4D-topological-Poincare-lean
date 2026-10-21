import NativeLocalRateFlow

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateCancel
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeHighPairTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b a₁ a₂ : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))} {p q : CappedCylinder (U:Set P)}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeLocalRateTargets NativeLocalRateFlowTargets NativeLocalRateFlow
open NativePairRestrictionCore NativeFiniteDisjointCancelTargets

/-- TRUE CP3: actual normalization and full positive-time-change transfer
remove the old OTHER-BALL clearance premise before real cancellation.
Original g/W, selected charts/rm, and the original end functions are retained. -/
theorem nativeLocalRateCancelOriginalTarget_holds :
    nativeLocalRateCancelOriginalTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
      (a₁:=a₁) (a₂:=a₂) (crit:=crit) (p:=p) (q:=q) (f₀:=f₀) (f₁:=f₁) := by
  intro D₀ hg hM D F hp hq ha hcut hb hpImage hqImage hcentre eps heps good hchart gap
  obtain ⟨lam,B,Dp,Fp,N⟩ := nativeLocalRateFlowTarget_holds hg hM D F hp hq ha hcut hb hpImage hqImage hcentre
  let data : RawCancelPair (U:=U) g a₁ a₂ := {
    p := p
    q := q
    D := Dp
    F := Fp
    hp := by simp
    hq := by simp
    ε := eps
    hε := heps
    good := (N.good eps (by simp) (by simp)).mpr good
    chart := by
      intro r hr
      let hrold := pair_mem hp hq hr
      rw [(N.normalized.charts r hr hrold).1,(N.normalized.charts r hr hrold).2]
      exact hchart r hrold (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hr)
    gap := gap }
  obtain ⟨h,hm,hs,hn,O,hO,hends,heq⟩ := NativeOpenEndPair.nativeOpenEndPairTarget_holds a₁ a₂ data hg
  have H : WindowResult g h a₁ a₂ := ⟨hm,hs,hn,O,hO,hends,heq⟩
  have S := NativeHighPairPreservation.survivorResult_of_window hg N.normalized.strip H
  exact ⟨h,H,S,⟨NativeHighPairPreservation.originalData_of_window D₀ H S O hO hends heq⟩⟩

#print axioms nativeLocalRateCancelOriginalTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeLocalRateCancel
