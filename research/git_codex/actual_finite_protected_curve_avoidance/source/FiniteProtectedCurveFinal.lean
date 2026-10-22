import FiniteCurveChoice
import CurveCleanConclusion
import GenericMasterStability
import MasterRelativeReplacement

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteProtectedCurveAvoidance
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualProtectedCurveAvoidance ActualFiniteSelfTransversality ActualGenericMasterStability
open FiniteNativePatchFamily CoreReembedding.WhitneyGeneralPosition

/-- Whole original finite protected-curve avoidance on one actual native4
master family. All cover/parameters are produced; no boundary-clean condition
is assumed. All earlier native general-position invariants remain true. -/
theorem finiteProtectedCurveAvoidanceTarget_holds : finiteProtectedCurveAvoidanceTarget := by
  intro X _ _ _ _ d hd S U hS hU himm hint htrans hno hprotected m c hc hcurve
  obtain ⟨n,D,_hcenters,hcover⟩ := exists_finite_original_curve_cover
    d hd S U hS hU himm hint hprotected c hc hcurve
  let e := curveMasterCharts D
  let ρ := curveMasterBumps D
  let B := curveMasterBuffers D
  let label := fun j=>(D j).curveIndex
  let A := fun j=>(D j).data.core
  let f := masterFamily e ρ d
  have hρ : ∀ j,ContDiff ℝ ∞ (ρ j) := fun j=>(D j).data.smooth
  have hB : ∀ j,IsCompact (B j) := fun j=>(D j).data.compact_source
  have hsupp : ∀ j,tsupport (ρ j)⊆B j := fun j=>(D j).data.support_buffer
  have hbound : ∀ j z,‖ρ j z‖≤1 := by
    intro j z
    change ‖(D j).data.bump z‖≤1
    rw [Real.norm_of_nonneg ((D j).data.bounds z).1]
    exact ((D j).data.bounds z).2
  have hchart : ∀ j,MapsTo d (B j) (e j).source := fun j=>(D j).data.source_safe
  obtain ⟨η,hη,ε,hε,hprefix,hball⟩ := genericMasterStabilityTarget_holds X n d hd
    e ρ hρ B hB hsupp hbound hchart S hS himm hint htrans hno
  have hjoint : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (ball 0 η ×ˢ univ) := by
    have h := hprefix ⟨n,Nat.lt_succ_self _⟩
    change ContMDiffOn (JointModel n) JFour ∞ (uncurry (prefixFamily e ρ d n)) _ at h
    rw [prefix_length] at h
    exact h
  have hcurrentChart : ∀ v : Parameters n,‖v‖<η → ∀ j,
      MapsTo (f v) (D j).data.sourceBuffer (D j).data.chart.source := by
    intro v hv j
    have h := (hball v hv).2.2.2.2.2 ⟨n,Nat.lt_succ_self _⟩ j
    change MapsTo (prefixFamily e ρ d n v) (B j) (e j).source at h
    rw [prefix_length] at h
    exact h
  let R := residualCurveRegion c S ε label A
  have hR : ∀ i,IsCompact (R i) := residualCurveRegion_compact c (fun i=>(hc i).continuous)
    S hS ε label A
  have hinit : ∀ i,CurveFreeOn d (c i) (R i) :=
    original_curve_residual_free d c S U hcurve label A hcover ε hε
  obtain ⟨v,hv,hfree⟩ := exists_finite_curve_clean_master_parameter d c hc U D η hη R hR
    hinit hjoint hcurrentChart
  let β := f v
  have hβ := master_slice_smooth e ρ d η hjoint v hv
  obtain ⟨hβrank,hβint,hβtrans,hβno,hβsep,_hβchart⟩ := hball v hv
  have hclean : ∀ i,∀ t∈Icc (0:ℝ) 1,∀ z∈S,β (c i t)=β z → c i t=z :=
    curve_clean_of_separation_and_processed β c S U hcurve ε label A hβsep hfree
  let C := ⋃ j,tsupport (ρ j)
  have hC : IsCompact C := isCompact_iUnion (fun j=>(D j).data.compact_support)
  have hCU : C⊆U := iUnion_subset (fun j=>(D j).data.support_permitted)
  have hzero : ∀ z,f 0 z=d z := fun z=>congrFun (ordered_zero e ρ d (List.finRange n)) z
  have hfixed : ∀ p z,z∉C → f p z=d z := by
    intro p z hz
    exact ordered_fixed e ρ d (List.finRange n) p z (fun j hj=>hz (mem_iUnion.mpr ⟨j,hj⟩))
  have hrel : RelativeReplacement d β U :=
    family_relative_replacement f d η hjoint hzero C U hC hCU hfixed v hv
  have hpairs := finiteTransverseSelfPairsTarget_holds X β hβ S hS hβrank hβint hβtrans
  exact ⟨β,hβ,hβrank,hβint,hβtrans,hβno,hrel,hclean,hpairs.2⟩

#print axioms finiteProtectedCurveAvoidanceTarget_holds
end Poincare4D.ActualFiniteProtectedCurveAvoidance
