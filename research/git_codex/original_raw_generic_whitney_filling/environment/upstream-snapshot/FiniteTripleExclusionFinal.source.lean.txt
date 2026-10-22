import FiniteTripleChoice
import FiniteTripleNoCoincidences
import TripleMasterRelative
import TripleMasterBall

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteTripleExclusion
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualLocalTripleExclusion
open FiniteNativePatchFamily ActualFiniteSelfTransversality ActualTripleMasterBall
open CoreReembedding.WhitneyGeneralPosition

/-- Original raw finite relative general-position theorem: all actual triple
points are removed, while native rank/interiority/self-transversality remain.
The finite packet and common ball are constructed, never assumed. -/
theorem finiteTripleExclusionTarget_holds : finiteTripleExclusionTarget := by
  intro X _ _ _ _ d hd S U hS hU himm hint htrans hprotected
  obtain ⟨n,center,D,_hcenter,hcover⟩ := exists_indexed_original_triple_data
    d hd S U hS hU himm hint htrans hprotected
  let e := packetCharts D
  let ρ := packetBumps D
  let B := packetBuffers D
  have hρ : ∀ j,ContDiff ℝ ∞ (ρ j) := by
    intro j
    change ContDiff ℝ ∞ (packetBumps D j)
    unfold packetBumps
    split_ifs
    · exact (D (packetIndex j)).smooth_left
    · exact (D (packetIndex j)).smooth_right
  have hB : ∀ j,IsCompact (B j) := fun j=>(D (packetIndex j)).compact_source
  have hsupp : ∀ j,tsupport (ρ j)⊆B j := by
    intro j
    change tsupport (packetBumps D j)⊆(D (packetIndex j)).sourceBuffer
    unfold packetBumps
    split_ifs
    · exact (D (packetIndex j)).support_left_buffer
    · exact (D (packetIndex j)).support_right_buffer
  have hbound : ∀ j z,‖ρ j z‖≤1 := by
    intro j z
    change ‖packetBumps D j z‖≤1
    unfold packetBumps
    split_ifs
    · rw [Real.norm_of_nonneg ((D (packetIndex j)).bounds z).1.1]
      exact ((D (packetIndex j)).bounds z).1.2
    · rw [Real.norm_of_nonneg ((D (packetIndex j)).bounds z).2.1]
      exact ((D (packetIndex j)).bounds z).2.2
  have hchart : ∀ j,MapsTo d (B j) (e j).source := fun j=>(D (packetIndex j)).source_safe
  obtain ⟨η,hη,ε,hε,hprefix,hball⟩ := tripleMasterBallTarget_holds X (n*2) d hd
    e ρ hρ B hB hsupp hbound hchart S hS himm hint htrans
  have hjoint : ContMDiffOn (JointModel (n*2)) JFour ∞
      (uncurry (masterFamily e ρ d)) (ball 0 η ×ˢ univ) := by
    have h := hprefix ⟨n*2,Nat.lt_succ_self _⟩
    change ContMDiffOn (JointModel (n*2)) JFour ∞
      (uncurry (prefixFamily e ρ d (n*2))) _ at h
    rw [prefix_length] at h
    exact h
  have hsmooth : ∀ v : Parameters (n*2),‖v‖<η →
      ContMDiff IPlane JFour ∞ (masterFamily e ρ d v) :=
    fun v hv=>master_slice_smooth e ρ d η hjoint v hv
  have hcurrentChart : ∀ v : Parameters (n*2),‖v‖<η → ∀ i,
      MapsTo (masterFamily e ρ d v) (D i).sourceBuffer (D i).chart.source := by
    intro v hv i
    have h := (hball v hv).2.2.2.2 ⟨n*2,Nat.lt_succ_self _⟩ (leftIndex i)
    change MapsTo (prefixFamily e ρ d (n*2) v)
      (packetBuffers D (leftIndex i)) (packetCharts D (leftIndex i)).source at h
    rw [prefix_length] at h
    have hBi : packetBuffers D (leftIndex i)=(D i).sourceBuffer :=
      congrArg (fun j=>(D j).sourceBuffer) (packetIndex_left i)
    have hei : packetCharts D (leftIndex i)=(D i).chart :=
      congrArg (fun j=>(D j).chart) (packetIndex_left i)
    rw [hBi,hei] at h
    exact h
  let A := fun i=>(D i).core
  let R := residualTripleRegion S ε A
  have hR : IsCompact R := residualTripleRegion_compact S hS ε A
  have hinit : TripleFreeOn d R := original_residual_triple_free d S A hcover ε hε
  obtain ⟨v,hv,hfree⟩ := exists_finite_triple_free_master_parameter
    d U center D η hη R hR hinit hsmooth hcurrentChart
  let β := masterFamily e ρ d v
  have hβ := hsmooth v hv
  obtain ⟨hβrank,hβinterior,hβtrans,hβsep,_hβchart⟩ := hball v hv
  have hrel : RelativeReplacement d β U :=
    triple_master_relative_replacement d U center D η hjoint v hv
  have hnotriple : selfTriples β S=∅ :=
    no_selfTriples_of_uniform_separation_and_processed β S ε A hβsep hfree
  have hpairs := finiteTransverseSelfPairsTarget_holds X β hβ S hS hβrank hβinterior hβtrans
  exact ⟨β,hβ,hβrank,hβinterior,hβtrans,hrel,hnotriple,hpairs.2⟩

#print axioms finiteTripleExclusionTarget_holds
end Poincare4D.ActualFiniteTripleExclusion
