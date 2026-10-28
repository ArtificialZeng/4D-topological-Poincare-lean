import ControlledTripleTarget
import CrossOpenMain
import ControlledFamilyHomotopy
import FiniteTripleChoice
import FiniteTripleNoCoincidences
import TripleMasterRelative
import TripleMasterBall

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualControlledTripleExclusion
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualControlledSelfTransversality
open ActualCrossPreparationOpenControl (eventually_compact_open_constraint_parameters)
open FiniteNativePatchFamily ActualFiniteSelfTransversality ActualTripleMasterBall
open CoreReembedding.WhitneyGeneralPosition

/-- Keep the actual finite triple master and choose its triple-free parameter
inside one positive ball that preserves EVERY caller compact-open constraint.
The SAME parameter/radial homotopy supplies actual all-time controlled output. -/
theorem controlledTripleExclusionTarget_holds : controlledTripleExclusionTarget := by
  intro X _ _ _ _ d hd S U hS hU himm hint htrans hprotected ι _ Bs Os hBs hOs hdBsOs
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
  have hzero : ∀ z,masterFamily e ρ d 0 z=d z :=
    fun z=>congrFun (ordered_zero e ρ d (List.finRange (n*2))) z
  have hopen : ∀ᶠ v : Parameters (n*2) in 𝓝 0,
      ∀ j,MapsTo (masterFamily e ρ d v) (Bs j) (Os j) := by
    apply Filter.eventually_all.mpr
    intro j
    apply eventually_compact_open_constraint_parameters (masterFamily e ρ d) 0
      (Bs j) (hBs j) (Os j) (hOs j)
    · intro z _
      exact (hjoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨mem_ball_self hη,mem_univ z⟩)).continuousAt
    · intro z hz
      rw [hzero]
      exact hdBsOs j hz
  obtain ⟨θ,hθ,hopenθ⟩ := Metric.eventually_nhds_iff.mp hopen
  let ζ := min η θ
  have hζ : 0<ζ := lt_min hη hθ
  have hsmall (v : Parameters (n*2)) (hv : ‖v‖<ζ) : ‖v‖<η :=
    hv.trans_le (min_le_left _ _)
  have hsmooth : ∀ v : Parameters (n*2),‖v‖<ζ →
      ContMDiff IPlane JFour ∞ (masterFamily e ρ d v) :=
    fun v hv=>master_slice_smooth e ρ d η hjoint v (hsmall v hv)
  have hcurrentChart : ∀ v : Parameters (n*2),‖v‖<ζ → ∀ i,
      MapsTo (masterFamily e ρ d v) (D i).sourceBuffer (D i).chart.source := by
    intro v hv i
    have h := (hball v (hsmall v hv)).2.2.2.2 ⟨n*2,Nat.lt_succ_self _⟩ (leftIndex i)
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
    d U center D ζ hζ R hR hinit hsmooth hcurrentChart
  let β := masterFamily e ρ d v
  have hβ := hsmooth v hv
  obtain ⟨hβrank,hβinterior,hβtrans,hβsep,_hβchart⟩ := hball v (hsmall v hv)
  have hrel : RelativeReplacement d β U :=
    triple_master_relative_replacement d U center D η hjoint v (hsmall v hv)
  have hnotriple : selfTriples β S=∅ :=
    no_selfTriples_of_uniform_separation_and_processed β S ε A hβsep hfree
  have hpairs := finiteTransverseSelfPairsTarget_holds X β hβ S hS hβrank hβinterior hβtrans
  let C := ⋃ j,tsupport (ρ j)
  have hC : IsCompact C := isCompact_iUnion (fun j=>(packetBumps_compact D j).isCompact)
  have hCU : C⊆U := iUnion_subset (fun j=>packetBumps_permitted D j)
  have hfixed : ∀ w z,z∉C → masterFamily e ρ d w z=d z := by
    intro w z hz
    exact ordered_fixed e ρ d (List.finRange (n*2)) w z
      (fun j hj=>hz (mem_iUnion.mpr ⟨j,hj⟩))
  have hjζ : ContinuousOn (uncurry (masterFamily e ρ d))
      (ball 0 ζ ×ˢ (univ : Set ℂ)) :=
    hjoint.continuousOn.mono
      (Set.prod_mono (ball_subset_ball (min_le_left η θ)) (Subset.refl _))
  have hcontrol : ∀ w : Parameters (n*2),‖w‖<ζ →
      ∀ j,MapsTo (masterFamily e ρ d w) (Bs j) (Os j) := by
    intro w hw
    exact hopenθ (by simpa only [dist_zero_right] using hw.trans_le (min_le_right η θ))
  obtain ⟨H,hEnds,hFixedH,hControlH⟩ := family_controlled_homotopy
    (masterFamily e ρ d) d ζ hjζ hzero C hfixed Bs Os hcontrol v hv
  refine ⟨β,hβ,hβrank,hβinterior,hrel,hβtrans,hnotriple,
    hpairs.2.1,hpairs.2.2.1,hpairs.2.2.2,C,hC,hCU,?_,H,hEnds,hFixedH,hControlH⟩
  intro z hz
  filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hz] with w hw
  exact hfixed v w hw

#print axioms controlledTripleExclusionTarget_holds
end Poincare4D.ActualControlledTripleExclusion
