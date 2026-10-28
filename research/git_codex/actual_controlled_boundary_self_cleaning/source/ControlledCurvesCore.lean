import ControlledProtectedCurvesTarget
import CrossOpenMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualControlledBoundarySelfCleaning
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualProtectedCurveAvoidance ActualFiniteSelfTransversality ActualGenericMasterStability
open FiniteNativePatchFamily CoreReembedding.WhitneyGeneralPosition
open ActualFiniteProtectedCurveAvoidance ActualControlledSelfTransversality
open ActualCrossPreparationOpenControl (eventually_compact_open_constraint_parameters)

/-- SAME actual finite protected-curve master, with a smaller parameter ball
controlling all supplied compact images AND the chosen entire compact support
at every time. No second perturbation is used after cleanliness is attained. -/
theorem controlledProtectedCurvesTarget_holds : controlledProtectedCurvesTarget := by
  intro X _ _ _ _ d hd S U hS hU himm hint htrans hno hprotected m c hc hcurve
    A hA hdUA ι _ Bs Os hBs hOs hdBsOs
  obtain ⟨n,D,_hcenters,hcover⟩ := exists_finite_original_curve_cover
    d hd S U hS hU himm hint hprotected c hc hcurve
  let e := curveMasterCharts D
  let ρ := curveMasterBumps D
  let Bbuf := curveMasterBuffers D
  let label := fun j=>(D j).curveIndex
  let Acore := fun j=>(D j).data.core
  let f := masterFamily e ρ d
  have hρ : ∀ j,ContDiff ℝ ∞ (ρ j) := fun j=>(D j).data.smooth
  have hB : ∀ j,IsCompact (Bbuf j) := fun j=>(D j).data.compact_source
  have hsupp : ∀ j,tsupport (ρ j)⊆Bbuf j := fun j=>(D j).data.support_buffer
  have hbound : ∀ j z,‖ρ j z‖≤1 := by
    intro j z
    change ‖(D j).data.bump z‖≤1
    rw [Real.norm_of_nonneg ((D j).data.bounds z).1]
    exact ((D j).data.bounds z).2
  have hchart : ∀ j,MapsTo d (Bbuf j) (e j).source := fun j=>(D j).data.source_safe
  obtain ⟨η,hη,ε,hε,hprefix,hball⟩ := genericMasterStabilityTarget_holds X n d hd
    e ρ hρ Bbuf hB hsupp hbound hchart S hS himm hint htrans hno
  have hjoint : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (ball 0 η ×ˢ univ) := by
    have h := hprefix ⟨n,Nat.lt_succ_self _⟩
    change ContMDiffOn (JointModel n) JFour ∞ (uncurry (prefixFamily e ρ d n)) _ at h
    rw [prefix_length] at h
    exact h
  let C := ⋃ j,tsupport (ρ j)
  have hC : IsCompact C := isCompact_iUnion (fun j=>(D j).data.compact_support)
  have hCU : C⊆U := iUnion_subset (fun j=>(D j).data.support_permitted)
  have hzero : ∀ z,f 0 z=d z := fun z=>congrFun (ordered_zero e ρ d (List.finRange n)) z
  have hfixed : ∀ p z,z∉C → f p z=d z := by
    intro p z hz
    exact ordered_fixed e ρ d (List.finRange n) p z (fun j hj=>hz (mem_iUnion.mpr ⟨j,hj⟩))
  let Ks : Option ι → Set ℂ := fun j => match j with | none => C | some i => Bs i
  let Vs : Option ι → Set X := fun j => match j with | none => A | some i => Os i
  have hKs : ∀ j,IsCompact (Ks j) := by
    intro j
    cases j with
    | none => exact hC
    | some i => exact hBs i
  have hVs : ∀ j,IsOpen (Vs j) := by
    intro j
    cases j with
    | none => exact hA
    | some i => exact hOs i
  have hInitial : ∀ j,MapsTo d (Ks j) (Vs j) := by
    intro j
    cases j with
    | none => exact fun _ hz => hdUA (hCU hz)
    | some i => exact hdBsOs i
  have hopen : ∀ᶠ w : Parameters n in 𝓝 0, ∀ j,MapsTo (f w) (Ks j) (Vs j) := by
    apply Filter.eventually_all.mpr
    intro j
    apply eventually_compact_open_constraint_parameters f 0 (Ks j) (hKs j) (Vs j) (hVs j)
    · intro z _
      exact (hjoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨mem_ball_self hη,mem_univ z⟩)).continuousAt
    · intro z hz
      rw [hzero]
      exact hInitial j hz
  obtain ⟨θ,hθ,hopenθ⟩ := Metric.eventually_nhds_iff.mp hopen
  let ζ := min η θ
  have hζ : 0<ζ := lt_min hη hθ
  have hsmall (w : Parameters n) (hw : ‖w‖<ζ) : ‖w‖<η := hw.trans_le (min_le_left _ _)
  have hjointζ : ContMDiffOn (JointModel n) JFour ∞ (uncurry f) (ball 0 ζ ×ˢ univ) :=
    hjoint.mono (Set.prod_mono (ball_subset_ball (min_le_left η θ)) (Subset.refl _))
  have hcurrentChart : ∀ v : Parameters n,‖v‖<ζ → ∀ j,
      MapsTo (f v) (D j).data.sourceBuffer (D j).data.chart.source := by
    intro v hv j
    have h := (hball v (hsmall v hv)).2.2.2.2.2 ⟨n,Nat.lt_succ_self _⟩ j
    change MapsTo (prefixFamily e ρ d n v) (Bbuf j) (e j).source at h
    rw [prefix_length] at h
    exact h
  let R := residualCurveRegion c S ε label Acore
  have hR : ∀ i,IsCompact (R i) := residualCurveRegion_compact c (fun i=>(hc i).continuous)
    S hS ε label Acore
  have hinit : ∀ i,CurveFreeOn d (c i) (R i) :=
    original_curve_residual_free d c S U hcurve label Acore hcover ε hε
  obtain ⟨v,hv,hfree⟩ := exists_finite_curve_clean_master_parameter d c hc U D ζ hζ R hR
    hinit hjointζ hcurrentChart
  let β := f v
  have hβ := master_slice_smooth e ρ d η hjoint v (hsmall v hv)
  obtain ⟨hβrank,hβint,hβtrans,hβno,hβsep,_hβchart⟩ := hball v (hsmall v hv)
  have hclean : ∀ i,∀ t∈Icc (0:ℝ) 1,∀ z∈S,β (c i t)=β z → c i t=z :=
    curve_clean_of_separation_and_processed β c S U hcurve ε label Acore hβsep hfree
  have hrel : RelativeReplacement d β U :=
    family_relative_replacement f d η hjoint hzero C U hC hCU hfixed v (hsmall v hv)
  have hpairs := finiteTransverseSelfPairsTarget_holds X β hβ S hS hβrank hβint hβtrans
  have hcontrol : ∀ w : Parameters n, ‖w‖<ζ → ∀ j,MapsTo (f w) (Ks j) (Vs j) := by
    intro w hw
    exact hopenθ (by simpa only [dist_zero_right] using hw.trans_le (min_le_right η θ))
  obtain ⟨H,hEnds,hFixedH,hControlH⟩ := family_controlled_homotopy
    f d ζ hjointζ.continuousOn hzero C hfixed Ks Vs hcontrol v hv
  refine ⟨β,?_,hclean⟩
  refine ⟨hβ,hβrank,hβint,hβtrans,hβno,hrel,hpairs.2.1,hpairs.2.2.1,hpairs.2.2.2,
    C,hC,hCU,?_,H,hEnds,hFixedH,?_,?_⟩
  · intro z hz
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hz] with w hw
    exact hfixed v w hw
  · intro t
    exact hControlH t none
  · intro t j
    exact hControlH t (some j)

end Poincare4D.ActualControlledBoundarySelfCleaning
#print axioms Poincare4D.ActualControlledBoundarySelfCleaning.controlledProtectedCurvesTarget_holds
