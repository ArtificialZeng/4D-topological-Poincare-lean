import ARCJoinedTipsTraces
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

/-- A continuous curve at a real endpoint is in the same neighborhood
at some strictly positive displacement. -/
private theorem enter_after {M : Type*} [TopologicalSpace M] {f : ℝ → M} {a b : ℝ}
    {V : Set M} (hf : ContinuousAt f a) (hV : IsOpen V) (ha : f a ∈ V) (hab : a < b) :
    ∃ t ∈ Ioo a b, f t ∈ V := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hf.preimage_mem_nhds (hV.mem_nhds ha))
  let d := min r (b-a) / 2
  have hd : 0 < d := half_pos (lt_min hr (sub_pos.mpr hab))
  have hdr : d < r := (half_lt_self (lt_min hr (sub_pos.mpr hab))).trans_le (min_le_left _ _)
  have hdb : d < b-a := (half_lt_self (lt_min hr (sub_pos.mpr hab))).trans_le (min_le_right _ _)
  refine ⟨a+d,⟨by linarith,by linarith⟩,hsub ?_⟩
  rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos hd]
  exact hdr

/-- An open neighborhood of the initial endpoint contains an actual path
point at a strictly interior time before one half. -/
private theorem enter_near_zero {M : Type*} [TopologicalSpace M]
    {f : unitInterval → M} {V : Set M}
    (hf : Continuous f) (hV : IsOpen V) (h0 : f 0 ∈ V) :
    ∃ t : unitInterval, 0 < (t : ℝ) ∧ (t : ℝ) < 1/2 ∧ f t ∈ V := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (hf.continuousAt.preimage_mem_nhds (hV.mem_nhds h0))
  let d := min r (1/2 : ℝ) / 2
  have hdmin : 0 < min r (1/2 : ℝ) := lt_min hr (by norm_num)
  have hd : 0 < d := half_pos hdmin
  have hdr : d < r := (half_lt_self hdmin).trans_le (min_le_left _ _)
  have hdhalf : d < 1/2 := (half_lt_self hdmin).trans_le (min_le_right _ _)
  let t : unitInterval := ⟨d,⟨hd.le,by linarith⟩⟩
  refine ⟨t,hd,hdhalf,hsub ?_⟩
  change dist d (0:ℝ) < r
  rwa [Real.dist_eq,sub_zero,abs_of_pos hd]

/-- Join the tips of the arbitrary supplied seed and collar in the actual
exterior, by two local joins and three pieces of the given traces. -/
theorem joinedTipsTarget_holds : JoinedTipsTarget U := by
  intro X N A B C
  obtain ⟨⟨V,hV,hVs,_,hVjoin⟩,⟨T,hT,hTt,_,hTjoin⟩⟩ := request_outer_neighborhoods N A
  let γ := liftedRequestPath A
  have hγ0 : γ 0 ∈ V := by rw [γ.source]; exact hVs
  have hγ1 : γ 1 ∈ T := by rw [γ.target]; exact hTt
  obtain ⟨t,ht₀,htHalf,htV⟩ := enter_near_zero γ.continuous hV hγ0
  have hrev0 : (γ ∘ unitInterval.symm) 0 ∈ T := by
    simpa only [Function.comp_apply,unitInterval.symm_zero] using hγ1
  obtain ⟨v,hv₀,hvHalf,hvT⟩ := enter_near_zero
    (γ.continuous.comp unitInterval.continuous_symm) hT hrev0
  let u := unitInterval.symm v
  have huT : γ u ∈ T := hvT
  have huHalf : (1/2 : ℝ) < (u:ℝ) := by
    rw [show (u:ℝ) = 1-(v:ℝ) from unitInterval.coe_symm_eq v]
    linarith
  have hu₁ : (u:ℝ) < 1 := by
    rw [show (u:ℝ) = 1-(v:ℝ) from unitInterval.coe_symm_eq v]
    linarith
  have ht₀' : (0:unitInterval) < t := ht₀
  have htu : t < u := htHalf.trans huHalf
  have hu₁' : u < (1:unitInterval) := hu₁
  have htO : γ t ∈ exterior A :=
    liftedRequestPath_exterior A t (ne_of_gt ht₀') (ne_of_lt (htu.trans hu₁'))
  have huO : γ u ∈ exterior A :=
    liftedRequestPath_exterior A u (ne_of_gt (ht₀'.trans htu)) (ne_of_lt hu₁')
  have hBs : seedTrace B (-1) ∈ V := by rw [seedTrace_source]; exact hVs
  obtain ⟨s,hs,hsV⟩ := enter_after (seedTrace_continuous B).continuousAt hV hBs
    (show (-1:ℝ) < 1 by norm_num)
  have hsO := seedTrace_exterior B hs.1 hs.2.le
  have hC0 : C.axis 0 ∈ T := by rw [supplied_axis_target]; exact hTt
  have hCc : ContinuousAt C.axis 0 :=
    (supplied_axis_continuousOn C).continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [C.positive],by linarith [C.positive]⟩)
  obtain ⟨q,hq,hqT⟩ := enter_after hCc hT hC0 (show 0 < 3*C.ε by linarith [C.positive])
  have hqO := supplied_axis_exterior C hq.1 hq.2.le
  exact (seedTip_joined_trace B hs.1 hs.2.le).trans
    ((hVjoin _ hsV _ htV hsO htO).trans
      ((liftedRequestPath_joined A t u ht₀' htu.le hu₁').trans
        ((hTjoin _ huT _ hqT huO hqO).trans (supplied_axis_joined_tip C hq.1 hq.2.le))))

/-- Apply the existing neat orbit consumer to the actual supplied tips. -/
theorem neat_reach_for_request {X : Set (W U)} {A : ArcRequest X}
    (N : NeatFrontier U X) (B : Seed N A) (C : TargetCollar N A) :
    ∃ ms : List (ChartMove A), composite ms B.tip = C.axis (3*C.ε) :=
  neat_reach_of_joinedTips N B C (joinedTipsTarget_holds N A B C)

/-- Discharge the joined-tip input of the original neat arc-site consumer. -/
theorem arcSiteLeaf_of_end_connector_assembly
    (he : EndTarget U) (hc : ConnectorTarget U) (ha : AssemblyTarget U) : ArcSiteLeaf U :=
  arcSiteLeaf_of_neat_transport joinedTipsTarget_holds he hc ha
end Poincare4D.H1.Handle.H1I2.ARCTransport
