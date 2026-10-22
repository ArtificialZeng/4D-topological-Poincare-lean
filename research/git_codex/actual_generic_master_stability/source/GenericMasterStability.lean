import GenericMasterStabilityTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGenericMasterStability
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualLocalPairTransversality
open FiniteNativePatchFamily ActualTripleMasterBall ActualLocalTripleExclusion
open ActualFiniteTripleExclusion CoreReembedding.WhitneyGeneralPosition

/-- Openness of the actual no-triple condition for this SAME finite family.
Compactness is used only AFTER a common uniform near-diagonal radius is fixed. -/
theorem genericMasterStabilityTarget_holds : genericMasterStabilityTarget := by
  intro X _ _ _ _ n d hd e ρ hρ B hB hsupp hbound hchart S hS himm hint htrans htriple
  obtain ⟨η₀,hη₀,ε,hε,hjoint,hgood⟩ := tripleMasterBallTarget_holds X n d hd e ρ hρ B hB
    hsupp hbound hchart S hS himm hint htrans
  have hzero : masterFamily e ρ d 0=d := by
    obtain ⟨hz,_⟩ := finiteNativePatchFamilyTarget_holds n X d hd e ρ hρ B hB hsupp hbound hchart
    exact funext hz
  have hm : ContMDiffOn (JointModel n) JFour ∞ (uncurry (masterFamily e ρ d))
      (ball 0 η₀ ×ˢ univ) := by
    have h := hjoint ⟨n,Nat.lt_succ_self n⟩
    change ContMDiffOn (JointModel n) JFour ∞ (uncurry (prefixFamily e ρ d n)) _ at h
    rw [prefix_length] at h
    exact h
  have hc (z : ℂ) : ContinuousAt (uncurry (masterFamily e ρ d)) (0,z) :=
    (hm.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨by simpa only [mem_ball,dist_self] using hη₀,mem_univ z⟩)).continuousAt
  let K := separatedTripleRegion S ε
  have hK : IsCompact K := separatedTripleRegion_compact S hS ε
  have hfree : TripleFreeOn (masterFamily e ρ d 0) K := by
    rw [hzero]
    intro q hq heq
    have hab : q.1≠q.2.1 := by
      intro h
      have ht := hq.2.1
      rw [h,dist_self] at ht
      exact (not_le_of_gt hε) ht
    have hac : q.1≠q.2.2 := by
      intro h
      have ht := hq.2.2.1
      rw [h,dist_self] at ht
      exact (not_le_of_gt hε) ht
    have hbc : q.2.1≠q.2.2 := by
      intro h
      have ht := hq.2.2.2
      rw [h,dist_self] at ht
      exact (not_le_of_gt hε) ht
    have hmem : q∈selfTriples d S := ⟨hq.1.1,hq.1.2.1,hq.1.2.2,hab,hac,hbc,heq⟩
    simp only [htriple,mem_empty_iff_false] at hmem
  obtain ⟨V,hVo,h0V,hV⟩ := exists_open_triple_free_parameter_tube (masterFamily e ρ d) K hK
    (fun q _ => ⟨hc q.1,hc q.2.1,hc q.2.2⟩) hfree
  have hball : (0 : Parameters n) ∈ ball 0 η₀ := by simpa using hη₀
  obtain ⟨η,hη,hηsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hball)
      (hVo.mem_nhds h0V))
  have hb (v : Parameters n) (hv : ‖v‖<η) : ‖v‖<η₀ ∧ v∈V := by
    have h := hηsub (by simpa only [mem_ball,dist_zero_right] using hv)
    exact ⟨by simpa only [mem_ball,dist_zero_right] using h.1,h.2⟩
  refine ⟨η,hη,ε,hε,?_,?_⟩
  · intro k
    exact (hjoint k).mono (prod_mono (fun v hv => by
      simpa only [mem_ball,dist_zero_right] using (hb v (by
        simpa only [mem_ball,dist_zero_right] using hv)).1) subset_rfl)
  · intro v hv
    have hg := hgood v (hb v hv).1
    have hnt : selfTriples (masterFamily e ρ d v) S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      have hab : ε≤dist q.1 q.2.1 := le_of_not_gt (fun h => hq.2.2.2.1
        (hg.2.2.2.1 q.1 hq.1 q.2.1 hq.2.1 h hq.2.2.2.2.2.2.1))
      have hac : ε≤dist q.1 q.2.2 := le_of_not_gt (fun h => hq.2.2.2.2.1
        (hg.2.2.2.1 q.1 hq.1 q.2.2 hq.2.2.1 h hq.2.2.2.2.2.2.2))
      have hbc : ε≤dist q.2.1 q.2.2 := le_of_not_gt (fun h => hq.2.2.2.2.2.1
        (hg.2.2.2.1 q.2.1 hq.2.1 q.2.2 hq.2.2.1 h
          (hq.2.2.2.2.2.2.1.symm.trans hq.2.2.2.2.2.2.2)))
      exact hV v (hb v hv).2 q ⟨⟨hq.1,hq.2.1,hq.2.2.1⟩,hab,hac,hbc⟩
        ⟨hq.2.2.2.2.2.2.1,hq.2.2.2.2.2.2.2⟩
    exact ⟨hg.1,hg.2.1,hg.2.2.1,hnt,hg.2.2.2⟩
end Poincare4D.ActualGenericMasterStability
#print axioms Poincare4D.ActualGenericMasterStability.genericMasterStabilityTarget_holds
