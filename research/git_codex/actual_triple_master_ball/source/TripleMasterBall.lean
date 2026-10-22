import NativeTransverseStability

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTripleMasterBall
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualLocalPairTransversality
open FiniteNativePatchFamily ParametricNativeRank CoreReembedding.WhitneyGeneralPosition

theorem tripleMasterBallTarget_holds : tripleMasterBallTarget := by
  intro X _ _ _ _ n d hd e ρ hρ B hB hsupp hbound hchart S hS himm hint htrans
  obtain ⟨hzero,_hfixed,W,hWo,h0W,hsm,_hfuture,_htarget⟩ :=
    finiteNativePatchFamilyTarget_holds n X d hd e ρ hρ B hB hsupp hbound hchart
  have hm : ContMDiffOn (JointModel n) JFour ∞ (uncurry (masterFamily e ρ d)) (W ×ˢ univ) := by
    have h := hsm ⟨n,Nat.lt_succ_self n⟩
    change ContMDiffOn (JointModel n) JFour ∞ (uncurry (prefixFamily e ρ d n)) _ at h
    rw [prefix_length] at h
    exact h
  have hfun : masterFamily e ρ d 0=d := funext hzero
  have hm0 (x : ℂ) : ContMDiffAt (JointModel n) JFour ∞
      (uncurry (masterFamily e ρ d)) (0,x) :=
    hm.contMDiffAt ((hWo.prod isOpen_univ).mem_nhds ⟨h0W,mem_univ x⟩)
  have him0 : ∀ z∈S, Injective (mfderiv IPlane JFour (masterFamily e ρ d 0) z) := by
    rw [hfun]
    exact himm
  have hrank := parametric_rank_stability (masterFamily e ρ d) S hS
    (fun x _ => by
      rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact (hm0 x).of_le (by simp : (1 : ℕ∞ω)≤∞)) him0
  obtain ⟨V,hVo,h0V,ε,hε,hsep,hfuture⟩ := exists_master_uniform_near_diagonal
    d hd e ρ hρ B hB hsupp hbound hchart S hS himm hint
  let K : Set (ℂ × ℂ) := (S ×ˢ S)∩{p | ε≤dist p.1 p.2}
  have hK : IsCompact K := (hS.prod hS).inter_right
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have hf : ∀ q∈K, ContMDiffAt (𝓘(ℝ,Parameters n).prod (IPlane.prod IPlane)) JFour 1
      (uncurry (fun (v : Parameters n) (p : ℂ × ℂ) => masterFamily e ρ d v p.1)) (0,q) := by
    intro q _
    have hm1 : ContMDiffAt (𝓘(ℝ,Parameters n).prod IPlane) JFour 1
        (uncurry (masterFamily e ρ d)) (0,q.1) := by
      rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact (hm0 q.1).of_le (by norm_num : (1 : ℕ∞ω)≤∞)
    have hm2 : ContMDiffAt (𝓘(ℝ,Parameters n).prod (IPlane.prod IPlane))
        (𝓘(ℝ,Parameters n).prod IPlane) 1
        (fun z : Parameters n × (ℂ × ℂ) => (z.1,z.2.1)) (0,q) :=
      contMDiffAt_fst.prodMk contMDiffAt_snd.fst
    exact hm1.comp (0,q) hm2
  have hg : ∀ q∈K, ContMDiffAt (𝓘(ℝ,Parameters n).prod (IPlane.prod IPlane)) JFour 1
      (uncurry (fun (v : Parameters n) (p : ℂ × ℂ) => masterFamily e ρ d v p.2)) (0,q) := by
    intro q _
    have hm1 : ContMDiffAt (𝓘(ℝ,Parameters n).prod IPlane) JFour 1
        (uncurry (masterFamily e ρ d)) (0,q.2) := by
      rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact (hm0 q.2).of_le (by norm_num : (1 : ℕ∞ω)≤∞)
    have hm2 : ContMDiffAt (𝓘(ℝ,Parameters n).prod (IPlane.prod IPlane))
        (𝓘(ℝ,Parameters n).prod IPlane) 1
        (fun z : Parameters n × (ℂ × ℂ) => (z.1,z.2.2)) (0,q) :=
      contMDiffAt_fst.prodMk contMDiffAt_snd.snd
    exact hm1.comp (0,q) hm2
  have hreg : NativePairSurjectiveOn (masterFamily e ρ d 0) K := by
    rw [hfun]
    exact native_pair_surjective_on_separated d hd S htrans ε hε
  have hstable : ∀ᶠ v in 𝓝 (0 : Parameters n), NativePairSurjectiveOn (masterFamily e ρ d v) K :=
    DifferentialGeometry.Topology.eventually_surjective_mfderiv_sub_at_coincidences_on_isCompact
      (by simp [Module.finrank_prod]) hK hf hg hreg
  have hopen : IsOpen (JFour.interior X) := JFour.isOpen_interior (n:=∞) (by simp)
  obtain ⟨T,hTo,h0T,hintT⟩ := compact_parameter_open_tube
    (uncurry (masterFamily e ρ d)) S hS (JFour.interior X) hopen
    (fun x _ => (hm0 x).continuousAt) (by
      intro x hx
      change JFour.IsInteriorPoint (masterFamily e ρ d 0 x)
      rw [hfun]
      exact hint x hx)
  have hgood : ∀ᶠ v : Parameters n in 𝓝 0,
      v∈W ∧ v∈V ∧ v∈T ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour (masterFamily e ρ d v) z)) ∧
      NativePairSurjectiveOn (masterFamily e ρ d v) K := by
    filter_upwards [hWo.mem_nhds h0W,hVo.mem_nhds h0V,hTo.mem_nhds h0T,hrank,hstable]
      with v hvW hvV hvT hvR hvS
    exact ⟨hvW,hvV,hvT,hvR,hvS⟩
  obtain ⟨η,hη,hηgood⟩ := Metric.eventually_nhds_iff.mp hgood
  have hb (v : Parameters n) (hv : ‖v‖<η) := hηgood (by simpa only [dist_zero_right] using hv)
  refine ⟨η,hη,ε,hε,?_,?_⟩
  · intro k
    exact (hsm k).mono (prod_mono (fun v hv =>
      (hb v (by simpa only [mem_ball,dist_zero_right] using hv)).1) subset_rfl)
  · intro v hv
    have h := hb v hv
    have hβ : ContMDiff IPlane JFour ∞ (masterFamily e ρ d v) := by
      intro x
      have hmV : ContMDiffAt (JointModel n) JFour ∞
          (uncurry (masterFamily e ρ d)) (v,x) :=
        hm.contMDiffAt ((hWo.prod isOpen_univ).mem_nhds ⟨h.1,mem_univ x⟩)
      have hmV' : ContMDiffAt (𝓘(ℝ,Parameters n).prod IPlane) JFour ∞
          (uncurry (masterFamily e ρ d)) (v,x) := by
        rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
        exact hmV
      exact hmV'.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
    have hs := hsep v h.2.1
    have hc := native_complementary_of_surjective (masterFamily e ρ d v) hβ K h.2.2.2.2
    have ht : NativeSelfTransverse (masterFamily e ρ d v) S := by
      intro x hx y hy hne heq
      have hdist : ε≤dist x y := le_of_not_gt (fun hxy => hne (hs x hx y hy hxy heq))
      exact (hc (x,y) ⟨⟨hx,hy⟩,hdist⟩ heq).2.2
    exact ⟨h.2.2.2.1,hintT v h.2.2.1,ht,hs,hfuture v h.2.1⟩

end Poincare4D.ActualTripleMasterBall
#print axioms Poincare4D.ActualTripleMasterBall.tripleMasterBallTarget_holds
