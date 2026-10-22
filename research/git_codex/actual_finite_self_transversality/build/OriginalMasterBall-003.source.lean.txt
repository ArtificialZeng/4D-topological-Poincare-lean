import OriginalPairPacket
import FiniteMasterNearDiagonal
import ParametricRankConsumers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteSelfTransversality
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualRelativePairCover FiniteNativePatchFamily ParametricNativeRank
open CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- On the SAME actual finite master family, select one ball preserving the
native rank, native interior image, all future chart-source constraints, and
one uniform near-diagonal separation scale. The residual is chosen later. -/
theorem exists_original_master_ball {n : ℕ}
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (hS : IsCompact S)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (center : Fin n → ℂ × ℂ) (data : ∀ i, PairCoverData d U (center i)) :
    let e := fun i => nativeInteriorChart (d (center i).1)
    let ρ := fun i => (data i).bump
    let B := fun i => (data i).sourceBuffer
    ∃ η : ℝ, 0<η ∧ ∃ ε : ℝ, 0<ε ∧
      (∀ k : Fin (n+1), ContMDiffOn (JointModel n) JFour ∞
        (uncurry (prefixFamily e ρ d k.val)) (ball 0 η ×ˢ univ)) ∧
      ∀ v : Parameters n, ‖v‖<η →
        (∀ z∈S, Injective (mfderiv IPlane JFour (masterFamily e ρ d v) z)) ∧
        (∀ z∈S, JFour.IsInteriorPoint (masterFamily e ρ d v z)) ∧
        (∀ x∈S, ∀ y∈S, dist x y<ε →
          masterFamily e ρ d v x=masterFamily e ρ d v y → x=y) ∧
        ∀ k : Fin (n+1), ∀ j, MapsTo (prefixFamily e ρ d k.val v) (B j) (e j).source := by
  let e := fun i => nativeInteriorChart (d (center i).1)
  let ρ := fun i => (data i).bump
  let B := fun i => (data i).sourceBuffer
  have hρ (i : Fin n) : ContDiff ℝ ∞ (ρ i) := (data i).smooth_bump.contDiff
  have hB (i : Fin n) : IsCompact (B i) := (data i).compact_sourceBuffer
  have hsupp (i : Fin n) : tsupport (ρ i)⊆B i := (data i).support_subset_source
  have hbound (i : Fin n) (z : ℂ) : ‖ρ i z‖≤1 := by
    rw [Real.norm_of_nonneg ((data i).bump_bounds z).1]
    exact ((data i).bump_bounds z).2
  have hchart (i : Fin n) : MapsTo d (B i) (e i).source := (data i).chart_safe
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
  have hopen : IsOpen (JFour.interior X) := JFour.isOpen_interior (n:=∞) (by simp)
  obtain ⟨T,hTo,h0T,hintT⟩ := compact_parameter_open_tube
    (uncurry (masterFamily e ρ d)) S hS (JFour.interior X) hopen
    (fun x _ => (hm0 x).continuousAt) (by
      intro x hx
      change JFour.IsInteriorPoint (masterFamily e ρ d 0 x)
      rw [hfun]
      exact hint x hx)
  have hgood : ∀ᶠ v : Parameters n in 𝓝 0,
      v∈W ∧ v∈V ∧ v∈T ∧ ∀ z∈S, Injective (mfderiv IPlane JFour (masterFamily e ρ d v) z) := by
    filter_upwards [hWo.mem_nhds h0W,hVo.mem_nhds h0V,hTo.mem_nhds h0T,hrank]
      with v hvW hvV hvT hvR
    exact ⟨hvW,hvV,hvT,hvR⟩
  obtain ⟨η,hη,hηgood⟩ := Metric.eventually_nhds_iff.mp hgood
  have hb (v : Parameters n) (hv : ‖v‖<η) := hηgood (by simpa only [dist_zero_right] using hv)
  refine ⟨η,hη,ε,hε,?_,?_⟩
  · intro k
    exact (hsm k).mono (prod_mono (fun v hv => (hb v (by simpa only [mem_ball,dist_zero_right] using hv)).1) subset_rfl)
  · intro v hv
    have h := hb v hv
    exact ⟨h.2.2.2,hintT v h.2.2.1,hsep v h.2.1,hfuture v h.2.1⟩
end Poincare4D.ActualFiniteSelfTransversality
