import FixedSheetRankStepTarget
import FixedSheetPatch

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetTransverseStep
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition ActualRankTransverseStep
open ActualRelativePairCover ActualLocalPairTransversality

/-- Choose an actual Sard parameter inside all the stability neighborhoods.
The sphere is fixed throughout; both old self intersections and old mixed
intersections remain transverse on their specified compact regions. -/
theorem fixedSheetRankStepTarget_holds : fixedSheetRankStepTarget := by
  intro X _ _ _ _ ι _ e a d g hd hg ρ hρ hcompact hsupport hbound U hsuppU
    S hS himm Lself hLself hself Lmix V hLmix hmix hV hpairs hone
    C O hC hO hdCO G hG h0G ε hε
  have hcompact' : IsCompact ((univ : Set ℂ)∩tsupport ρ) := by
    simpa only [univ_inter] using hcompact.isCompact
  have hsupport' : (univ : Set ℂ)∩tsupport ρ⊆d ⁻¹' e.source :=
    fun _ h => hsupport h.2
  obtain ⟨δ,hδ,hjoint,_,_,hzero,_⟩ := e.exists_pos_contMDiffOn_patchMap_bump
    hd.contMDiffOn hρ.contMDiffOn hcompact' hsupport' hbound
  let F : Ambient → ℂ → X := fun v => e.patchMap d (fun z => e (d z)-ρ z • v)
  have hFzero : F 0=d := funext hzero
  have hFjoint : ContMDiffOn (ICoord.prod IPlane) JFour ∞ (uncurry F)
      (ball 0 δ ×ˢ univ) := hjoint
  have hFAt (z : ℂ) : ContMDiffAt (ICoord.prod IPlane) JFour ∞
      (uncurry F) ((0 : Ambient),z) :=
    hFjoint.contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      ⟨by simpa only [mem_ball,dist_self] using hδ,mem_univ _⟩)
  have hFAt1 (z : ℂ) : ContMDiffAt (ICoord.prod IPlane) JFour 1
      (uncurry F) ((0 : Ambient),z) := (hFAt z).of_le (by norm_num)
  have hrank : ∀ᶠ v in 𝓝 (0 : Ambient),
      ∀ z∈S, Injective (mfderiv IPlane JFour (F v) z) :=
    ParametricNativeRank.parametric_rank_stability F S hS (fun z _ => hFAt1 z)
      (by rw [hFzero]; exact himm)
  have hleftSelf : ∀ q∈Lself, ContMDiffAt (ICoord.prod (IPlane.prod IPlane)) JFour 1
      (uncurry (fun (v : Ambient) (p : ℂ × ℂ) => F v p.1)) (0,q) := by
    intro q _
    have hm : ContMDiffAt (ICoord.prod (IPlane.prod IPlane)) (ICoord.prod IPlane) 1
        (fun z : Ambient × (ℂ × ℂ) => (z.1,z.2.1)) (0,q) :=
      contMDiffAt_fst.prodMk contMDiffAt_snd.fst
    exact (hFAt1 q.1).comp (0,q) hm
  have hrightSelf : ∀ q∈Lself, ContMDiffAt (ICoord.prod (IPlane.prod IPlane)) JFour 1
      (uncurry (fun (v : Ambient) (p : ℂ × ℂ) => F v p.2)) (0,q) := by
    intro q _
    have hm : ContMDiffAt (ICoord.prod (IPlane.prod IPlane)) (ICoord.prod IPlane) 1
        (fun z : Ambient × (ℂ × ℂ) => (z.1,z.2.2)) (0,q) :=
      contMDiffAt_fst.prodMk contMDiffAt_snd.snd
    exact (hFAt1 q.2).comp (0,q) hm
  have hself0 : NativePairSurjectiveOn (F 0) Lself := by
    rw [hFzero]; exact hself
  have hselfStable : ∀ᶠ v in 𝓝 (0 : Ambient), NativePairSurjectiveOn (F v) Lself :=
    DifferentialGeometry.Topology.eventually_surjective_mfderiv_sub_at_coincidences_on_isCompact
      (by simp [Module.finrank_prod]) hLself hleftSelf hrightSelf hself0
  have hleftMix : ∀ q∈Lmix, ContMDiffAt (ICoord.prod MixedModel) JFour 1
      (uncurry (fun (v : Ambient) (p : MixedSpace) => F v p.1)) (0,q) := by
    intro q _
    have hm : ContMDiffAt (ICoord.prod MixedModel) (ICoord.prod IPlane) 1
        (fun z : Ambient × MixedSpace => (z.1,z.2.1)) (0,q) :=
      contMDiffAt_fst.prodMk contMDiffAt_snd.fst
    exact (hFAt1 q.1).comp (0,q) hm
  have hrightMix : ∀ q∈Lmix, ContMDiffAt (ICoord.prod MixedModel) JFour 1
      (uncurry (fun (_v : Ambient) (p : MixedSpace) => g p.2)) (0,q) := by
    intro q _
    exact (hg.of_le (by norm_num : (1 : ℕ∞)≤∞)).contMDiffAt.comp (0,q)
      contMDiffAt_snd.snd
  have hmix0 : NativeMixedSurjectiveOn (F 0) g Lmix := by
    rw [hFzero]; exact hmix
  have hmixStable : ∀ᶠ v in 𝓝 (0 : Ambient), NativeMixedSurjectiveOn (F v) g Lmix :=
    DifferentialGeometry.Topology.eventually_surjective_mfderiv_sub_at_coincidences_on_isCompact
      (by simp [MixedModel, MixedVector, Module.finrank_prod]) hLmix hleftMix hrightMix hmix0
  have hconstraints : ∀ᶠ v in 𝓝 (0 : Ambient), ∀ j, MapsTo (F v) (C j) (O j) := by
    apply Filter.eventually_all.mpr
    intro j
    exact eventually_compact_open_constraint F (C j) (hC j) (O j) (hO j)
      (fun z _ => (hFAt z).continuousAt) (by simpa only [hFzero] using hdCO j)
  obtain ⟨η,hη,hηall⟩ := Metric.eventually_nhds_iff.mp
    (hrank.and (hselfStable.and (hmixStable.and
      (hconstraints.and (hG.mem_nhds h0G)))))
  obtain ⟨v,β,hv,hdef,hβ,hβfixed,hcoords,hnew⟩ :=
    fixedSheetPatchTarget_holds X e a d g hd hg ρ hρ hcompact hsupport hbound
      V hV hpairs hone (min ε (min η δ)) (lt_min hε (lt_min hη hδ))
  have hvε : ‖v‖<ε := hv.trans_le (min_le_left _ _)
  have hvη : dist v 0<η := by
    simpa only [dist_zero_right] using hv.trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
  have hvδ : ‖v‖<δ := hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hvRank,hvSelf,hvMix,hvConstraints,hvG⟩ := hηall hvη
  have hβdef : β=F v := hdef
  have hwhole : NativeMixedSurjectiveOn β g (Lmix∪(V∩a.source)) := by
    intro q hq heq
    rcases hq with hq | hq
    · rw [hβdef]
      exact hvMix q hq (by simpa only [hβdef] using heq)
    · exact hnew q hq heq
  refine ⟨v,β,hvε,hvG,hdef,hβ,?_,?_,hwhole,?_,hβfixed,?_,?_⟩
  · rw [hβdef]; exact hvRank
  · rw [hβdef]; exact hvSelf
  · simpa only [hβdef] using hvConstraints
  · rw [hdef]
    exact patch_relative_replacement e d ρ hcompact U hsuppU δ hjoint v hvδ
  · intro z hz
    obtain ⟨hsrc,hco,hsmall⟩ := hcoords z hz
    exact ⟨hsrc,hco,hsmall.trans_le (min_le_left _ _)⟩

#print axioms fixedSheetRankStepTarget_holds
end Poincare4D.ActualFixedSheetTransverseStep
