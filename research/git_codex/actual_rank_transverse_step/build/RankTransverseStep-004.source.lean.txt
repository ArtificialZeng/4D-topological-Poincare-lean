import RankTransverseStepTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRankTransverseStep
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition
open ActualRelativePairCover ActualLocalPairTransversality
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Fixed source-chart orientation only changes the sign of the actual
pair coincidence derivative; the unoriented native condition is preserved. -/
theorem native_surjective_of_oriented
    (β : ℂ → X) (b : Bool) (V : Set (ℂ × ℂ))
    (h : ∀ q∈V, β (pairLeft b q)=β (pairRight b q) → Surjective
      ((show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv (IPlane.prod IPlane) JFour (β ∘ pairLeft b) q) -
       (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv (IPlane.prod IPlane) JFour (β ∘ pairRight b) q))) :
    NativePairSurjectiveOn β V := by
  intro q hq heq
  cases b
  · let A : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (IPlane.prod IPlane) JFour (β ∘ Prod.fst) q
    let B : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (IPlane.prod IPlane) JFour (β ∘ Prod.snd) q
    have hh := h q hq heq
    change Surjective (A-B) at hh
    change Surjective (A-B)
    exact hh
  · have hleft : pairLeft true = (Prod.snd : ℂ × ℂ → ℂ) := by funext p; rfl
    have hright : pairRight true = (Prod.fst : ℂ × ℂ → ℂ) := by funext p; rfl
    let A : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (IPlane.prod IPlane) JFour (β ∘ Prod.fst) q
    let B : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
      mfderiv (IPlane.prod IPlane) JFour (β ∘ Prod.snd) q
    have hs := h q hq heq.symm
    change Surjective (B-A) at hs
    change Surjective (A-B)
    intro z
    obtain ⟨u,hu⟩ := hs (-z)
    refine ⟨u,?_⟩
    change A u-B u=z
    change B u-A u= -z at hu
    calc
      A u-B u= -(B u-A u) := by abel
      _= -(-z) := congrArg Neg.neg hu
      _=z := neg_neg z

/-- A compact source constraint persists for all sufficiently small
parameters of an actual jointly continuous family. -/
theorem eventually_compact_open_constraint
    (F : Ambient → ℂ → X) (C : Set ℂ) (hC : IsCompact C)
    (O : Set X) (hO : IsOpen O)
    (hF : ∀ z∈C, ContinuousAt (uncurry F) ((0 : Ambient),z))
    (h0 : MapsTo (F 0) C O) :
    ∀ᶠ v in 𝓝 (0 : Ambient), MapsTo (F v) C O := by
  apply hC.eventually_forall_of_forall_eventually
  intro z hz
  exact (hF z hz).eventually (hO.mem_nhds (h0 hz))

/-- Actual fixed-bump Sard parameter, preserving compact native immersion
rank, old transverse pairs, finite source-open constraints and any supplied
open parameter gate. No successful parameter is an input. -/
theorem rankTransverseStepTarget_holds : rankTransverseStepTarget := by
  intro X _ _ _ _ ι _ e d hd ρ hρ hcompact hsupport hbound U hsuppU
    S hS himm L V hL hold hV hpairs b hleft hright C O hC hO hdCO G hG h0G ε hε
  have hcompact' : IsCompact ((univ : Set ℂ)∩tsupport ρ) := by
    simpa only [univ_inter] using hcompact.isCompact
  have hsupport' : (univ : Set ℂ)∩tsupport ρ⊆d ⁻¹' e.source :=
    fun _ h => hsupport h.2
  obtain ⟨δ,hδ,hjoint,_,hfixed,hzero,_⟩ := e.exists_pos_contMDiffOn_patchMap_bump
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
  have hf : ∀ q∈L, ContMDiffAt (ICoord.prod (IPlane.prod IPlane)) JFour 1
      (uncurry (fun (v : Ambient) (p : ℂ × ℂ) => F v p.1)) (0,q) := by
    intro q _
    have hm : ContMDiffAt (ICoord.prod (IPlane.prod IPlane)) (ICoord.prod IPlane) 1
        (fun z : Ambient × (ℂ × ℂ) => (z.1,z.2.1)) (0,q) :=
      contMDiffAt_fst.prodMk contMDiffAt_snd.fst
    exact (hFAt1 q.1).comp (0,q) hm
  have hg : ∀ q∈L, ContMDiffAt (ICoord.prod (IPlane.prod IPlane)) JFour 1
      (uncurry (fun (v : Ambient) (p : ℂ × ℂ) => F v p.2)) (0,q) := by
    intro q _
    have hm : ContMDiffAt (ICoord.prod (IPlane.prod IPlane)) (ICoord.prod IPlane) 1
        (fun z : Ambient × (ℂ × ℂ) => (z.1,z.2.2)) (0,q) :=
      contMDiffAt_fst.prodMk contMDiffAt_snd.snd
    exact (hFAt1 q.2).comp (0,q) hm
  have hreg : ∀ q∈L, F 0 q.1=F 0 q.2 → Surjective
      ((show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv (IPlane.prod IPlane) JFour ((F 0) ∘ Prod.fst) q) -
       (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv (IPlane.prod IPlane) JFour ((F 0) ∘ Prod.snd) q)) := by
    change NativePairSurjectiveOn (F 0) L
    rw [hFzero]
    exact hold
  have hstable : ∀ᶠ v in 𝓝 (0 : Ambient), NativePairSurjectiveOn (F v) L :=
    DifferentialGeometry.Topology.eventually_surjective_mfderiv_sub_at_coincidences_on_isCompact
      (by simp [Module.finrank_prod]) hL hf hg hreg
  have hconstraints : ∀ᶠ v in 𝓝 (0 : Ambient), ∀ j, MapsTo (F v) (C j) (O j) := by
    apply Filter.eventually_all.mpr
    intro j
    exact eventually_compact_open_constraint F (C j) (hC j) (O j) (hO j)
      (fun z _ => (hFAt z).continuousAt) (by simpa only [hFzero] using hdCO j)
  obtain ⟨η,hη,hηall⟩ := Metric.eventually_nhds_iff.mp
    (hrank.and (hstable.and (hconstraints.and (hG.mem_nhds h0G))))
  let a := DifferentialGeometry.PartialDiffeomorph.extChartAt (IPlane.prod IPlane) ∞
    ((0 : ℂ),(0 : ℂ))
  have ha (q : ℂ × ℂ) : q∈a.source := by
    change q∈(_root_.extChartAt (IPlane.prod IPlane) ((0 : ℂ),(0 : ℂ))).source
    rw [extChartAt_source]
    trivial
  have hleftmap : MapsTo (pairLeft b) V ((univ : Set ℂ)∩d ⁻¹' e.source) := by
    intro q hq
    refine ⟨mem_univ _,?_⟩
    cases b
    · exact (hpairs q hq).1
    · exact (hpairs q hq).2
  have hrightmap : MapsTo (pairRight b) V ((univ : Set ℂ)∩d ⁻¹' e.source) := by
    intro q hq
    refine ⟨mem_univ _,?_⟩
    cases b
    · exact (hpairs q hq).2
    · exact (hpairs q hq).1
  obtain ⟨v,β,hv,hdef,hβ,hβfixed,hcoords,hnew⟩ :=
    DifferentialGeometry.Manifold.exists_small_chart_perturbation_transverse_on_pair_region
      e a hd.contMDiffOn hρ.contMDiffOn hcompact' hsupport' hbound hV
      (pairLeft_contMDiff b).contMDiffOn (pairRight_contMDiff b).contMDiffOn
      hleftmap hrightmap hleft hright (lt_min hε (lt_min hη hδ))
  have hvε : ‖v‖<ε := hv.trans_le (min_le_left _ _)
  have hvη : dist v 0<η := by
    simpa only [dist_zero_right] using hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hvδ : ‖v‖<δ := hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hvRank,hvOld,hvConstraints,hvG⟩ := hηall hvη
  have hβdef : β=F v := hdef
  have hnewNative : NativePairSurjectiveOn β V :=
    native_surjective_of_oriented β b V (fun q hq heq => hnew q ⟨hq,ha q⟩ heq)
  have hwhole : NativePairSurjectiveOn β (L∪V) := by
    intro q hq heq
    rcases hq with hq | hq
    · rw [hβdef]
      exact hvOld q hq (by simpa only [hβdef] using heq)
    · exact hnewNative q hq heq
  refine ⟨v,β,hvε,hvG,hdef,contMDiffOn_univ.mp hβ,?_,?_,hwhole,hβfixed,?_,?_⟩
  · rw [hβdef]
    exact hvRank
  · simpa only [hβdef] using hvConstraints
  · rw [hdef]
    exact patch_relative_replacement e d ρ hcompact U hsuppU δ hjoint v hvδ
  · intro z hz
    obtain ⟨hsrc,hco,hsmall⟩ := hcoords z (mem_univ _) hz
    exact ⟨hsrc,hco,hsmall.trans_le (min_le_left _ _)⟩

#print axioms rankTransverseStepTarget_holds
end Poincare4D.ActualRankTransverseStep
