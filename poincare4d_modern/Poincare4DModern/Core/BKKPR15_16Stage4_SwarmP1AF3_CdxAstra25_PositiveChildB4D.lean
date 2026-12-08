import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_51_DirectMeridianBudget4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_49_WideRegularExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerGeometry4D

/-! A uniform lower bound for the excursion of a meridian filling from the
regular torus chart of a positive-genus wide branch. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private inward_zero from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerGeometry4D

private theorem meridian_exits_open_chart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {U : Set Euc4} (hU : IsOpen U) {F : Euc4 → M}
    (hcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U)
    (hb : ∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hi : InjOn F U) (hsecond : ∀ z ∈ U, euc4SndCLM z ≠ 0)
    (f : C(ClosedD2,M))
    (hboundary : ∀ u : ClosedD2, ‖u.1‖ = 1 → ∃ z ∈ U, F z = f u ∧
      ∃ a : ℝ, 0 < a ∧ euc4SndCLM z = a • u.1) :
    ∃ u : ClosedD2, ‖u.1‖ < 1 ∧ f u ∉ F '' U := by
  by_contra! h
  have hfu (u : ClosedD2) : f u ∈ F '' U := by
    by_cases hu : ‖u.1‖ < 1
    · exact h u hu
    · have hu' := le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt hu)
      obtain ⟨z,hz,he,_⟩ := hboundary u hu'
      exact ⟨z,hz,he⟩
  choose g hg hFg using hfu
  have hgc : Continuous g := by
    apply continuous_def.mpr
    intro V hV
    have he : g ⁻¹' V = f ⁻¹' (F '' (U ∩ V)) := by
      ext u
      constructor
      · intro hu
        exact ⟨g u,⟨hg u,hu⟩,hFg u⟩
      · rintro ⟨z,⟨hz,hzV⟩,he⟩
        change g u ∈ V
        rwa [← hi hz (hg u) (he.trans (hFg u).symm)]
    rw [he]
    exact (isOpen_image_of_contMDiffOn_bijective_fderiv hU hcd hb
      (hU.inter hV) inter_subset_left).preimage f.continuous
  let N := fun u => -euc4SndCLM (g u)
  obtain ⟨u,_,hzero⟩ := inward_zero N (euc4SndCLM.continuous.comp hgc).neg (by
    intro u hu
    obtain ⟨z,hz,he,a,ha,hp⟩ := hboundary u hu
    have hgu := hi (hg u) hz ((hFg u).trans he.symm)
    refine ⟨-a,neg_lt_zero.mpr ha,?_⟩
    change -euc4SndCLM (g u) = _
    rw [hgu,hp,neg_smul])
  exact hsecond (g u) (hg u) (neg_eq_zero.mp hzero)

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}


/-- At each actual puncture, every continuous meridian disk must exit the
whole open torus chart, a set containing a fixed metric neighborhood
of the union of the full thickened torus and the departure annulus. The
same width works for every disk and every boundary normal parameter. -/
theorem cdxAstra25_positive_childB_exit_clearance
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
    ∃ (d δ : ℝ), 0 < d ∧ d ≤ 1/16 ∧ 0 < δ ∧
      let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
      (∀ q : attachingRegion, L (handleToEuc4 q.1) =
        F (cdxUltra25_wideExitRawFramed d (1,q))) ∧
      (∀ q : attachingRegion, L (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        ((B.branch x).bB j).map q) ∧
      Disjoint (L '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (L '' cdx25B_annulus) ∧
      Metric.thickening δ ((F '' swarmFullThickTorus4D) ∪ (L '' cdx25B_annulus)) ⊆
        F '' swarmParTorusOpenDom ∧
      ∀ f : C(ClosedD2,M), (∀ u : ClosedD2, ∀ hu : ‖u.1‖ = 1,
        ∃ w : ClosedD2, f u = ((B.branch x).bB j).map
          ⟨(u,w),mem_sphere_zero_iff_norm.mpr hu⟩) →
        ∃ u : ClosedD2, ‖u.1‖ < 1 ∧ f u ∉ F '' swarmParTorusOpenDom := by
  intro p F
  obtain ⟨d,hd,hd',_,hs,hcd,_,_,hIn,hOut,hCar,_,hSmall⟩ :=
    cdx25B_wide_regular_exit B x j
  obtain ⟨hFcd,hFbij,hFinj,_⟩ := W.regular p (GN.glued p).sgnV1
  let L := F ∘ cdxUltra25_meridianExitAnnulusModel d
  have hc₁ := SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
    (hFcd.continuousOn.mono s2b_fullThick_sub_openDom)
  have hc₂ := cdx25B_annulus_compact.image_of_continuousOn (hcd.continuousOn.mono hs)
  have hDom := (cdxUltra25_meridianExitAnnulus_regular hd hd').2.2.2.1
  have hs₂ : L '' cdx25B_annulus ⊆ F '' swarmParTorusOpenDom := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,hDom (hs hz),rfl⟩
  have hopen := isOpen_image_of_contMDiffOn_bijective_fderiv isOpen_swarmParTorusOpenDom hFcd hFbij
    isOpen_swarmParTorusOpenDom Subset.rfl
  obtain ⟨δ,hδ,hth⟩ := (hc₁.union hc₂).exists_thickening_subset_open hopen
    (union_subset (image_mono s2b_fullThick_sub_openDom) hs₂)
  refine ⟨d,δ,hd,hd',hδ,hIn,hOut,hCar,hSmall,hth,?_⟩
  intro f hf
  apply meridian_exits_open_chart isOpen_swarmParTorusOpenDom hFcd hFbij hFinj _ f
  · intro u hu
    obtain ⟨w,hw⟩ := hf u hu
    let q : attachingRegion := ⟨(u,w),mem_sphere_zero_iff_norm.mpr hu⟩
    let v := rotAngle2D ((1/8 : ℝ)*w.1 1) torusAntiE0
    have hnorm : ‖v‖ = 1 := by simp only [v,norm_rotAngle2D,norm_torusAntiE0]
    have hsize : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hnorm.le
    have hz : torusBasisBMap q ∈ swarmParTorusOpenDom := torusThickMap_mem_swarmParTorusOpenDom
      (by rw [norm_rotAngle2D,norm_torusAntiE0]) hu hnorm.le
    refine ⟨torusBasisBMap q,hz,?_,1+(1/4 : ℝ)*v 1,by linarith [(abs_le.mp hsize).1],?_⟩
    · change F (torusBasisBMap q) = f u
      rw [← cdxUltra25_meridianExitAnnulus_outer (d := d)]
      exact (hOut q).trans hw.symm
    · exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 _)
  · intro z hz he
    have hn : (1/2 : ℝ) < ‖euc4SndCLM z‖ := hz.1.2.2.1
    rw [he,norm_zero] at hn
    norm_num at hn

#print axioms cdxAstra25_positive_childB_exit_clearance
end Poincare4DModern.Core
