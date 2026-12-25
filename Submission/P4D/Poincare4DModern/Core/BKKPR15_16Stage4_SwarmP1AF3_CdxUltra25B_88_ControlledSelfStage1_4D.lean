import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_SelfHitDomainTransfer4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_86_ControlledLocalizedDistinct4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Controlled push-down of a selected self-hit, keeping the moving
domain local and preserving the entire framing in a native body-radius
room. The marked point reaches its own actual Stage-1 surface. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private bodyRoom from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_86_ControlledLocalizedDistinct4D
open private cdxUltra25B_self_cont_zeroLoc from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_SelfHitDomainTransfer4D
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  (Sel : Extra05EPunctureSelection G)
local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Kobs" => stage3WhitneyObstacle P Qv.Q.S.F'
/-- A genuine self-puncture can be transferred along its retained partner
into the actual Stage-1 thickening. The moving disc is altered only on a
small source parameter ball, so the retained partner is not moved. The
output is a regular framed immersion; the new Stage-1 intersection still
requires transverse-body surgery. -/
theorem cdxUltra25B_transfer_actual_self_hit_controlled_into_stage1
    (x : I) (u : Sel.P x) (hself : x = (Sel.partner x u).1)
    (cut : ℝ) (hcut : 0 < cut) :
    ∃ (W : CInfFramedDisc (s2bParBdry x)) (ue : Euc2) (a : ℝ) (N : Set M),
      IsOpen N ∧ HasControlDiameter r (extra05E_r1BodyRadius η_fill) N ∧
      (S1.T x.1).stage.toThickened.thickening ⊆ N ∧ Set.range W.framing ⊆ N ∧
      (∀ k : Qv.Q.S.κ, k ≠ x.1 → Disjoint
        (W.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening) ∧
      0 < a ∧ a ≤ cut ∧ ball u.1.1 a ⊆ OpenD2 ∧
      1 < ‖ue‖ ∧ (G.C x).zeroSheetPush ue ∈ ((S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4DInt) ∧
      W.core u.1 = (G.C x).zeroSheetPush ue ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 p)) ∘ W.extMap) (handleToEuc4 p))) ∧
      (∀ p : attachingRegion, W.framing p.1 = (G.C x).disc.framing p.1) ∧
      (∀ w : ClosedD2, a ≤ ‖w.1-u.1.1‖ → W.core w = (G.C x).disc.core w) ∧
      W.core '' {w : ClosedD2 | ‖w.1-u.1.1‖ ≤ a} ∩
        W.core '' {w : ClosedD2 | a ≤ ‖w.1-u.1.1‖} =
        ((G.C x).disc.core '' {w : ClosedD2 | ‖w.1-u.1.1‖ ≤ a} ∩
        (G.C x).disc.core '' {w : ClosedD2 | a ≤ ‖w.1-u.1.1‖}) \
          {(G.C x).disc.core u.1} ∧
      (∀ z : I, z ≠ x → Set.range W.core ∩ Set.range (G.C z).disc.core =
        Set.range (G.C x).disc.core ∩ Set.range (G.C z).disc.core) ∧
      (∀ m, Disjoint (Set.range W.core)
        (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) := by
  classical
  let D := G.C x
  have hmeet : (Set.range D.disc.framing ∩ Set.range D.disc.core).Nonempty :=
    ⟨_,D.disc.range_core_subset ⟨u.1,rfl⟩,u.1,rfl⟩
  obtain ⟨N,hNo,hNsub,hNsmall⟩ := bodyRoom (G := G) x x hmeet
  let v := (Sel.partner x u).2
  have hp : Sel.partner x u = (x,v) := Prod.ext hself.symm rfl
  have hHit : D.disc.core u.1 = D.disc.core v := by
    have h := Sel.partner_hit x u
    rw [hp] at h
    exact h
  have hUnique0 (z : I) (w : ClosedD2) (heq : D.disc.core v = (G.C z).disc.core w) :
      (z,w) = (x,u.1) ∨ (z,w) = (x,v) := by
    have h := Sel.partner_unique x u z w
    rw [hp] at h
    exact h heq
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  obtain ⟨R⟩ := cdxUltra25B_exists_pushDownRays Sel x
  let p : cdxUltra25B_incomingTargetSet Sel x := ⟨v,⟨x,u,hp⟩⟩
  let b := G.r_col x / 2
  let θ := R.θ p
  have hb : 0 < b := by dsimp [b]; linarith [(G.hr_col x).1]
  have hb1 : b < 1 := by dsimp [b]; linarith [(G.hr_col x).2]
  have hθ : ‖θ‖ = 1 := R.hθ p
  let f : ℝ → Euc2 := fun t => (b+(1-b)*t) • θ
  let γ : ℝ → Euc2 := R.H ∘ f
  have hγcd : ContDiff ℝ ∞ γ := R.hH.comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).smul contDiff_const)
  have hγinj : Injective γ := by
    intro s t he
    have h := R.H.injective he
    have hnθ : θ ≠ 0 := by intro hh; rw [hh,norm_zero] at hθ; norm_num at hθ
    have h' := smul_left_injective ℝ hnθ h
    change b+(1-b)*s = b+(1-b)*t at h'
    exact mul_left_cancel₀ (sub_ne_zero.mpr hb1.ne') (add_left_cancel h')
  have hγimm (t : ℝ) : deriv γ t ≠ 0 := by
    intro hz
    have hd : HasDerivAt f ((1-b) • θ) t := by
      simpa [f] using (((hasDerivAt_id t).const_mul (1-b)).const_add b).smul_const θ
    have h := ((R.hHinv.differentiable (by simp) (γ t)).hasFDerivAt).comp_hasDerivAt t
      ((hγcd.differentiable (by simp) t).hasDerivAt)
    have he : ((R.H.symm : Euc2 → Euc2) ∘ γ) = f := by
      funext s; exact R.H.symm_apply_apply (f s)
    rw [he] at h
    have heq := h.unique hd
    rw [hz,map_zero] at heq
    have hnθ : θ ≠ 0 := by intro hh; rw [hh,norm_zero] at hθ; norm_num at hθ
    exact smul_ne_zero (sub_ne_zero.mpr hb1.ne') hnθ heq.symm
  have hγ0 : γ 0 = v.1 := by
    change R.H ((b+(1-b)*0) • θ) = v.1
    rw [mul_zero,add_zero]
    exact R.hStart p
  let s (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : Icc b 1 :=
    ⟨b+(1-b)*t,⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hb1.le) ht.1],
      by nlinarith [mul_nonneg (sub_nonneg.mpr hb1.le) (sub_nonneg.mpr ht.2)]⟩⟩
  have hγParam (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      γ t = (R.param p (s t ht) : Euc2) := rfl
  have hγClosed (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ ClosedD2 := by
    rw [hγParam t ht]
    exact (R.param p (s t ht)).2
  have hUnique (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (ht0 : 0 < t)
      (z : I) (w : ClosedD2)
      (he : D.zeroSheetPush (γ t) = (G.C z).disc.core w) :
      (z,w) = (x,R.param p (s t ht)) := by
    have hs : G.r_col x / 2 < (s t ht).1 := by
      change b < b+(1-b)*t
      nlinarith [mul_pos (sub_pos.mpr hb1) ht0]
    have he' : D.zeroSheetPush (R.param p (s t ht)).1 = (G.C z).disc.core w := by
      rw [← hγParam t ht]
      exact he
    exact R.core_unique_after_start p (s t ht) hs z w
      ((D.zeroSheetPush_eq_core (R.param p (s t ht))).symm.trans he')
  let L := γ '' Icc (0:ℝ) 1
  have hLc : IsCompact L := isCompact_Icc.image hγcd.continuous
  have huL : u.1.1 ∉ L := by
    rintro ⟨t,ht,he⟩
    have hp' := R.hAwayP p (s t ht) (s t ht).2.1
    exact hp' ⟨u.1,u.2,by exact he.symm.trans (hγParam t ht)⟩
  let Bad := ((fun w : ClosedD2 × ClosedD2 => w.1.1) ''
    {w | w.1 ≠ w.2 ∧ D.disc.core w.1 = D.disc.core w.2}) \ {u.1.1}
  have hBadc : IsClosed Bad := (((G.self_fin x).image (fun w => w.1.1)).subset
    (show Bad ⊆ (fun w : ClosedD2 × ClosedD2 => w.1.1) ''
      {w | w.1 ≠ w.2 ∧ D.disc.core w.1 = D.disc.core w.2} from sdiff_subset)).isClosed
  have huO : u.1.1 ∈ (OpenD2 \ Bad) \ L :=
    ⟨⟨mem_ball_zero_iff.mpr ((Sel.P_lt_rcol x u.1 u.2).trans (G.hr_col x).2),
      fun h => h.2 (mem_singleton _)⟩,huL⟩
  obtain ⟨e,he,hE⟩ := Metric.isOpen_iff.mp ((isOpen_ball.sdiff hBadc).sdiff hLc.isClosed) _ huO
  let a := min (e/4) cut
  have ha : 0 < a := lt_min (by positivity) hcut
  have haCut : a ≤ cut := min_le_right _ _
  have haE : a ≤ e/4 := min_le_left _ _
  have hBall : closedBall u.1.1 (2*a) ⊆ (OpenD2 \ Bad) \ L :=
    (closedBall_subset_ball (show 2*a < e by linarith)).trans hE
  have hAopen : ball u.1.1 (2*a) ⊆ OpenD2 :=
    ball_subset_closedBall.trans (hBall.trans (sdiff_subset.trans sdiff_subset))
  let Aparam : Set ClosedD2 := {w | ‖w.1-u.1.1‖ ≤ a}
  let Tparam : Set ClosedD2 := {w | a ≤ ‖w.1-u.1.1‖}
  let Annparam : Set ClosedD2 := {w | a/2 ≤ ‖w.1-u.1.1‖ ∧ ‖w.1-u.1.1‖ ≤ a}
  let A := D.disc.core '' Aparam
  let Ann := D.disc.core '' Annparam
  have hAc : IsCompact Aparam := (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact
  have hTc : IsCompact Tparam := (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact
  have hAnnc : IsCompact Annparam := ((isClosed_le continuous_const
    (continuous_subtype_val.sub continuous_const).norm).inter (isClosed_le
    (continuous_subtype_val.sub continuous_const).norm continuous_const)).isCompact
  have hAparamBall (w : ClosedD2) (hw : w ∈ Aparam) :
      w.1 ∈ closedBall u.1.1 (2*a) := by
    rw [mem_closedBall,dist_eq_norm]; change ‖w.1-u.1.1‖ ≤ a at hw; linarith
  have hParamR (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : a < ‖γ t-u.1.1‖ := by
    by_contra! hh
    exact (hBall (hAparamBall ⟨γ t,hγClosed t ht⟩ hh)).2 ⟨t,ht,rfl⟩
  have hArcUnique (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (w : ClosedD2) (hw : w ∈ Tparam)
      (heq : D.zeroSheetPush (γ t) = D.zeroSheetPush w.1) : w.1 = γ t := by
    by_cases ht0 : t = 0
    · rw [ht0,hγ0,D.zeroSheetPush_eq_core v,D.zeroSheetPush_eq_core w] at heq
      rcases hUnique0 x w heq with h | h
      · have hwu : w = u.1 := congrArg Prod.snd h
        have ha0 : a ≤ 0 := by simpa [Tparam,hwu] using hw
        linarith
      · rw [ht0,hγ0]
        exact congrArg (fun z : I × ClosedD2 => z.2.1) h
    · rw [D.zeroSheetPush_eq_core w] at heq
      exact (congrArg (fun z : I × ClosedD2 => z.2.1)
        (hUnique t ht (lt_of_le_of_ne ht.1 (Ne.symm ht0)) x w heq)).trans (hγParam t ht).symm
  have hArcNoCross (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : D.zeroSheetPush (γ t) ∉ A := by
    rintro ⟨w,hw,heq⟩
    have hew := congrArg (fun z : I × ClosedD2 => z.2.1)
      (hUnique t ⟨ht.1.le,ht.2⟩ ht.1 x w heq.symm)
    rw [← hγParam t ⟨ht.1.le,ht.2⟩] at hew
    exact (not_le_of_gt (hParamR t ⟨ht.1.le,ht.2⟩)) (by change ‖w.1-u.1.1‖ ≤ a at hw; rwa [hew] at hw)
  have hIso : IsClosed ((D.zeroSheetPush ⁻¹' A) \ {v.1}) := by
    let E := D.zeroSheetPush ⁻¹' A
    have hEc : IsClosed E := (hAc.image D.disc.core.continuous).isClosed.preimage
      (D.disc.contMDiff_extMap.continuous.comp cdxUltra25B_self_cont_zeroLoc)
    let O := OpenD2 \ closedBall u.1.1 a
    have hO : IsOpen O := isOpen_ball.sdiff isClosed_closedBall
    have hvO : v.1 ∈ O := by
      have hvsmall := Sel.partner_lt_rcol x u
      rw [hp] at hvsmall
      refine ⟨mem_ball_zero_iff.mpr (hvsmall.trans (G.hr_col x).2),?_⟩
      intro hh
      have h := hParamR 0 (by simp)
      rw [hγ0] at h
      exact (not_le_of_gt h) (by simpa [dist_eq_norm] using hh)
    have hEO : E ∩ O ⊆ {v.1} := by
      rintro w ⟨⟨q,hq,heq⟩,hw⟩
      let w' : ClosedD2 := ⟨w,ball_subset_closedBall hw.1⟩
      have hqw : q ≠ w' := fun he => hw.2 (by
        rw [← show q.1 = w from congrArg Subtype.val he,mem_closedBall,dist_eq_norm]; exact hq)
      have hqHit : D.disc.core q = D.disc.core w' := heq.trans (D.zeroSheetPush_eq_core w')
      have hq_eq : q.1 = u.1.1 := by
        by_contra hne
        exact (hBall (hAparamBall q hq)).1.2 ⟨⟨(q,w'),⟨hqw,hqHit⟩,rfl⟩,hne⟩
      have hwu : q = u.1 := Subtype.ext hq_eq
      have hvw : D.disc.core v = D.disc.core w' := hHit.symm.trans (hwu ▸ hqHit)
      rcases hUnique0 x w' hvw with he | he
      · exact False.elim (hqw (hwu.trans (congrArg Prod.snd he).symm))
      · exact congrArg (fun z : I × ClosedD2 => z.2.1) he
    have hEq : E \ {v.1} = E ∩ Oᶜ := by
      ext w; constructor
      · rintro ⟨hw,hn⟩; exact ⟨hw,fun hb => hn (hEO ⟨hw,hb⟩)⟩
      · rintro ⟨hw,hn⟩; exact ⟨hw,fun hb => hn ((mem_singleton_iff.mp hb).symm ▸ hvO)⟩
    rw [hEq]; exact hEc.inter hO.isClosed_compl
  let Other := ⋃ z : {z : I // z ≠ x}, Set.range (G.C z.1).disc.core
  let Z := ((Kobs ∪ s2bZcore sep x) ∪ Other) ∪ Ann
  have hOtherCl : IsClosed Other := by
    have hLF := G.lf.subset (fun i => (G.C i).disc.range_core_subset)
    exact (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun z =>
      (isCompact_range (G.C z.1).disc.core.continuous).isClosed
  have hZcoreCl : IsClosed (s2bZcore sep x) :=
    (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union
      (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  have hZcl : IsClosed Z := ((Qv.Q.S.isClosed_obstacleW.union hZcoreCl).union hOtherCl).union
    (hAnnc.image D.disc.core.continuous).isClosed
  have hArcRoom (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : D.zeroSheetPush (γ t) ∉ Z := by
    have hc : D.zeroSheetPush (γ t) ∈ Set.range D.disc.core :=
      ⟨⟨γ t,hγClosed t ht⟩,(D.zeroSheetPush_eq_core ⟨γ t,hγClosed t ht⟩).symm⟩
    rintro ((h | h) | h)
    · exact disjoint_left.mp ((D.disc.disjoint_K.mono_left D.disc.range_core_subset).union_right (G.core_disj x)) hc h
    · obtain ⟨z,w,heq⟩ := mem_iUnion.mp h
      by_cases ht0 : t = 0
      · rw [ht0,hγ0,D.zeroSheetPush_eq_core v] at heq
        rcases hUnique0 z.1 w heq.symm with h | h
        · exact z.2 (congrArg Prod.fst h)
        · exact z.2 (congrArg Prod.fst h)
      · exact z.2 (congrArg Prod.fst (hUnique t ht (lt_of_le_of_ne ht.1 (Ne.symm ht0)) z.1 w heq.symm))
    · obtain ⟨w,hw,heq⟩ := h
      by_cases ht0 : t = 0
      · rw [ht0,hγ0,D.zeroSheetPush_eq_core v] at heq
        rcases hUnique0 x w heq.symm with he | he
        · have hw' := hw.1
          change a/2 ≤ ‖w.1-u.1.1‖ at hw'
          rw [congrArg (fun z : I × ClosedD2 => z.2.1) he,sub_self,norm_zero] at hw' 
          linarith
        · have hw' := hw.2
          change ‖w.1-u.1.1‖ ≤ a at hw'
          rw [congrArg (fun z : I × ClosedD2 => z.2.1) he] at hw' 
          have hv' := hParamR 0 (by simp)
          rw [hγ0] at hv'
          exact (not_le_of_gt hv') hw'
      · exact hArcNoCross t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0),ht.2⟩ ⟨w,hw.2,heq⟩
  let Lm := Set.range (fun t : Icc (0:ℝ) 1 => D.zeroSheetPush (γ t.1))
  have hLmC : IsCompact Lm := isCompact_range
    ((D.disc.contMDiff_extMap.continuous.comp cdxUltra25B_self_cont_zeroLoc).comp
      (hγcd.continuous.comp continuous_subtype_val))
  obtain ⟨d,hd,hsub⟩ := hLmC.exists_cthickening_subset_open
    (hZcl.isOpen_compl.inter hNo)
    (show Lm ⊆ Zᶜ ∩ N from by
      rintro _ ⟨t,rfl⟩
      exact ⟨hArcRoom t.1 t.2,hNsub (Or.inl (Or.inr
        ⟨⟨γ t.1,hγClosed t.1 t.2⟩,(D.zeroSheetPush_eq_core ⟨γ t.1,hγClosed t.1 t.2⟩).symm⟩))⟩)
  let Supp := Metric.cthickening d Lm
  let V := Metric.thickening d Lm
  have hVSupp : V ⊆ Supp := Metric.thickening_subset_cthickening _ _
  have hVZ : Disjoint V Z := disjoint_left.mpr fun m hm hz => (hsub (hVSupp hm)).1 hz
  obtain ⟨δ,hδ,hRad⟩ := cdxUltra25B_actual_target_radial_entry_interior (G := G) x θ hθ
  have hExit (t : ℝ) (ht : t ∈ Ioc (1:ℝ) (1+δ/2)) :
      1 < ‖γ t‖ ∧ D.zeroSheetPush (γ t) ∈ ((S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4DInt) := by
    let e := (1-b)*(t-1)
    have he0 : 0 < e := mul_pos (sub_pos.mpr hb1) (sub_pos.mpr ht.1)
    have heδ : e < δ := by
      dsimp [e]; nlinarith [mul_nonneg hb.le (sub_nonneg.mpr ht.1.le),ht.2]
    have hef : f t = (1+e) • θ := by dsimp [f,e]; congr 1; ring
    have hn : ‖f t‖ = 1+e := by rw [hef,norm_smul,Real.norm_of_nonneg (by linarith),hθ,mul_one]
    have hγf : γ t = f t := R.hExterior (f t) (by rw [hn]; linarith)
    rw [hγf,hn,hef]
    exact ⟨by linarith,hRad e he0 heδ⟩
  obtain ⟨Φ,ue,hue,hDest,_,_,hFix,hFixZ,_,hMove,hMeet⟩ :=
    cdxUltra25B_pushDown_trimmed_core_along_given_arc D A V Z N
      ((S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4DInt) Metric.isOpen_thickening
      (fun _ hm => (hsub (hVSupp hm)).2) hVZ
      Tparam hTc v.1 (by simpa [hp] using (Sel.partner_lt_rcol x u).trans (G.hr_col (Sel.partner x u).1).2)
      ⟨u.1,by simp [Aparam,ha.le],hHit.trans (D.zeroSheetPush_eq_core v).symm⟩
      hIso γ hγcd hγinj hγimm hγ0 hγClosed
      (fun t ht => (hParamR t ht).le) hArcUnique
      (fun t ht => Metric.mem_thickening_iff.mpr ⟨_,⟨⟨t,ht⟩,rfl⟩,by simpa using hd⟩)
      hArcNoCross (δ/2) (by positivity) hExit
  have hSuppCl : IsClosed Supp := Metric.isClosed_cthickening
  have hSuppK : Disjoint Supp Kobs := disjoint_left.mpr fun m hm hk => (hsub hm).1 (Or.inl (Or.inl (Or.inl hk)))
  have hFixOut (m : M) (hm : m ∉ Supp) : Φ m = m ∧ Φ.toHomeomorph.symm m = m := by
    have he := hFix m (fun h => hm (hVSupp h))
    exact ⟨he,(congrArg Φ.toHomeomorph.symm he.symm).trans (Φ.toHomeomorph.symm_apply_apply m)⟩
  obtain ⟨q,hq,hq1,hAnn⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 D.disc hAnnc hSuppCl
    (fun w hw h => (hsub h).1 (Or.inr ⟨w,hw,rfl⟩))
  let c : Fin 1 → Euc2 := fun _ => u.1.1
  let rad : Fin 1 → ℝ := fun _ => a
  have hpw (t : ℝ) : Pairwise (fun i j : Fin 1 => Disjoint (ball (c i) t) (ball (c j) t)) := by
    intro i j h; exact (h (Subsingleton.elim i j)).elim
  obtain ⟨Wt,lam,_,_,_,hLam,hExt,hCore,hWtFram,_,hBij⟩ :=
    swarmW13_thin_disc_in_balls D.disc D.bij_fderiv c (fun _ => 2*a) (fun _ => q/2)
      (fun _ => by positivity) (fun _ => hAopen) (hpw _) (fun _ => by positivity)
      (fun _ => by linarith)
  have hAnnOut (j : Fin 1) (z w : Euc2) (hz1 : rad j/2 < ‖z-c j‖)
      (hz2 : ‖z-c j‖ < rad j) (hw : ‖w‖ < 3/2) :
      Wt.extMap (euc2ProdToEuc4 (z,w)) ∉ Supp := by
    have hz : z ∈ ClosedD2 := ball_subset_closedBall (hAopen (mem_ball.mpr (by rw [dist_eq_norm]; dsimp [rad,c] at *; linarith)))
    have hqW : ‖(q/2) • w‖ ≤ q := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]; nlinarith
    let g : StandardHandle := (⟨z,hz⟩,⟨(q/2) • w,mem_closedBall_zero_iff.mpr (hqW.trans hq1)⟩)
    rw [hExt]
    have h1 : euc4FstCLM (euc2ProdToEuc4 (z,w)) = z := by ext i; fin_cases i <;> rfl
    have h2 : euc4SndCLM (euc2ProdToEuc4 (z,w)) = w := by ext i; fin_cases i <;> rfl
    rw [h1,h2,show lam z = q/2 from hLam j z (by dsimp [c,rad] at *; linarith)]
    change D.disc.extMap (handleToEuc4 g) ∉ Supp
    rw [D.disc.extMap_eq]
    exact fun h => Set.disjoint_left.mp hAnn ⟨g,⟨⟨hz1.le,hz2.le⟩,hqW⟩,rfl⟩ h
  obtain ⟨W,hFIn,hFOut,hIn,hOut,hFr,hWbij⟩ :=
    swarmW13_piecewise_diffeo_disc Wt hBij c rad (fun _ => ha)
      (fun _ => (ball_subset_ball (by linarith : a ≤ 2*a)).trans hAopen) (hpw a)
      (fun _ => Supp) (fun _ => Φ) (fun _ => hSuppCl) (fun _ => hSuppK)
      (fun _ => hFixOut) hAnnOut
  have hWOut (w : ClosedD2) (hw : a ≤ ‖w.1-u.1.1‖) : W.core w = D.disc.core w := by
    rw [hOut w (fun _ => hw),hCore]
  have hWIn (w : ClosedD2) (hw : ‖w.1-u.1.1‖ ≤ a) : W.core w = Φ (D.disc.core w) := by
    rcases lt_or_eq_of_le hw with hh | hh
    · rw [hIn (0 : Fin 1) w hh,hCore]
    · rw [hWOut w hh.ge]
      exact (hFixOut _ (fun hs => (hsub hs).1 (Or.inr ⟨w,⟨by linarith,hw⟩,rfl⟩))).1.symm
  have hPres (m : M) (hm : m ∈ Z) (w : ClosedD2) : W.core w = m ↔ D.disc.core w = m := by
    by_cases hw : a ≤ ‖w.1-u.1.1‖
    · rw [hWOut w hw]
    · rw [hWIn w (le_of_lt (lt_of_not_ge hw))]
      exact ⟨fun h => Φ.injective (h.trans (hFixZ m hm).symm),fun h => by rw [h,hFixZ m hm]⟩
  have hFrN : Set.range W.framing ⊆ N := hFr.trans
    (union_subset (hWtFram.trans fun _ hm => hNsub (Or.inl (Or.inl hm)))
      (iUnion_subset fun _ _ hm => (hsub hm).2))
  have hStageN (k : Qv.Q.S.κ) (hk : k ≠ x.1) :
      Disjoint (W.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening := by
    rw [Set.disjoint_left]
    rintro m ⟨w,hw,he⟩ hm
    have hz : m ∈ Z := Or.inl (Or.inl (Or.inr (Or.inl
      (SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 hk.symm hm))))
    have he' : D.disc.core w = m := (hPres m hz w).mp he
    exact G.open_disj x w hw (Or.inl (Or.inl (mem_iUnion.mpr ⟨k,he' ▸ hm⟩)))
  refine ⟨W,ue,a,N,hNo,hNsmall,fun _ hm => hNsub (Or.inr hm),hFrN,hStageN,
    ha,haCut,(ball_subset_ball (by linarith : a ≤ 2*a)).trans hAopen,
    hue,hDest,?_,hWbij,fun p => (W.agrees_boundary p).trans (D.disc.agrees_boundary p).symm,hWOut,?_,?_,?_⟩
  · rw [hWIn u.1 (by simp [ha.le]),hHit,← D.zeroSheetPush_eq_core v,hMove]
  · have hEqA : W.core '' Aparam = Φ '' A := by
      ext m; constructor
      · rintro ⟨w,hw,rfl⟩; exact ⟨_,⟨w,hw,rfl⟩,(hWIn w hw).symm⟩
      · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩; exact ⟨w,hw,hWIn w hw⟩
    have hEqT : W.core '' Tparam = D.disc.core '' Tparam := by
      ext m; constructor
      · rintro ⟨w,hw,rfl⟩; exact ⟨w,hw,(hWOut w hw).symm⟩
      · rintro ⟨w,hw,rfl⟩; exact ⟨w,hw,hWOut w hw⟩
    rw [hEqA,hEqT,hMeet,D.zeroSheetPush_eq_core v,← hHit]
  · intro z hzx
    have hz (m : M) (hm : m ∈ Set.range (G.C z).disc.core) : m ∈ Z :=
      Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨z,hzx⟩,hm⟩))
    ext m; constructor <;> rintro ⟨⟨w,hw⟩,hm⟩
    · exact ⟨⟨w,(hPres m (hz m hm) w).mp hw⟩,hm⟩
    · exact ⟨⟨w,(hPres m (hz m hm) w).mpr hw⟩,hm⟩
  · intro m
    rw [Set.disjoint_left]
    rintro z ⟨w,hw⟩ hz
    exact Set.disjoint_left.mp (cdxUltra25B_prop162_mustSeparate_empty (G := G) x m)
      ⟨w,(hPres z (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m,hz⟩))))) w).mp hw⟩ hz
#print axioms cdxUltra25B_transfer_actual_self_hit_controlled_into_stage1
end Poincare4DModern.Core
