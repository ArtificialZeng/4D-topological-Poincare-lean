import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_07A_ControlledDistinctBBTransfer4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `Sub25BInj_07B`: Controlled-Diameter Single-Branch Self-Hit Transfer (`x = y`) & Frontier Distinction

Completes the B–B / general transfer dichotomy alongside `Sub25BInj_07A`:

1. **`sub25BInj_controlled_self_hit_to_retained_pole`** (`x = y`, including B-self):
   Unconditionally moves one selected self-crossing `(x, u) ↔ (x, v)` all the way into any
   prescribed retained donor pole `e = (Qv.Q.S.whitney x.1).core z` as a globally regular
   (`bij_fderiv`) `W' : CInfFramedDisc (s2bParBdry x)` with:
   - exact frozen V3 `HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range W'.framing)`,
   - global avoidance of EVERY foreign Stage-1 shell `(S1.T k)` (`k ≠ x.1`),
   - avoidance of OWN Stage-1 shell `(S1.T x.1)` on the punctured open core `OpenD2 \ ball u.1 a`,
   - exact self-hit deletion `W'.core '' Aparam ∩ W'.core '' Tparam = ... \ {(G.C x).disc.core u.1}`,
   - exact retained sheet, third-sheet, boundary, and Class-I (`M_A1 ∪ exactDualCore M_B1`) clearance.
2. **`sub25BInj_self_hit_must_cross_own_stage1_frontier`**:
   Sharp topological distinction theorem certifying that any continuous disc map `f : ClosedD2 → M`
   landing an interior point inside `(S1.T x.1)` while keeping another interior point outside
   `(S1.T x.1)` MUST cross `frontier (S1.T x.1)` on `OpenD2` — proving rigorously why `x = y`
   outputs a regular `CInfFramedDisc` awaiting donor excision/tubing rather than an unpunctured
   `SmoothCap4D` avoiding own `(S1.T x.1)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private safeStage safeStage_sub safeStage_bdy safeStage_core interior_to_retained from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D

section ControlledSelfBB

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Kobs" => stage3WhitneyObstacle P Qv.Q.S.F'

/-- **Theorem 2 (Single-Branch Self-Intersection `x = y`, including B-self)**:
Unconditionally transfers one selected self-intersection `(x, u) ↔ (x, v)` all the way to any
prescribed retained donor pole `e = (Qv.Q.S.whitney x.1).core z` as a globally regular
(`bij_fderiv`) `W' : CInfFramedDisc (s2bParBdry x)`, with exact frozen V3 body diameter
`extra05E_r1BodyRadius η_fill`, global avoidance of every foreign Stage-1 shell `(S1.T k)`
(`k ≠ x.1`), avoidance of own Stage-1 shell on the punctured open core `OpenD2 \ ball u.1 a`,
exact self-hit deletion, and exact third-sheet & Class-I preservation. -/
theorem sub25BInj_controlled_self_hit_to_retained_pole
    (Sel : Extra05EPunctureSelection G)
    (x : I) (u : Sel.P x) (hself : x = (Sel.partner x u).1)
    (z : ClosedD2)
    (hr : ∀ i, (S1.δ x.1).1 i ≤ ‖z.1 - (S1.C x.1).u i‖)
    (hoff : (Qv.Q.S.whitney x.1).core z ≠ Qv.Q.q x.1) :
    let e := (Qv.Q.S.whitney x.1).core z
    ∃ (W' : CInfFramedDisc (s2bParBdry x)) (a : ℝ),
      0 < a ∧ ball u.1.1 a ⊆ OpenD2 ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range W'.framing) ∧
      (∀ k : Qv.Q.S.κ, k ≠ x.1 →
        Disjoint (Set.range W'.core) (S1.T k).stage.toThickened.thickening) ∧
      Disjoint (W'.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2 ∧ a ≤ ‖w.1 - u.1.1‖})
        (S1.T x.1).stage.toThickened.thickening ∧
      W'.core u.1 = e ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) (handleToEuc4 p))) ∧
      (∀ p : attachingRegion, W'.framing p.1 = (G.C x).disc.framing p.1) ∧
      (∀ w : ClosedD2, a ≤ ‖w.1 - u.1.1‖ → W'.core w = (G.C x).disc.core w) ∧
      W'.core '' {w : ClosedD2 | ‖w.1 - u.1.1‖ ≤ a} ∩
        W'.core '' {w : ClosedD2 | a ≤ ‖w.1 - u.1.1‖} =
        ((G.C x).disc.core '' {w : ClosedD2 | ‖w.1 - u.1.1‖ ≤ a} ∩
          (G.C x).disc.core '' {w : ClosedD2 | a ≤ ‖w.1 - u.1.1‖}) \
            {(G.C x).disc.core u.1} ∧
      (∀ w : I, w ≠ x → Set.range W'.core ∩ Set.range (G.C w).disc.core =
        Set.range (G.C x).disc.core ∩ Set.range (G.C w).disc.core) ∧
      ∀ m, Disjoint (Set.range W'.core)
        (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  intro e
  let D := G.C x
  let v := (Sel.partner x u).2
  have hp : Sel.partner x u = (x, v) := Prod.ext hself.symm rfl
  have hHit : D.disc.core u.1 = D.disc.core v := by
    have h := Sel.partner_hit x u; rw [hp] at h; exact h
  have hUnique0 (w : I) (q : ClosedD2) (heq : D.disc.core v = (G.C w).disc.core q) :
      (w, q) = (x, u.1) ∨ (w, q) = (x, v) := by
    have h := Sel.partner_unique x u w q; rw [hp] at h; exact h heq
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  have hmeet : (Set.range D.disc.framing ∩ Set.range D.disc.core).Nonempty :=
    ⟨D.disc.core u.1, D.disc.range_core_subset ⟨u.1, rfl⟩, ⟨u.1, rfl⟩⟩
  obtain ⟨N, hNo, hNsub, hNsmall⟩ := sub25BInj_bodyRadius_pair_and_stage1_nhd (G := G) x x hmeet
  -- Step 1: Domain-localized self-hit push-down into `(S1.t x.1) '' modelPuncturedTorus4DInt` inside `N`.
  obtain ⟨γ, δ_ex, hγcd, hγinj, hγimm, hγ0, hγClosed, hAwayP, hUnique, hδ_ex, hExit⟩ :=
    sub25BInj_pushDownRay_arc Sel x ⟨v, ⟨x, u, hp⟩⟩
  let L := γ '' Icc (0 : ℝ) 1
  have hLc : IsCompact L := isCompact_Icc.image hγcd.continuous
  have huL : u.1.1 ∉ L := by rintro ⟨t, ht, he⟩; exact hAwayP t ht u he.symm
  let Bad := ((fun w : ClosedD2 × ClosedD2 => w.1.1) ''
    {w | w.1 ≠ w.2 ∧ D.disc.core w.1 = D.disc.core w.2}) \ {u.1.1}
  have hBadc : IsClosed Bad := (((G.self_fin x).image fun w => w.1.1).subset sdiff_subset).isClosed
  have huO : u.1.1 ∈ (OpenD2 \ Bad) \ L :=
    ⟨⟨mem_ball_zero_iff.mpr ((Sel.P_lt_rcol x u.1 u.2).trans (G.hr_col x).2),
      fun h => h.2 (mem_singleton _)⟩, huL⟩
  obtain ⟨e0, he0, hE0⟩ := Metric.isOpen_iff.mp ((isOpen_ball.sdiff hBadc).sdiff hLc.isClosed) _ huO
  let a := e0 / 4
  have ha : 0 < a := by positivity
  have hBall : closedBall u.1.1 (2 * a) ⊆ (OpenD2 \ Bad) \ L :=
    (closedBall_subset_ball (by dsimp [a]; linarith)).trans hE0
  have hAopen : ball u.1.1 (2 * a) ⊆ OpenD2 :=
    ball_subset_closedBall.trans (hBall.trans (sdiff_subset.trans sdiff_subset))
  let Aparam : Set ClosedD2 := {w | ‖w.1 - u.1.1‖ ≤ a}
  let Tparam : Set ClosedD2 := {w | a ≤ ‖w.1 - u.1.1‖}
  let Annparam : Set ClosedD2 := {w | a / 2 ≤ ‖w.1 - u.1.1‖ ∧ ‖w.1 - u.1.1‖ ≤ a}
  let A := D.disc.core '' Aparam
  let Ann := D.disc.core '' Annparam
  have hAc : IsCompact Aparam := (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact
  have hTc : IsCompact Tparam := (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact
  have hAnnc : IsCompact Annparam := ((isClosed_le continuous_const
    (continuous_subtype_val.sub continuous_const).norm).inter
    (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)).isCompact
  have hAparamBall (w : ClosedD2) (hw : w ∈ Aparam) : w.1 ∈ closedBall u.1.1 (2 * a) := by
    rw [mem_closedBall, dist_eq_norm]; change ‖w.1 - u.1.1‖ ≤ a at hw; linarith
  have hParamR (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a < ‖γ t - u.1.1‖ := by
    by_contra! hh
    exact (hBall (hAparamBall ⟨γ t, hγClosed t ht⟩ hh)).2 ⟨t, ht, rfl⟩
  have hArcUnique (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (w : ClosedD2) (hw : w ∈ Tparam)
      (heq : D.zeroSheetPush (γ t) = D.zeroSheetPush w.1) : w.1 = γ t := by
    by_cases ht0 : t = 0
    · rw [ht0, hγ0, D.zeroSheetPush_eq_core v, D.zeroSheetPush_eq_core w] at heq
      rcases hUnique0 x w heq with h | h
      · have hwu : w = u.1 := congrArg Prod.snd h
        have ha0 : a ≤ 0 := by simpa [Tparam, hwu] using hw
        linarith
      · rw [ht0, hγ0]; exact congrArg (fun q : I × ClosedD2 => q.2.1) h
    · rw [D.zeroSheetPush_eq_core w] at heq
      exact (hUnique t ht (lt_of_le_of_ne ht.1 (Ne.symm ht0)) x w heq).2
  have hArcNoCross (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : D.zeroSheetPush (γ t) ∉ A := by
    rintro ⟨w, hw, heq⟩
    have hew := (hUnique t ⟨ht.1.le, ht.2⟩ ht.1 x w heq.symm).2
    exact (not_le_of_gt (hParamR t ⟨ht.1.le, ht.2⟩)) (by change ‖w.1 - u.1.1‖ ≤ a at hw; rwa [hew] at hw)
  have hIso : IsClosed ((D.zeroSheetPush ⁻¹' A) \ {v.1}) := by
    let E := D.zeroSheetPush ⁻¹' A
    have hEc : IsClosed E := (hAc.image D.disc.core.continuous).isClosed.preimage
      (D.disc.contMDiff_extMap.continuous.comp sub25BInj_cont_zeroLoc)
    let O := OpenD2 \ closedBall u.1.1 a
    have hvO : v.1 ∈ O := by
      have hvsmall := Sel.partner_lt_rcol x u; rw [hp] at hvsmall
      refine ⟨mem_ball_zero_iff.mpr (hvsmall.trans (G.hr_col x).2), fun hh => ?_⟩
      have h := hParamR 0 (by simp); rw [hγ0] at h
      exact (not_le_of_gt h) (by simpa [dist_eq_norm] using hh)
    have hEO : E ∩ O ⊆ {v.1} := by
      rintro w ⟨⟨q, hq, heq⟩, hw⟩
      let w' : ClosedD2 := ⟨w, ball_subset_closedBall hw.1⟩
      have hqw : q ≠ w' := fun he => hw.2 (by
        rw [← show q.1 = w from congrArg Subtype.val he, mem_closedBall, dist_eq_norm]; exact hq)
      have hqHit : D.disc.core q = D.disc.core w' := heq.trans (D.zeroSheetPush_eq_core w')
      have hwu : q = u.1 := Subtype.ext (by
        by_contra hne; exact (hBall (hAparamBall q hq)).1.2 ⟨⟨(q, w'), ⟨hqw, hqHit⟩, rfl⟩, hne⟩)
      rcases hUnique0 x w' (hHit.symm.trans (hwu ▸ hqHit)) with he | he
      · exact False.elim (hqw (hwu.trans (congrArg Prod.snd he).symm))
      · exact congrArg (fun q : I × ClosedD2 => q.2.1) he
    have hEq : E \ {v.1} = E ∩ Oᶜ := by
      ext w; constructor
      · rintro ⟨hw, hn⟩; exact ⟨hw, fun hb => hn (hEO ⟨hw, hb⟩)⟩
      · rintro ⟨hw, hn⟩; exact ⟨hw, fun hb => hn ((mem_singleton_iff.mp hb).symm ▸ hvO)⟩
    rw [hEq]; exact hEc.inter (isOpen_ball.sdiff isClosed_closedBall).isClosed_compl
  let Other := ⋃ w : {w : I // w ≠ x}, Set.range (G.C w.1).disc.core
  let Z := ((Kobs ∪ s2bZcore sep x) ∪ Other) ∪ Ann
  have hOtherCl : IsClosed Other :=
    ((G.lf.subset fun i => (G.C i).disc.range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun w =>
      (isCompact_range (G.C w.1).disc.core.continuous).isClosed
  have hZcl : IsClosed Z :=
    ((Qv.Q.S.isClosed_obstacleW.union
      ((SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 x.1).union
        (s2b_isClosed_iUnion_MA1_exactDualCore sep))).union hOtherCl).union
      (hAnnc.image D.disc.core.continuous).isClosed
  have hArcRoom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : D.zeroSheetPush (γ t) ∈ Zᶜ ∩ N := by
    have hc : D.zeroSheetPush (γ t) ∈ Set.range D.disc.core :=
      ⟨⟨γ t, hγClosed t ht⟩, (D.zeroSheetPush_eq_core ⟨γ t, hγClosed t ht⟩).symm⟩
    refine ⟨?_, hNsub (Or.inl (Or.inr hc))⟩
    rintro ((h | h) | h)
    · exact disjoint_left.mp ((D.disc.disjoint_K.mono_left D.disc.range_core_subset).union_right
        (G.core_disj x)) hc h
    · obtain ⟨w, q, heq⟩ := mem_iUnion.mp h
      by_cases ht0 : t = 0
      · rw [ht0, hγ0, D.zeroSheetPush_eq_core v] at heq
        rcases hUnique0 w.1 q heq.symm with h | h <;> exact w.2 (congrArg Prod.fst h)
      · exact w.2 (hUnique t ht (lt_of_le_of_ne ht.1 (Ne.symm ht0)) w.1 q heq.symm).1
    · obtain ⟨w, hw, heq⟩ := h
      by_cases ht0 : t = 0
      · rw [ht0, hγ0, D.zeroSheetPush_eq_core v] at heq
        rcases hUnique0 x w heq.symm with he | he
        · have hw' := hw.1; change a / 2 ≤ ‖w.1 - u.1.1‖ at hw'
          rw [congrArg (fun q : I × ClosedD2 => q.2.1) he, sub_self, norm_zero] at hw'; linarith
        · have hw' := hw.2; change ‖w.1 - u.1.1‖ ≤ a at hw'
          rw [congrArg (fun q : I × ClosedD2 => q.2.1) he] at hw'
          have hv' := hParamR 0 (by simp); rw [hγ0] at hv'; exact (not_le_of_gt hv') hw'
      · exact hArcNoCross t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩ ⟨w, hw.2, heq⟩
  let Lm := Set.range fun t : Icc (0 : ℝ) 1 => D.zeroSheetPush (γ t.1)
  have hLmC : IsCompact Lm := isCompact_range
    ((D.disc.contMDiff_extMap.continuous.comp sub25BInj_cont_zeroLoc).comp
      (hγcd.continuous.comp continuous_subtype_val))
  obtain ⟨d, hd, hsub⟩ := hLmC.exists_cthickening_subset_open (hZcl.isOpen_compl.inter hNo)
    (by rintro _ ⟨t, rfl⟩; exact hArcRoom t.1 t.2)
  let Supp := Metric.cthickening d Lm
  let V := Metric.thickening d Lm
  have hVSupp : V ⊆ Supp := Metric.thickening_subset_cthickening _ _
  have hVZ : Disjoint V Z := disjoint_left.mpr fun m hm hz => (hsub (hVSupp hm)).1 hz
  obtain ⟨Φ, ue, _, hDest, _, _, hFix, hFixZ, _, hMove, hMeet⟩ :=
    cdxUltra25B_pushDown_trimmed_core_along_given_arc D A V Z Kobsᶜ
      ((S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4DInt)
      Metric.isOpen_thickening
      (fun _ hm hk => disjoint_left.mp hVZ hm (Or.inl (Or.inl (Or.inl hk)))) hVZ
      Tparam hTc v.1
      (by simpa [hp] using (Sel.partner_lt_rcol x u).trans (G.hr_col (Sel.partner x u).1).2)
      ⟨u.1, by simp [Aparam, ha.le], hHit.trans (D.zeroSheetPush_eq_core v).symm⟩
      hIso γ hγcd hγinj hγimm hγ0 hγClosed
      (fun t ht => (hParamR t ht).le) hArcUnique
      (fun t ht => Metric.mem_thickening_iff.mpr ⟨_, ⟨⟨t, ht⟩, rfl⟩, by simpa using hd⟩)
      hArcNoCross δ_ex hδ_ex hExit
  have hFixOut (m : M) (hm : m ∉ Supp) : Φ m = m ∧ Φ.toHomeomorph.symm m = m := by
    have he := hFix m fun h => hm (hVSupp h)
    exact ⟨he, (congrArg Φ.toHomeomorph.symm he.symm).trans (Φ.toHomeomorph.symm_apply_apply m)⟩
  obtain ⟨q, hq, hq1, hAnn⟩ := swarmW13_disc_tube_avoid_closed_on_closedD2 D.disc hAnnc
    Metric.isClosed_cthickening (fun w hw h => (hsub h).1 (Or.inr ⟨w, hw, rfl⟩))
  let c : Fin 1 → Euc2 := fun _ => u.1.1
  let rad : Fin 1 → ℝ := fun _ => a
  have hpw (t : ℝ) : Pairwise fun i j : Fin 1 => Disjoint (ball (c i) t) (ball (c j) t) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  obtain ⟨Wt, lam, _, _, _, hLam, hExt, hCore, hWtFram, _, hBij⟩ :=
    swarmW13_thin_disc_in_balls D.disc D.bij_fderiv c (fun _ => 2 * a) (fun _ => q / 2)
      (fun _ => by positivity) (fun _ => hAopen) (hpw _) (fun _ => by positivity)
      (fun _ => by linarith)
  have hAnnOut (j : Fin 1) (z' w' : Euc2) (hz1 : rad j / 2 < ‖z' - c j‖)
      (hz2 : ‖z' - c j‖ < rad j) (hw : ‖w'‖ < 3 / 2) :
      Wt.extMap (euc2ProdToEuc4 (z', w')) ∉ Supp := by
    have hz : z' ∈ ClosedD2 := ball_subset_closedBall (hAopen (mem_ball.mpr (by
      rw [dist_eq_norm]; dsimp [rad, c] at *; linarith)))
    have hqW : ‖(q / 2) • w'‖ ≤ q := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith
    let g : StandardHandle := (⟨z', hz⟩, ⟨(q / 2) • w', mem_closedBall_zero_iff.mpr (hqW.trans hq1)⟩)
    rw [hExt]
    have h1 : euc4FstCLM (euc2ProdToEuc4 (z', w')) = z' := by ext i; fin_cases i <;> rfl
    have h2 : euc4SndCLM (euc2ProdToEuc4 (z', w')) = w' := by ext i; fin_cases i <;> rfl
    rw [h1, h2, hLam j z' (by dsimp [c, rad] at *; linarith)]
    change D.disc.extMap (handleToEuc4 g) ∉ Supp; rw [D.disc.extMap_eq]
    exact fun h => disjoint_left.mp hAnn ⟨g, ⟨⟨hz1.le, hz2.le⟩, hqW⟩, rfl⟩ h
  obtain ⟨W, _, _, hIn, hOut, hWFramSub, hWbij⟩ :=
    swarmW13_piecewise_diffeo_disc Wt hBij c rad (fun _ => ha)
      (fun _ => (ball_subset_ball (by linarith : a ≤ 2 * a)).trans hAopen) (hpw a)
      (fun _ => Supp) (fun _ => Φ) (fun _ => Metric.isClosed_cthickening)
      (fun _ => disjoint_left.mpr fun m hm hk => (hsub hm).1 (Or.inl (Or.inl (Or.inl hk))))
      (fun _ => hFixOut) hAnnOut
  have hWFramN : Set.range W.framing ⊆ N :=
    hWFramSub.trans (union_subset (hWtFram.trans (fun _ h => hNsub (Or.inl (Or.inl h))))
      (iUnion_subset fun _ _ h => (hsub h).2))
  have hWOut (w : ClosedD2) (hw : a ≤ ‖w.1 - u.1.1‖) : W.core w = D.disc.core w := by
    rw [hOut w fun _ => hw, hCore]
  have hWIn (w : ClosedD2) (hw : ‖w.1 - u.1.1‖ ≤ a) : W.core w = Φ (D.disc.core w) := by
    rcases lt_or_eq_of_le hw with hh | hh
    · rw [hIn (0 : Fin 1) w hh, hCore]
    · rw [hWOut w hh.ge]
      exact (hFixOut _ fun hs => (hsub hs).1 (Or.inr ⟨w, ⟨by linarith, hw⟩, rfl⟩)).1.symm
  have hPres (m : M) (hm : m ∈ Z) (w : ClosedD2) : W.core w = m ↔ D.disc.core w = m := by
    by_cases hw : a ≤ ‖w.1 - u.1.1‖
    · rw [hWOut w hw]
    · rw [hWIn w (le_of_lt (lt_of_not_ge hw))]
      exact ⟨fun h => Φ.injective (h.trans (hFixZ m hm).symm), fun h => by rw [h, hFixZ m hm]⟩
  have hWCoreU : W.core u.1 = D.zeroSheetPush ue := by
    rw [hWIn u.1 (by simp [ha.le]), hHit, ← D.zeroSheetPush_eq_core v, hMove]
  have hWSelf : W.core '' Aparam ∩ W.core '' Tparam =
      (D.disc.core '' Aparam ∩ D.disc.core '' Tparam) \ {D.disc.core u.1} := by
    have hEqA : W.core '' Aparam = Φ '' A := by
      ext m; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨_, ⟨w, hw, rfl⟩, (hWIn w hw).symm⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, hWIn w hw⟩
    have hEqT : W.core '' Tparam = D.disc.core '' Tparam := by
      ext m; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (hWOut w hw).symm⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, hWOut w hw⟩
    rw [hEqA, hEqT, hMeet, D.zeroSheetPush_eq_core v, ← hHit]
  have hWForS1 (k : Qv.Q.S.κ) (hk : k ≠ x.1) :
      Disjoint (Set.range W.core) (S1.T k).stage.toThickened.thickening := by
    rw [Set.disjoint_left]; rintro m ⟨w, hw⟩ hm
    have hmZ : m ∈ Z := Or.inl (Or.inl (Or.inr (Or.inl
      (SwarmV5Close.v5cStage1ExtObstacle_foreign_stage1_sub S1 hk.symm hm))))
    have hDw : D.disc.core w = m := (hPres m hmZ w).mp hw
    by_cases hwO : (w : Euc2) ∈ OpenD2
    · exact G.open_disj x w hwO (Or.inl (Or.inl (mem_iUnion.mpr ⟨k, hDw.symm ▸ hm⟩)))
    · have hw1 : ‖w.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp w.2)
        (le_of_not_gt fun h => hwO (mem_ball_zero_iff.mpr h))
      let qAtt : attachingRegion := ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_sphere_zero_iff_norm.mpr hw1⟩
      have hBdy : m ∈ (S1.T x.1).stage.toThickened.thickening := by
        rw [← hDw]; change D.disc.framing qAtt.1 ∈ _; rw [D.disc.agrees_boundary qAtt]
        rcases x with ⟨l, ⟨j | j, h⟩⟩
        · exact (S1.T l).stage.toThickened.basisA_subset j ⟨qAtt, rfl⟩
        · exact (S1.T l).stage.toThickened.basisB_subset j ⟨qAtt, rfl⟩
      exact disjoint_left.mp (S1.stage1_pw hk.symm) hBdy hm
  have hWOther (w : I) (hwx : w ≠ x) :
      Set.range W.core ∩ Set.range (G.C w).disc.core =
        Set.range D.disc.core ∩ Set.range (G.C w).disc.core := by
    ext m; constructor <;> rintro ⟨⟨q, hq⟩, hm⟩
    · exact ⟨⟨q, (hPres m (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨w, hwx⟩, hm⟩))) q).mp hq⟩, hm⟩
    · exact ⟨⟨q, (hPres m (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨w, hwx⟩, hm⟩))) q).mpr hq⟩, hm⟩
  have hWMain (m : Qv.Q.S.κ) : Disjoint (Set.range W.core)
      (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    rw [Set.disjoint_left]; rintro q ⟨w, hw⟩ hq
    exact disjoint_left.mp (cdxUltra25B_prop162_mustSeparate_empty (G := G) x m)
      ⟨w, (hPres q (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m, hq⟩))))) w).mp hw⟩ hq
  -- Step 2: Controlled push along `safeStage x.1` inside `N` fixing `Tparam`, foreign Stage-1, etc.!
  let aPt := D.zeroSheetPush ue
  by_cases hae : aPt = e
  · refine ⟨W, a, ha, (ball_subset_ball (by linarith : a ≤ 2 * a)).trans hAopen,
      hNsmall.mono hWFramN, hWForS1, ?_, hae ▸ hWCoreU, hWbij,
      fun p => (W.agrees_boundary p).trans (D.disc.agrees_boundary p).symm,
      hWOut, hWSelf, hWOther, hWMain⟩
    rw [Set.disjoint_left]; rintro m ⟨w, ⟨hwO, hwA⟩, rfl⟩ hm
    rw [hWOut w hwA] at hm
    exact G.open_disj x w hwO (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hm⟩)))
  let Main := ⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let ForS1 := ⋃ k : {k : Qv.Q.S.κ // k ≠ x.1}, (S1.T k.1).stage.toThickened.thickening
  let Timg := D.disc.core '' Tparam
  let Ffix := (Kobs ∪ Set.range (s2bParBdry x).map) ∪ ((Main ∪ Other) ∪ (ForS1 ∪ Timg))
  have hForS1Cl : IsClosed ForS1 :=
    ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun k =>
      (S1.T k.1).stage.toThickened.isCompact_thickening.isClosed
  have hFcl : IsClosed Ffix :=
    (Qv.Q.S.isClosed_obstacleW.union
      (isCompact_range (s2bParBdry x).isEmbedding.continuous).isClosed).union
      (((s2b_isClosed_iUnion_MA1_exactDualCore sep).union hOtherCl).union
        (hForS1Cl.union (hTc.image D.disc.core.continuous).isClosed))
  have hPath := interior_to_retained (sep := sep) x hDest z hr hoff
  have hPathU : JoinedIn (Ffixᶜ ∩ N) aPt e := hPath.mono fun m hm => by
    have hSt := safeStage_sub (S1 := S1) x.1 hm.1
    refine ⟨?_, hNsub (Or.inr hSt)⟩
    rintro ((hK | hB) | ((hM | hO) | (hF | hT)))
    · exact disjoint_left.mp (S1.T x.1).stage.toThickened.disjoint_K hSt hK
    · exact disjoint_left.mp (safeStage_bdy (sep := sep) x.1 x) hm.1 hB
    · obtain ⟨k, hA | hExact⟩ := mem_iUnion.mp hM
      · exact disjoint_left.mp (sub25BInj_stage1_disj_M1_core (sep := sep) x.1 k) hSt (Or.inl hA)
      · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (sep.M_B1 k)
          (sep.validMB1.hCollar k)] at hExact
        rcases hExact with hN' | ⟨q, _, hq⟩
        · exact hm.2 (mem_iUnion.mpr ⟨k, hN'⟩)
        · exact disjoint_left.mp (sub25BInj_stage1_disj_M1_core (sep := sep) x.1 k) hSt (Or.inr ⟨q, hq⟩)
    · obtain ⟨w, hw⟩ := mem_iUnion.mp hO
      exact disjoint_left.mp (safeStage_core (G := G) x.1 w.1) hm.1 hw
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hF
      exact disjoint_left.mp (S1.stage1_pw k.2.symm) hSt hk
    · exact disjoint_left.mp (safeStage_core (G := G) x.1 x) hm.1 (image_subset_range _ _ hT)
  obtain ⟨γ2, hγ2⟩ := hPathU
  obtain ⟨φ, W2, _, hW2sub, hφout, hMove2⟩ :=
    exists_guidingArcPushDiffeo (hFcl.isOpen_compl.inter hNo) isClosed_empty isSmooth2DTrace_empty
      (disjoint_compl_left.mono_left (sdiff_subset.trans inter_subset_left))
      hae (notMem_empty _) (notMem_empty _) γ2 hγ2
  have hφfix (m : M) (hm : m ∈ Ffix) : φ m = m :=
    hφout m fun h => (hW2sub h).1.1 hm
  have hφN : MapsTo φ N N := fun m hm => by
    by_cases hW : m ∈ W2
    · by_contra hnot
      have hfix : φ (φ m) = φ m := hφout (φ m) fun h => hnot (hW2sub h).1.2
      exact hnot ((φ.injective hfix).symm ▸ hm)
    · rw [hφout m hW]; exact hm
  have hφK : Disjoint (φ '' Set.range W.framing) Kobs := by
    rw [Set.disjoint_left]; rintro q ⟨m, hm, he⟩ hq
    have hfix : φ q = q := hφfix q (Or.inl (Or.inl hq))
    exact disjoint_left.mp W.disjoint_K (φ.injective (he.trans hfix.symm) ▸ hm) hq
  obtain ⟨W', _, hW'core, hW'fram, hW'coreRange, hW'bij⟩ :=
    sub25BInj_cinfFramedDisc_mapDiffeoRel W hWbij φ hφK (fun p => hφfix _ (Or.inl (Or.inr ⟨p, rfl⟩)))
  have hW'FramN : Set.range W'.framing ⊆ N := by
    rw [hW'fram]; exact image_subset_iff.mpr fun m hm => hφN (hWFramN hm)
  have hW'Out (w : ClosedD2) (hw : a ≤ ‖w.1 - u.1.1‖) : W'.core w = D.disc.core w := by
    rw [hW'core w, hWOut w hw, hφfix _ (Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩)))]
  have hW'Self : W'.core '' Aparam ∩ W'.core '' Tparam =
      (D.disc.core '' Aparam ∩ D.disc.core '' Tparam) \ {D.disc.core u.1} := by
    have hEqA : W'.core '' Aparam = φ '' (W.core '' Aparam) := by
      ext m; simp only [mem_image, hW'core]; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨W.core w, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    have hEqT : W'.core '' Tparam = φ '' (W.core '' Tparam) := by
      ext m; simp only [mem_image, hW'core]; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨W.core w, ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
    rw [hEqA, hEqT, ← image_inter φ.injective, hWSelf]
    ext m; constructor
    · rintro ⟨q, hq, rfl⟩
      have hfix : φ q = q := hφfix q (Or.inr (Or.inr (Or.inr hq.1.2)))
      rwa [hfix]
    · intro hm
      exact ⟨m, hm, hφfix m (Or.inr (Or.inr (Or.inr hm.1.2)))⟩
  refine ⟨W', a, ha, (ball_subset_ball (by linarith : a ≤ 2 * a)).trans hAopen,
    hNsmall.mono hW'FramN, ?_, ?_, by rw [hW'core, hWCoreU, hMove2], hW'bij,
    fun p => (W'.agrees_boundary p).trans (D.disc.agrees_boundary p).symm,
    hW'Out, hW'Self, ?_, ?_⟩
  · intro k hk
    rw [hW'coreRange, Set.disjoint_left]; rintro q ⟨m, hm, he⟩ hq
    have hfix : φ q = q := hφfix q (Or.inr (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨k, hk⟩, hq⟩))))
    exact disjoint_left.mp (hWForS1 k hk) (φ.injective (he.trans hfix.symm) ▸ hm) hq
  · rw [Set.disjoint_left]; rintro m ⟨w, ⟨hwO, hwA⟩, rfl⟩ hm
    rw [hW'Out w hwA] at hm
    exact G.open_disj x w hwO (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hm⟩)))
  · intro w hwx
    have hfix (m : M) (hm : m ∈ Set.range (G.C w).disc.core) : φ m = m :=
      hφfix m (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨w, hwx⟩, hm⟩))))
    rw [hW'coreRange, ← hWOther w hwx]; ext m; constructor
    · rintro ⟨⟨q, hq, he⟩, hm⟩; exact ⟨φ.injective (he.trans (hfix m hm).symm) ▸ hq, hm⟩
    · rintro ⟨hm, hw⟩; exact ⟨⟨m, hm, hfix m hw⟩, hw⟩
  · intro m
    rw [hW'coreRange, Set.disjoint_left]; rintro q ⟨m', hm', he⟩ hq
    have hfix : φ q = q := hφfix q (Or.inr (Or.inl (Or.inl (mem_iUnion.mpr ⟨m, hq⟩))))
    exact disjoint_left.mp (hWMain m) (φ.injective (he.trans hfix.symm) ▸ hm') hq

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **Theorem 3 (Sharp Topological Distinction: `x = y` vs `x ≠ y`)**:
Whenever a continuous disc map `f : ClosedD2 → M` lands one interior point `u ∈ OpenD2` inside
a set `S ⊆ M` (such as own Stage-1 shell `(S1.T x.1).stage.toThickened.thickening`) while keeping
another interior point `w ∈ OpenD2` outside `S`, there MUST exist `q ∈ OpenD2` with
`f q ∈ frontier S`. In contrast to distinct-branch `x ≠ y` (`x.1 ≠ y.1`), a single-branch
self-hit push-down into `(S1.T x.1)` CANNOT stay clear of own Stage-1 shell on `OpenD2` and
therefore genuinely requires excision + tubing onto a reserved Prop. 16.2 donor copy. -/
theorem sub25BInj_self_hit_must_cross_own_stage1_frontier
    (f : C(ClosedD2, M)) (S : Set M)
    {u w : ClosedD2} (hu : (u : Euc2) ∈ OpenD2) (hw : (w : Euc2) ∈ OpenD2)
    (hfu : f u ∈ S) (hfw : f w ∉ S) :
    ∃ q : ClosedD2, (q : Euc2) ∈ OpenD2 ∧ f q ∈ frontier S := by
  let segI : C(unitInterval, ClosedD2) :=
    ⟨fun t => ⟨(1 - (t : ℝ)) • u.1 + (t : ℝ) • w.1,
      (convex_closedBall (0 : Euc2) 1) u.2 w.2 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩,
     Continuous.subtype_mk
       (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
         (continuous_subtype_val.smul continuous_const)) _⟩
  have hseg_open : ∀ t : unitInterval, ((segI t : ClosedD2) : Euc2) ∈ OpenD2 := fun t =>
    (convex_ball (0 : Euc2) 1) hu hw (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  let g : C(unitInterval, M) := f.comp segI
  have h0 : g 0 ∈ S := by
    have : segI 0 = u := Subtype.ext (by simp [segI])
    change f (segI 0) ∈ S; rw [this]; exact hfu
  have h1 : g 1 ∉ S := by
    have : segI 1 = w := Subtype.ext (by simp [segI])
    change f (segI 1) ∉ S; rw [this]; exact hfw
  have hconn : IsConnected (range g) := isConnected_range g.continuous
  have hinter : (range g ∩ frontier S).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hdisj : Disjoint (range g) (frontier S) := disjoint_iff_inter_eq_empty.mpr hne
    have hsub : range g ⊆ interior S ∪ (closure S)ᶜ := fun y hy => by
      by_cases hcl : y ∈ closure S
      · left; exact by_contra fun hint => disjoint_left.mp hdisj hy ⟨hcl, hint⟩
      · exact Or.inr hcl
    have hne1 : (range g ∩ interior S).Nonempty :=
      ⟨g 0, ⟨0, rfl⟩, by_contra fun hint => disjoint_left.mp hdisj ⟨0, rfl⟩ ⟨subset_closure h0, hint⟩⟩
    have hne2 : (range g ∩ (closure S)ᶜ).Nonempty := by
      refine ⟨g 1, ⟨1, rfl⟩, fun hcl => ?_⟩
      by_cases hint : g 1 ∈ interior S
      · exact h1 (interior_subset hint)
      · exact disjoint_left.mp hdisj ⟨1, rfl⟩ ⟨hcl, hint⟩
    rcases hconn.isPreconnected (interior S) (closure S)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl hsub hne1 hne2 with ⟨y, -, hyI, hyC⟩
    exact hyC (subset_closure (interior_subset hyI))
  obtain ⟨_, ⟨t, rfl⟩, htF⟩ := hinter
  exact ⟨segI t, hseg_open t, htF⟩

end ControlledSelfBB

#print axioms sub25BInj_controlled_self_hit_to_retained_pole
#print axioms sub25BInj_self_hit_must_cross_own_stage1_frontier

end Poincare4DModern.Core
