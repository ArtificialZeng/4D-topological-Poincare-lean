import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGNInterface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideCapsAndArcs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_26_WideCaseASingleFinger4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellArcSourceClear4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Simultaneous actual wide Case-A glued neck and fixed outer-shell assembly.
The original ray/guide construction is retained; every new end chart
is the modified full-B-clear chart. Guide neighborhoods avoid the
closed changed-region union before the gluing radii are selected.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private s2b_chord_mem_fullThick s2b_chord_dist_sq s2b_arc_pt_props
    s2b_isCompact_farDom s2b_cont_t_vec
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C1_GluedNecksAndOuterShells4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

theorem cdxUltra25_exists_wideGluedNeckAndOuterDataGen
    {η η_cap η_pre2 η_sep η_tor η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ}
    (W : CdxUltra25WideGlobalPlanGen η_branch Sel V ρ_B)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    Nonempty (CdxUltra25WideGluedNeckAndOuterDataGen η_sep W) := by
  classical
  let Plan := W.old
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  -- Step 1: Compactness, nonemptiness, local finiteness, and pairwise disjointness of `s2bFingerArc Plan`.
  have hArc_cpt (p : S2BPuncIdx Sel) : IsCompact (s2bFingerArc Plan p) := by
    set y := (Sel.partner p.1 p.2).1
    refine isCompact_Icc.image ?_
    exact (G.C y).disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp
        (((Plan.hH_cd y).continuous.comp
          ((contDiff_s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)).continuous.comp
            s2b_cont_t_vec)).prodMk continuous_const))
  have hArc_ne (p : S2BPuncIdx Sel) : (s2bFingerArc Plan p).Nonempty := by
    set y := (Sel.partner p.1 p.2).1
    have hL0 : 0 ≤ Plan.r_hit p - Plan.r_lo y / 2 := by
      linarith only [Plan.hr_lo_ge y, Plan.hr_lo_r1 y, Plan.hr1_rcol p, Plan.hrcol_rhit p]
    exact ⟨_, 0, ⟨le_rfl, hL0⟩, rfl⟩
  have hArc_sub_G (p : S2BPuncIdx Sel) :
      s2bFingerArc Plan p ⊆ Set.range (G.C (Sel.partner p.1 p.2).1).disc.framing := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨_, u, _, _, hcore⟩ := s2b_arc_pt_props Plan p ht
    exact (G.C (Sel.partner p.1 p.2).1).disc.range_core_subset ⟨u, hcore.symm⟩
  have hArc_lf : LocallyFinite (s2bFingerArc Plan) := fun z => by
    obtain ⟨U, hUz, hUfin⟩ := G.lf z
    refine ⟨U, hUz, (hUfin.biUnion fun y _ => s2b_inPunc_finite Sel y).subset ?_⟩
    rintro p ⟨w, hwA, hwU⟩
    exact mem_biUnion ⟨w, hArc_sub_G p hwA, hwU⟩ rfl
  have hArc_pw : Pairwise (Disjoint on s2bFingerArc Plan) := fun p₁ p₂ hne => by
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
    obtain ⟨_, u₁, hu₁_eq, hu₁_notP, hc₁⟩ := s2b_arc_pt_props Plan p₁ ht₁
    obtain ⟨_, u₂, hu₂_eq, hu₂_notP, hc₂⟩ := s2b_arc_pt_props Plan p₂ ht₂
    dsimp only at hEq; rw [hc₁, hc₂] at hEq
    by_cases hy : (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1
    · set y := (Sel.partner p₁.1 p₁.2).1
      have hEq' : (G.C y).disc.core u₁ = (G.C y).disc.core u₂ := by
        have := hEq.symm; rwa [← hy] at this
      have hu₂_notP' : u₂ ∉ Sel.P y := by rwa [hy]
      have hu_eq : u₁ = u₂ := by
        by_contra hune; exact Sel.self_inj_off_P y u₁ u₂ hu₁_notP hu₂_notP' hune hEq'
      have hval : u₁.1 = u₂.1 := congrArg Subtype.val hu_eq
      rw [hu₁_eq, hu₂_eq, ← hy] at hval
      have hraw := (Plan.H_y y).injective hval
      exact Plan.hRay_pw p₁ p₂ hy hne (WithLp.toLp 2 ![t₁, 0]) (WithLp.toLp 2 ![t₂, 0])
        (by simp only [Matrix.cons_val_zero]; linarith only [ht₁.1, (Plan.hεstrip y).1])
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact (Plan.hεstrip y).1.le)
        (by simp only [Matrix.cons_val_zero]; linarith only [ht₂.1, (Plan.hεstrip y).1])
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact (Plan.hεstrip y).1.le) hraw
    · exact Sel.pair_disj_off_P _ _ hy u₁ u₂ hu₁_notP hu₂_notP hEq.symm
  -- Step 2: Voronoi open neighborhoods `U_vor_arc p` + control-diameter open neighborhoods `W_arm y`.
  obtain ⟨U_vor, hUvor_open, hUvor_sub, hUvor_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost (s2bFingerArc Plan) hArc_lf
      (fun p => (hArc_cpt p).isClosed) hArc_ne hArc_pw
  have hWarm_ex (y : Idx) : ∃ W : Set M, IsOpen W ∧ Set.range (G.C y).disc.framing ⊆ W ∧
      HasControlDiameter r η_sep W := by
    have hsm : HasControlDiameter r η_sep (Set.range (G.C y).disc.framing) := by
      rcases y with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_small k j h).1.mono (G.sub ⟨k, ⟨.inl j, h⟩⟩)
      · exact (sep.hCpar_small k j h).2.mono (G.sub ⟨k, ⟨.inr j, h⟩⟩)
    exact s2b_exists_open_nhd_controlDiam P.continuous_r (isCompact_range (G.C y).disc.framing.continuous) hsm
  choose W_arm hWarm_open hWarm_sub hWarm_small using hWarm_ex
  -- Step 3: Closed obstacles avoided by `Arc p` → open `U_neck p`.
  have hZopen_cl : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hShellCap_lf : LocallyFinite (cdxUltra25_wideShellCap W) :=
    cdxUltra25_wideShellCap_locallyFinite W hCaseA
  -- Closed box complement `K_y_out p` on `G.C y_p` and foreign-core obstacle `K_other p`.
  let S_box (p : S2BPuncIdx Sel) : Set (Euc 2) :=
    let y := (Sel.partner p.1 p.2).1
    {s : Euc 2 | s 0 ∈ Set.Ioo (-(Plan.ε_Ψ p)) ((Plan.r_hit p - Plan.r_lo y / 2) + Plan.ε_Ψ p) ∧
      |s 1| < Plan.ε_Ψ p}
  have hSbox_open (p : S2BPuncIdx Sel) : IsOpen (S_box p) :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Iio.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs))
  let Φ_p (p : S2BPuncIdx Sel) : Euc 2 → Euc 2 :=
    let y := (Sel.partner p.1 p.2).1
    fun s => Plan.H_y y (s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0) s)
  have hΦ_open (p : S2BPuncIdx Sel) : IsOpen (Φ_p p '' S_box p) := by
    set y := (Sel.partner p.1 p.2).1
    have hθn : ‖rotAngle2D (Plan.τ_p p) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    let e : Euc 2 ≃ₜ Euc 2 :=
      { toFun := Φ_p p
        invFun := fun u => s2bRayAffInv (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0) ((Plan.H_y y).symm u)
        left_inv := fun s => by dsimp only [Φ_p]; rw [(Plan.H_y y).symm_apply_apply, s2bRayAff_leftInv hθn]
        right_inv := fun u => by dsimp only [Φ_p]; rw [s2bRayAff_rightInv hθn, (Plan.H_y y).apply_symm_apply]
        continuous_toFun := (Plan.hH_cd y).continuous.comp (contDiff_s2bRayAffFun _ _).continuous
        continuous_invFun := (contDiff_s2bRayAffInv _ _).continuous.comp (Plan.hHinv_cd y).continuous }
    exact e.isOpenMap _ (hSbox_open p)
  let Z_cores (p : S2BPuncIdx Sel) : Set M :=
    let y := (Sel.partner p.1 p.2).1
    ⋃ x : Idx,
      (G.C x).disc.core '' {u : ClosedD2 |
        (x = y → u.1 ∉ Φ_p p '' S_box p) ∧
        (x = p.1 → Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖)}
  have hZcores_cl (p : S2BPuncIdx Sel) : IsClosed (Z_cores p) := by
    refine (G.lf.subset fun x => (Set.image_subset_range _ _).trans (G.C x).disc.range_core_subset).isClosed_iUnion
      fun x => ?_
    have hdom_cl : IsClosed {u : ClosedD2 |
        (x = (Sel.partner p.1 p.2).1 → u.1 ∉ Φ_p p '' S_box p) ∧
        (x = p.1 → Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖)} := by
      have hcl1 : IsClosed {u : ClosedD2 | x = (Sel.partner p.1 p.2).1 → u.1 ∉ Φ_p p '' S_box p} := by
        by_cases hxy : x = (Sel.partner p.1 p.2).1
        · have hEq : {u : ClosedD2 | x = (Sel.partner p.1 p.2).1 → u.1 ∉ Φ_p p '' S_box p} =
              Subtype.val ⁻¹' (Φ_p p '' S_box p)ᶜ := by ext u; simp [hxy]
          rw [hEq]; exact (hΦ_open p).isClosed_compl.preimage continuous_subtype_val
        · have hEq : {u : ClosedD2 | x = (Sel.partner p.1 p.2).1 → u.1 ∉ Φ_p p '' S_box p} = Set.univ := by
            ext u; simp [hxy]
          rw [hEq]; exact isClosed_univ
      have hcl2 : IsClosed {u : ClosedD2 | x = p.1 → Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖} := by
        by_cases hxp : x = p.1
        · have hEq : {u : ClosedD2 | x = p.1 → Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖} =
              {u : ClosedD2 | Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖} := by ext u; simp [hxp]
          rw [hEq]; exact isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
        · have hEq : {u : ClosedD2 | x = p.1 → Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖} = Set.univ := by
            ext u; simp [hxp]
          rw [hEq]; exact isClosed_univ
      exact hcl1.inter hcl2
    exact (hdom_cl.isCompact.image (G.C x).disc.core.continuous).isClosed
  have hArc_disj_Zcores (p : S2BPuncIdx Sel) : Disjoint (s2bFingerArc Plan p) (Z_cores p) := by
    set y := (Sel.partner p.1 p.2).1
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hz
    obtain ⟨_, w, hw_eq, hw_notP, hcore_w⟩ := s2b_arc_pt_props Plan p ht
    dsimp only at hz; rw [hcore_w] at hz
    rcases mem_iUnion.mp hz with ⟨x, u, ⟨hu_box, hu_far⟩, hEq⟩
    by_cases huP : u ∈ Sel.P x
    · let q : S2BPuncIdx Sel := ⟨x, ⟨u, huP⟩⟩
      have hpart : (G.C (Sel.partner q.1 q.2).1).disc.core (Sel.partner q.1 q.2).2 = (G.C y).disc.core w :=
        (Sel.partner_hit q.1 q.2).symm.trans hEq
      rcases Sel.partner_unique q.1 q.2 y w hpart with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        exact hw_notP huP
      · rcases Prod.mk.inj h2 with ⟨hyq', hwq'⟩
        have hyq : (Sel.partner q.1 q.2).1 = y := hyq'.symm
        have hwq : (Sel.partner q.1 q.2).2 = w := hwq'.symm
        by_cases hqp : q = p
        · have hxp : x = p.1 := congrArg Sigma.fst hqp
          have hup : u = p.2.1 := congrArg (fun a : S2BPuncIdx Sel => a.2.1) hqp
          have hle := hu_far hxp; rw [hup, sub_self, norm_zero] at hle; linarith only [hle, (Plan.hrH p).1]
        · have hrayq : Plan.H_y y ((Plan.r_lo y / 2) • rotAngle2D (Plan.τ_p q) torusAntiE0) = w.1 := by
            have h1 := Plan.hH_ray q; rw [hyq, hwq] at h1; exact h1
          have hraw0 : s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p q) torusAntiE0) 0 =
              (Plan.r_lo y / 2) • rotAngle2D (Plan.τ_p q) torusAntiE0 := by
            have h0 : (0 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext i; fin_cases i <;> rfl
            rw [h0, s2bRayAffFun_axis, add_zero]
          have hinj := (Plan.H_y y).injective (hrayq.trans hw_eq)
          rw [← hraw0] at hinj
          exact Plan.hRay_pw q p hyq hqp 0 (WithLp.toLp 2 ![t, 0])
            (by rw [hyq, PiLp.zero_apply]; linarith only [(Plan.hεstrip y).1])
            (by rw [hyq, PiLp.zero_apply, abs_zero]; exact (Plan.hεstrip y).1.le)
            (by rw [hyq]; simp only [Matrix.cons_val_zero]; linarith only [ht.1, (Plan.hεstrip y).1])
            (by rw [hyq]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact (Plan.hεstrip y).1.le)
            (by rw [hyq]; exact hinj)
    · by_cases hxy : x = y
      · subst hxy
        have huw : u = w := by by_contra hne; exact Sel.self_inj_off_P y u w huP hw_notP hne hEq
        refine hu_box rfl ⟨WithLp.toLp 2 ![t, 0], ⟨?_, ?_⟩, ?_⟩
        · simp only [Matrix.cons_val_zero]
          exact ⟨by linarith only [ht.1, (Plan.hεΨ p).1], by linarith only [ht.2, (Plan.hεΨ p).1]⟩
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact (Plan.hεΨ p).1
        · rw [huw]; exact hw_eq.symm
      · exact Sel.pair_disj_off_P x y hxy u w huP hw_notP hEq
  -- Assemble closed `Z_neck p` and open `U_neck p`.
  let Z_neck (p : S2BPuncIdx Sel) : Set M :=
    s2bZopen Qv S1 ∪
    s2bZcore sep (Sel.partner p.1 p.2).1 ∪
    s2bLocalFillGropeUnion S1 ∪
    Z_cores p ∪
    (⋃ p' : {p' : S2BPuncIdx Sel // p' ≠ p}, cdxUltra25_wideShellCap W p'.1)
  have hZneck_cl (p : S2BPuncIdx Sel) : IsClosed (Z_neck p) :=
    (((hZopen_cl.union ((SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 _).union
        (s2b_isClosed_iUnion_MA1_exactDualCore sep))).union
      (s2bLocalFillGropeUnion_isClosed S1)).union (hZcores_cl p)).union
      ((hShellCap_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun p' =>
        (cdxUltra25_wideShellCap_compact W p'.1).isClosed)
  have hArc_disj_Zneck (p : S2BPuncIdx Sel) : Disjoint (s2bFingerArc Plan p) (Z_neck p) := by
    set y := (Sel.partner p.1 p.2).1
    rw [Set.disjoint_left]
    rintro pt hpt ((((hZo | hZc) | hLoc) | hCor) | hSh)
    · rcases hpt with ⟨t, ht, rfl⟩
      obtain ⟨hu_open, u, hu_eq, _, hcore⟩ := s2b_arc_pt_props Plan p ht
      dsimp only at hZo; rw [hcore] at hZo
      exact G.open_disj y u (by rw [hu_eq]; exact hu_open) hZo
    · rcases hpt with ⟨t, ht, rfl⟩
      obtain ⟨_, u, _, _, hcore⟩ := s2b_arc_pt_props Plan p ht
      exact Set.disjoint_left.mp (G.core_disj y) ⟨u, hcore.symm⟩ hZc
    · rcases hpt with ⟨t, ht, rfl⟩
      obtain ⟨_, u, _, _, hcore⟩ := s2b_arc_pt_props Plan p ht
      refine Set.disjoint_left.mp (G.core_disj y) ⟨u, hcore.symm⟩ (Or.inl ?_)
      rcases mem_iUnion.mp hLoc with ⟨⟨k₂, j₂⟩, hy₂⟩
      refine Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨j₂, ?_⟩⟩))
      cases hk2 : S1.kind k₂ j₂ with
      | parallelTorus => simp [hk2] at hy₂
      | localFill _ fill _ _ _ _ _ _ =>
        simp only [hk2] at hy₂ ⊢
        obtain ⟨_, ⟨q, ⟨hq1, _⟩, rfl⟩, hqEq⟩ := (union_subset fill.hGA_sub fill.hGB_sub) hy₂
        exact ⟨handleToEuc4 q, ⟨q, hq1.le, rfl⟩, hqEq⟩
    · exact Set.disjoint_left.mp (hArc_disj_Zcores p) hpt hCor
    · rcases mem_iUnion.mp hSh with ⟨⟨p', hne⟩, hp'⟩
      exact Set.disjoint_left.mp (cdxUltra25_wideShellCap_disj_foreign_arc W hne.symm) hpt hp'
  have hArcSourceExt (p : S2BPuncIdx Sel) :
      Disjoint (s2bFingerArc Plan p) (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1) :=
    cdxUltra25_fingerArc_source_ext_clear Plan p
  let U_neck0 (p : S2BPuncIdx Sel) : Set M := U_vor p ∩ W_arm (Sel.partner p.1 p.2).1 ∩ (Z_neck p)ᶜ
  let U_neck (p : S2BPuncIdx Sel) : Set M :=
    (U_neck0 p ∩ W.Zᶜ) ∩ (SwarmV5Close.v5cStage1ExtObstacle S1 p.1.1)ᶜ
  have hUneck_open (p : S2BPuncIdx Sel) : IsOpen (U_neck p) :=
    ((((hUvor_open p).inter (hWarm_open _)).inter (hZneck_cl p).isOpen_compl).inter W.hZclosed.isOpen_compl).inter
      (SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 p.1.1).isOpen_compl
  have hArc_disj_Z (p : S2BPuncIdx Sel) : Disjoint (s2bFingerArc Plan p) W.Z := by
    rw [Set.disjoint_left]
    intro pt hpt hZ
    obtain ⟨t,ht,rfl⟩ := hpt
    obtain ⟨_,u,_,_,hcore⟩ := s2b_arc_pt_props Plan p ht
    exact Set.disjoint_left.mp W.hZclear hZ (mem_iUnion.mpr ⟨(Sel.partner p.1 p.2).1,
      Or.inl ⟨u,hcore.symm⟩⟩)
  have hArc_Uneck (p : S2BPuncIdx Sel) : s2bFingerArc Plan p ⊆ U_neck p := fun pt hpt =>
    ⟨⟨⟨⟨hUvor_sub p hpt, hWarm_sub _ (hArc_sub_G p hpt)⟩, Set.disjoint_left.mp (hArc_disj_Zneck p) hpt⟩,
      Set.disjoint_left.mp (hArc_disj_Z p) hpt⟩, Set.disjoint_left.mp (hArcSourceExt p) hpt⟩
  -- Step 4: Per-puncture start radius bound `r_start_max p` ensuring pairwise puncture gap on `G.C p.1`.
  let r_start_max (p : S2BPuncIdx Sel) : ℝ :=
    let others := (Sel.P p.1).erase p.2.1
    if hne : others.Nonempty then
      min (1 / 16) (others.inf' hne (fun u => ‖(p.2.1 : Euc 2) - (u : Euc 2)‖) / 4)
    else 1 / 16
  have hrs_max_pos (p : S2BPuncIdx Sel) : 0 < r_start_max p := by
    dsimp only [r_start_max]; split_ifs with hne
    · refine lt_min (by norm_num) (div_pos ((Finset.lt_inf'_iff hne).mpr fun u hu => ?_) (by norm_num))
      exact norm_sub_pos_iff.mpr (fun h => (Finset.ne_of_mem_erase hu) (Subtype.ext h.symm))
    · norm_num
  have hrs_gap : ∀ (x : Idx) (u₁ u₂ : Sel.P x), u₁ ≠ u₂ →
      r_start_max ⟨x, u₁⟩ + r_start_max ⟨x, u₂⟩ < ‖(u₁.1 : Euc 2) - (u₂.1 : Euc 2)‖ := by
    intro x u₁ u₂ hne
    have hu_ne : u₁.1 ≠ u₂.1 := fun h => hne (Subtype.ext h)
    have h1 : r_start_max ⟨x, u₁⟩ ≤ ‖(u₁.1 : Euc 2) - (u₂.1 : Euc 2)‖ / 4 := by
      have hm : u₂.1 ∈ (Sel.P x).erase u₁.1 := Finset.mem_erase.mpr ⟨hu_ne.symm, u₂.2⟩
      dsimp only [r_start_max]; rw [dite_eq_left ⟨u₂.1, hm⟩]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hm) (by norm_num))
    have h2 : r_start_max ⟨x, u₂⟩ ≤ ‖(u₁.1 : Euc 2) - (u₂.1 : Euc 2)‖ / 4 := by
      have hm : u₁.1 ∈ (Sel.P x).erase u₂.1 := Finset.mem_erase.mpr ⟨hu_ne, u₁.2⟩
      dsimp only [r_start_max]; rw [dite_eq_left ⟨u₁.1, hm⟩]
      rw [norm_sub_rev]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hm) (by norm_num))
    have hpos : 0 < ‖(u₁.1 : Euc 2) - (u₂.1 : Euc 2)‖ := norm_sub_pos_iff.mpr (fun h => hu_ne (Subtype.ext h))
    linarith only [h1, h2, hpos]
  -- Step 5: Invoke `s2b_exists_glued_shell_finger_4d` for every puncture `p`!
  have hGlue_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    cdxUltra25_exists_wideCaseA_glued_shell_finger_4d
      (V.hVinj_open t) (((S1.t t.1).htor_cd t.2.1).mono (V.hVinj_dom t))
      (fun z hz => (S1.t t.1).htor_bij t.2.1 z (V.hVinj_dom t hz))
      subset_rfl (V.hVinj_inj t) (G.C y) (Plan.tr y)
      (by linarith only [Plan.hr_lo_ge y] : 0 < Plan.r_lo y / 2)
      (by linarith only [Plan.hr_lo_ge y, Plan.hr_lo_r1 y] : Plan.r_lo y / 2 < Plan.r_1 y)
      (Plan.hr1_rcol p) (Plan.hrcol_rhit p) (Plan.hrhit_lt1 p)
      (Plan.H_y y) (Plan.hH_cd y) (Plan.hHinv_cd y) (Plan.hH_out y)
      (Plan.hRΨ p).1 (Plan.hεΨ p).1 (Plan.hUΨ_open p) (Plan.hΨ_bij p) (Plan.hΨ_inj p)
      (Plan.hrH p).1 (Plan.hrH p).2 (Plan.hHs_cd p) (Plan.hHs0 p) (Plan.hHs_bij p)
      (Plan.hAs_bij p) (Plan.hHs_axis p) (Plan.hHs_lift p)
      (Plan.hp_params p) (Plan.hS_dom_V p) (Plan.hS_hit p false) (Plan.hS_ball_V p false)
      (Plan.hAe_bij p false) (Plan.hHe_axis p false) (Plan.hRay_hit_W p)
      (Plan.hCore_disj_far p false)
      (hUneck_open p)
      (fun s hs => hArc_Uneck p ⟨s, hs, rfl⟩)
      (fun s hs => (s2b_arc_pt_props Plan p hs).1)
      (hCaseA p) (W.tilt p) (le_rfl : Plan.ε_s p ≤ Plan.ε_s p)
      (fun s => (W.regular p s).1) (fun s z hz => (W.regular p s).2.1 z hz)
      (fun s => (W.regular p s).2.2.1.mono swarmFullThickTorus4D_subset_openDom)
      (Set.disjoint_left.mpr fun _ hU hBand => hU.1.2 (W.band_sub p hBand))
      (hrs_max_pos p) (by linarith only [(Plan.hrH p).1] : 0 < Plan.r_H p / 4)
  choose R_cap ε_cap glued hR0 hRlt hε0 hεlt hGr_le hGρ_le hKneck_Uneck' _hBox_Uneck using hGlue_ex
  have hKneck_Uneck (p : S2BPuncIdx Sel) : (glued p).K_neck ⊆ U_neck0 p :=
    fun _ hK => (hKneck_Uneck' p hK).1.1
  -- Step 6: Run `s2b_shell_annulus_off_cap_core` at `r_min := (glued p).r` → `ρ_ann p`, fix `ρ_cap p` & `outerShell p`!
  have hAnn_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    s2b_shell_annulus_off_cap_core (Plan.tr y)
      (Plan.hrH p).1 (Plan.hrH p).2 (glued p).hr_pos (by linarith only [(glued p).hr_lt_rH, (Plan.hrH p).1])
      (contDiffOn_s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
        (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) (glued p).sgnV1)
      (fun w hw => (Plan.hS_ball_V p (glued p).sgnV1 w hw).1)
      (Plan.hHe_axis p (glued p).sgnV1)
  choose ρ_ann y_ann hρann0 hρann_le hyann0 hAnn_spec using hAnn_ex
  let ρ_cap (p : S2BPuncIdx Sel) : ℝ := min (glued p).ρ_max (ρ_ann p)
  have hρcap0 (p : S2BPuncIdx Sel) : 0 < ρ_cap p := lt_min (glued p).hρ_pos (hρann0 p)
  have hρcap_le_max (p : S2BPuncIdx Sel) : ρ_cap p ≤ (glued p).ρ_max := min_le_left _ _
  have hρcap_le_ann (p : S2BPuncIdx Sel) : ρ_cap p ≤ ρ_ann p := min_le_right _ _
  have hρcap_le_rH4 (p : S2BPuncIdx Sel) : ρ_cap p ≤ Plan.r_H p / 4 := (hρcap_le_ann p).trans (hρann_le p)
  let outerShell (p : S2BPuncIdx Sel) : Set M :=
    cdxUltra25_widePlanTEnd Plan p (glued p).sgnV1 '' (swarmFullThickTorus4D ∩
      {z : Euc4 | (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) ∪
    cdxUltra25_widePlanTEnd Plan p (glued p).sgnV1 '' (torusChordMap '' {w : Euc4 |
      (glued p).r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ ρ_cap p})
  have hOuter_sub_shellCap (p : S2BPuncIdx Sel) : outerShell p ⊆ cdxUltra25_wideShellCap W p := by
    rintro pt (⟨z, ⟨hz_full, hz38⟩, rfl⟩ | ⟨_, ⟨w, ⟨_, hw1, hw2⟩, rfl⟩, rfl⟩)
    · refine mem_iUnion.mpr ⟨(glued p).sgnV1, Or.inl ⟨z, ⟨hz_full, ?_⟩, rfl⟩⟩
      have h1 : Plan.r_H p / 2 ≤ 3 / 8 := by linarith only [(Plan.hrH p).2]
      have h2 : (Plan.r_H p / 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by nlinarith only [h1, (Plan.hrH p).1]
      exact h2.trans hz38
    · by_cases hle : ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2
      · exact mem_iUnion.mpr ⟨(glued p).sgnV1, Or.inr ⟨torusChordMap w,
          ⟨w, ⟨hle, hw2.trans (hρcap_le_rH4 p)⟩, rfl⟩, rfl⟩⟩
      · push Not at hle
        have hw_full : torusChordMap w ∈ swarmFullThickTorus4D :=
          s2b_chord_mem_fullThick (hw1.trans (by norm_num)) (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))
        have hsq := s2b_chord_dist_sq (hw1.trans (by norm_num)) (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))
        refine mem_iUnion.mpr ⟨(glued p).sgnV1, Or.inl ⟨torusChordMap w, ⟨hw_full, ?_⟩, rfl⟩⟩
        change (Plan.r_H p / 2) ^ 2 ≤ _; rw [hsq]
        nlinarith only [hle, (Plan.hrH p).1]
  have hOuter_sub_shell (p : S2BPuncIdx Sel) :
      outerShell p ⊆ cdxUltra25_widePlanTEnd Plan p (glued p).sgnV1 '' swarmFullThickTorus4D := by
    rintro pt (⟨z, ⟨hz, _⟩, rfl⟩ | ⟨_, ⟨w, ⟨_, hw1, hw2⟩, rfl⟩, rfl⟩)
    · exact ⟨z, hz, rfl⟩
    · exact ⟨torusChordMap w,
        s2b_chord_mem_fullThick (hw1.trans (by norm_num)) (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one)), rfl⟩
  have hOuter_cpt (p : S2BPuncIdx Sel) : IsCompact (outerShell p) := by
    have hT_cont : ContinuousOn (cdxUltra25_widePlanTEnd Plan p (glued p).sgnV1) swarmFullThickTorus4D :=
      (W.regular p (glued p).sgnV1).1.continuousOn.mono swarmFullThickTorus4D_subset_openDom
    have hann_cpt : IsCompact {w : Euc4 | (glued p).r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ ρ_cap p} := by
      refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
        ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
          ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
            (isClosed_le euc4SndCLM.continuous.norm continuous_const))) fun w ⟨_, h1, h2⟩ => ?_
      rw [mem_closedBall_zero_iff]
      have hsq : ‖w‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs]; ring
      have h21 : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := h2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one)
      nlinarith only [hsq, h1, h21, norm_nonneg w, norm_nonneg (euc4ToEuc2Prod w).1, norm_nonneg (euc4ToEuc2Prod w).2]
    have hch_cpt : IsCompact (torusChordMap '' {w : Euc4 | (glued p).r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ ρ_cap p}) :=
      hann_cpt.image_of_continuousOn (contDiffOn_torusChordMap.continuousOn.mono fun w ⟨_, h1, _⟩ => by
        change ‖(euc4ToEuc2Prod w).1‖ < 2; linarith only [h1])
    refine ((s2b_isCompact_farDom (3 / 8)).image_of_continuousOn (hT_cont.mono inter_subset_left)).union
      (hch_cpt.image_of_continuousOn (hT_cont.mono fun _ ⟨w, ⟨_, h1, h2⟩, hEq⟩ =>
        hEq ▸ s2b_chord_mem_fullThick (h1.trans (by norm_num)) (h2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))))
  have hKneck_lf : LocallyFinite (fun p => (glued p).K_neck) := fun z => by
    obtain ⟨U, hUz, hUfin⟩ := hArc_lf z
    -- Actually use `G.lf`? No, `K_neck p ⊆ W_arm y_p` where `W_arm` has control diameter `r1Whit`!
    -- Even better: `s2b_lf_of_finite_fiber_and_control` using `W_arm y_p`!
    have hWarm_lf : LocallyFinite (fun y : Idx => W_arm y) :=
      s2b_lf_of_control_and_meet P.continuous_r P.proper_r G.lf
        (fun y => ⟨(G.C y).disc.core ⟨0, mem_closedBall_self zero_le_one⟩,
          hWarm_sub y ((G.C y).disc.range_core_subset ⟨_, rfl⟩),
          (G.C y).disc.range_core_subset ⟨_, rfl⟩⟩) hWarm_small
    obtain ⟨V₀, hV₀z, hV₀fin⟩ := hWarm_lf z
    exact ⟨V₀, hV₀z, (hV₀fin.biUnion fun y _ => s2b_inPunc_finite Sel y).subset fun p ⟨w, hwK, hwV⟩ =>
      mem_biUnion ⟨w, (hKneck_Uneck p hwK).1.2, hwV⟩ rfl⟩
  -- Step 7: Package `S2BGluedNeckAndOuterData`!
  refine ⟨{
    R_cap := R_cap, ε_cap := ε_cap
    hRcap := fun p => ⟨hR0 p, hRlt p⟩
    hεcap := fun p => ⟨hε0 p, hεlt p⟩
    glued := glued
    hr_gap := fun x u₁ u₂ hne => by
      have h1 := hGr_le ⟨x, u₁⟩; have h2 := hGr_le ⟨x, u₂⟩; have hg := hrs_gap x u₁ u₂ hne
      linarith only [h1, h2, hg]
    ρ_cap := ρ_cap, hρcap0 := hρcap0, hρcap_le_max := hρcap_le_max, hρcap_le_rH4 := hρcap_le_rH4
    outerShell := outerShell, hOuter_eq := fun _ => rfl
    hOuter_cpt := hOuter_cpt
    hOuter_lf := hShellCap_lf.subset hOuter_sub_shellCap
    hKneck_lf := hKneck_lf
    W_arm := W_arm, hWarm_small := hWarm_small, hWarm_sub := hWarm_sub
    hKneck_Warm := fun p _ h => (hKneck_Uneck p h).1.2
    hKneck_pw := fun p₁ p₂ hne =>
      (hUvor_pw hne).mono (fun _ h => (hKneck_Uneck p₁ h).1.1) (fun _ h => (hKneck_Uneck p₂ h).1.1)
    hOuter_pw := fun p₁ p₂ hne =>
      (W.shell_pw p₁ p₂ hne (glued p₁).sgnV1 (glued p₂).sgnV1).mono
        (hOuter_sub_shell p₁) (hOuter_sub_shell p₂)
    hKneck_disj_outer_ne := fun p₁ p₂ hne => by
      rw [Set.disjoint_left]
      intro pt hK hO
      exact (hKneck_Uneck p₁ hK).2 (Or.inr (mem_iUnion.mpr ⟨⟨p₂, hne.symm⟩, hOuter_sub_shellCap p₂ hO⟩))
    hOuter_sub_shell := hOuter_sub_shell
    hTorus_sub_neck_outer := fun p {ρ'} hρ'0 hρ'le => by
      intro pt hpt
      rcases (glued p).himg_sub_sharp hρ'0 (hρ'le.trans (hρcap_le_max p)) hpt with (hK | hFar) | hAnn
      · exact Or.inl hK
      · exact Or.inr (Or.inl hFar)
      · rcases hAnn with ⟨_, ⟨w, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
        exact Or.inr (Or.inr ⟨torusChordMap w, ⟨w, ⟨h1, h2, h3.trans hρ'le⟩, rfl⟩, rfl⟩)
    hOuter_disj_core := fun p x => by
      set y := (Sel.partner p.1 p.2).1
      set t := s2bParBranchTorusIdx y
      by_cases hxy : x = y
      · subst hxy
        rw [Set.disjoint_left]
        rintro pt hO ⟨u, huEq⟩
        rcases hO with ⟨z, ⟨hz_full, hz38⟩, rfl⟩ | ⟨_, ⟨w, ⟨hwr, hw1, hw2⟩, rfl⟩, rfl⟩
        · have h1 : Plan.r_H p / 2 ≤ 3 / 8 := by linarith only [(Plan.hrH p).2]
          exact Set.disjoint_left.mp (W.core_far p (glued p).sgnV1) ⟨u, huEq⟩
            ⟨z, ⟨hz_full, (show (Plan.r_H p / 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 by nlinarith only [h1, (Plan.hrH p).1]).trans hz38⟩, rfl⟩
        · by_cases hle : ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2
          · -- The entire small annulus agrees with the old endpoint chart.
            have hwSmall : ‖w‖ ≤ 1/4 := by
              have hsq : ‖w‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_two,Fin.sum_univ_two]
                simp [euc4ToEuc2Prod,mkEuc2,Real.norm_eq_abs]; ring
              have h2 := hw2.trans (hρcap_le_rH4 p)
              have h3 : ‖w‖ ≤ Plan.r_H p := by
                nlinarith only [hsq,hle,h2,norm_nonneg w,norm_nonneg (euc4ToEuc2Prod w).1,
                  norm_nonneg (euc4ToEuc2Prod w).2,(Plan.hrH p).1]
              exact h3.trans (Plan.hrH p).2
            have hEqOld : cdxUltra25_widePlanTEnd Plan p (glued p).sgnV1 (torusChordMap w) =
                s2bPlanTEnd Plan p (glued p).sgnV1 (torusChordMap w) := by
              unfold cdxUltra25_widePlanTEnd s2bPlanTEnd
              simp only [Function.comp_apply,hCaseA p]
              rw [cdxUltra25_widePinchedA_fixes_chord_ball (Plan.hp_params p) _ hwSmall]
            rw [hEqOld] at huEq
            obtain ⟨hSV, hy_lb⟩ := hAnn_spec p (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod w).2 hwr hle (hw2.trans (hρcap_le_ann p))
            rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hSV hy_lb
            by_cases hfar : ‖(u : Euc 2)‖ ≤ Plan.r_far_cap y
            · have hy_self : y = s2bBranchOfTor sep.hG_eq t y.2.1.isRight := s2b_eq_branchOfTor_of_torusIdx rfl
              have hw_full := s2b_chord_mem_fullThick (hw1.trans (by norm_num))
                (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))
              refine Set.disjoint_left.mp (Plan.hShell_disj_obs p (glued p).sgnV1) ⟨torusChordMap w, hw_full, hEqOld.symm⟩ ?_
              refine Or.inr (mem_iUnion.mpr ⟨y, ?_⟩)
              rw [ite_eq_left hy_self]; exact ⟨u, hfar, huEq.trans hEqOld.symm⟩
            · push Not at hfar
              have hu_W := Plan.hr_far_W y u hfar.le
              have hCu : (G.C y).disc.core u = (S1.t t.1).torusMap t.2.1 ((Plan.tr y).H (euc2ProdToEuc4 (u.1, 0))) :=
                ((G.C y).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans ((Plan.tr y).hGH _ hu_W).symm
              have hEq_H := V.hVinj_inj t ((Plan.tr y).hV_sub_inj ((Plan.tr y).hH_mapsTo hu_W))
                ((Plan.tr y).hV_sub_inj hSV) (hCu.symm.trans huEq)
              have hInv : euc2ProdToEuc4 (u.1, 0) = (Plan.tr y).H_inv
                  (s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
                    (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) (glued p).sgnV1 (torusChordMap w)) := by
                rw [← hEq_H, (Plan.tr y).hH_left _ hu_W]
              rw [← hInv] at hy_lb
              have hz0 : euc4SndCLM (euc2ProdToEuc4 (u.1, (0 : Euc 2))) = 0 := by
                change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              rw [hz0, norm_zero] at hy_lb; linarith only [hy_lb, hyann0 p]
          · push Not at hle
            have hw_full := s2b_chord_mem_fullThick (hw1.trans (by norm_num))
              (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))
            have hsq := s2b_chord_dist_sq (hw1.trans (by norm_num))
              (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))
            exact Set.disjoint_left.mp (W.core_far p (glued p).sgnV1) ⟨u, huEq⟩
              ⟨torusChordMap w, ⟨hw_full, by change (Plan.r_H p / 2) ^ 2 ≤ _; rw [hsq]; nlinarith only [hle, (Plan.hrH p).1]⟩, rfl⟩
      · exact (W.core_other p (glued p).sgnV1 x hxy).mono_left (hOuter_sub_shell p)
    hOuter_disj_bdy := fun p x => by
      rw [Set.disjoint_left]
      rintro _ hO ⟨q,rfl⟩
      have hb_tor : (s2bParBdry x).map q ∈ (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D := by
        rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
        · exact ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, rfl⟩
        · exact ⟨torusBasisBMap q, s2bCollarOutPt_mem_model true q, rfl⟩
      have hbStage : (s2bParBdry x).map q ∈ ⋃ l, (S1.T l).stage.toThickened.thickening :=
        mem_iUnion.mpr ⟨x.1,S1.stage1_thickening_eq x.1 ▸ Or.inr
          (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1,hb_tor⟩)⟩
      exact Set.disjoint_left.mp (W.regular p (glued p).sgnV1).2.2.2.1
        (Set.image_mono swarmFullThickTorus4D_subset_openDom (hOuter_sub_shell p hO))
        (Or.inl (Or.inr hbStage))
    hKneck_disj_core_other := fun p x hxp => by
      rw [Set.disjoint_left]
      rintro pt hK ⟨u, rfl⟩
      by_cases hxy : x = (Sel.partner p.1 p.2).1
      · subst hxy
        set y := (Sel.partner p.1 p.2).1
        by_cases hbox : u.1 ∈ Φ_p p '' S_box p
        · rcases hbox with ⟨s, hs, hus⟩
          obtain ⟨z, ⟨hy_lb, hzR, hz0, hz1⟩, hzEq⟩ := (glued p).hK_sub_box hK
          change (euc4SndCLM z) 0 ∈ _ at hz0
          let z0 : Euc4 := euc2ProdToEuc4 (0, s)
          have hz_U : z ∈ {z : Euc4 | ‖euc4FstCLM z‖ < Plan.R_Ψ p ∧
              (euc4SndCLM z) 0 ∈ Set.Ioo (-(Plan.ε_Ψ p)) ((Plan.r_hit p - Plan.r_lo y / 2) + Plan.ε_Ψ p) ∧
              |(euc4SndCLM z) 1| < Plan.ε_Ψ p} :=
            ⟨hzR.trans_lt (hRlt p),
             ⟨by linarith only [hz0.1, hεlt p], by linarith only [hz0.2, hεlt p]⟩,
             hz1.trans_lt (hεlt p)⟩
          have hz0_U : z0 ∈ {z : Euc4 | ‖euc4FstCLM z‖ < Plan.R_Ψ p ∧
              (euc4SndCLM z) 0 ∈ Set.Ioo (-(Plan.ε_Ψ p)) ((Plan.r_hit p - Plan.r_lo y / 2) + Plan.ε_Ψ p) ∧
              |(euc4SndCLM z) 1| < Plan.ε_Ψ p} := by
            change ‖euc4FstCLM z0‖ < Plan.R_Ψ p ∧ _ ∧ _
            have hf : euc4FstCLM z0 = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hsn : euc4SndCLM z0 = s := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = s; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hf, hsn, norm_zero]; exact ⟨(Plan.hRΨ p).1, hs.1, hs.2⟩
          have hΨz0 : s2bPlanΨ Plan p z0 = (G.C y).disc.core u := by
            dsimp only [s2bPlanΨ]; dsimp only [Φ_p] at hus
            have hf : euc4FstCLM z0 = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hsn : euc4SndCLM z0 = s := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = s; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hf, hsn, hus]
            exact (G.C y).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hzz0 := Plan.hΨ_inj p hz_U hz0_U (hzEq.trans hΨz0.symm)
          have hf0 : (euc4ToEuc2Prod z0).1 = 0 := by rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hzz0, hf0, norm_zero] at hy_lb; linarith only [hy_lb, (glued p).hy_pos]
        · exact (hKneck_Uneck p hK).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨y, u, ⟨fun _ => hbox, fun h => absurd h hxp⟩, rfl⟩)))
      · exact (hKneck_Uneck p hK).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨x, u, ⟨fun h => absurd h hxy, fun h => absurd h hxp⟩, rfl⟩)))
    hKneck_disj_core_own_far := fun p => by
      rw [Set.disjoint_left]
      rintro pt hK ⟨u, hfar, rfl⟩
      by_cases hxy : p.1 = (Sel.partner p.1 p.2).1
      · by_cases hbox : u.1 ∈ Φ_p p '' S_box p
        · rcases hbox with ⟨s, hs, hus⟩
          obtain ⟨z, ⟨hy_lb, hzR, hz0, hz1⟩, hzEq⟩ := (glued p).hK_sub_box hK
          change (euc4SndCLM z) 0 ∈ _ at hz0
          let z0 : Euc4 := euc2ProdToEuc4 (0, s)
          have hz_U : z ∈ {z : Euc4 | ‖euc4FstCLM z‖ < Plan.R_Ψ p ∧
              (euc4SndCLM z) 0 ∈ Set.Ioo (-(Plan.ε_Ψ p)) ((Plan.r_hit p - Plan.r_lo (Sel.partner p.1 p.2).1 / 2) + Plan.ε_Ψ p) ∧
              |(euc4SndCLM z) 1| < Plan.ε_Ψ p} :=
            ⟨hzR.trans_lt (hRlt p),
             ⟨by linarith only [hz0.1, hεlt p], by linarith only [hz0.2, hεlt p]⟩,
             hz1.trans_lt (hεlt p)⟩
          have hz0_U : z0 ∈ {z : Euc4 | ‖euc4FstCLM z‖ < Plan.R_Ψ p ∧
              (euc4SndCLM z) 0 ∈ Set.Ioo (-(Plan.ε_Ψ p)) ((Plan.r_hit p - Plan.r_lo (Sel.partner p.1 p.2).1 / 2) + Plan.ε_Ψ p) ∧
              |(euc4SndCLM z) 1| < Plan.ε_Ψ p} := by
            change ‖euc4FstCLM z0‖ < Plan.R_Ψ p ∧ _ ∧ _
            have hf : euc4FstCLM z0 = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hsn : euc4SndCLM z0 = s := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = s; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hf, hsn, norm_zero]; exact ⟨(Plan.hRΨ p).1, hs.1, hs.2⟩
          have hΨz0 : s2bPlanΨ Plan p z0 = (G.C p.1).disc.core u := by
            dsimp only [s2bPlanΨ]; dsimp only [Φ_p] at hus
            have hf : euc4FstCLM z0 = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hsn : euc4SndCLM z0 = s := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = s; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hf, hsn, hus, ← hxy]
            exact (G.C p.1).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hzz0 := Plan.hΨ_inj p hz_U hz0_U (hzEq.trans hΨz0.symm)
          have hf0 : (euc4ToEuc2Prod z0).1 = 0 := by rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hzz0, hf0, norm_zero] at hy_lb; linarith only [hy_lb, (glued p).hy_pos]
        · exact (hKneck_Uneck p hK).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨p.1, u, ⟨fun _ => hbox, fun _ => hfar⟩, rfl⟩)))
      · exact (hKneck_Uneck p hK).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨p.1, u, ⟨fun h => absurd h hxy, fun _ => hfar⟩, rfl⟩)))
    hKneck_disj_zopen := fun p => Set.disjoint_left.mpr fun _ hK hZ =>
      (hKneck_Uneck p hK).2 (Or.inl (Or.inl (Or.inl (Or.inl hZ))))
    hKneck_disj_MA1_exact := fun p m => Set.disjoint_left.mpr fun _ hK hM =>
      (hKneck_Uneck p hK).2 (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m, hM⟩))))))
    hKneck_disj_localFill := fun p => Set.disjoint_left.mpr fun _ hK hL =>
      (hKneck_Uneck p hK).2 (Or.inl (Or.inl (Or.inr hL)))
    hKneck_disj_ext := fun p => Set.disjoint_left.mpr fun _ hK hZ =>
      (hKneck_Uneck' p hK).2 hZ
    hKneck_disj_highBand := fun p => Set.disjoint_left.mpr fun _ hK hZ =>
      (hKneck_Uneck' p hK).1.2 hZ
    hBox_base_open := fun p w h1 h2 h3 => (_hBox_Uneck p w h1 h2 h3).2 }⟩

theorem cdxUltra25_exists_wideGluedNeckAndOuterData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ}
    (W : CdxUltra25WideGlobalPlan Sel V ρ_B)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    Nonempty (CdxUltra25WideGluedNeckAndOuterData W)  :=
  cdxUltra25_exists_wideGluedNeckAndOuterDataGen Qv hLift hFull outCaps S1 sep G Sel V W hCaseA

#print axioms cdxUltra25_exists_wideGluedNeckAndOuterDataGen
#print axioms cdxUltra25_exists_wideGluedNeckAndOuterData
end Poincare4DModern.Core
