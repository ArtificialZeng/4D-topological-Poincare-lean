import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_04B1A_CoreHelpers4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 04B1B: Sub-Step 1 (Whitney Core Clearing)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_04B1B_CorePush4D`)

Proves `sub24Neck_clear_whitney_core_one`: clears ALL of `Set.range (Qv.Q.S.whitney l).core`
inside `Shell(2/5)` while fixing `parabLensBdry2D` and preserving closed `K_cur`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff unitInterval Classical

section CorePushMain

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1600000 in
/-- **Sub-Step 1 (`sub24Neck_clear_whitney_core_one`)**: Clears ALL of `Set.range (Qv.Q.S.whitney l).core`
inside `Shell(2/5)` while fixing `parabLensBdry2D` and preserving closed `K_cur`. -/
theorem sub24Neck_clear_whitney_core_one
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (T : Sub24NeckTrappedStage1 η_fill Qv hLift outCaps probe ownProbe ε_s1)
    {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps T.S1 Z_slab}
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps T.S1 Z_slab C0) (i : B.Idx)
    (l : Qv.Q.S.κ)
    {R_cur : Sub24NeckDpSet Qv → ℝ}
    (hRcur0 : ∀ p, 0 < R_cur p) (hRcur_le : ∀ p, R_cur p ≤ 2 * T.env.dp.r_p p)
    {K_cur : Set M} (hKcur_cl : IsClosed K_cur)
    (hKcur_has_base : s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ⊆ K_cur)
    (hKcur_has_dp : ∀ p, T.env.dp.dpBox p (R_cur p) ⊆ K_cur)
    (hKcur_sph : Disjoint K_cur (Set.range (T.sph l).sphere.core))
    (hKcur_core : K_cur ∩ Set.range (Qv.Q.S.whitney l).core ⊆
      s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∪ ⋃ p, T.env.dp.dpBox p (R_cur p))
    {ρ_c' : ℝ} (hρc'0 : 0 < ρ_c') (hρc'_le : ρ_c' ≤ B.ρ_c i) (hρc'_14 : ρ_c' < 1 / 4)
    (hCol_disj_Kcur : Disjoint (B.Φ_col i '' Metric.thickening ρ_c' parabLensBdry4D) K_cur)
    (hWhit_shell : Set.range (Qv.Q.S.whitney l).framing ⊆
      {y : M | dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r y) <
        (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))})
    (hSph_shell : Set.range (T.sph l).sphere.core ⊆
      {y : M | dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r y) <
        (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))})
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ q ∈ parabLensBdry2D, f q = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) K_cur)
    (hf_shell : ∀ q ∈ parabLens2D,
      dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f q)) <
        (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) :
    ∃ f₁ : Euc 2 → M,
      ContinuousOn f₁ parabLens2D ∧
      (∀ q ∈ parabLensBdry2D, f₁ q = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) ∧
      Disjoint (f₁ '' parabLens2D) (K_cur ∪ Set.range (Qv.Q.S.whitney l).core) ∧
      (∀ q ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₁ q)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let env := T.env
  let dp := env.dp
  let W := Qv.Q.S.whitney l
  let p₀ := (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  let U_25 : Set M := {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * R}
  have hU25_open : IsOpen U_25 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hWcore_cl : IsClosed (Set.range W.core) := (isCompact_range W.core.continuous).isClosed
  have hTh_sub : Metric.thickening ρ_c' parabLensBdry4D ⊆ Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
    Metric.thickening_mono (hρc'_le.trans (B.hρc_lt_hi i).le) _
  have hCol_disj_W : Disjoint (B.Φ_col i '' Metric.thickening ρ_c' parabLensBdry4D) (Set.range W.core) :=
    (B.hCol_disj_whitney i l).mono_left (Set.image_mono hTh_sub)
  have hW_cd : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W) :=
    W.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  obtain ⟨f_sm, U_f, hUf_open, hLens_Uf, hfsm_cd, hfsm_bdry, hfsm_disj, hfsm_shell, hfsm_tr, _⟩ :=
    s32c_resmooth_transv_on_lens P.continuous_r (c := 2 / 5) (L := 1 / 12)
      (by norm_num) (by norm_num) (by norm_num) (s24c_r1SlabClear_lipschitz η_fill)
      hKcur_cl hρc'0 hρc'_14
      ((B.hΦ_sm i).mono hTh_sub) ((B.hΦ_inj i).mono hTh_sub) (fun z hz => B.hΦ_bij i z (hTh_sub hz))
      hCol_disj_Kcur
      (fun y hy => (B.hCol_shell i y (Set.image_mono hTh_sub hy)).trans (by linarith [(extra05_r1SlabClearRadius η_fill).pos (r p₀)]))
      hf_cont hf_bdry hf_disj hf_shell zero_lt_one hWcore_cl hCol_disj_W
      (B_pr := 1) (surf := fun _ => discCoreMap4D W) (fun _ => hW_cd)
  have hfsm_cont : ContinuousOn f_sm parabLens2D := hfsm_cd.continuousOn.mono hLens_Uf
  let S_inc : Set (Sub24NeckDpSet Qv) := {p | dp.k₁ p = l ∨ dp.l₁ p = l}
  have hSinc_fin : S_inc.Finite := by
    have hFin := dp.hBox_lf.finite_nonempty_inter_compact (isCompact_range W.core.continuous)
    refine hFin.subset fun p hp => ⟨p.1, ⟨0, ⟨(0, 0), ⟨mem_closedBall_self (by linarith [dp.hrp_pos p]),
      mem_closedBall_self (by linarith [dp.hrp_pos p])⟩, euc2ProdToEuc4CLM.map_zero⟩, dp.hΨ_0 p⟩, ?_⟩
    rcases hp with h | h
    · exact ⟨dp.x₁ p, by dsimp only [W]; rw [← h]; exact dp.hcore₁ p⟩
    · exact ⟨dp.y₁ p, by dsimp only [W]; rw [← h]; exact dp.hcore₂ p⟩
  let A_ret : Set (Euc 2) := ClosedD2 \ ⋃ p ∈ S_inc,
    (if dp.k₁ p = l then Metric.ball (dp.x₁ p).1 (R_cur p / 2) else ∅) ∪
    (if dp.l₁ p = l then Metric.ball (dp.y₁ p).1 (R_cur p / 2) else ∅)
  have hAret_cpt : IsCompact A_ret := (isCompact_closedBall (0 : Euc 2) 1).diff
    (isOpen_biUnion fun p _ => IsOpen.union (by split_ifs <;> simp [Metric.isOpen_ball]) (by split_ifs <;> simp [Metric.isOpen_ball]))
  have hAret_inj : Set.InjOn (discCoreMap4D W) A_ret := by
    intro u₁ hu₁ u₂ hu₂ hEq; by_contra hne
    have hEq' : W.core ⟨u₁, hu₁.1⟩ = W.core ⟨u₂, hu₂.1⟩ := by rwa [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
    let p : Sub24NeckDpSet Qv := ⟨W.core ⟨u₁, hu₁.1⟩, Set.mem_iUnion.mpr ⟨l, ⟨u₁, hu₁.1⟩,
      ⟨l, ⟨u₂, hu₂.1⟩, fun h => hne (congrArg (fun q : ClosedD2 => q.1) (congrArg Prod.snd h)), hEq'⟩, rfl⟩⟩
    rcases dp.hno_third p l ⟨u₁, hu₁.1⟩ rfl with h | h
    · have hk : l = dp.k₁ p := congrArg Prod.fst h
      have hx : u₁ = (dp.x₁ p).1 := by subst hk; exact congrArg (fun q : ClosedD2 => q.1) (congrArg Prod.snd h)
      exact hu₁.2 (Set.mem_iUnion₂.mpr ⟨p, Or.inl hk.symm, Or.inl (by simp [hk.symm, hx, half_pos (hRcur0 p)])⟩)
    · have hl : l = dp.l₁ p := congrArg Prod.fst h
      have hy : u₁ = (dp.y₁ p).1 := by subst hl; exact congrArg (fun q : ClosedD2 => q.1) (congrArg Prod.snd h)
      exact hu₁.2 (Set.mem_iUnion₂.mpr ⟨p, Or.inr hl.symm, Or.inr (by simp [hl.symm, hy, half_pos (hRcur0 p)])⟩)
  have hInIntAret : ∀ {u : Euc 2}, u ∈ OpenD2 →
      (∀ p : Sub24NeckDpSet Qv, (dp.k₁ p = l → u ∉ Metric.closedBall (dp.x₁ p).1 (R_cur p)) ∧
        (dp.l₁ p = l → u ∉ Metric.closedBall (dp.y₁ p).1 (R_cur p))) → u ∈ interior A_ret := fun {u} huO huDp => by
    let V : Set (Euc 2) := OpenD2 ∩ (⋃ p ∈ S_inc,
      (if dp.k₁ p = l then Metric.closedBall (dp.x₁ p).1 (R_cur p / 2) else ∅) ∪
      (if dp.l₁ p = l then Metric.closedBall (dp.y₁ p).1 (R_cur p / 2) else ∅))ᶜ
    refine mem_interior.mpr ⟨V, fun w ⟨hwO, hwC⟩ => ⟨Metric.ball_subset_closedBall hwO, fun hbad => hwC ?_⟩,
      Metric.isOpen_ball.inter (hSinc_fin.isClosed_biUnion fun p _ =>
        IsClosed.union (by split_ifs <;> simp [Metric.isClosed_closedBall]) (by split_ifs <;> simp [Metric.isClosed_closedBall])).isOpen_compl,
      ⟨huO, fun hbad => ?_⟩⟩
    · rcases Set.mem_iUnion₂.mp hbad with ⟨p, hp, h1 | h2⟩
      · split_ifs at h1 with hk
        · exact Set.mem_iUnion₂.mpr ⟨p, hp, Or.inl (by simp only [hk, ↓reduceIte]; exact Metric.ball_subset_closedBall h1)⟩
        · exact h1.elim
      · split_ifs at h2 with hl
        · exact Set.mem_iUnion₂.mpr ⟨p, hp, Or.inr (by simp only [hl, ↓reduceIte]; exact Metric.ball_subset_closedBall h2)⟩
        · exact h2.elim
    · rcases Set.mem_iUnion₂.mp hbad with ⟨p, _, h1 | h2⟩
      · split_ifs at h1 with hk
        · exact (huDp p).1 hk (Metric.closedBall_subset_closedBall (by linarith [hRcur0 p]) h1)
        · exact h1
      · split_ifs at h2 with hl
        · exact (huDp p).2 hl (Metric.closedBall_subset_closedBall (by linarith [hRcur0 p]) h2)
        · exact h2
  have hHit_props : ∀ q ∈ parabLens2D, ∀ x : ClosedD2, f_sm q = W.core x →
      x.1 ∈ OpenD2 ∧
      (∀ p : Sub24NeckDpSet Qv, (dp.k₁ p = l → x.1 ∉ Metric.closedBall (dp.x₁ p).1 (R_cur p)) ∧
        (dp.l₁ p = l → x.1 ∉ Metric.closedBall (dp.y₁ p).1 (R_cur p))) ∧
      discCoreMap4D W x.1 ∉ (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell := by
    intro q hq x hfx
    refine ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun h1 =>
      Set.disjoint_left.mp hfsm_disj ⟨q, hq, rfl⟩ (hfx ▸ hKcur_has_base (sub24Neck_whitney_core_bdry_in_baseObs Qv l x h1))),
      fun p => ⟨fun hk hB => Set.disjoint_left.mp hfsm_disj ⟨q, hq, rfl⟩
          (hfx ▸ hKcur_has_dp p ((dp.hBox_preimage p l x (hRcur0 p) ((hRcur_le p).trans (by linarith [dp.hrp_pos p]))).mpr
            (Or.inl ⟨hk.symm, by simpa [Metric.mem_closedBall, dist_eq_norm] using hB⟩))),
        fun hl hB => Set.disjoint_left.mp hfsm_disj ⟨q, hq, rfl⟩
          (hfx ▸ hKcur_has_dp p ((dp.hBox_preimage p l x (hRcur0 p) ((hRcur_le p).trans (by linarith [dp.hrp_pos p]))).mpr
            (Or.inr ⟨hl.symm, by simpa [Metric.mem_closedBall, dist_eq_norm] using hB⟩)))⟩,
      fun hN => Set.disjoint_left.mp hfsm_disj ⟨q, hq, rfl⟩
        (hfx ▸ (discCoreMap4D_eq_core W x).symm ▸ hKcur_has_base (Or.inr (Set.mem_iUnion.mpr ⟨l, hN⟩)))⟩
  obtain ⟨U_W, hUW_open, hUW_sub, hUW_bij⟩ := sub24Neck_disc_open_bij_fderiv W (Qv.Q.S.whitney_bij_fderiv l)
  let K_ret0 : Set Euc4 := euc2ProdToEuc4 '' (A_ret ×ˢ ({(0 : Euc 2)} : Set (Euc 2)))
  obtain ⟨r_w0, hrw0, hrw0_sub, hrw0_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUW_open ((hAret_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous)
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact hUW_sub ⟨(u, v), ⟨hu.1, by rw [hv]; exact mem_closedBall_self zero_le_one⟩, rfl⟩)
      W.contMDiff_extMap.contMDiffOn hUW_bij
      (by
        rintro _ ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩ _ ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩ hEq
        rw [Set.mem_singleton_iff.mp hv₁, Set.mem_singleton_iff.mp hv₂] at hEq ⊢
        exact congrArg (fun u => euc2ProdToEuc4 (u, 0)) (hAret_inj hu₁ hu₂ hEq))
  let S_hit : Set (Euc 2) := {q ∈ parabLens2D | ∃ x ∈ A_ret, f_sm q = discCoreMap4D W x}
  have hShit_cpt : IsCompact S_hit := by
    have hEq : S_hit = parabLens2D ∩ f_sm ⁻¹' (discCoreMap4D W '' A_ret) := by
      ext q; simp only [S_hit, Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨hq, x, hx, hfx⟩ => ⟨hq, x, hx, hfx.symm⟩, fun ⟨hq, x, hx, hfx⟩ => ⟨hq, x, hx, hfx.symm⟩⟩
    rw [hEq]; exact isCompact_parabLens2D.of_isClosed_subset
      (hfsm_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed (hAret_cpt.image hW_cd.continuous).isClosed)
      Set.inter_subset_left
  have hShit_fin : S_hit.Finite := s32c_finite_of_compact_isolated hShit_cpt fun q ⟨hqL, x, hxR, hfx⟩ => by
    have hhp := hHit_props q hqL ⟨x, hxR.1⟩ (hfx.trans (discCoreMap4D_eq_core W ⟨x, hxR.1⟩))
    have hqInt : q ∈ parabLensInt2D := by
      by_contra hnotInt
      have hqB : q ∈ parabLensBdry2D := ⟨hqL.1, by
        by_contra hnot
        rcases not_or.mp hnot with ⟨hnot1, hnot2⟩
        have h1 : |q 0| < 1 := lt_of_le_of_ne hqL.1 fun habs => by
          have hsq : q 0 ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
          exact hnot1 (le_antisymm (by linarith [hqL.2.2]) (by linarith [hqL.2.1]))
        exact hnotInt ⟨h1, lt_of_le_of_ne hqL.2.1 (Ne.symm hnot1), lt_of_le_of_ne hqL.2.2 hnot2⟩⟩
      exact Set.disjoint_left.mp hCol_disj_W
        ⟨_, Metric.self_subset_thickening hρc'0 _ ⟨rfl, rfl, hqB.1, hqB.2⟩, (hfsm_bdry q hqB).symm⟩
        ⟨⟨x, hxR.1⟩, (discCoreMap4D_eq_core W ⟨x, hxR.1⟩).symm.trans hfx.symm⟩
    obtain ⟨rU, hrU0, hrUsub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D q hqInt
    have htr : IsManifoldTransverseAt 4 (discCoreMap4D W) f_sm x q := fun hEq => by
      have h := hfsm_tr q hqL ⟨⟨x, hxR.1⟩, (discCoreMap4D_eq_core W ⟨x, hxR.1⟩).symm.trans hEq⟩ 0 x hxR.1 hEq.symm
      rw [← hEq, sup_comm]; exact h
    obtain ⟨ρ, _, _, _, hρ0, _, _, _, _, _, _, huniq⟩ :=
      r2b_transverse_hit_to_meridian_circle hUW_open
        (hrw0_sub (Metric.self_subset_thickening hrw0 K_ret0 ⟨(x, 0), ⟨hxR, rfl⟩, rfl⟩))
        W.contMDiff_extMap.contMDiffOn hUW_bij hUf_open (hLens_Uf hqL) hfsm_cd hfx htr
        isOpen_interior (hInIntAret hhp.1 hhp.2.1) (half_pos hrU0) (min (1 / 2) (r_w0 / 2)) (lt_min (by norm_num) (half_pos hrw0))
        ((Metric.closedBall_subset_ball (half_lt_self hrU0)).trans (hrUsub.trans (parabLensInt2D_subset_parabLens2D.trans hLens_Uf)))
        (fun u hu v hv => hrw0_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0),
          ⟨(u, 0), ⟨interior_subset hu, rfl⟩, rfl⟩, (s24c_euc2Prod_dist_le u v u 0).trans_lt (by
            rw [dist_self, zero_add, dist_zero_right]; linarith [min_le_right (1 / 2 : ℝ) (r_w0 / 2)])⟩))
    refine ⟨ρ, hρ0, fun q' ⟨hq'B, _, x', hx'R, hfq'⟩ => ?_⟩
    by_contra hne
    obtain ⟨u, huI, v, hv0, hvLe, hEq⟩ := huniq q' (Metric.ball_subset_closedBall hq'B) hne
    have hzv_in : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_w0 K_ret0 :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨interior_subset huI, rfl⟩, rfl⟩,
        (s24c_euc2Prod_dist_le u v u 0).trans_lt (by
          rw [dist_self, zero_add, dist_zero_right]; linarith [min_le_right (1 / 2 : ℝ) (r_w0 / 2)])⟩
    have hzEq := hrw0_inj (Metric.self_subset_thickening hrw0 K_ret0 ⟨(x', 0), ⟨hx'R, rfl⟩, rfl⟩) hzv_in (hfq'.symm.trans hEq)
    have hv0' : (0 : Euc 2) = v := by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).2) hzEq
    rw [← hv0', norm_zero] at hv0; exact lt_irrefl 0 hv0
  by_cases hEmpty : S_hit = ∅
  · refine ⟨f_sm, hfsm_cont, hfsm_bdry, Disjoint.union_right hfsm_disj ?_, hfsm_shell⟩
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨x, hxEq⟩
    have hhp := hHit_props q hq x hxEq.symm
    have hmem : q ∈ S_hit := ⟨hq, x.1, interior_subset (hInIntAret hhp.1 hhp.2.1), hxEq.symm.trans (discCoreMap4D_eq_core W x).symm⟩
    rw [hEmpty] at hmem; exact hmem
  let X_hit : Set (Euc 2) := {x ∈ A_ret | ∃ q ∈ parabLens2D, f_sm q = discCoreMap4D W x}
  have hXhit_fin : X_hit.Finite := by
    have : Finite S_hit := hShit_fin.to_subtype
    refine (Set.finite_univ.image fun q : S_hit => q.2.2.choose).subset fun x ⟨hxR, q, hqL, hfx⟩ => ?_
    let qS : S_hit := ⟨q, hqL, x, hxR, hfx⟩
    exact ⟨qS, trivial, hAret_inj qS.2.2.choose_spec.1 hxR (qS.2.2.choose_spec.2.symm.trans hfx)⟩
  have hXhit_ne : X_hit.Nonempty := let ⟨q, hq, x, hxR, hfx⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty; ⟨x, hxR, q, hq, hfx⟩
  obtain ⟨N_dp, D_dp, hDdp_sub, hDdp_pw, hDdp_ext, hDdp_iff⟩ :=
    sub24Neck_dp_discs_for_label Qv env l hRcur0 hRcur_le
  let x_hit : Euc 2 := (T.sph l).x_hit.1
  have hxhit_dp_p : ∀ p : Sub24NeckDpSet Qv,
      (dp.k₁ p = l → x_hit ∉ Metric.closedBall (dp.x₁ p).1 (R_cur p)) ∧
      (dp.l₁ p = l → x_hit ∉ Metric.closedBall (dp.y₁ p).1 (R_cur p)) := fun p =>
    ⟨fun hk hB => Set.disjoint_left.mp (T.sph l).clear_extra ⟨swarmContractionHitPole, (T.sph l).hit_eq⟩
        (Or.inl (Set.mem_iUnion.mpr ⟨p, dp.dpBox_mono p (hRcur_le p)
          ((dp.hBox_preimage p l (T.sph l).x_hit (hRcur0 p) ((hRcur_le p).trans (by linarith [dp.hrp_pos p]))).mpr
            (Or.inl ⟨hk.symm, by simpa [Metric.mem_closedBall, dist_eq_norm] using hB⟩))⟩)),
     fun hl hB => Set.disjoint_left.mp (T.sph l).clear_extra ⟨swarmContractionHitPole, (T.sph l).hit_eq⟩
        (Or.inl (Set.mem_iUnion.mpr ⟨p, dp.dpBox_mono p (hRcur_le p)
          ((dp.hBox_preimage p l (T.sph l).x_hit (hRcur0 p) ((hRcur_le p).trans (by linarith [dp.hrp_pos p]))).mpr
            (Or.inr ⟨hl.symm, by simpa [Metric.mem_closedBall, dist_eq_norm] using hB⟩))⟩))⟩
  have hxhit_nar : discCoreMap4D W x_hit ∉ (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell := by
    rw [discCoreMap4D_eq_core W (T.sph l).x_hit, ← (T.sph l).hit_eq]
    rintro ⟨z, hzN, hzEq⟩
    exact Set.disjoint_left.mp ((T.sph l).clear_parTorusShell l) ⟨swarmContractionHitPole, rfl⟩ ⟨z, hzN.1, hzEq⟩
  have hPath_ex : ∀ x : X_hit, ∃ γ : C(unitInterval, Euc 2),
      γ 0 = x.1 ∧ γ 1 = x_hit ∧ ∀ t : unitInterval, γ t ∈ OpenD2 ∧ (∀ j, γ t ∉ (D_dp j).disc) ∧
        discCoreMap4D W (γ t) ∉ (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell := fun ⟨x, hxR, q, hqL, hfx⟩ => by
    have hhp := hHit_props q hqL ⟨x, hxR.1⟩ (hfx.trans (discCoreMap4D_eq_core W ⟨x, hxR.1⟩))
    exact sub24Neck_exists_clean_path_openD2 Qv l (env.hrgt l) (env.hrle l)
      ((env.hD_sub l).trans (Metric.ball_subset_ball (by norm_num)))
      (env.hParam l) (env.hOwn l) hDdp_sub hDdp_pw hDdp_ext hhp.1 (T.sph l).x_hit_open
      ((hDdp_iff x).mpr hhp.2.1) ((hDdp_iff x_hit).mpr hxhit_dp_p) hhp.2.2 hxhit_nar
  choose γ hγ0 hγ1 hγok using hPath_ex
  have hfsm_bdry_cl : IsClosed (f_sm '' parabLensBdry2D) :=
    (sub24Neck_isCompact_parabLensBdry2D.image_of_continuousOn (hfsm_cont.mono fun q hq => by
      have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hq.1]
      exact ⟨hq.1, by rcases hq.2 with h | h <;> linarith, by rcases hq.2 with h | h <;> linarith⟩)).isClosed
  let U_clean_u : Set (Euc 2) := interior A_ret ∩ (discCoreMap4D W) ⁻¹' (K_curᶜ ∩ (f_sm '' parabLensBdry2D)ᶜ)
  have hUclean_open : IsOpen U_clean_u :=
    isOpen_interior.inter ((hKcur_cl.isOpen_compl.inter hfsm_bdry_cl.isOpen_compl).preimage hW_cd.continuous)
  have hInUclean : ∀ {u : Euc 2}, u ∈ OpenD2 → (∀ j, u ∉ (D_dp j).disc) →
      discCoreMap4D W u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell → u ∈ U_clean_u := fun {u} huO huDp huNar =>
    ⟨hInIntAret huO ((hDdp_iff u).mp huDp),
     sub24Neck_whitney_core_avoid_Kcur Qv hLift env l hRcur0 (fun p => (hRcur_le p).trans (by linarith [dp.hrp_pos p]))
       hKcur_core huO ((hDdp_iff u).mp huDp) huNar,
     fun ⟨q, hqB, hqEq⟩ => Set.disjoint_left.mp hCol_disj_W
       ⟨_, Metric.self_subset_thickening hρc'0 _ ⟨rfl, rfl, hqB.1, hqB.2⟩, (hfsm_bdry q hqB).symm⟩
       ⟨⟨_, Metric.ball_subset_closedBall huO⟩, (discCoreMap4D_eq_core W _).symm.trans hqEq.symm⟩⟩
  obtain ⟨r_u, hru0, hru_sub⟩ := (hXhit_fin.union (Set.finite_singleton x_hit)).isCompact.exists_thickening_subset_open hUclean_open fun u hu => by
    rcases hu with ⟨hxR, q, hqL, hfx⟩ | rfl
    · have hhp := hHit_props q hqL ⟨u, hxR.1⟩ (hfx.trans (discCoreMap4D_eq_core W ⟨u, hxR.1⟩))
      exact hInUclean hhp.1 ((hDdp_iff u).mpr hhp.2.1) hhp.2.2
    · exact hInUclean (T.sph l).x_hit_open ((hDdp_iff x_hit).mpr hxhit_dp_p) hxhit_nar
  let δ_ball : ℝ := r_u / 4
  have hδball0 : 0 < δ_ball := by positivity
  let A : Set (Euc 2) := ⋃ x ∈ X_hit, Metric.closedBall x δ_ball
  let A_in : Set (Euc 2) := Metric.closedBall x_hit δ_ball
  have hA_cpt : IsCompact A := hXhit_fin.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hA_ne : A.Nonempty := let ⟨x, hx⟩ := hXhit_ne; ⟨x, Set.mem_iUnion₂.mpr ⟨x, hx, mem_closedBall_self hδball0.le⟩⟩
  have hCtA_sub_U : Metric.cthickening δ_ball A ⊆ U_clean_u := fun u hu => by
    apply hru_sub
    obtain ⟨w, hwA, hdw⟩ := hA_cpt.exists_infDist_eq_dist hA_ne u
    have hdw_le : dist u w ≤ δ_ball := by rw [← hdw]; exact Metric.infDist_le_of_mem_cthickening hu hA_ne
    rcases Set.mem_iUnion₂.mp hwA with ⟨x, hx, hwx⟩
    exact Metric.mem_thickening_iff.mpr ⟨x, Or.inl hx, (dist_triangle u w x).trans_lt (by linarith [Metric.mem_closedBall.mp hwx])⟩
  have hAin_sub_U : A_in ⊆ U_clean_u := fun u hu => hru_sub (Metric.mem_thickening_iff.mpr ⟨x_hit, Or.inr rfl, by
    linarith [Metric.mem_closedBall.mp hu]⟩)
  let K_clean_u : Set (Euc 2) := Metric.cthickening δ_ball A ∪ A_in ∪ ⋃ x : X_hit, Set.range (γ x)
  have : Finite X_hit := hXhit_fin.to_subtype
  have hKclean_cpt : IsCompact K_clean_u :=
    (((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset Metric.isClosed_cthickening
      (fun u hu => (interior_subset (hCtA_sub_U hu).1).1)).union (isCompact_closedBall _ _)).union
      (isCompact_iUnion fun x => isCompact_range (γ x).continuous)
  have hKclean_sub_U : K_clean_u ⊆ U_clean_u := by
    rintro u ((h1 | h2) | h3)
    · exact hCtA_sub_U h1
    · exact hAin_sub_U h2
    · rcases Set.mem_iUnion.mp h3 with ⟨x, t, rfl⟩
      exact hInUclean (hγok x t).1 (hγok x t).2.1 (hγok x t).2.2
  obtain ⟨ρ_c1, hρc10, _, hρc1_ok⟩ := sub24Neck_exists_thin_radius_on_compact W hKclean_cpt
    ((hU25_open.inter hKcur_cl.isOpen_compl).inter hfsm_bdry_cl.isOpen_compl) fun u hu =>
    ⟨⟨hWhit_shell (W.range_core_subset ⟨⟨u, (interior_subset (hKclean_sub_U hu).1).1⟩, (discCoreMap4D_eq_core _ _).symm⟩),
      (hKclean_sub_U hu).2.1⟩, (hKclean_sub_U hu).2.2⟩
  let B_guard : Set (Euc 2) := A_ret \ interior A
  obtain ⟨ρ_c2, hρc20, _, hρc2_ok⟩ := sub24Neck_exists_thin_radius_on_compact W (hAret_cpt.diff isOpen_interior)
    (isCompact_parabLens2D.image_of_continuousOn hfsm_cont).isClosed.isOpen_compl fun u ⟨huR, huNot⟩ ⟨q, hqL, hfq⟩ =>
    huNot (mem_interior.mpr ⟨Metric.ball u δ_ball, fun w hw => Set.mem_iUnion₂.mpr ⟨u, ⟨huR, q, hqL, hfq⟩, Metric.ball_subset_closedBall hw⟩,
      Metric.isOpen_ball, mem_ball_self hδball0⟩)
  obtain ⟨ρ_c3, hρc30, _, hρc3_ok⟩ := sub24Neck_exists_thin_radius_on_compact W (hAret_cpt.diff isOpen_interior)
    (isCompact_range (T.sph l).sphere.core.continuous).isClosed.isOpen_compl fun u ⟨huR, huNot⟩ ⟨y, hyEq⟩ => by
    have hyP : y = swarmContractionHitPole := (T.sph l).hit_unique y ⟨⟨u, huR.1⟩, (discCoreMap4D_eq_core W _).symm.trans hyEq.symm⟩
    rw [hyP, (T.sph l).hit_eq, ← discCoreMap4D_eq_core W (T.sph l).x_hit] at hyEq
    have huEq : u = x_hit := hAret_inj huR (interior_subset (hAin_sub_U (mem_closedBall_self hδball0.le)).1) hyEq.symm
    exact huNot (huEq ▸ mem_interior.mpr ⟨Metric.ball x_hit δ_ball, Metric.ball_subset_closedBall, Metric.isOpen_ball, mem_ball_self hδball0⟩)
  let ρ_core : ℝ := min (1 / 4) (min (r_w0 / 4) (min (ρ_c1 / 4) (min (ρ_c2 / 4) (ρ_c3 / 4))))
  have hρcore0 : 0 < ρ_core := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  let scCore : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ_core • euc4SndCLM))
  let Ψ_core : Euc4 → M := fun z => W.extMap (scCore z)
  let U_Ψ : Set Euc4 := scCore ⁻¹' U_W
  have hUΨ_open : IsOpen U_Ψ := hUW_open.preimage scCore.continuous
  have hSc_eval : ∀ z : Euc4,
      scCore z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_core • (euc4ToEuc2Prod z).2) := fun _ => rfl
  have hSc_uv : ∀ u v : Euc 2,
      scCore (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, ρ_core • v) := fun u v => by
    rw [hSc_eval, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hSc_bij : Function.Bijective scCore := by
    constructor
    · intro z₁ z₂ hEq
      rw [hSc_eval, hSc_eval] at hEq
      have h12 := congrArg euc4ToEuc2Prod hEq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h12
      rcases Prod.mk.inj h12 with ⟨h1, h2⟩
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext h1 (smul_right_injective (Euc 2) hρcore0.ne' h2))
    · intro w; refine ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, ρ_core⁻¹ • (euc4ToEuc2Prod w).2), ?_⟩
      rw [hSc_uv, smul_smul, mul_inv_cancel₀ hρcore0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_core U_Ψ :=
    W.contMDiff_extMap.contMDiffOn.comp scCore.contDiff.contMDiff.contMDiffOn fun _ hz => hz
  have hΨ_bij : ∀ z ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_core z) ∘ Ψ_core) z) := by
    intro z hz
    let e := chartAt Euc4 (W.extMap (scCore z))
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ W.extMap) (scCore z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := W.extMap (scCore z))).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (scCore z) W.contMDiff_extMap.contMDiffAt
    have hW_diff : DifferentiableAt ℝ (e ∘ W.extMap) (scCore z) :=
      (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((e ∘ W.extMap) ∘ scCore) z)
    rw [fderiv_comp z hW_diff scCore.differentiableAt, scCore.fderiv]
    exact (hUW_bij (scCore z) hz).comp hSc_bij
  have hΨ_eval : ∀ u v : Euc 2, Ψ_core (euc2ProdToEuc4 (u, v)) = W.extMap (euc2ProdToEuc4 (u, ρ_core • v)) := fun u v => by
    change W.extMap (scCore _) = _; rw [hSc_uv]
  have hRet2_in_th : ∀ u ∈ A_ret, ∀ v : Euc 2, ‖v‖ ≤ 2 → scCore (euc2ProdToEuc4 (u, v)) ∈ Metric.thickening r_w0 K_ret0 := by
    intro u hu v hv
    have hρle : ρ_core ≤ r_w0 / 4 := (min_le_right _ _).trans (min_le_left _ _)
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
    rw [hSc_uv]; refine (s24c_euc2Prod_dist_le u (ρ_core • v) u 0).trans_lt ?_
    rw [dist_self, zero_add, dist_zero_right, norm_smul, Real.norm_of_nonneg hρcore0.le]; nlinarith
  have hRet2_inj : Set.InjOn Ψ_core (euc2ProdToEuc4 '' (A_ret ×ˢ Metric.closedBall (0 : Euc 2) 2)) := by
    rintro _ ⟨⟨u₁, v₁⟩, ⟨hu₁, hv₁⟩, rfl⟩ _ ⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, rfl⟩ hEq
    exact hSc_bij.1 (hrw0_inj (hRet2_in_th u₁ hu₁ v₁ (mem_closedBall_zero_iff.mp hv₁))
      (hRet2_in_th u₂ hu₂ v₂ (mem_closedBall_zero_iff.mp hv₂)) hEq)
  have hClean2_ok : ∀ u ∈ K_clean_u, ∀ v : Euc 2, ‖v‖ ≤ 2 →
      Ψ_core (euc2ProdToEuc4 (u, v)) ∈ U_25 ∧ Ψ_core (euc2ProdToEuc4 (u, v)) ∉ K_cur ∧
      Ψ_core (euc2ProdToEuc4 (u, v)) ∉ f_sm '' parabLensBdry2D := by
    intro u hu v hv
    rw [hΨ_eval u v, show ρ_core • v = (2 * ρ_core) • ((1 / 2 : ℝ) • v) by rw [smul_smul]; ring_nf]
    have h := hρc1_ok (2 * ρ_core) (by linarith) (by linarith [(min_le_right (1 / 4 : ℝ) _).trans ((min_le_right _ _).trans (min_le_left _ _))])
      u hu ((1 / 2 : ℝ) • v) (by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)
    exact ⟨h.1.1, h.1.2, h.2⟩
  have hHit_tr : IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ_core (euc2ProdToEuc4 (u, 0)))
      (sphereLocalCoreMap4D (T.sph l).sphere swarmContractionHitPole) x_hit (sphereLocalCoord4D swarmContractionHitPole) := by
    have hfun : (fun u : Euc 2 => Ψ_core (euc2ProdToEuc4 (u, 0))) = discCoreMap4D W := by
      funext u; rw [hΨ_eval u 0, smul_zero]; rfl
    rw [hfun]
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient ?_).mp (T.sph l).hit_transv
    rw [discCoreMap4D_eq_core _ (T.sph l).x_hit, ← (T.sph l).hit_eq]
    change (T.sph l).sphere.core swarmContractionHitPole =
      (T.sph l).sphere.extMap (sphereLocalParam4D _ (sphereLocalCoord4D _), 0)
    rw [sphereLocalParam4D_sphereLocalCoord4D]
    exact ((T.sph l).sphere.extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm
  obtain ⟨ε_hit, hεhit0, hCap_hit⟩ := s24c_chart_hit_meridian_cap_trim hUΨ_open hΨ_cd hΨ_bij
    hAret_cpt (isCompact_closedBall _ _) (fun u hu => interior_subset (hAin_sub_U hu).1)
    (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact hrw0_sub (hRet2_in_th u hu v ((mem_closedBall_zero_iff.mp hv).trans (by norm_num))))
    (hRet2_inj.mono (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨(u, v), ⟨hu, Metric.closedBall_subset_closedBall (by norm_num) hv⟩, rfl⟩))
    (T.sph l).sphere swarmContractionHitPole x_hit
    (mem_interior.mpr ⟨Metric.ball x_hit δ_ball, Metric.ball_subset_closedBall, Metric.isOpen_ball, mem_ball_self hδball0⟩)
    (by rw [hΨ_eval x_hit 0, smul_zero]; exact (discCoreMap4D_eq_core W (T.sph l).x_hit).trans (T.sph l).hit_eq.symm)
    (fun y u hu hEq => by
      rw [hΨ_eval u 0, smul_zero, discCoreMap4D_eq_core W ⟨u, hu.1⟩] at hEq
      exact (T.sph l).hit_unique y ⟨⟨u, hu.1⟩, hEq.symm⟩)
    hHit_tr hKcur_cl hU25_open hKcur_sph.symm hSph_shell
    (by rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
        exact (hClean2_ok u (Or.inl (Or.inr hu)) v ((mem_closedBall_zero_iff.mp hv).trans (by norm_num))).2.1)
    (by rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
        exact (hClean2_ok u (Or.inl (Or.inr hu)) v ((mem_closedBall_zero_iff.mp hv).trans (by norm_num))).1)
    (by rw [Set.disjoint_right]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huR, huNot⟩, hv⟩, rfl⟩, rfl⟩
        rw [hΨ_eval u v]
        exact hρc3_ok ρ_core hρcore0 (by linarith [(min_le_right (1 / 4 : ℝ) _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))])
          u ⟨huR, fun hI => huNot (interior_subset hI)⟩ v hv)
  have hSlide (x : X_hit) : ∃ ε_x : ℝ, 0 < ε_x ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε_x →
      ∃ D_x : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_x (boundaryS1ToD2 z) = Ψ_core (euc2ProdToEuc4 (x.1, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_x) (K_cur ∪ Ψ_core '' (euc2ProdToEuc4 '' (A_ret ×ˢ ClosedD2))) ∧
        Set.range D_x ⊆ U_25 := by
    have hγ_ret : ∀ t, γ x t ∈ A_ret := fun t => interior_subset (hKclean_sub_U (Or.inr (Set.mem_iUnion.mpr ⟨x, t, rfl⟩))).1
    obtain ⟨ε_x, hεx0, hCap_x⟩ := s24c_chart_slide_meridian_cap hUΨ_open hΨ_cd hΨ_bij hAret_cpt
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact hrw0_sub (hRet2_in_th u hu v ((mem_closedBall_zero_iff.mp hv).trans (by norm_num))))
      (hRet2_inj.mono (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨(u, v), ⟨hu, Metric.closedBall_subset_closedBall (by norm_num) hv⟩, rfl⟩))
      (γ x) hγ_ret hKcur_cl hU25_open
      (fun t v => (hClean2_ok (γ x t) (Or.inr (Set.mem_iUnion.mpr ⟨x, t, rfl⟩)) v.1 ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num))).2.1)
      (fun t v => (hClean2_ok (γ x t) (Or.inr (Set.mem_iUnion.mpr ⟨x, t, rfl⟩)) v.1 ((mem_closedBall_zero_iff.mp v.2).trans (by norm_num))).1)
      hεhit0 (fun ε hε0 hεle => by rw [hγ1 x]; exact hCap_hit ε hε0 hεle)
    exact ⟨ε_x, hεx0, fun ε hε0 hεle => by rw [← hγ0 x]; exact hCap_x ε hε0 hεle⟩
  choose ε_x hεx0 hCap_x using hSlide
  let radFin : Finset ℝ := hXhit_fin.toFinset.attach.image fun x => ε_x ⟨x.1, hXhit_fin.mem_toFinset.mp x.2⟩
  have hrad_ne : radFin.Nonempty := let ⟨x, hx⟩ := hXhit_ne; ⟨ε_x ⟨x, hx⟩, Finset.mem_image.mpr
    ⟨⟨x, hXhit_fin.mem_toFinset.mpr hx⟩, Finset.mem_attach _ _, rfl⟩⟩
  let ε : ℝ := min (1 / 4) (radFin.min' hrad_ne)
  have hε0 : 0 < ε := lt_min (by norm_num) ((Finset.lt_min'_iff radFin hrad_ne).mpr fun y hy => by
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩; exact hεx0 _)
  have h12ε_le2 : 1 + 2 * ε ≤ 2 := by linarith [min_le_left (1 / 4 : ℝ) (radFin.min' hrad_ne)]
  obtain ⟨f₁, hf₁_cont, hf₁_bdry, hf₁_disj, hf₁_shell⟩ :=
    s32c_single_chart_pushdown_with_u_guard hUΨ_open hΨ_cd hΨ_bij hA_cpt hA_ne
      (fun u hu => interior_subset (hCtA_sub_U (Metric.self_subset_cthickening A hu)).1)
      (fun u ⟨huR, huNotA⟩ => ⟨huR, fun hI => huNotA (interior_subset hI)⟩)
      hδball0 hε0
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          exact hrw0_sub (hRet2_in_th u (interior_subset (hCtA_sub_U hu).1) v
            ((mem_closedBall_zero_iff.mp hv).trans h12ε_le2)))
      (hRet2_inj.mono (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          exact ⟨(u, v), ⟨hu.elim id (fun h => interior_subset (hCtA_sub_U h).1),
            Metric.closedBall_subset_closedBall h12ε_le2 hv⟩, rfl⟩))
      hUf_open hLens_Uf hfsm_cd hfsm_disj (by rintro _ ⟨q, hq, rfl⟩; exact hfsm_shell q hq)
      (by rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
          exact (hClean2_ok u (Or.inl (Or.inl hu)) v ((mem_closedBall_zero_iff.mp hv).trans h12ε_le2)).2.1)
      (by rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
          exact (hClean2_ok u (Or.inl (Or.inl hu)) v ((mem_closedBall_zero_iff.mp hv).trans h12ε_le2)).1)
      (fun q hq u huB v hv hEq => by
        rw [hΨ_eval u v, show ρ_core • v = (2 * ρ_core) • ((1 / 2 : ℝ) • v) by rw [smul_smul]; ring_nf] at hEq
        exact hρc2_ok (2 * ρ_core) (by linarith) (by linarith [(min_le_right (1 / 4 : ℝ) _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))])
          u huB ((1 / 2 : ℝ) • v) (by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)
          ⟨q, hq, hEq.symm⟩)
      (by rw [Set.disjoint_right]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
          exact (hClean2_ok u (Or.inl (Or.inl hu)) v ((mem_closedBall_zero_iff.mp hv).trans h12ε_le2)).2.2)
      (fun q hq u huA hEq => by
        rw [hΨ_eval u 0, smul_zero] at hEq
        have huR : u ∈ A_ret := interior_subset (hCtA_sub_U (Metric.self_subset_cthickening A huA)).1
        exact mem_interior.mpr ⟨Metric.ball u δ_ball, fun w hw => Set.mem_iUnion₂.mpr ⟨u, ⟨huR, q, hq, hEq⟩, Metric.ball_subset_closedBall hw⟩,
          Metric.isOpen_ball, mem_ball_self hδball0⟩)
      (fun q hq u huA hEq => by
        have hfun : (fun w : Euc 2 => Ψ_core (euc2ProdToEuc4 (w, 0))) = discCoreMap4D W := by
          funext w; rw [hΨ_eval w 0, smul_zero]; rfl
        rw [hfun] at hEq ⊢
        have hu1 : u ∈ ClosedD2 := (interior_subset (hCtA_sub_U (Metric.self_subset_cthickening A huA)).1).1
        intro hEq'
        have h := hfsm_tr q hq ⟨⟨u, hu1⟩, (discCoreMap4D_eq_core W _).symm.trans hEq'⟩ 0 u hu1 hEq'.symm
        rw [← hEq', sup_comm]; exact h)
      (fun u huI => by
        rcases Set.mem_iUnion₂.mp (interior_subset huI) with ⟨x₀, hx₀, hux₀⟩
        have hε_le : ε ≤ ε_x ⟨x₀, hx₀⟩ := (min_le_right _ _).trans (Finset.min'_le radFin _
          (Finset.mem_image.mpr ⟨⟨x₀, hXhit_fin.mem_toFinset.mpr hx₀⟩, Finset.mem_attach _ _, rfl⟩))
        obtain ⟨D_base, hDb_bdy, hDb_av, hDb_sh⟩ := hCap_x ⟨x₀, hx₀⟩ ε hε0 hε_le
        have hBall_A : Metric.closedBall x₀ δ_ball ⊆ A := fun w hw => Set.mem_iUnion₂.mpr ⟨x₀, hx₀, hw⟩
        have hBall_ret : Metric.closedBall x₀ δ_ball ⊆ A_ret := fun w hw =>
          interior_subset (hCtA_sub_U (Metric.self_subset_cthickening A (hBall_A hw))).1
        exact sub24Neck_meridian_cap_glue_segment hΨ_cd hε0 hux₀ hBall_ret
          (hRet2_inj.mono (by rintro _ ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩; exact ⟨(w, v), ⟨hw, Metric.closedBall_subset_closedBall (by linarith) hv⟩, rfl⟩))
          (by rintro _ ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩; exact hrw0_sub (hRet2_in_th w (hBall_ret hw) v ((mem_closedBall_zero_iff.mp hv).trans (by linarith))))
          (by rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩, rfl⟩
              exact (hClean2_ok w (Or.inl (Or.inl (Metric.self_subset_cthickening A (hBall_A hw)))) v
                ((mem_closedBall_zero_iff.mp hv).trans (by linarith))).2.1)
          (by rintro _ ⟨_, ⟨⟨w, v⟩, ⟨hw, hv⟩, rfl⟩, rfl⟩
              exact (hClean2_ok w (Or.inl (Or.inl (Metric.self_subset_cthickening A (hBall_A hw)))) v
                ((mem_closedBall_zero_iff.mp hv).trans (by linarith))).1)
          D_base hDb_bdy hDb_av hDb_sh)
  refine ⟨f₁, hf₁_cont, fun q hq => (hf₁_bdry q hq).trans (hfsm_bdry q hq), ?_, fun q hq => hf₁_shell ⟨q, hq, rfl⟩⟩
  refine hf₁_disj.mono_right ?_
  rintro y (hK | ⟨x, rfl⟩)
  · exact Or.inl hK
  · by_cases hxR : x.1 ∈ A_ret
    · exact Or.inr ⟨euc2ProdToEuc4 (x.1, 0), ⟨(x.1, 0), ⟨hxR, mem_closedBall_self zero_le_one⟩, rfl⟩,
        by rw [hΨ_eval x.1 0, smul_zero, discCoreMap4D_eq_core]⟩
    · have hbad : x.1 ∈ ⋃ p ∈ S_inc,
          (if dp.k₁ p = l then Metric.ball (dp.x₁ p).1 (R_cur p / 2) else ∅) ∪
          (if dp.l₁ p = l then Metric.ball (dp.y₁ p).1 (R_cur p / 2) else ∅) := by
        by_contra hnot; exact hxR ⟨x.2, hnot⟩
      rcases Set.mem_iUnion₂.mp hbad with ⟨p, _, h1 | h2⟩
      · split_ifs at h1 with hk
        · exact Or.inl (hKcur_has_dp p ((dp.hBox_preimage p l x (hRcur0 p) ((hRcur_le p).trans (by linarith [dp.hrp_pos p]))).mpr
            (Or.inl ⟨hk.symm, by have : ‖x.1 - (dp.x₁ p).1‖ < R_cur p / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using h1; linarith [hRcur0 p]⟩)))
        · exact h1.elim
      · split_ifs at h2 with hl
        · exact Or.inl (hKcur_has_dp p ((dp.hBox_preimage p l x (hRcur0 p) ((hRcur_le p).trans (by linarith [dp.hrp_pos p]))).mpr
            (Or.inr ⟨hl.symm, by have : ‖x.1 - (dp.y₁ p).1‖ < R_cur p / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using h2; linarith [hRcur0 p]⟩)))
        · exact h2.elim

end CorePushMain

#print axioms sub24Neck_clear_whitney_core_one

end Poincare4DModern.Core
