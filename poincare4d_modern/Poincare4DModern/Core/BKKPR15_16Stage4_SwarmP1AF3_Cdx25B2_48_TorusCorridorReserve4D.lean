import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_ActualDescentReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B2A1_TorusChartAndStaircase4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_45_FarTorusBodyClear4D

/-! Compact horizontal and far-torus corridor reserves for ChildB on a
Stage-1 parallel torus. Both reserves avoid every generic cap core and
attaching seam (so they can be reserved alongside ChildA before building
the wide body), clear all fixed carrier obstacles and retained bases,
stay inside a prescribed control-diameter room, and stay strictly below
every wide Case-A outer shell on the same torus. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Compact 4D coordinate band in `s31cMerTubeChart4D false` coordinates. -/
def cdx25B2_torusBox4D (α_lo α_hi ψ_lim r_lo r_hi : ℝ) : Set Euc4 :=
  s31cMerTubeChart4D false ''
    {q : Euc4 | α_lo ≤ q 0 ∧ q 0 ≤ α_hi ∧ |q 1| ≤ ψ_lim ∧
      r_lo ≤ ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ ≤ r_hi}

theorem cdx25B2_torusBox4D_compact (α_lo α_hi ψ_lim r_lo r_hi : ℝ) :
    IsCompact (cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi) := by
  let K : Set ((ℝ × ℝ) × Euc 2) :=
    (Icc α_lo α_hi ×ˢ Icc (-ψ_lim) ψ_lim) ×ˢ
      (Metric.closedBall (0 : Euc 2) r_hi ∩ {v : Euc 2 | r_lo ≤ ‖v‖})
  have hv : IsCompact (Metric.closedBall (0 : Euc 2) r_hi ∩ {v : Euc 2 | r_lo ≤ ‖v‖}) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm)) inter_subset_left
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod hv
  let mk : ((ℝ × ℝ) × Euc 2) → Euc4 := fun p =>
    euc2ProdToEuc4 (WithLp.toLp 2 ![p.1.1, p.1.2], p.2)
  have hmk : Continuous mk := by
    have h2 : Continuous (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : Euc 2)) := by
      have hEq : (fun p : ℝ × ℝ => (WithLp.toLp 2 ![p.1, p.2] : Euc 2)) =
          fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm
            (fun i : Fin 2 => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2) := by
        funext p; ext i; fin_cases i <;> rfl
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd
    exact euc2ProdToEuc4CLM.continuous.comp ((h2.comp continuous_fst).prodMk continuous_snd)
  have hEq : {q : Euc4 | α_lo ≤ q 0 ∧ q 0 ≤ α_hi ∧ |q 1| ≤ ψ_lim ∧
      r_lo ≤ ‖euc4SndCLM q‖ ∧ ‖euc4SndCLM q‖ ≤ r_hi} = mk '' K := by
    ext q; constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨((q 0, q 1), euc4SndCLM q), ⟨⟨⟨h1, h2⟩, abs_le.mp h3⟩,
        mem_closedBall_zero_iff.mpr h5, h4⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨⟨⟨α, ψ⟩, v⟩, ⟨⟨hα, hψ⟩, hv1, hv2⟩, rfl⟩
      have h0 : mk ((α, ψ), v) 0 = α := rfl
      have h1 : mk ((α, ψ), v) 1 = ψ := rfl
      have h2 : euc4SndCLM (mk ((α, ψ), v)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = v
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨by rw [h0]; exact hα.1, by rw [h0]; exact hα.2, by rw [h1]; exact abs_le.mpr hψ,
        by rw [h2]; exact hv2, by rw [h2]; exact mem_closedBall_zero_iff.mp hv1⟩
  unfold cdx25B2_torusBox4D
  rw [hEq]
  exact (hK.image hmk).image (s31cMerTubeChart4D_contDiff false).continuous

theorem cdx25B2_torusBox4D_mem_iff {α_lo α_hi ψ_lim r_lo r_hi : ℝ} {z : Euc4} :
    z ∈ cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi ↔
      ∃ (α ψ : ℝ) (v : Euc 2),
        α_lo ≤ α ∧ α ≤ α_hi ∧ |ψ| ≤ ψ_lim ∧ r_lo ≤ ‖v‖ ∧ ‖v‖ ≤ r_hi ∧
        z = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v := by
  constructor
  · rintro ⟨q, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
    refine ⟨q 0, q 1, euc4SndCLM q, h1, h2, h3, h4, h5, ?_⟩
    have hq : q = euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, q 1], euc4SndCLM q) := by
      ext i; fin_cases i <;> rfl
    conv_lhs => rw [hq]
    rw [s31cMerTubeChart4D_apply]; rfl
  · rintro ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩
    refine ⟨euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v), ?_, ?_⟩
    · have h0 : euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v) 0 = α := rfl
      have h1' : euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v) 1 = ψ := rfl
      have h2' : euc4SndCLM (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) = v := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = v
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨by rwa [h0], by rwa [h0], by rwa [h1'], by rwa [h2'], by rwa [h2']⟩
    · rw [s31cMerTubeChart4D_apply]; rfl

theorem cdx25B2_angle_exposed_le_two {α : ℝ} (h0 : 0 ≤ α) (h2 : α ≤ 2) :
    (7 / 16 : ℝ) ^ 2 ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 := by
  have hnorm : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
    rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    linarith [Real.cos_sq_add_sin_sq α, show (-Real.cos α - 1) ^ 2 + (-Real.sin α) ^ 2 =
      (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 + 2 * Real.cos α by ring]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hcos : -(1 / 2 : ℝ) ≤ Real.cos α := by
    have h1 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← h1]
    exact Real.strictAntiOn_cos.antitoneOn ⟨h0, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  linarith [hnorm, hcos]

theorem cdx25B2_sin_ge_on_le_two {θ α : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hlo : θ ≤ α) (hhi : α ≤ 2) : Real.sin θ ≤ Real.sin α := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  by_cases h : α ≤ Real.pi / 2
  · exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, h⟩ hlo
  · have hgt : Real.pi / 2 < α := not_le.mp h
    rw [← Real.sin_pi_sub α]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

theorem cdx25B2_sin_quarter_gt_eighth : (1 / 8 : ℝ) < Real.sin (1 / 4) := by
  have h : (1 / 4 : ℝ) - (1 / 4 : ℝ) ^ 3 / 6 < Real.sin (1 / 4) :=
    Real.sin_gt_sub_cube (by norm_num)
  linarith

section ActualCorridors

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep η_tor : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}

/-- Horizontal corridor reserve on torus `t` connecting `τ_m / 2 ≤ α ≤ 1 / 2` at `1 + μ/8 ≤ ‖v‖ ≤ 1 + μ/4`. -/
def cdx25B2_horizReserve (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (τ_m μ : ℝ) : Set M :=
  (S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4)

/-- Far-torus drop reserve on torus `t` covering `1/4 ≤ α ≤ 2` all the way down to `1 ≤ ‖v‖ ≤ 1 + μ/4`. -/
def cdx25B2_farReserve (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (μ : ℝ) : Set M :=
  (S1.t t.1).torusMap t.2.1 '' cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4)

private lemma cdx25B2_farFoot_no_A (θ : ℝ) (q : attachingRegion) :
    torusBasisAMap q ∉ cdxUltra25_lowDescentFoot θ := by
  intro h
  have hφ : 0 ≤ (torusThickInvPhi (torusBasisAMap q)) 0 := h.2.2
  have hInv := torusThickInv_leftInverse (θ := q.1.1.1)
    (φ := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0)
    (v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0)
    (mem_sphere_zero_iff_norm.mp q.2)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0])
  unfold torusBasisAMap at hφ
  rw [hInv.2.1, rotAngle2D_torusAntiE0] at hφ
  have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (q.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hq0).1, Real.pi_gt_three],
      by linarith [(abs_le.mp hq0).2, Real.pi_gt_three]⟩
  simp at hφ; linarith

private lemma cdx25B2_farFoot_no_B {θ : ℝ} (hθ : 1 / 8 < Real.sin θ) (q : attachingRegion) :
    torusBasisBMap q ∉ cdxUltra25_lowDescentFoot θ := by
  intro h
  have hθ1 : (torusThickInvTheta (torusBasisBMap q)) 1 ≤ -Real.sin θ := h.2.1
  have hInv := torusThickInv_leftInverse
    (θ := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0)
    (φ := q.1.1.1)
    (v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp q.2)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
  unfold torusBasisBMap at hθ1
  rw [hInv.1, rotAngle2D_torusAntiE0] at hθ1
  have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (q.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hn : |Real.sin ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0)| ≤ 1 / 8 :=
    Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith)
  simp at hθ1; linarith [(abs_le.mp hn).2]

theorem cdx25B2_farFoot_clear_genericCoreSeamUnion
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) {θ : ℝ} (hθ : 1 / 8 < Real.sin θ) :
    Disjoint ((S1.t k).torusMap j '' cdxUltra25_lowDescentFoot θ)
      (cdxUltra25_genericCoreSeamUnion G) := by
  refine disjoint_iUnion_right.mpr fun x => Disjoint.union_right ?_ ?_
  · exact (cdxUltra25_lowDescentFoot_clear_generic_cores G k j (by linarith)).mono_right
      (subset_iUnion (fun z => Set.range (G.C z).disc.core) x)
  · rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨q, hq⟩
    have hStage : (S1.t k).torusMap j z ∈ (S1.T k).stage.toThickened.thickening :=
      S1.stage1_thickening_eq k ▸ Or.inr (mem_iUnion.mpr ⟨j, z, hz.1, rfl⟩)
    by_cases hk : x.1 = k
    · obtain ⟨k', ⟨i, hi⟩⟩ := x
      dsimp only at hk; subst k'
      rcases i with i | i
      · let j' := i.cast (sep.hG_eq k)
        have hMem := s2bCollarOutPt_mem_model false q
        by_cases hj : j' = j
        · subst j
          have heq := (S1.t k).htor_inj j' hMem hz.1 hq
          change torusBasisAMap q = z at heq
          exact cdx25B2_farFoot_no_A θ q (heq ▸ hz)
        · exact Set.disjoint_left.mp ((S1.t k).htor_pw hj) ⟨_, hMem, hq⟩ ⟨_, hz.1, rfl⟩
      · let j' := i.cast (sep.hG_eq k)
        have hMem := s2bCollarOutPt_mem_model true q
        by_cases hj : j' = j
        · subst j
          have heq := (S1.t k).htor_inj j' hMem hz.1 hq
          change torusBasisBMap q = z at heq
          exact cdx25B2_farFoot_no_B hθ q (heq ▸ hz)
        · exact Set.disjoint_left.mp ((S1.t k).htor_pw hj) ⟨_, hMem, hq⟩ ⟨_, hz.1, rfl⟩
    · have hpTor := cdxUltra25_parallel_seam_subset_own_torus x ⟨q, hq⟩
      have htx : (S1.t k).torusMap j z ∈ (S1.T x.1).stage.toThickened.thickening :=
        S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1, hpTor⟩)
      exact Set.disjoint_left.mp (S1.stage1_pw hk) htx hStage

/-- Pre-`W0` normal-radius margin on torus `t` making BOTH `cdx25B2_horizReserve` and
`cdx25B2_farReserve` compact, inside `V.U_tor t ∩ Room_t`, disjoint from
`cdxUltra25_genericCoreSeamUnion G`, `cdxUltra25_fixedShellObs sep t.1 t.2.1`,
every retained base, and every exact dual core, AND keeping any descent reserve inside `Room_t`. -/
theorem cdx25B2_exists_torus_corridor_margins
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {Room_t : Set M} (hRoom_open : IsOpen Room_t)
    (hRoom_sub : (S1.T t.1).stage.toThickened.thickening ⊆ Room_t)
    {τ_m : ℝ} (hτm0 : 0 < τ_m) (hτm_le : τ_m ≤ 1 / 64) :
    ∃ lim : ℝ, 0 < lim ∧
      (∀ {μ : ℝ}, 0 < μ → μ < 2 * lim →
        let H := cdx25B2_horizReserve S1 t τ_m μ
        let F := cdx25B2_farReserve S1 t μ
        cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ⊆ V.V_inj t ∧
        cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) ⊆ V.V_inj t ∧
        IsCompact H ∧ IsCompact F ∧
        H ⊆ V.U_tor t ∧ F ⊆ V.U_tor t ∧
        H ⊆ Room_t ∧ F ⊆ Room_t ∧
        Disjoint H (cdxUltra25_genericCoreSeamUnion G) ∧
        Disjoint F (cdxUltra25_genericCoreSeamUnion G) ∧
        Disjoint H (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
        Disjoint F (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
        Disjoint H (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
        (∀ l, Disjoint F (S1.B.swarmRetainedBase S1.ρ l)) ∧
        (∀ m, Disjoint H (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
        (∀ m, Disjoint F (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))) ∧
      (∀ {τ φ δ a b lo hi e : ℝ},
        |τ| + δ ≤ 1 / 16 → 1 < a → b ≤ 1 + 2 * e → 0 ≤ e → e < lim →
        (S1.t t.1).torusMap t.2.1 ''
          (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) lo hi ''
            cdxUltra25_radialDescentBand τ φ δ a b) ⊆ Room_t) := by
  obtain ⟨a_fix, hafix, hFix⟩ := cdxUltra25_exists_exterior_fixed_clear hFull hCr hClear sep t.1 t.2.1 t.2.2
  obtain ⟨a_vinj, havinj, hVinj⟩ := v0_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open
    (V.hVinj_open t) (V.hMod_Vinj t)
  -- Open preimage of `Room_t`:
  let U_rm := (S1.t t.1).torusOpenDom t.2.1 ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' Room_t
  have hUrm_open : IsOpen U_rm :=
    ((S1.t t.1).htor_cd t.2.1).continuousOn.isOpen_inter_preimage ((S1.t t.1).htor_open t.2.1) hRoom_open
  have hMod_rm : modelPuncturedTorus4D ⊆ U_rm := fun z hz =>
    ⟨(S1.t t.1).htor_dom t.2.1 hz,
      hRoom_sub (S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, z, hz, rfl⟩))⟩
  obtain ⟨a_rm, harm, hRm⟩ := v0_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open hUrm_open hMod_rm
  -- Open preimage clearing generic cores on `cdxUltra25_lowDescentFoot (τ_m / 2)`:
  let Z_core : Set M := ⋃ x, Set.range (G.C x).disc.core
  have hZcore_cl : IsClosed Z_core :=
    (G.lf.subset fun x => (G.C x).disc.range_core_subset).isClosed_iUnion
      fun x => (isCompact_range (G.C x).disc.core.continuous).isClosed
  let U_core := (S1.t t.1).torusOpenDom t.2.1 ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' Z_coreᶜ
  have hUcore_open : IsOpen U_core :=
    ((S1.t t.1).htor_cd t.2.1).continuousOn.isOpen_inter_preimage ((S1.t t.1).htor_open t.2.1) hZcore_cl.isOpen_compl
  have hsin_τ : 0 < Real.sin (τ_m / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hτm0) (by linarith [Real.two_le_pi])
  have hFoot_core : cdxUltra25_lowDescentFoot (τ_m / 2) ⊆ U_core := fun z hz =>
    ⟨(S1.t t.1).htor_dom t.2.1 hz.1, fun h => Set.disjoint_left.mp
      (cdxUltra25_lowDescentFoot_clear_generic_cores G t.1 t.2.1 hsin_τ) ⟨z, hz, rfl⟩ h⟩
  obtain ⟨a_core, hacore, hCore⟩ :=
    (cdxUltra25_lowDescentFoot_compact (τ_m / 2)).exists_thickening_subset_open hUcore_open hFoot_core
  -- Open preimage clearing full `cdxUltra25_genericCoreSeamUnion G` on `cdxUltra25_lowDescentFoot (1 / 4)`:
  let U_far := (S1.t t.1).torusOpenDom t.2.1 ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' (cdxUltra25_genericCoreSeamUnion G)ᶜ
  have hUfar_open : IsOpen U_far :=
    ((S1.t t.1).htor_cd t.2.1).continuousOn.isOpen_inter_preimage
      ((S1.t t.1).htor_open t.2.1) (cdxUltra25_genericCoreSeamUnion_closed G).isOpen_compl
  have hFoot_far : cdxUltra25_lowDescentFoot (1 / 4) ⊆ U_far := fun z hz =>
    ⟨(S1.t t.1).htor_dom t.2.1 hz.1, fun h => Set.disjoint_left.mp
      (cdx25B2_farFoot_clear_genericCoreSeamUnion G t.1 t.2.1 cdx25B2_sin_quarter_gt_eighth) ⟨z, hz, rfl⟩ h⟩
  obtain ⟨a_far, hafar, hFar⟩ :=
    (cdxUltra25_lowDescentFoot_compact (1 / 4)).exists_thickening_subset_open hUfar_open hFoot_far
  let lim := min (min a_fix a_vinj) (min (min a_rm a_core) (min a_far (1 / 64)))
  have hlim0 : 0 < lim :=
    lt_min (lt_min hafix havinj) (lt_min (lt_min harm hacore) (lt_min hafar (by norm_num)))
  have hlim_fix : lim ≤ a_fix := (min_le_left _ _).trans (min_le_left _ _)
  have hlim_vinj : lim ≤ a_vinj := (min_le_left _ _).trans (min_le_right _ _)
  have hlim_rm : lim ≤ a_rm := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hlim_core : lim ≤ a_core := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hlim_far : lim ≤ a_far := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlim_64 : lim ≤ 1 / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨lim, hlim0, ?_, ?_⟩
  · intro μ hμ0 hμ_lt H F
    let e := μ / 8
    have he0 : 0 ≤ e := by dsimp [e]; positivity
    have he_lt : e < lim := by dsimp [e]; linarith
    have h2e : 1 + μ / 4 = 1 + 2 * e := by dsimp [e]; ring
    have hBoxPt : ∀ {α_lo α ψ : ℝ} {v : Euc 2},
        0 < α_lo → α_lo ≤ 1 / 2 → α_lo ≤ α → α ≤ 2 → |ψ| ≤ 1 / 8 → ‖v‖ ≤ 1 + μ / 4 →
        let z := torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v
        z ∈ V.V_inj t ∧ (S1.t t.1).torusMap t.2.1 z ∈ Room_t ∧
        (S1.t t.1).torusMap t.2.1 z ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1 ∧
        ∃ v₀ : Euc 2, ‖v₀‖ ≤ 1 ∧
          torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v₀ ∈
            cdxUltra25_lowDescentFoot α_lo ∧
          dist z (torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v₀) ≤ e := by
      intro α_lo α ψ v hαlo0 hαlo_half hαlo hαhi hψ hv z
      let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      have hQ : (7 / 16 : ℝ) ^ 2 ≤ ‖Θ.1 - torusBaseE0‖ ^ 2 + ‖Φ.1 - torusBaseE0‖ ^ 2 := by
        have h1 := cdx25B2_angle_exposed_le_two (by linarith) hαhi
        change _ ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 + _
        linarith [sq_nonneg ‖Φ.1 - torusBaseE0‖]
      obtain ⟨v₀, hv₀, hDist⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ) (φ := Φ) he0 (h2e ▸ hv)
      have hExp := cdxUltra25_thickMap_mem_exposedTorus Θ Φ ⟨v₀, mem_closedBall_zero_iff.mpr hv₀⟩ hQ
      have hSin := cdx25B2_sin_ge_on_le_two hαlo0 hαlo_half hαlo hαhi
      have hCos : 0 ≤ Real.cos ψ := (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [(abs_le.mp hψ).1, Real.two_le_pi],
         by linarith [(abs_le.mp hψ).2, Real.two_le_pi]⟩).le
      have hFoot : torusThickMap Θ.1 Φ.1 v₀ ∈ cdxUltra25_lowDescentFoot α_lo := by
        refine ⟨hExp.1, ?_⟩
        have hI := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 Θ) (norm_eq_one_of_boundaryS1 Φ) hv₀
        change (torusThickInvTheta _) 1 ≤ _ ∧ 0 ≤ (torusThickInvPhi _) 0
        rw [hI.1, hI.2.1]
        exact ⟨by simpa [Θ, rotAngle2D_torusAntiE0] using neg_le_neg hSin,
          by simpa [Φ, rotAngle2D_torusBaseE0] using hCos⟩
      refine ⟨hVinj (Metric.mem_thickening_iff.mpr ⟨_, hExp.1, hDist.trans_lt (he_lt.trans_le hlim_vinj)⟩),
        (hRm (Metric.mem_thickening_iff.mpr ⟨_, hExp.1, hDist.trans_lt (he_lt.trans_le hlim_rm)⟩)).2,
        (hFix Θ Φ v e he0 (he_lt.trans_le hlim_fix) hQ (h2e ▸ hv)).2,
        v₀, hv₀, hFoot, hDist⟩
    have hH_V : cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ⊆ V.V_inj t := by
      intro z hz
      obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      exact (hBoxPt (half_pos hτm0) (by linarith) h1 (by linarith) h3 h5).1
    have hF_V : cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) ⊆ V.V_inj t := by
      intro z hz
      obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      exact (hBoxPt (by norm_num) (by norm_num) h1 h2 h3 h5).1
    have hH_cpt : IsCompact H := (cdx25B2_torusBox4D_compact _ _ _ _ _).image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (hH_V.trans (V.hVinj_dom t)))
    have hF_cpt : IsCompact F := (cdx25B2_torusBox4D_compact _ _ _ _ _).image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (hF_V.trans (V.hVinj_dom t)))
    have hH_rm : H ⊆ Room_t := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      exact (hBoxPt (half_pos hτm0) (by linarith) h1 (by linarith) h3 h5).2.1
    have hF_rm : F ⊆ Room_t := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      exact (hBoxPt (by norm_num) (by norm_num) h1 h2 h3 h5).2.1
    have hH_fix : Disjoint H (cdxUltra25_fixedShellObs sep t.1 t.2.1) := by
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
      obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      exact (hBoxPt (half_pos hτm0) (by linarith) h1 (by linarith) h3 h5).2.2.1
    have hF_fix : Disjoint F (cdxUltra25_fixedShellObs sep t.1 t.2.1) := by
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
      obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      exact (hBoxPt (by norm_num) (by norm_num) h1 h2 h3 h5).2.2.1
    have hH_stage : Disjoint H (⋃ l, (S1.T l).stage.toThickened.thickening) := by
      refine disjoint_iUnion_right.mpr fun l => ?_
      by_cases hl : l = t.1
      · subst l; rw [S1.stage1_thickening_eq t.1]
        refine Disjoint.union_right (hH_fix.mono_right fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr hx))))
          (disjoint_iUnion_right.mpr fun i => ?_)
        by_cases hi : i = t.2.1
        · subst i; rw [Set.disjoint_left]
          rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
          have hzw := V.hVinj_inj t (V.hMod_Vinj t hw) (hH_V hz) hEq
          rw [hzw] at hw
          obtain ⟨α, ψ, v, _, _, _, hv_lo, hv_hi, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
          rcases hw with ⟨⟨⟨θ₀, φ₀⟩, w₀⟩, _, hEq'⟩
          have hv2 (i' : Fin 2) : |v i'| < 2 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i').trans_lt (by linarith)
          have hI1 := (torusThickInv_leftInverse_open
            (θ := rotAngle2D α torusAntiE0) (φ := rotAngle2D ψ torusBaseE0)
            (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv2 0) (hv2 1)).2.2.1
          have hI2 := (torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₀)
            (norm_eq_one_of_boundaryS1 φ₀) (mem_closedBall_zero_iff.mp w₀.2)).2.2
          change torusThickMap θ₀.1 φ₀.1 w₀.1 = torusThickMap _ _ v at hEq'
          rw [hEq', hI1] at hI2
          have hw1 : ‖w₀.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w₀.2
          rw [← hI2] at hw1; linarith
        · exact hH_fix.mono_right fun _ hx =>
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)))))
      · exact hH_fix.mono_right fun _ hx =>
          Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, hx⟩)))))))
    have hH_gcs : Disjoint H (cdxUltra25_genericCoreSeamUnion G) := by
      rw [Set.disjoint_left]; rintro y hy hbad
      obtain ⟨x, hx | hx⟩ := mem_iUnion.mp hbad
      · rcases hy with ⟨z, hz, rfl⟩
        obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
        obtain ⟨_, _, _, v₀, _, hFoot, hDist⟩ :=
          hBoxPt (half_pos hτm0) (by linarith) h1 (by linarith) h3 h5
        exact (hCore (Metric.mem_thickening_iff.mpr
          ⟨_, hFoot, hDist.trans_lt (he_lt.trans_le hlim_core)⟩)).2 (mem_iUnion.mpr ⟨x, hx⟩)
      · have hpTor := cdxUltra25_parallel_seam_subset_own_torus x hx
        have hST : y ∈ (S1.T x.1).stage.toThickened.thickening :=
          S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1, hpTor⟩)
        exact Set.disjoint_left.mp hH_stage hy (mem_iUnion.mpr ⟨x.1, hST⟩)
    have hF_gcs : Disjoint F (cdxUltra25_genericCoreSeamUnion G) := by
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hbad
      obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      obtain ⟨_, _, _, v₀, _, hFoot, hDist⟩ := hBoxPt (by norm_num) (by norm_num) h1 h2 h3 h5
      exact (hFar (Metric.mem_thickening_iff.mpr
        ⟨_, hFoot, hDist.trans_lt (he_lt.trans_le hlim_far)⟩)).2 hbad
    have hF_ret (l : Qv.Q.S.κ) : Disjoint F (S1.B.swarmRetainedBase S1.ρ l) := by
      by_cases hl : l = t.1
      · subst l; exact hF_fix.mono_right fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr hx)))
      · exact hF_fix.mono_right fun _ hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, S1.stage1_thickening_eq l ▸ Or.inl hx⟩)))))))
    have hExactSub (m : Qv.Q.S.κ) :
        SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) ⊆ cdxUltra25_fixedShellObs sep t.1 t.2.1 :=
      fun _ hx => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hx⟩))
    exact ⟨hH_V, hF_V, hH_cpt, hF_cpt,
      (image_mono hH_V).trans (V.hVinj_Utor t), (image_mono hF_V).trans (V.hVinj_Utor t),
      hH_rm, hF_rm, hH_gcs, hF_gcs, hH_fix, hF_fix, hH_stage, hF_ret,
      fun m => hH_fix.mono_right (hExactSub m), fun m => hF_fix.mono_right (hExactSub m)⟩
  · intro τ φ δ a b lo hi e hτ ha hb he0 hel
    rintro _ ⟨z, hz, rfl⟩
    have hb54 : b < 5 / 4 := by linarith [hel.trans_le hlim_64]
    obtain ⟨Θ, Φ, v, _, hvb, hQ, rfl⟩ := cdxUltra25_taperedDescentBand_exposed_repr hτ ha hb54 hz
    obtain ⟨v₀, hv₀, hDist⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ) (φ := Φ) he0 (hvb.trans hb)
    exact (hRm (Metric.mem_thickening_iff.mpr ⟨_,
      (cdxUltra25_thickMap_mem_exposedTorus Θ Φ ⟨v₀, mem_closedBall_zero_iff.mpr hv₀⟩ hQ).1,
      hDist.trans_lt (hel.trans_le hlim_rm)⟩)).2

/-- Any wide Case-A outer shell on torus `t` has normal radius at least `1 + μ`,
so any box with `r_hi ≤ 1 + μ / 4` avoids every wide outer shell on torus `t`. -/
theorem cdx25B2_torusBox4D_clear_sameTorus_wideShell
    {τ φ s ε_s ε_t0 ε_t1 μ α_lo α_hi ψ_lim r_lo r_hi : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ ε_s - ε_t0)
    (hr_hi : r_hi ≤ 1 + μ / 4) (hr_hi_lt : r_hi < 2) :
    Disjoint (cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi)
      (cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn '' swarmFullThickTorus4D) := by
  have hlo : 0 ≤ 1 + μ / 4 := by linarith
  have hlt : 1 + μ / 4 < 1 + μ / 2 := by linarith
  have hth : 1 + μ / 2 ≤ 1 + ε_s - ε_t0 := by linarith
  have hEq : cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
      cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi = cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨α, ψ, v, _, _, _, _, hv_hi, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hw
      have hv2 (i : Fin 2) : |v i| < 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (hv_hi.trans_lt hr_hi_lt)
      have hI := (torusThickInv_leftInverse_open
        (θ := rotAngle2D α torusAntiE0) (φ := rotAngle2D ψ torusBaseE0)
        (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv2 0) (hv2 1)).2.2.1
      rw [cdxUltra25_radialTaperTwist_eq_id _ hlo hlt (by rw [hI]; exact hv_hi.trans hr_hi)]
      exact hw
    · intro hz
      obtain ⟨α, ψ, v, _, _, _, _, hv_hi, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      have hv2 (i : Fin 2) : |v i| < 2 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (hv_hi.trans_lt hr_hi_lt)
      have hI := (torusThickInv_leftInverse_open
        (θ := rotAngle2D α torusAntiE0) (φ := rotAngle2D ψ torusBaseE0)
        (by rw [norm_rotAngle2D, norm_torusAntiE0])
        (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv2 0) (hv2 1)).2.2.1
      exact ⟨_, hz, cdxUltra25_radialTaperTwist_eq_id _ hlo hlt (by rw [hI]; exact hv_hi.trans hr_hi)⟩
  rw [← hEq]
  refine cdxUltra25_radialTaper_transport_caseA hlo hlt hp sgn hth ?_
  rw [Set.disjoint_left]
  intro z hz hsh
  obtain ⟨α, ψ, v, _, _, _, _, hv_hi, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
  have hv2 (i : Fin 2) : |v i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt (hv_hi.trans_lt hr_hi_lt)
  have hI := (torusThickInv_leftInverse_open
    (θ := rotAngle2D α torusAntiE0) (φ := rotAngle2D ψ torusBaseE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv2 0) (hv2 1)).2.2.1
  have hl := cdxUltra25_oldShell_radial_lower hp sgn _ hsh
  rw [hI] at hl
  linarith

end ActualCorridors

#print axioms cdx25B2_torusBox4D_compact
#print axioms cdx25B2_farFoot_clear_genericCoreSeamUnion
#print axioms cdx25B2_exists_torus_corridor_margins
#print axioms cdx25B2_torusBox4D_clear_sameTorus_wideShell

end Poincare4DModern.Core
