import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03B4_OneLabelBufs4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 03B5: Unconditional Pre-Stage-1 Envelope Builder
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03B5_BuildEnvelope4D`)

Combines the modular per-label thinning & buffer lemmas (`03B4_OneLabelBufs4D`) into
`sub24Neck_exists_envelope : Nonempty (Sub24NeckEnvelope Qv Z_base)` without any multi-binder
`choose` blowup.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section BuildEnvelope

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private structure Sub24NeckOneLabelTube
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    (δ_box θ_box a_band : Qv.Q.S.κ → ℝ) (K_cb : Qv.Q.S.κ → Set M) (l : Qv.Q.S.κ) : Type where
  r_W : ℝ
  ρ_trap : ℝ
  hrW0 : 0 < r_W
  hrW1 : r_W ≤ 1
  hρtrap0 : 0 < ρ_trap
  hρtrap_le : ρ_trap ≤ r_W
  hTube_inj : Set.InjOn (sub24NeckTubeMap Qv l r_W (a_band l))
    (euc2ProdToEuc4 '' (sub24NeckAOut Qv dp δ_box l ×ˢ ClosedD2))
  hTout_thick : ∀ y ∈ sub24NeckTout Qv l r_W (a_band l) (sub24NeckAOut Qv dp δ_box l),
    ∀ k, k ≠ l → ∀ z ∈ K_cb k, ∃ y₀ ∈ K_cb l, dist y y₀ < dist y₀ z / 3
  hTout_disjZ : Disjoint (sub24NeckTout Qv l r_W (a_band l) (sub24NeckAOut Qv dp δ_box l)) Z_base
  hTout_disjForW : ∀ k, k ≠ l → Disjoint
    (sub24NeckTout Qv l r_W (a_band l) (sub24NeckAOut Qv dp δ_box l)) (Set.range (Qv.Q.S.whitney k).core)
  hTout_disjForPbig : ∀ k, k ≠ l → Disjoint
    (sub24NeckTout Qv l r_W (a_band l) (sub24NeckAOut Qv dp δ_box l))
    (sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k))
  hTout_disjForNS : ∀ k, k ≠ l → Disjoint
    (sub24NeckTout Qv l r_W (a_band l) (sub24NeckAOut Qv dp δ_box l))
    (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)
  hTout_disjForDp : ∀ p, dp.k₁ p ≠ l → dp.l₁ p ≠ l → Disjoint
    (sub24NeckTout Qv l r_W (a_band l) (sub24NeckAOut Qv dp δ_box l)) (dp.dpBox p (3 * dp.r_p p))
  hTout_disjBaseObs : ∀ u ∈ sub24NeckAOut Qv dp δ_box l, ‖u‖ < 1 → ∀ v ∈ ClosedD2,
    sub24NeckTubeMap Qv l r_W (a_band l) (euc2ProdToEuc4 (u, v)) ∉
      s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv)
  hPolar_buf_in : ∀ u ∈ sub24NeckAOut Qv dp δ_box l,
    u ∈ (D_ext l).φ '' Metric.closedBall (0 : Euc 2) (Real.sqrt (cliffR0 ^ 2 + (5 / 4 : ℝ) * δ_box l) / r_ext l) →
    ∀ v ∈ ClosedD2, sub24NeckTubeMap Qv l r_W (a_band l) (euc2ProdToEuc4 (u, v)) ∈
      sub24NeckPolarBoxOpenAt Qv l (cliffR0 ^ 2 + (3 / 2 : ℝ) * δ_box l) ((3 / 2 : ℝ) * θ_box l)
  hPolar_buf_out : ∀ u ∈ sub24NeckAOut Qv dp δ_box l,
    u ∉ (D_ext l).φ '' Metric.ball (0 : Euc 2) (Real.sqrt (cliffR0 ^ 2 + (5 / 4 : ℝ) * δ_box l) / r_ext l) →
    ∀ v ∈ ClosedD2, sub24NeckTubeMap Qv l r_W (a_band l) (euc2ProdToEuc4 (u, v)) ∉
      sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + δ_box l) (θ_box l) ∪
      (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell
  hDp_buf_in : ∀ p (R : ℝ), (R = 2 * dp.r_p p ∨ R = (3 / 2 : ℝ) * dp.r_p p) →
    ∀ u ∈ sub24NeckAOut Qv dp δ_box l,
      ((dp.k₁ p = l ∧ ‖u - (dp.x₁ p).1‖ ≤ R - dp.r_p p / 4) ∨
       (dp.l₁ p = l ∧ ‖u - (dp.y₁ p).1‖ ≤ R - dp.r_p p / 4)) →
      ∀ v ∈ ClosedD2, sub24NeckTubeMap Qv l r_W (a_band l) (euc2ProdToEuc4 (u, v)) ∈
        sub24NeckProdBoxOpen (dp.Ψ p) R
  hDp_buf_out : ∀ p (R : ℝ), (R = 2 * dp.r_p p ∨ R = (3 / 2 : ℝ) * dp.r_p p) →
    ∀ u ∈ sub24NeckAOut Qv dp δ_box l,
      (dp.k₁ p = l → R - dp.r_p p / 4 ≤ ‖u - (dp.x₁ p).1‖) →
      (dp.l₁ p = l → R - dp.r_p p / 4 ≤ ‖u - (dp.y₁ p).1‖) →
      ∀ v ∈ ClosedD2, sub24NeckTubeMap Qv l r_W (a_band l) (euc2ProdToEuc4 (u, v)) ∉
        dp.dpBox p (R - dp.r_p p / 2)
  hTrap_inner : ∀ u : ClosedD2, u.1 ∉ sub24NeckAOut Qv dp δ_box l → ∀ v ∈ ClosedD2,
    (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u.1, ρ_trap • v)) ∈
      (⋃ p, sub24NeckProdBoxOpen (dp.Ψ p) (dp.r_p p)) ∪
      sub24NeckPolarBoxOpenAt Qv l (cliffR0 ^ 2 + δ_box l) (θ_box l)

private lemma sub24Neck_build_one_label_tube
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (hrgt : ∀ k, cliffR0 < r_ext k) (hrle : ∀ k, r_ext k ≤ 9 / 64)
    (hD_sub : ∀ k, (D_ext k).disc ⊆ Metric.ball (0 : Euc 2) (7 / 16))
    (hParam : ∀ k, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D (Qv.Q.S.whitney k) ((D_ext k).φ u) =
        (Qv.Q.cornerChart k).chart.scaledEmbed (sub24NeckQuarterPt (r_ext k) u))
    (hOwn : ∀ k, ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2, cliffRhoSq z ≤ r_ext k ^ 2 →
      (Qv.Q.S.whitney k).core x = (Qv.Q.cornerChart k).chart.scaledEmbed z → x.1 ∈ (D_ext k).disc)
    (hFor : ∀ k m : Qv.Q.S.κ, m ≠ k → ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2,
      cliffRhoSq z ≤ r_ext k ^ 2 →
      (Qv.Q.S.whitney m).core x ≠ (Qv.Q.cornerChart k).chart.scaledEmbed z)
    (hZb_cl : IsClosed Z_base)
    (hZb_whit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_base)
    (hCr_sub_Zb : extra05E_crescentUnion Qv ⊆ Z_base)
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    {δ_box θ_box a_band : Qv.Q.S.κ → ℝ}
    (hδ0 : ∀ k, 0 < δ_box k) (hθ0 : ∀ k, 0 < θ_box k)
    (h2δ_le : ∀ k, cliffR0 ^ 2 + 2 * δ_box k ≤ r_ext k ^ 2)
    (h2θ_lt : ∀ k, 2 * θ_box k < Real.pi / 4)
    (hPbig_img : ∀ k, sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k) ⊆
      (Qv.Q.cornerChart k).chart.imgBall)
    (hPbig_disjForW : ∀ k m, m ≠ k → Disjoint
      (sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k))
      (Set.range (Qv.Q.S.whitney m).core))
    (ha_bounds : ∀ k, 7 / 16 < a_band k ∧ Qv.Q.bandStart k < a_band k ∧ a_band k < 1 / 2)
    (ha_dpBall : ∀ p, Metric.closedBall (dp.x₁ p).1 (3 * dp.r_p p) ⊆ Metric.ball (0 : Euc 2) (a_band (dp.k₁ p)) ∧
      Metric.closedBall (dp.y₁ p).1 (3 * dp.r_p p) ⊆ Metric.ball (0 : Euc 2) (a_band (dp.l₁ p)))
    (ha_disj : ∀ k, Disjoint ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | a_band k ≤ ‖(p.1 : Euc 2)‖})
      (Z_base ∪ (⋃ p, dp.dpBox p (3 * dp.r_p p)) ∪
        (⋃ m, sub24NeckPolarBoxAt Qv m (cliffR0 ^ 2 + 2 * δ_box m) (2 * θ_box m)) ∪
        (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
        (⋃ m, Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
          Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ∪
        sub24NeckNarrowShellUnion Qv ∪
        (⋃ m : Qv.Q.S.κ, ⋃ (_ : m ≠ k), Set.range (Qv.Q.S.whitney m).core) ∪
        (⋃ m : Qv.Q.S.κ, ⋃ (_ : m ≠ k), Set.range (Qv.Q.S.outerCollar m).collarMap)))
    {K_cb : Qv.Q.S.κ → Set M}
    (hKcb_cpt : ∀ k, IsCompact (K_cb k)) (hKcb_lf : LocallyFinite K_cb)
    (hKcb_pw : Pairwise fun k m => Disjoint (K_cb k) (K_cb m))
    (hCore_in_Kcb : ∀ l u, u ∈ sub24NeckAOut Qv dp δ_box l → discCoreMap4D (Qv.Q.S.whitney l) u ∈ K_cb l)
    (hBand_in_Kcb : ∀ l, (Qv.Q.S.whitney l).framing '' {p : StandardHandle | a_band l ≤ ‖(p.1 : Euc 2)‖} ⊆ K_cb l)
    (hCore_no_dp : ∀ l u (hu : u ∈ sub24NeckAOut Qv dp δ_box l),
      ∀ m (v : ClosedD2), (l, ⟨u, hu.1⟩) ≠ (m, v) →
        (Qv.Q.S.whitney l).core ⟨u, hu.1⟩ ≠ (Qv.Q.S.whitney m).core v)
    (l : Qv.Q.S.κ) :
    Nonempty (Sub24NeckOneLabelTube Qv dp δ_box θ_box a_band K_cb l) := by
  have hr0 : ∀ k, 0 < r_ext k := fun k => cliffR0_pos.trans (hrgt k)
  let W := Qv.Q.S.whitney l
  let A_out := sub24NeckAOut Qv dp δ_box l
  have hAout_cpt := sub24Neck_isCompact_AOut Qv dp hr0 h2δ_le hδ0 l
  have hCore_inj : Set.InjOn (discCoreMap4D W) A_out := fun u₁ hu₁ u₂ hu₂ hEq => by
    by_contra hne
    have hEq' : W.core ⟨u₁, hu₁.1⟩ = W.core ⟨u₂, hu₂.1⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
    exact hCore_no_dp l u₁ hu₁ l ⟨u₂, hu₂.1⟩
      (fun h => hne (congrArg (fun q : ClosedD2 => q.1) (congrArg Prod.snd h))) hEq'
  obtain ⟨ρ_inj, hρinj0, hρinj1, hInj⟩ := sub24Neck_exists_thin_inj Qv l hAout_cpt
    Set.sdiff_subset hCore_inj (ha_bounds l).2.1 (ha_bounds l).2.2
  obtain ⟨d_kb, ρ_obs, hdkb0, hρobs0, _, hdkb_ge, hObs_ok⟩ := sub24Neck_oneLabel_obsRadius Qv hLift hFull
    hrgt hrle hParam hOwn hFor hZb_cl hZb_whit dp hδ0 h2δ_le h2θ_lt hPbig_img hPbig_disjForW
    (fun k => (ha_bounds k).2.2) hKcb_cpt hKcb_lf hKcb_pw hCore_in_Kcb hCore_no_dp l
  obtain ⟨ρ_pol, hρpol0, hPolA_ok, hPolB_ok⟩ := sub24Neck_oneLabel_polarBufs Qv hrgt hrle hParam hOwn dp
    (a_band := a_band) hδ0 hθ0 h2δ_le h2θ_lt l
  obtain ⟨ρ_dp, hρdp0, hDp_ok⟩ := sub24Neck_oneLabel_dpBufs Qv hr0 dp (a_band := a_band) hδ0 h2δ_le l
  obtain ⟨ρ_t0, hρt0, hTrap_ok⟩ := sub24Neck_oneLabel_trapRadius Qv hrgt hrle hParam dp hδ0 hθ0 h2δ_le l
  let r_W : ℝ := min ρ_inj (min ρ_obs (min ρ_pol ρ_dp))
  have hrW0 : 0 < r_W := lt_min hρinj0 (lt_min hρobs0 (lt_min hρpol0 hρdp0))
  have hrW_inj : r_W ≤ ρ_inj := min_le_left _ _
  have hrW1 : r_W ≤ 1 := hrW_inj.trans hρinj1
  have hrW_obs : r_W ≤ ρ_obs := (min_le_right _ _).trans (min_le_left _ _)
  have hrW_pol : r_W ≤ ρ_pol := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrW_dp : r_W ≤ ρ_dp := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  let ρ_trap : ℝ := min r_W ρ_t0
  have hTube_split : ∀ u ∈ A_out, ∀ v ∈ ClosedD2,
      (a_band l ≤ ‖u‖ → sub24NeckTubeMap Qv l r_W (a_band l) (euc2ProdToEuc4 (u, v)) ∈
        W.framing '' {p : StandardHandle | a_band l ≤ ‖(p.1 : Euc 2)‖}) ∧
      (‖u‖ < a_band l → sub24NeckTubeMap Qv l r_W (a_band l) (euc2ProdToEuc4 (u, v)) =
        W.extMap (euc2ProdToEuc4 (u, r_W • v))) := fun u hu v hv => by
    constructor
    · intro hua
      have hbd := thinNormalScale_bounds (r₀ := 2 * a_band l) hrW1 (2 * ‖u‖)
      let q : StandardHandle := (⟨u, hu.1⟩, ⟨thinNormalScale r_W (2 * a_band l) (2 * ‖u‖) • v, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hrW0.le.trans hbd.1)]
        nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg v]⟩)
      refine ⟨q, hua, ?_⟩
      change W.framing q = W.extMap (preparedThinMap r_W (a_band l) (euc2ProdToEuc4 (u, v)))
      rw [preparedThinMap_product_eq_v3, ← W.extMap_eq q]; rfl
    · intro hult
      change W.extMap (preparedThinMap r_W (a_band l) (euc2ProdToEuc4 (u, v))) = _
      rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_rho (by linarith [(ha_bounds l).2.2]) (by linarith)]
  refine ⟨{
    r_W := r_W, ρ_trap := ρ_trap, hrW0 := hrW0, hrW1 := hrW1
    hρtrap0 := lt_min hrW0 hρt0, hρtrap_le := min_le_left _ _
    hTube_inj := hInj r_W hrW0 hrW_inj
    hTout_thick := ?_, hTout_disjZ := ?_, hTout_disjForW := ?_, hTout_disjForPbig := ?_
    hTout_disjForNS := ?_, hTout_disjForDp := ?_, hTout_disjBaseObs := ?_
    hPolar_buf_in := ?_, hPolar_buf_out := ?_, hDp_buf_in := ?_, hDp_buf_out := ?_
    hTrap_inner := fun u huNot v hv => hTrap_ok ρ_trap (lt_min hrW0 hρt0) (min_le_right _ _) u huNot v hv
  }⟩
  · rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ k hkl z hz
    by_cases hua : a_band l ≤ ‖u‖
    · have hyK : sub24NeckTubeMap Qv l r_W (a_band l) (euc2ProdToEuc4 (u, v)) ∈ K_cb l :=
        hBand_in_Kcb l ((hTube_split u hu v hv).1 hua)
      refine ⟨_, hyK, ?_⟩; rw [dist_self]
      exact div_pos (dist_pos.mpr fun h => Set.disjoint_left.mp (hKcb_pw (Ne.symm hkl)) hyK (h ▸ hz)) (by norm_num)
    · push Not at hua; rw [(hTube_split u hu v hv).2 hua]
      obtain ⟨y₀, hy₀K, hd⟩ := Metric.mem_thickening_iff.mp
        (hObs_ok r_W hrW0 hrW_obs u ⟨hu, mem_closedBall_zero_iff.mpr hua.le⟩ v hv).2.2.2.2.2.2.2.2.2
      exact ⟨y₀, hy₀K, by linarith [hdkb_ge k hkl y₀ hy₀K z hz]⟩
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hZ
    by_cases hua : a_band l ≤ ‖u‖
    · exact Set.disjoint_left.mp (ha_disj l) ((hTube_split u hu v hv).1 hua)
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hZ)))))))
    · push Not at hua; rw [(hTube_split u hu v hv).2 hua] at hZ
      exact (hObs_ok r_W hrW0 hrW_obs u ⟨hu, mem_closedBall_zero_iff.mpr hua.le⟩ v hv).1 hZ
  · intro k hkl; rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hW
    by_cases hua : a_band l ≤ ‖u‖
    · exact Set.disjoint_left.mp (ha_disj l) ((hTube_split u hu v hv).1 hua)
        (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, hW⟩)))
    · push Not at hua; rw [(hTube_split u hu v hv).2 hua] at hW
      exact (hObs_ok r_W hrW0 hrW_obs u ⟨hu, mem_closedBall_zero_iff.mpr hua.le⟩ v hv).2.1 k hkl hW
  · intro k hkl; rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hP
    by_cases hua : a_band l ≤ ‖u‖
    · exact Set.disjoint_left.mp (ha_disj l) ((hTube_split u hu v hv).1 hua)
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hP⟩)))))))
    · push Not at hua; rw [(hTube_split u hu v hv).2 hua] at hP
      exact (hObs_ok r_W hrW0 hrW_obs u ⟨hu, mem_closedBall_zero_iff.mpr hua.le⟩ v hv).2.2.1 k hkl hP
  · intro k hkl; rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hNS
    by_cases hua : a_band l ≤ ‖u‖
    · exact Set.disjoint_left.mp (ha_disj l) ((hTube_split u hu v hv).1 hua)
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hNS⟩))))))
    · push Not at hua; rw [(hTube_split u hu v hv).2 hua] at hNS
      exact (hObs_ok r_W hrW0 hrW_obs u ⟨hu, mem_closedBall_zero_iff.mpr hua.le⟩ v hv).2.2.2.2.2.2.2.1 k hNS
  · intro p hk hl; rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hDp
    by_cases hua : a_band l ≤ ‖u‖
    · exact Set.disjoint_left.mp (ha_disj l) ((hTube_split u hu v hv).1 hua)
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, hDp⟩))))))))
    · push Not at hua; rw [(hTube_split u hu v hv).2 hua] at hDp
      exact (hObs_ok r_W hrW0 hrW_obs u ⟨hu, mem_closedBall_zero_iff.mpr hua.le⟩ v hv).2.2.2.1 p hk hl hDp
  · intro u hu hult1 v hv hObs
    by_cases hua : a_band l ≤ ‖u‖
    · have hyB := (hTube_split u hu v hv).1 hua
      rcases hObs with (((((hK | hCol) | hBdy) | hNS) | hCr) | hNar)
      · rcases hyB with ⟨q, _, hqEq⟩; exact Set.disjoint_left.mp W.disjoint_K ⟨q, hqEq⟩ hK
      · rcases Set.mem_iUnion.mp hCol with ⟨k, q, hqH, hqEq⟩
        by_cases hkl : k = l
        · subst hkl
          have hbd := thinNormalScale_bounds (r₀ := 2 * a_band k) hrW1 (2 * ‖u‖)
          let pH : StandardHandle := (⟨u, hu.1⟩, ⟨thinNormalScale r_W (2 * a_band k) (2 * ‖u‖) • v, by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hrW0.le.trans hbd.1)]
            nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg v]⟩)
          have hEqp : W.framing pH = sub24NeckTubeMap Qv k r_W (a_band k) (euc2ProdToEuc4 (u, v)) := by
            change W.framing pH = W.extMap (preparedThinMap r_W (a_band k) (euc2ProdToEuc4 (u, v)))
            rw [preparedThinMap_product_eq_v3, ← W.extMap_eq pH]; rfl
          exact Qv.Q.band_own_clear k pH ((ha_bounds k).2.1.le.trans hua) hult1 ⟨q, hqH, hqEq.trans hEqp.symm⟩
        · exact Set.disjoint_left.mp (ha_disj l) hyB (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, q, hqEq⟩))
      · exact Set.disjoint_left.mp (ha_disj l) hyB (Or.inl (Or.inl (Or.inl (Or.inr hBdy))))
      · exact Set.disjoint_left.mp (ha_disj l) hyB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hNS)))))
      · exact Set.disjoint_left.mp (ha_disj l) hyB
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hCr_sub_Zb hCr))))))))
      · exact Set.disjoint_left.mp (ha_disj l) hyB (Or.inl (Or.inl (Or.inr hNar)))
    · push Not at hua; rw [(hTube_split u hu v hv).2 hua] at hObs
      have h := hObs_ok r_W hrW0 hrW_obs u ⟨hu, mem_closedBall_zero_iff.mpr hua.le⟩ v hv
      rcases hObs with (((((hK | hCol) | hBdy) | hNS) | hCr) | hNar)
      · exact h.2.2.2.2.1 hK
      · rcases Set.mem_iUnion.mp hCol with ⟨k, hk⟩; exact h.2.2.2.2.2.1 k hk
      · rcases Set.mem_iUnion.mp hBdy with ⟨k, hk⟩; exact h.2.2.2.2.2.2.1 k hk
      · rcases Set.mem_iUnion.mp hNS with ⟨k, hk⟩; exact h.2.2.2.2.2.2.2.1 k hk
      · exact h.1 (hCr_sub_Zb hCr)
      · exact h.2.2.2.2.2.2.2.2.1 hNar
  · intro u hu huD v hv
    have hr54_le1 : Real.sqrt (cliffR0 ^ 2 + (5 / 4 : ℝ) * δ_box l) / r_ext l ≤ 1 := (div_le_one (hr0 l)).mpr (by
      rw [← Real.sqrt_sq (hr0 l).le]; exact Real.sqrt_le_sqrt (by linarith [h2δ_le l, hδ0 l]))
    have hult : ‖u‖ < a_band l := by
      rcases huD with ⟨w, hw, rfl⟩
      linarith [mem_ball_zero_iff.mp (hD_sub l ⟨w, Metric.closedBall_subset_closedBall hr54_le1 hw, rfl⟩), (ha_bounds l).1]
    rw [(hTube_split u hu v hv).2 hult]
    exact hPolA_ok r_W hrW0 hrW_pol u hu huD v hv
  · intro u hu huOut v hv
    by_cases hua : a_band l ≤ ‖u‖
    · have hyB := (hTube_split u hu v hv).1 hua
      rintro (hPb | hNar)
      · exact Set.disjoint_left.mp (ha_disj l) hyB (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
          (Set.mem_iUnion.mpr ⟨l, by
            rcases hPb with ⟨z, hz, hzEq⟩
            exact ⟨z, ⟨hz.1, by linarith [hz.2.1, hδ0 l], by linarith [hz.2.2, hθ0 l]⟩, hzEq⟩⟩)))))))
      · exact Set.disjoint_left.mp (ha_disj l) hyB (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hNar⟩))))
    · push Not at hua; rw [(hTube_split u hu v hv).2 hua]
      exact hPolB_ok r_W hrW0 hrW_pol u ⟨hu, mem_closedBall_zero_iff.mpr hua.le⟩ huOut v hv
  · intro p R hR u hu hIn v hv
    have hR3 : R - dp.r_p p / 4 ≤ 3 * dp.r_p p := by rcases hR with rfl | rfl <;> linarith [dp.hrp_pos p]
    have hult : ‖u‖ < a_band l := by
      rcases hIn with ⟨hk, hle⟩ | ⟨hl, hle⟩
      · have h := mem_ball_zero_iff.mp ((ha_dpBall p).1 (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith))
        rwa [hk] at h
      · have h := mem_ball_zero_iff.mp ((ha_dpBall p).2 (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith))
        rwa [hl] at h
    rw [(hTube_split u hu v hv).2 hult]
    exact (hDp_ok p (hIn.imp And.left And.left) R hR r_W hrW0 hrW_dp).1 u hu hIn v hv
  · intro p R hR u hu hK hL v hv
    have h3 : R - dp.r_p p / 2 ≤ 3 * dp.r_p p := by rcases hR with rfl | rfl <;> linarith [dp.hrp_pos p]
    by_cases hua : a_band l ≤ ‖u‖
    · intro hMem
      exact Set.disjoint_left.mp (ha_disj l) ((hTube_split u hu v hv).1 hua)
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, dp.dpBox_mono p h3 hMem⟩))))))))
    · push Not at hua; rw [(hTube_split u hu v hv).2 hua]
      by_cases hpS : dp.k₁ p = l ∨ dp.l₁ p = l
      · exact (hDp_ok p hpS R hR r_W hrW0 hrW_dp).2 u ⟨hu, mem_closedBall_zero_iff.mpr hua.le⟩ hK hL v hv
      · push Not at hpS; intro hMem
        exact (hObs_ok r_W hrW0 hrW_obs u ⟨hu, mem_closedBall_zero_iff.mpr hua.le⟩ v hv).2.2.2.1 p hpS.1 hpS.2
          (dp.dpBox_mono p h3 hMem)

set_option maxHeartbeats 1600000 in
/-- **Unconditional Pre-Stage-1 Envelope Builder (`sub24Neck_exists_envelope`)**. -/
theorem sub24Neck_exists_envelope
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hExt : Sub24NeckStage3Extra η P Qv hLift)
    {Z_base : Set M} (hZb_cl : IsClosed Z_base)
    (hZb_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_base)
    (hZb_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_base)
    (hCr_sub_Zb : extra05E_crescentUnion Qv ⊆ Z_base) :
    Nonempty (Sub24NeckEnvelope Qv Z_base) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let hFull := hExt.toFull
  choose r_ext D_ext hExt_p using hExt.body_ext_disc
  have hrgt : ∀ l, cliffR0 < r_ext l := fun l => (hExt_p l).1
  have hrle : ∀ l, r_ext l ≤ 9 / 64 := fun l => (hExt_p l).2.1
  have hD_sub : ∀ l, (D_ext l).disc ⊆ Metric.ball (0 : Euc 2) (7 / 16) := fun l => (hExt_p l).2.2.1
  have hParam := fun l => (hExt_p l).2.2.2.1
  have hOwn := fun l => (hExt_p l).2.2.2.2.1
  have hFor := fun l => (hExt_p l).2.2.2.2.2
  have hr0 : ∀ l, 0 < r_ext l := fun l => cliffR0_pos.trans (hrgt l)
  obtain ⟨dp⟩ := sub24Neck_exists_dpBoxes Qv hLift hFull hr0 hrle hrgt hParam hOwn hFor hZb_cl hZb_whit
  have hPol (l : Qv.Q.S.κ) := sub24Neck_exists_polarBox_one Qv hLift hFull hrgt hrle hD_sub hParam hFor
    hZb_cl hZb_whit hCr_sub_Zb dp l
  choose δ_box θ_box hPol_p using hPol
  have hδ0 : ∀ l, 0 < δ_box l := fun l => (hPol_p l).1
  have hθ0 : ∀ l, 0 < θ_box l := fun l => (hPol_p l).2.1
  have h2δ_le : ∀ l, cliffR0 ^ 2 + 2 * δ_box l ≤ r_ext l ^ 2 := fun l => (hPol_p l).2.2.1
  have h2θ_lt : ∀ l, 2 * θ_box l < Real.pi / 4 := fun l => (hPol_p l).2.2.2.1
  have hPbig_img := fun l => (hPol_p l).2.2.2.2.1
  have hPbig_disjZ := fun l => (hPol_p l).2.2.2.2.2.1
  have hPbig_disjDp := fun l => (hPol_p l).2.2.2.2.2.2.1
  have hPbig_disjCol := fun l => (hPol_p l).2.2.2.2.2.2.2.1
  have hPbig_disjForW := fun l => (hPol_p l).2.2.2.2.2.2.2.2.1
  have hPbig_disjForNS := fun l => (hPol_p l).2.2.2.2.2.2.2.2.2.1
  have hPbig_baseObs := fun l => (hPol_p l).2.2.2.2.2.2.2.2.2.2
  have h2δ_14 : ∀ l, cliffR0 ^ 2 + 2 * δ_box l ≤ (1 / 4 : ℝ) ^ 2 := fun l =>
    (h2δ_le l).trans (by nlinarith [hrle l, hr0 l])
  obtain ⟨a_band, ha_bounds, ha_punc, ha_dpBall, ha_disj, ha_pw⟩ :=
    sub24Neck_exists_aBand_all Qv hLift hFull hZb_cl hZb_col dp δ_box θ_box hδ0 hθ0 h2δ_14 h2θ_lt
      hPbig_img hPbig_disjCol
  let A_out (l : Qv.Q.S.κ) : Set (Euc 2) := sub24NeckAOut Qv dp δ_box l
  have hAout_cpt : ∀ l, IsCompact (A_out l) := fun l => sub24Neck_isCompact_AOut Qv dp hr0 h2δ_le hδ0 l
  have hCore_no_dp : ∀ l (u : Euc 2) (hu : u ∈ A_out l),
      ∀ m (v : ClosedD2), (l, ⟨u, hu.1⟩) ≠ (m, v) →
        (Qv.Q.S.whitney l).core ⟨u, hu.1⟩ ≠ (Qv.Q.S.whitney m).core v := by
    intro l u hu m v hne hEq
    let p : Sub24NeckDpSet Qv := ⟨(Qv.Q.S.whitney l).core ⟨u, hu.1⟩,
      Set.mem_iUnion.mpr ⟨l, ⟨u, hu.1⟩, ⟨m, v, hne, hEq⟩, rfl⟩⟩
    rcases dp.hno_third p l ⟨u, hu.1⟩ rfl with h | h
    · have hk : l = dp.k₁ p := (Prod.mk.inj h).1
      have hx : u = (dp.x₁ p).1 := congrArg (fun q : ClosedD2 => q.1) (Prod.mk.inj h).2
      exact hu.2 (Or.inl (Set.mem_iUnion.mpr ⟨p, Or.inl (by simp [hk.symm, hx, dp.hrp_pos p])⟩))
    · have hl : l = dp.l₁ p := (Prod.mk.inj h).1
      have hy : u = (dp.y₁ p).1 := congrArg (fun q : ClosedD2 => q.1) (Prod.mk.inj h).2
      exact hu.2 (Or.inl (Set.mem_iUnion.mpr ⟨p, Or.inr (by simp [hl.symm, hy, dp.hrp_pos p])⟩))
  let Band (l : Qv.Q.S.κ) : Set M := (Qv.Q.S.whitney l).framing '' {p : StandardHandle | a_band l ≤ ‖(p.1 : Euc 2)‖}
  let K_cb (l : Qv.Q.S.κ) : Set M := (discCoreMap4D (Qv.Q.S.whitney l) '' A_out l) ∪ Band l
  have hKcb_cpt : ∀ l, IsCompact (K_cb l) := fun l =>
    ((hAout_cpt l).image ((Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))).union
      (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
        (Qv.Q.S.whitney l).framing.continuous)
  have hKcb_lf : LocallyFinite K_cb := Qv.Q.S.whitney_lf.subset fun l => by
    rintro _ (⟨u, hu, rfl⟩ | ⟨p, _, rfl⟩)
    · exact (Qv.Q.S.whitney l).range_core_subset ⟨⟨u, hu.1⟩, (discCoreMap4D_eq_core _ _).symm⟩
    · exact ⟨p, rfl⟩
  have hKcb_pw : Pairwise fun l k => Disjoint (K_cb l) (K_cb k) := by
    intro l k hlk
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ (ha_pw hlk))
    · rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
      exact hCore_no_dp l u hu k ⟨v, hv.1⟩ (fun h => hlk (congrArg Prod.fst h))
        (by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq.symm)
    · rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hyB
      exact Set.disjoint_left.mp (ha_disj k) hyB
        (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, hlk, ⟨u, hu.1⟩, (discCoreMap4D_eq_core _ _).symm⟩)))
    · rw [Set.disjoint_left]; rintro y hyB ⟨v, hv, rfl⟩
      exact Set.disjoint_left.mp (ha_disj l) hyB
        (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hlk.symm, ⟨v, hv.1⟩, (discCoreMap4D_eq_core _ _).symm⟩)))
  let t : (l : Qv.Q.S.κ) → Sub24NeckOneLabelTube Qv dp δ_box θ_box a_band K_cb l := fun l =>
    Classical.choice (sub24Neck_build_one_label_tube Qv hLift hFull hrgt hrle hD_sub hParam hOwn hFor
      hZb_cl hZb_whit hCr_sub_Zb dp hδ0 hθ0 h2δ_le h2θ_lt hPbig_img hPbig_disjForW ha_bounds ha_dpBall
      ha_disj hKcb_cpt hKcb_lf hKcb_pw (fun m u hu => Or.inl ⟨u, hu, rfl⟩) (fun _ => Set.subset_union_right)
      hCore_no_dp l)
  have hTout_pw : Pairwise fun l k => Disjoint
      (sub24NeckTout Qv l (t l).r_W (a_band l) (A_out l)) (sub24NeckTout Qv k (t k).r_W (a_band k) (A_out k)) := by
    intro l k hlk; rw [Set.disjoint_left]; intro y hyl hyk
    have h1 := (t l).hTout_thick y hyl k hlk.symm
    have h2 := (t k).hTout_thick y hyk l hlk
    let u1 : ClosedD2 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
    have hz_seed : (Qv.Q.S.whitney k).framing (u1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ K_cb k :=
      Or.inr ⟨(u1, ⟨0, mem_closedBall_self zero_le_one⟩), by
        change a_band k ≤ ‖(u1 : Euc 2)‖
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [u1]; linarith [(ha_bounds k).2.2], rfl⟩
    obtain ⟨y₀, hy₀, _⟩ := h1 _ hz_seed
    obtain ⟨z₀, hz₀, _⟩ := h2 y₀ hy₀
    obtain ⟨yM, hyM_K, hyM_min⟩ := (hKcb_cpt l).exists_isMinOn ⟨y₀, hy₀⟩ (continuous_const.dist continuous_id).continuousOn
    obtain ⟨zM, hzM_K, hzM_min⟩ := (hKcb_cpt k).exists_isMinOn ⟨z₀, hz₀⟩ (continuous_const.dist continuous_id).continuousOn
    obtain ⟨y₂, hy₂_K, hy₂_lt⟩ := h1 zM hzM_K
    obtain ⟨z₂, hz₂_K, hz₂_lt⟩ := h2 yM hyM_K
    have hd_y : dist y yM ≤ dist y y₂ := hyM_min hy₂_K
    have hd_z : dist y zM ≤ dist y z₂ := hzM_min hz₂_K
    linarith [dist_triangle_left y₂ zM y, dist_triangle_left z₂ yM y,
      dist_nonneg (x := y) (y := yM), dist_nonneg (x := y) (y := zM)]
  let U_inner : Set M :=
    (⋃ p, sub24NeckProdBoxOpen (dp.Ψ p) (dp.r_p p)) ∪
    (⋃ l, sub24NeckPolarBoxOpenAt Qv l (cliffR0 ^ 2 + δ_box l) (θ_box l)) ∪
    (⋃ l, sub24NeckTubeMap Qv l (t l).r_W (a_band l) '' (euc2ProdToEuc4 '' (interior (A_out l) ×ˢ OpenD2)))
  have hUinner_open : IsOpen U_inner :=
    ((isOpen_iUnion fun p => sub24Neck_isOpen_prodBoxOpen dp p (by linarith [dp.hrp_pos p])).union
      (isOpen_iUnion fun l => sub24Neck_isOpen_polarBoxOpenAt Qv l
        (by nlinarith [hδ0 l, sq_nonneg cliffR0]) (by linarith [h2δ_14 l, hδ0 l]))).union
      (isOpen_iUnion fun l => sub24Neck_isOpen_tubeInt Qv l (t l).hrW0 (t l).hrW1
        (by linarith [(ha_bounds l).1]) (ha_bounds l).2.2 isOpen_interior (interior_subset.trans Set.sdiff_subset))
  have hUinner_covers : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 → (Qv.Q.S.whitney l).core x ∈ U_inner := by
    intro l x hx_half
    by_cases hxInt : x.1 ∈ interior (A_out l)
    · right; refine Set.mem_iUnion.mpr ⟨l, euc2ProdToEuc4 (x.1, 0),
        ⟨(x.1, 0), ⟨hxInt, mem_ball_self zero_lt_one⟩, rfl⟩, ?_⟩
      change (Qv.Q.S.whitney l).extMap (preparedThinMap (t l).r_W (a_band l) (euc2ProdToEuc4 (x.1, 0))) = _
      rw [preparedThinMap_product_eq_v3, smul_zero]; exact (Qv.Q.S.whitney l).extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    · have hxNot_int : ¬ (∀ p : Sub24NeckDpSet Qv,
            (dp.k₁ p = l → (7 / 8 : ℝ) * dp.r_p p < ‖x.1 - (dp.x₁ p).1‖) ∧
            (dp.l₁ p = l → (7 / 8 : ℝ) * dp.r_p p < ‖x.1 - (dp.y₁ p).1‖)) ∨
          x.1 ∈ (D_ext l).φ '' Metric.closedBall (0 : Euc 2) (Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box l) / r_ext l) := by
        by_contra hBoth; push Not at hBoth; rcases hBoth with ⟨hDp_gt, hx_notD⟩
        let S_p : Set (Sub24NeckDpSet Qv) := {p | dp.k₁ p = l ∨ dp.l₁ p = l}
        have hSp_fin : S_p.Finite := by
          have hFin := dp.hBox_lf.finite_nonempty_inter_compact (isCompact_range (Qv.Q.S.whitney l).core.continuous)
          refine hFin.subset fun p hp => ⟨p.1, ⟨0, ⟨(0, 0), ⟨mem_closedBall_self (by linarith [dp.hrp_pos p]),
            mem_closedBall_self (by linarith [dp.hrp_pos p])⟩, euc2ProdToEuc4CLM.map_zero⟩, dp.hΨ_0 p⟩, ?_⟩
          rcases hp with h | h
          · exact ⟨dp.x₁ p, by rw [← h]; exact dp.hcore₁ p⟩
          · exact ⟨dp.y₁ p, by rw [← h]; exact dp.hcore₂ p⟩
        let K_rm : Set (Euc 2) := (⋃ p ∈ S_p,
            (if dp.k₁ p = l then Metric.closedBall (dp.x₁ p).1 ((7 / 8 : ℝ) * dp.r_p p) else ∅) ∪
            (if dp.l₁ p = l then Metric.closedBall (dp.y₁ p).1 ((7 / 8 : ℝ) * dp.r_p p) else ∅)) ∪
          (D_ext l).φ '' Metric.closedBall (0 : Euc 2) (Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box l) / r_ext l)
        have hρ1 : Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box l) / r_ext l ≤ 1 :=
          (div_le_one (hr0 l)).mpr (by rw [← Real.sqrt_sq (hr0 l).le]; exact Real.sqrt_le_sqrt (by linarith [h2δ_le l, hδ0 l]))
        have hKcl : IsClosed K_rm := (hSp_fin.isClosed_biUnion fun p _ =>
          IsClosed.union (by split_ifs <;> simp [Metric.isClosed_closedBall]) (by split_ifs <;> simp [Metric.isClosed_closedBall])).union
          ((isCompact_closedBall (0 : Euc 2) _).image_of_continuousOn
            ((D_ext l).cd_φ.continuousOn.mono ((Metric.closedBall_subset_closedBall hρ1).trans
              (Metric.closedBall_subset_ball (by norm_num))))).isClosed
        refine hxInt (mem_interior.mpr ⟨OpenD2 ∩ K_rmᶜ, fun u ⟨huO, huC⟩ => ⟨Metric.ball_subset_closedBall huO, fun hbad =>
          huC (hbad.imp (fun hU => ?_) (fun ⟨w, hw, hwEq⟩ => ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩))⟩,
          Metric.isOpen_ball.inter hKcl.isOpen_compl, ⟨mem_ball_zero_iff.mpr (by linarith), fun hbad => hbad.elim ?_ hx_notD⟩⟩)
        · rcases Set.mem_iUnion.mp hU with ⟨p, h1 | h2⟩
          · split_ifs at h1 with hk
            · exact Set.mem_iUnion₂.mpr ⟨p, Or.inl hk, Or.inl (by simp only [hk, ↓reduceIte]; exact Metric.ball_subset_closedBall h1)⟩
            · exact h1.elim
          · split_ifs at h2 with hl
            · exact Set.mem_iUnion₂.mpr ⟨p, Or.inr hl, Or.inr (by simp only [hl, ↓reduceIte]; exact Metric.ball_subset_closedBall h2)⟩
            · exact h2.elim
        · rintro hU; rcases Set.mem_iUnion₂.mp hU with ⟨p, _, h1 | h2⟩
          · split_ifs at h1 with hk
            · have : ‖x.1 - (dp.x₁ p).1‖ ≤ (7 / 8 : ℝ) * dp.r_p p := by simpa [Metric.mem_closedBall, dist_eq_norm] using h1
              linarith [(hDp_gt p).1 hk]
            · exact h1
          · split_ifs at h2 with hl
            · have : ‖x.1 - (dp.y₁ p).1‖ ≤ (7 / 8 : ℝ) * dp.r_p p := by simpa [Metric.mem_closedBall, dist_eq_norm] using h2
              linarith [(hDp_gt p).2 hl]
            · exact h2
      rcases hxNot_int with hNotDp | ⟨w, hw, hwEq⟩
      · have hex : ∃ p : Sub24NeckDpSet Qv,
            (dp.k₁ p = l ∧ ‖x.1 - (dp.x₁ p).1‖ ≤ (7 / 8 : ℝ) * dp.r_p p) ∨
            (dp.l₁ p = l ∧ ‖x.1 - (dp.y₁ p).1‖ ≤ (7 / 8 : ℝ) * dp.r_p p) := by
          by_contra hAll; apply hNotDp; intro p
          refine ⟨fun hk => lt_of_not_ge fun hle => hAll ⟨p, Or.inl ⟨hk, hle⟩⟩,
            fun hl => lt_of_not_ge fun hle => hAll ⟨p, Or.inr ⟨hl, hle⟩⟩⟩
        rcases hex with ⟨p, ⟨hk, hle⟩ | ⟨hl, hle⟩⟩
        · left; left; refine Set.mem_iUnion.mpr ⟨p, euc2ProdToEuc4 (x.1 - (dp.x₁ p).1, 0),
            ⟨(x.1 - (dp.x₁ p).1, 0), ⟨mem_ball_zero_iff.mpr (by linarith [dp.hrp_pos p]), mem_ball_self (dp.hrp_pos p)⟩, rfl⟩, ?_⟩
          rw [dp.hΨ_sheet₁ p _ (by linarith [dp.h6rp_lt p, dp.hrp_pos p]), add_sub_cancel, hk, discCoreMap4D_eq_core]
        · left; left; refine Set.mem_iUnion.mpr ⟨p, euc2ProdToEuc4 (0, x.1 - (dp.y₁ p).1),
            ⟨(0, x.1 - (dp.y₁ p).1), ⟨mem_ball_self (dp.hrp_pos p), mem_ball_zero_iff.mpr (by linarith [dp.hrp_pos p])⟩, rfl⟩, ?_⟩
          rw [dp.hΨ_sheet₂ p _ (by linarith [dp.h6rp_lt p, dp.hrp_pos p]), add_sub_cancel, hl, discCoreMap4D_eq_core]
      · left; right
        have hρ1 : Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box l) / r_ext l ≤ 1 :=
          (div_le_one (hr0 l)).mpr (by rw [← Real.sqrt_sq (hr0 l).le]; exact Real.sqrt_le_sqrt (by linarith [h2δ_le l, hδ0 l]))
        have hw1 : ‖w‖ ≤ 1 := (mem_closedBall_zero_iff.mp hw).trans hρ1
        have hqp := sub24NeckQuarterPt_props (hr0 l) (hrle l) (hw1.trans (by norm_num))
        have hposQ : sub24NeckQuarterPt (r_ext l) w ∈ sub24NeckPosQuad := by
          have hw0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw1)).1
          have hw1' := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw1)).1
          exact ⟨by simp only [sub24NeckQuarterPt, Matrix.cons_val_zero]; nlinarith [hr0 l, hrle l],
            by simp only [sub24NeckQuarterPt, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; nlinarith [hr0 l, hrle l]⟩
        refine Set.mem_iUnion.mpr ⟨l, sub24NeckQuarterPt (r_ext l) w, ⟨hposQ, ?_, ?_⟩, ?_⟩
        · rw [hqp.2.2]
          have hwn := (le_div_iff₀ (hr0 l)).mp (mem_closedBall_zero_iff.mp hw)
          have hsq : r_ext l ^ 2 * ‖w‖ ^ 2 ≤ cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box l := by
            have := mul_self_le_mul_self (mul_nonneg (norm_nonneg w) (hr0 l).le) hwn
            rw [Real.mul_self_sqrt (by nlinarith [hδ0 l, sq_nonneg cliffR0])] at this; nlinarith
          linarith [hsq, hδ0 l]
        · rw [(sub24NeckThetaNorm_eq_zero_iff hposQ).mpr hqp.1]; exact hθ0 l
        · rw [← hParam l w (Metric.closedBall_subset_closedBall hρ1 hw), hwEq, discCoreMap4D_eq_core]
  have hUinner_sub : U_inner ⊆ (⋃ p, dp.dpBox p (dp.r_p p)) ∪
      (⋃ l, sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + δ_box l) (θ_box l)) ∪
      (⋃ l, sub24NeckTout Qv l (t l).r_W (a_band l) (A_out l)) := by
    rintro y ((hDp | hPol) | hTube)
    · rcases Set.mem_iUnion.mp hDp with ⟨p, z, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨p, _, ⟨(u, v),
        ⟨Metric.ball_subset_closedBall hu, Metric.ball_subset_closedBall hv⟩, rfl⟩, rfl⟩))
    · rcases Set.mem_iUnion.mp hPol with ⟨l, z, hz, rfl⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, z, ⟨hz.1, hz.2.1.le, hz.2.2.le⟩, rfl⟩))
    · rcases Set.mem_iUnion.mp hTube with ⟨l, z, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨l, _, ⟨(u, v), ⟨interior_subset hu, Metric.ball_subset_closedBall hv⟩, rfl⟩, rfl⟩)
  exact ⟨{
    r_ext := r_ext, D_ext := D_ext, hrgt := hrgt, hrle := hrle, hD_sub := hD_sub
    hParam := hParam, hOwn := hOwn, hFor := hFor, dp := dp, δ_box := δ_box, θ_box := θ_box
    hδ0 := hδ0, hθ0 := hθ0, h2δ_le := h2δ_le, h2θ_lt := h2θ_lt, hPbig_img := hPbig_img
    hPbig_disj_Z := hPbig_disjZ, hPbig_disj_dp := hPbig_disjDp, hPbig_disj_col := hPbig_disjCol
    hPbig_disj_forW := hPbig_disjForW, hPbig_disj_forNS := hPbig_disjForNS, hPbig_baseObs := hPbig_baseObs
    a_band := a_band, r_W := fun l => (t l).r_W, ρ_trap := fun l => (t l).ρ_trap
    ha_bounds := ha_bounds, ha_punc := ha_punc, ha_dpBall := ha_dpBall
    hrW_pos := fun l => (t l).hrW0, hrW_le1 := fun l => (t l).hrW1
    hρtrap_pos := fun l => (t l).hρtrap0, hρtrap_le := fun l => (t l).hρtrap_le
    hTube_inj := fun l => (t l).hTube_inj, hTout_pw := hTout_pw
    hTout_disj_Z := fun l => (t l).hTout_disjZ, hTout_disj_forW := fun l => (t l).hTout_disjForW
    hTout_disj_forPbig := fun l => (t l).hTout_disjForPbig, hTout_disj_forNS := fun l => (t l).hTout_disjForNS
    hTout_disj_forDp := fun l => (t l).hTout_disjForDp, hTout_disj_baseObs_lt1 := fun l => (t l).hTout_disjBaseObs
    hPolar_buf_in := fun l => (t l).hPolar_buf_in, hPolar_buf_out := fun l => (t l).hPolar_buf_out
    hDp_buf_in := fun l => (t l).hDp_buf_in, hDp_buf_out := fun l => (t l).hDp_buf_out
    hTrap_inner := fun l => (t l).hTrap_inner
    U_inner := U_inner, hUinner_open := hUinner_open, hUinner_covers := hUinner_covers, hUinner_sub := hUinner_sub
  }⟩

end BuildEnvelope

#print axioms sub24Neck_exists_envelope

end Poincare4DModern.Core
