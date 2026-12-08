import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_40_NativeSeamBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_45_FarTorusBodyClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_49B2_JointChildAChildBBody4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_51A_TorusLowerLegs4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_51B2_TorusUpperAndJoin4D

/-! Full Euclidean torus corridor assembly and seam-foot clearance margins
(`Cdx25B2_51C_FullTorusCorridor4D`):
1. `cdx25B2_torus_full_corridor_euc4`: joins `T_low` (`51A`) and `T_high` (`51B2`) at
   `(2 - Q₂.α₁, 0, r_3)` in `Euc4` inside a tiny open coordinate box (`50C`), yielding ONE
   `T_tor : Cdx25B2RegularAnnulus Euc4` matching `C_seam` at `‖u‖ = 1` and `E_exit'` at `‖u‖ = 3/2`,
   with complete region decomposition and `openAnnulus` disjointness from `E_exit`.
2. `cdx25B2_seamFoot_clear_margin`: compactness margin `e_foot > 0` certifying BOTH:
   - `K_region3` (compact, independent of `e` and `R_out`) clears body, retained bases, fixed shell
     obstacles, exact dual cores, and stays in `Room t` and `D.V.V_inj t`;
   - Regions 1 & 2 (`e ≤ e_foot`) stay in `D.V.V_inj t`, `Room t`, clear `⋃ y, bodyEnv`, and clear
     every component of `cdxUltra25_fixedShellObs` except own `S1.B.swarmRetainedBase S1.ρ t.1`. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **Full Euclidean Torus Corridor (`cdx25B2_torus_full_corridor_euc4`)**:
joins `T_low` (`51A`) and `T_high` (`51B2`) at `(2 - Q₂.α₁, 0, r_3)` in `Euc4`. -/
theorem cdx25B2_torus_full_corridor_euc4
    {τ_star φ_star s_star ε_s ε_t0 ε_t1 τm μ L_q₂ ell e δ_tor_cap δ_sec d' σ_max : ℝ}
    (hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1) (sgn : Bool)
    (hτm0 : 0 < τm) (hτm_le : τm ≤ 1 / 64)
    (hτ_lo : (3 / 4 : ℝ) * τm < τ_star) (hτ_hi : τ_star ≤ 1 / 16)
    (hφ_le : |φ_star| ≤ 1 / 16) (hεt1 : ε_t1 < τm / 64)
    (hμ0 : 0 < μ) (hμ_le_es : μ ≤ ε_s - ε_t0)
    (Q₂ : Cdx25B2QuarterTurnData L_q₂) (hLq2_le : L_q₂ ≤ min (μ / 64) (1 / 64))
    (hell0 : 0 < ell) (hell_8 : ell ≤ 1 / 8)
    (he0 : 0 < e) (he_le : e ≤ min (μ / 128) (1 / 128))
    (hδtc0 : 0 < δ_tor_cap) (hδsec0 : 0 < δ_sec) (hδsec_le : δ_sec ≤ 1 / 2)
    (hd0 : 0 < d') (hd_le : d' ≤ min (1 / 16) ((ε_s - ε_t0 - μ / 2) / (4 * ε_t0)))
    (hσm0 : 0 < σ_max) (hσm1 : σ_max ≤ 1) :
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
    let c_sgn : ℝ := cdx25B2_shellSgn sgn
    let α_1 : ℝ := s31cMerTubeSeamAlpha + ell * e
    let r_end : ℝ := 1 + 2 * e
    let b' : ℝ := 1 + ε_s - ε_t0 * (1 + d' / 2)
    ∃ (δ_far σ' : ℝ) (T_tor : Cdx25B2RegularAnnulus Euc4),
      0 < δ_far ∧ δ_far ≤ δ_tor_cap ∧ δ_far ≤ ell * e / 4 ∧ 0 < σ' ∧ σ' ≤ σ_max ∧
      (∀ q : attachingRegion, T_tor.F (handleToEuc4 q.1) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_1 - c_sgn * δ_far * q.1.2.1 1, δ_far * q.1.2.1 0], r_end • q.1.1.1))) ∧
      (∀ q : attachingRegion, T_tor.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        cdxUltra25_wideAngularTwist (Real.pi / 2 + 1 / 8)
          (s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 0) torusAntiE0) q.1.1.1
              ((1 + d') • rotAngle2D ((1 / 8 : ℝ) * (σ' • q.1.2.1) 1) torusAntiE0)))) ∧
      (∀ z ∈ cdx25B_annulus,
        (∃ (α ψ : ℝ) (v : Euc 2), 1 + e ≤ ‖v‖ ∧ ‖v‖ ≤ r_end ∧
          T_tor.F z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∧
          ((WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e)) ∨
           (s31cMerTubeSeamAlpha - δ_sec ≤ α ∧ α ≤ s31cMerTubeSeamAlpha - 4 * ell * e ∧ |ψ| ≤ δ_far) ∨
           (2 ≤ α ∧ α ≤ s31cMerTubeSeamAlpha - δ_sec ∧ |ψ| ≤ 1 / 8))) ∨
        T_tor.F z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e) (1 + μ / 4) ∨
        T_tor.F z ∈ cdx25B2_torusBox4D (τm / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
        T_tor.F z ∈ cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
          cdxUltra25_radialDescentBand τ_star φ_star (τm / 64) (1 + μ / 4) b') ∧
      Disjoint (T_tor.F '' cdx25B_openAnnulus)
        (cdxUltra25_wideAngularTwist (Real.pi / 2 + 1 / 8) ''
          (s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn ''
            (swarmParTorusOpenDom ∩ {y : Euc4 | ‖torusThickInvV y‖ ≤ 1 + d'}))) := by
  intro p₀ c_sgn α_1 r_end b'
  have hμ_le16 : μ ≤ 1 / 16 := hμ_le_es.trans (by linarith [hp.hεs_le, hp.hεt0_pos])
  have hLq2_64 : L_q₂ ≤ 1 / 64 := hLq2_le.trans (min_le_right _ _)
  have hd_16 : d' ≤ 1 / 16 := hd_le.trans (min_le_left _ _)
  have hd_es : 4 * ε_t0 * d' ≤ ε_s - ε_t0 - μ / 2 := by
    have h := hd_le.trans (min_le_right _ _)
    have := (le_div_iff₀ (show 0 < 4 * ε_t0 by linarith [hp.hεt0_pos])).mp h
    linarith
  obtain ⟨r_3, δ_h, σ', T_high, hr3_lo, hr3_hi, hδh0, hδh_le, hσ'0, hσ'_le,
      hTh_in, hTh_out, hTh_bd, hTh_disj⟩ :=
    cdx25B2_torus_upper_legs_euc4 hp sgn hτm0 hτm_le hτ_lo hτ_hi hφ_le hεt1
      hμ0 hμ_le_es Q₂ hLq2_le hd0 hd_le hσm0 hσm1
  obtain ⟨δ_far, T_low, hδf0, hδf_tc, hδf_elle, hTl_in, hTl_out, hTl_bd⟩ :=
    cdx25B2_torus_lower_legs_euc4 (cdx25B2_shellSgn_abs sgn) hμ0 hμ_le16 Q₂ hLq2_le
      hr3_lo hr3_hi hδh0 hδh_le hell0 hell_8 he0 he_le hδtc0 hδsec0 hδsec_le
  have hδh_64 : δ_h ≤ 1 / 64 := hδh_le.trans (min_le_left _ _)
  have hδh_μ : δ_h ≤ μ / 64 := hδh_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδh_Q2 : δ_h ≤ Q₂.α₁ / 4 := hδh_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let α_3 : ℝ := 2 - Q₂.α₁
  let δ_r : ℝ := min (δ_h / 2) ((r_3 - (1 + μ / 8)) / 2)
  have hδr0 : 0 < δ_r := lt_min (half_pos hδh0) (by linarith)
  have hδr_lo : 1 + μ / 8 < r_3 - δ_r := by
    have : δ_r ≤ (r_3 - (1 + μ / 8)) / 2 := min_le_right _ _; linarith
  have hδr_hi : r_3 + δ_r < 1 + μ / 4 := by
    have : δ_r ≤ δ_h / 2 := min_le_left _ _; linarith
  let V : Set Euc4 :=
    cdx25B2_torusOpenBox (α_3 - 2 * δ_h) (α_3 + 2 * δ_h) (-(2 * δ_h)) (2 * δ_h) (r_3 - δ_r) (r_3 + δ_r)
  have hV_open : IsOpen V := cdx25B2_torusOpenBox_isOpen _ _ _ _ _ _
  have hSeam : ∀ q : attachingRegion,
      T_low.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = T_high.F (handleToEuc4 q.1) :=
    fun q => (hTl_out q).trans (hTh_in q).symm
  have hSep : Disjoint (T_low.F '' cdx25B_openAnnulus) (T_high.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    obtain ⟨α, ψ, v, hα1, hα2, hψ, _, hv_hi, hv_lt, hF, _⟩ := hTl_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    have hi := cdx25B2_merChart_eval_inv (α := α) (ψ := ψ) (v := v) (by linarith) hα2 (by linarith) (by linarith)
    have hlt : ‖torusThickInvV (T_low.F z₁)‖ < r_3 := by
      rw [hF, hi.2.2.2.2.2.1]; exact hv_lt hz₁
    have hge : r_3 ≤ ‖torusThickInvV (T_high.F z₂)‖ := (hTh_bd z₂ hz₂).2.1
    rw [hEq] at hge; linarith
  have hSeamV : ∀ q : attachingRegion, T_high.F (handleToEuc4 q.1) ∈ V := by
    intro q
    rw [hTh_in q]
    have hw1 : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw0 : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hab1 : |c_sgn * δ_h * q.1.2.1 1| ≤ δ_h := by
      rw [abs_mul, abs_mul, cdx25B2_shellSgn_abs sgn, one_mul, abs_of_pos hδh0]
      exact mul_le_of_le_one_right hδh0.le hw1
    have hab0 : |δ_h * q.1.2.1 0| ≤ δ_h := by
      rw [abs_mul, abs_of_pos hδh0]; exact mul_le_of_le_one_right hδh0.le hw0
    have hrn : ‖r_3 • q.1.1.1‖ = r_3 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact cdx25B2_mem_torusOpenBox
      (by dsimp [α_3]; linarith [(abs_le.mp hab1).1, Q₂.hα1_le])
      (by dsimp [α_3]; linarith [(abs_le.mp hab1).2, Q₂.hα1_pos, Real.pi_gt_three])
      (by linarith [(abs_le.mp hab0).1, (abs_le.mp hab0).2])
      (by rw [hrn]; linarith)
      (by linarith [(abs_le.mp hab1).1]) (by linarith [(abs_le.mp hab1).2])
      (by linarith [(abs_le.mp hab0).1]) (by linarith [(abs_le.mp hab0).2])
      (by rw [hrn]; linarith) (by rw [hrn]; linarith)
  obtain ⟨T_tor, hTin, hTout, hTsub, hTopen⟩ := cdx25B2_join_annuli T_low T_high hV_open hSeam hSep hSeamV
  have hV_box : V ⊆ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e) (1 + μ / 4) := by
    intro y hy
    obtain ⟨α, ψ, v, hα1, hα2, hψ1, hψ2, hr1, hr2, rfl⟩ := cdx25B2_torusOpenBox_elim hy
    refine cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, ?_, ?_, ?_, ?_, ?_, by simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩
    · dsimp [α_3] at hα1; linarith [Q₂.hα1_le]
    · dsimp [α_3] at hα2; linarith [Q₂.hα1_pos]
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · linarith [he_le.trans (min_le_left _ _)]
    · linarith
  have hRad_disj (w : Euc4) (hw : ‖torusThickInvV w‖ < 1 + μ / 4) :
      w ∉ cdxUltra25_wideAngularTwist (Real.pi / 2 + 1 / 8) ''
        (s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn ''
          (swarmParTorusOpenDom ∩ {y : Euc4 | ‖torusThickInvV y‖ ≤ 1 + d'})) := by
    rintro ⟨_, ⟨y, ⟨hy_dom, hy_v⟩, rfl⟩, hEq⟩
    have hB := cdx25B2_shellPinched_radial_and_polar_bounds hp sgn (by linarith : 0 < 1 + d') (by linarith)
      (by nlinarith [hp.hεt1_le]) (by nlinarith [hp.hεt1_le]) hy_dom hy_v
    have hrad : ‖torusThickInvV w‖ = ‖torusThickInvV (s2bShellPinched false τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn y)‖ := by
      rw [← hEq, cdxUltra25_wideAngularTwist_radial]
    rw [hrad] at hw; nlinarith [hB.1, hp.hεt0_pos]
  refine ⟨δ_far, σ', T_tor, hδf0, hδf_tc, hδf_elle, hσ'0, hσ'_le,
    fun q => (hTin q).trans (hTl_in q), fun q => (hTout q).trans (hTh_out q), ?_, ?_⟩
  · intro z hz
    rcases hTsub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]
      obtain ⟨α, ψ, v, _, _, hψ, hv1, hv2, _, hF, hreg⟩ := hTl_bd z₁ hz₁
      rcases hreg with ⟨hb, hvr⟩ | ⟨ha1, ha2, hp1, hvr⟩ | ⟨ha1, ha2, hvr⟩ | ⟨ha1, ha2, hvr⟩
      · exact Or.inl ⟨α, ψ, v, hv1, hvr, hF, Or.inl hb⟩
      · exact Or.inl ⟨α, ψ, v, hv1, hvr, hF, Or.inr (Or.inl ⟨ha1, ha2, hp1⟩)⟩
      · exact Or.inl ⟨α, ψ, v, hv1, hvr, hF, Or.inr (Or.inr ⟨ha1, ha2, hψ⟩)⟩
      · refine Or.inr (Or.inl (cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, ha1, ha2, hψ, by linarith, by linarith, ?_⟩))
        rw [hF]; simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]
    · exact Or.inr (Or.inl (hV_box hV))
    · rw [← hEq]
      rcases (hTh_bd z₂ hz₂).2.2 with h1 | h2 | h3
      · refine Or.inr (Or.inl ?_)
        obtain ⟨α, ψ, v, a1, a2, a3, a4, a5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp h1
        exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, a1, a2, a3, by linarith [he_le.trans (min_le_left _ _)], a5, rfl⟩
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr h3))
  · rw [Set.disjoint_left]
    rintro w hw hEx
    rcases hTopen hw with (⟨z₁, hz₁, rfl⟩ | hV) | hTh
    · obtain ⟨α, ψ, v, hα1, hα2, hψ, _, hv2, _, hF, _⟩ := hTl_bd z₁ hz₁
      have hi := cdx25B2_merChart_eval_inv (α := α) (ψ := ψ) (v := v) (by linarith) hα2 (by linarith) (by linarith)
      exact hRad_disj _ (by rw [hF, hi.2.2.2.2.2.1]; linarith) hEx
    · obtain ⟨α, ψ, v, hα1, hα2, hψ1, hψ2, hr1, hr2, rfl⟩ := cdx25B2_torusOpenBox_elim hV
      have hi := cdx25B2_merChart_eval_inv (α := α) (ψ := ψ) (v := v) (by dsimp [α_3] at hα1; linarith [Q₂.hα1_le])
        (by dsimp [α_3] at hα2; linarith [Q₂.hα1_pos, Real.pi_gt_three])
        (abs_lt.mpr ⟨by linarith, by linarith⟩) (by linarith)
      exact hRad_disj _ (by rw [hi.2.2.2.2.2.1]; linarith) hEx
    · exact Set.disjoint_left.mp hTh_disj hTh hEx

section SeamFootMargin

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Every component of `cdxUltra25_fixedShellObs sep k j` EXCEPT the own retained base
`S1.B.swarmRetainedBase S1.ρ k`. Disjoint from the entire `(S1.t k).torusMap j '' modelPuncturedTorus4D`. -/
def cdx25B2_fixedShellObsNoOwnBase
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) : Set M :=
  v0Stage4Obs_noCapBdy Qv ∪
  (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, (S1.T l.1).stage.toThickened.thickening) ∪
  (⋃ l : {l : Qv.Q.S.κ // l ≠ k}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
  (⋃ i : {i : Fin (S1.C k).g // i ≠ j}, (S1.t k).torusMap i.1 '' modelPuncturedTorus4D) ∪
  s2bLocalFillGropeUnion S1 ∪
  (⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
  extra05E_crescentUnion Qv

lemma cdx25B2_fixedShellObs_subset_noOwnBase_union_retBase
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    cdxUltra25_fixedShellObs sep k j ⊆
      cdx25B2_fixedShellObsNoOwnBase sep k j ∪ S1.B.swarmRetainedBase S1.ρ k := by
  rintro x (((((((h | h) | h) | h) | h) | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
  · exact Or.inr h
  · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)

private lemma cdx25B2_fixedShellObsNoOwnBase_closed_and_clear
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    IsClosed (cdx25B2_fixedShellObsNoOwnBase sep k j) ∧
    Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
      (cdx25B2_fixedShellObsNoOwnBase sep k j) := by
  have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  letI : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
  have hCl : IsClosed (cdx25B2_fixedShellObsNoOwnBase sep k j) := by
    have h1 := v0Stage4Obs_noCapBdy_isClosed Qv hLift
    have h2 := ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l : {l : Qv.Q.S.κ // l ≠ k} => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed)
    have h3 := (Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l : {l : Qv.Q.S.κ // l ≠ k} => (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
    have h4 : IsClosed (⋃ i : {i : Fin (S1.C k).g // i ≠ j}, (S1.t k).torusMap i.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun i =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t k).htor_cd i.1).continuousOn.mono ((S1.t k).htor_dom i.1))).isClosed
    exact (((((h1.union h2).union h3).union h4).union
      (s2bLocalFillGropeUnion_isClosed S1)).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hT_sub : (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T k).stage.toThickened.thickening :=
    fun _ h => S1.stage1_thickening_eq k ▸ Or.inr (mem_iUnion.mpr ⟨j, h⟩)
  refine ⟨hCl, ?_⟩
  rw [Set.disjoint_left]
  intro x hxT hZ
  rcases hZ with ((((((h1 | h2) | h3) | h4) | h6) | h7) | h8)
  · rcases h1 with (hW | hCol) | hNS
    · exact Set.disjoint_left.mp ((S1.t k).htor_K j) hxT hW
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
      by_cases he : l = k
      · subst l; exact Set.disjoint_left.mp (S1.torus_own_collar k j) hxT hl
      · exact Set.disjoint_left.mp (S1.torus_foreign_collar k l (Ne.symm he) j) hxT (Set.image_subset_range _ _ hl)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hNS
      exact Set.disjoint_left.mp (hClear.2.1 l k j) hxT hl
  · obtain ⟨⟨l, hl⟩, hL⟩ := mem_iUnion.mp h2
    exact Set.disjoint_left.mp (S1.stage1_pw hl.symm) (hT_sub hxT) hL
  · obtain ⟨⟨l, hl⟩, hL⟩ := mem_iUnion.mp h3
    exact Set.disjoint_left.mp (S1.torus_foreign_collar k l hl.symm j) hxT hL
  · obtain ⟨⟨i, hi⟩, hI⟩ := mem_iUnion.mp h4
    exact Set.disjoint_left.mp ((S1.t k).htor_pw hi.symm) hxT hI
  · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 hpar) hxT h6
  · obtain ⟨m, hm⟩ := mem_iUnion.mp h7
    exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m k j) hxT hm
  · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint hCr hClear hpar) hxT h8

lemma cdx25B2_torusPt_mem_seamFoot {α ψ : ℝ} {v : Euc 2}
    (hα_lo : 2 ≤ α) (hα_hi : α ≤ s31cMerTubeSeamAlpha) (hψ : |ψ| ≤ 1 / 8) (hv : ‖v‖ ≤ 1) :
    let z := torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v
    z ∈ cdxUltra25_lowDescentFoot s31cMerTubeSeamAlpha ∧
    (α < s31cMerTubeSeamAlpha →
      (1 / 16 : ℝ) < ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2) := by
  intro z
  obtain ⟨_, hcosS, hS2, hSpi⟩ := cdx25B2_sin_seamAlpha_gt_eighth
  have hnorm_sq : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
    rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    linarith [Real.cos_sq_add_sin_sq α, show (-Real.cos α - 1) ^ 2 + (-Real.sin α) ^ 2 =
      (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 + 2 * Real.cos α by ring]
  have hcos_ge : Real.cos s31cMerTubeSeamAlpha ≤ Real.cos α :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hSpi.le⟩ hα_hi
  have hQ_ge : (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 := by
    rw [hnorm_sq]; linarith [sq_nonneg ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖]
  let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
  let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  have hMod : z ∈ modelPuncturedTorus4D :=
    ⟨((Θ, Φ), ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hQ_ge, trivial⟩, rfl⟩
  have hsin_ge : Real.sin s31cMerTubeSeamAlpha ≤ Real.sin α := by
    rw [← Real.sin_pi_sub s31cMerTubeSeamAlpha, ← Real.sin_pi_sub α]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_lt_four]⟩
      ⟨by linarith [Real.pi_lt_four], by linarith [Real.pi_lt_four]⟩ (by linarith)
  have hcosψ : 0 ≤ Real.cos ψ := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp hψ).1, Real.two_le_pi],
     by linarith [(abs_le.mp hψ).2, Real.two_le_pi]⟩).le
  have hI := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 Θ) (norm_eq_one_of_boundaryS1 Φ) hv
  refine ⟨⟨hMod, ?_, ?_⟩, fun hlt => ?_⟩
  · change (torusThickInvTheta z) 1 ≤ -Real.sin s31cMerTubeSeamAlpha
    rw [hI.1]; simpa [Θ, rotAngle2D_torusAntiE0] using neg_le_neg hsin_ge
  · change 0 ≤ (torusThickInvPhi z) 0
    rw [hI.2.1]; simpa [Φ, rotAngle2D_torusBaseE0] using hcosψ
  · have hcos_gt : Real.cos s31cMerTubeSeamAlpha < Real.cos α :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, hSpi.le⟩ hlt
    rw [hnorm_sq]; linarith [sq_nonneg ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖]

/-- **Seam-Foot & Region-3 Clearance Margin (`cdx25B2_seamFoot_clear_margin`)**:
returns `e_foot > 0` such that:
1. `K_region3` (at `1 ≤ ‖v‖ ≤ 1 + 2 * e_foot`, `2 ≤ α ≤ α_seam - δ_sec`) is compact, inside
   `Room t` and `torusMap '' D.V.V_inj t`, and disjoint from `⋃ y, bodyEnv`, `⋃ l, retBase`,
   `cdxUltra25_fixedShellObs sep t.1 t.2.1`, and `⋃ m, exactDualCore`;
2. Every point of Region 1 (`closedBall p₀ (5 * ell * e)`, `‖v‖ ≤ 1 + 2 * e`) or Region 2
   (`α ∈ [2, α_seam]`, `|ψ| ≤ 1/8`, `‖v‖ ≤ 1 + 2 * e`) with `0 < e ≤ e_foot` and `ell ≤ 1/8`
   lies in `D.V.V_inj t`, maps into `Room t`, and avoids `⋃ y, bodyEnv` AND
   `cdx25B2_fixedShellObsNoOwnBase sep t.1 t.2.1`. -/
theorem cdx25B2_seamFoot_clear_margin
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M)
    (hJ : Cdx25B2JointCorridorProp D Room)
    (p : S2BPuncIdx Sel) {δ_sec : ℝ} (hδsec0 : 0 < δ_sec) (hδsec_le : δ_sec ≤ 1 / 2) :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
    ∃ e_foot : ℝ, 0 < e_foot ∧ e_foot ≤ 1 / 32 ∧
      let K_reg3 : Set M := (S1.t t.1).torusMap t.2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot)
      IsCompact K_reg3 ∧
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot) ⊆ D.V.V_inj t ∧
      K_reg3 ⊆ Room t ∧
      Disjoint K_reg3 (⋃ y, (D.B.branch y).bodyEnv) ∧
      (∀ l : Qv.Q.S.κ, Disjoint K_reg3 (S1.B.swarmRetainedBase S1.ρ l)) ∧
      Disjoint K_reg3 (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
      (∀ m : Qv.Q.S.κ, Disjoint K_reg3 (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      (∀ {e ell α ψ : ℝ} {v : Euc 2}, 0 < e → e ≤ e_foot → 0 < ell → ell ≤ 1 / 8 →
        ‖v‖ ≤ 1 + 2 * e →
        (WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e) ∨
          (2 ≤ α ∧ α ≤ s31cMerTubeSeamAlpha ∧ |ψ| ≤ 1 / 8)) →
        let z := s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))
        z ∈ D.V.V_inj t ∧ (S1.t t.1).torusMap t.2.1 z ∈ Room t ∧
        (S1.t t.1).torusMap t.2.1 z ∉ (⋃ y, (D.B.branch y).bodyEnv) ∧
        (S1.t t.1).torusMap t.2.1 z ∉ cdx25B2_fixedShellObsNoOwnBase sep t.1 t.2.1) := by
  intro t p₀
  obtain ⟨hsinS, _, hS2, _⟩ := cdx25B2_sin_seamAlpha_gt_eighth
  obtain ⟨hNoOwn_cl, hNoOwn_disj⟩ :=
    cdx25B2_fixedShellObsNoOwnBase_closed_and_clear hFull hCr hClear t.1 t.2.1 t.2.2
  have hBody_disj : Disjoint ((S1.t t.1).torusMap t.2.1 '' cdxUltra25_lowDescentFoot s31cMerTubeSeamAlpha)
      (⋃ y, (D.B.branch y).bodyEnv) :=
    cdx25B2_far_torus_foot_clear_body D.B t.1 t.2.1 hsinS
  -- Open neighborhood `U_foot` of `cdxUltra25_lowDescentFoot α_seam` inside `D.V.V_inj t`:
  let Z_all : Set M := (⋃ y, (D.B.branch y).bodyEnv) ∪ cdx25B2_fixedShellObsNoOwnBase sep t.1 t.2.1
  have hZall_cl : IsClosed Z_all := D.B.hBody_union_cl.union hNoOwn_cl
  let U_foot : Set Euc4 := D.V.V_inj t ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' (Room t ∩ Z_allᶜ)
  have hUfoot_open : IsOpen U_foot :=
    (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (D.V.hVinj_dom t)).isOpen_inter_preimage
      (D.V.hVinj_open t) ((hJ.1 t).inter hZall_cl.isOpen_compl)
  have hFoot_sub : cdxUltra25_lowDescentFoot s31cMerTubeSeamAlpha ⊆ U_foot := by
    intro z hz
    refine ⟨D.V.hMod_Vinj t hz.1,
      hJ.2.1 t (S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, z, hz.1, rfl⟩)), ?_⟩
    rintro (hB | hN)
    · exact Set.disjoint_left.mp hBody_disj ⟨z, hz, rfl⟩ hB
    · exact Set.disjoint_left.mp hNoOwn_disj ⟨z, hz.1, rfl⟩ hN
  obtain ⟨a_foot, hafoot0, hafoot_sub⟩ :=
    (cdxUltra25_lowDescentFoot_compact s31cMerTubeSeamAlpha).exists_thickening_subset_open hUfoot_open hFoot_sub
  -- Open neighborhood of `{p₀} × ClosedD2` inside `(s31cMerTubeChart4D false)⁻¹' U_foot`:
  let U_r1 : Set Euc4 := s31cMerTubeChart4D false ⁻¹' U_foot
  have hUr1_open : IsOpen U_r1 := hUfoot_open.preimage (s31cMerTubeChart4D_contDiff false).continuous
  have hUr1_disc : euc2ProdToEuc4 '' ({p₀} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_r1 := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
    rw [show q = p₀ from hq]
    apply hFoot_sub
    have hpt := (cdx25B2_torusPt_mem_seamFoot (α := s31cMerTubeSeamAlpha) (ψ := 0) (v := v)
      hS2.le le_rfl (by norm_num) (mem_closedBall_zero_iff.mp hv)).1
    simpa [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt, p₀] using hpt
  obtain ⟨d_r1, hdr1_0, hdr1_sub⟩ := cdx25B2_prod_box_subset_open p₀ hUr1_open hUr1_disc
  -- Open neighborhood of `K_reg3_0` (`r_lo = 0`, `r_hi = 1`) clearing own retained base:
  let K0 : Set Euc4 := cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 0 1
  let U_r3 : Set Euc4 :=
    U_foot ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' (S1.B.swarmRetainedBase S1.ρ t.1)ᶜ
  have hUr3_open : IsOpen U_r3 :=
    (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (inter_subset_left.trans (D.V.hVinj_dom t))).isOpen_inter_preimage
      hUfoot_open (s2b_isCompact_swarmRetainedBase S1 t.1).isClosed.isOpen_compl
  have hK0_sub : K0 ⊆ U_r3 := by
    intro z hz
    obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    have hpt := cdx25B2_torusPt_mem_seamFoot h1 (by linarith) h3 h5
    refine ⟨hFoot_sub hpt.1, ?_⟩
    let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    exact s32c_stage1_torus_gt_sixteenth_not_mem_base Qv hLift S1 t.1 t.2.1
      (hpt.2 (by linarith)) ⟨v, mem_closedBall_zero_iff.mpr h5⟩
  obtain ⟨a_r3, har3_0, har3_sub⟩ :=
    (cdx25B2_torusBox4D_compact 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 0 1).exists_thickening_subset_open
      hUr3_open hK0_sub
  let e_foot : ℝ := min (1 / 32) (min (a_foot / 2) (min (d_r1 / 2) (a_r3 / 2)))
  have hefoot0 : 0 < e_foot :=
    lt_min (by norm_num) (lt_min (half_pos hafoot0) (lt_min (half_pos hdr1_0) (half_pos har3_0)))
  have hefoot_32 : e_foot ≤ 1 / 32 := min_le_left _ _
  have hefoot_af : e_foot < a_foot := by
    have := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hefoot_r1 : 2 * e_foot ≤ d_r1 := by
    have := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hefoot_r3 : e_foot < a_r3 := by
    have := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)); linarith
  have hR3_sub_Ur3 : cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot) ⊆ U_r3 := by
    intro z hz
    obtain ⟨α, ψ, v, h1, h2, h3, _, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    obtain ⟨v₀, hv₀, hDist⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ) (φ := Φ) hefoot0.le h5
    refine har3_sub (Metric.mem_thickening_iff.mpr ⟨_, ?_, hDist.trans_lt hefoot_r3⟩)
    exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v₀, h1, h2, h3, norm_nonneg v₀, hv₀, rfl⟩
  have hR3_Vinj : cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot) ⊆ D.V.V_inj t :=
    hR3_sub_Ur3.trans (inter_subset_left.trans inter_subset_left)
  have hR3_cpt : IsCompact ((S1.t t.1).torusMap t.2.1 ''
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot)) :=
    (cdx25B2_torusBox4D_compact _ _ _ _ _).image_of_continuousOn
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (hR3_Vinj.trans (D.V.hVinj_dom t)))
  have hR3_fix : Disjoint ((S1.t t.1).torusMap t.2.1 ''
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha - δ_sec) (1 / 8) 1 (1 + 2 * e_foot))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hF
    have hU := hR3_sub_Ur3 hz
    rcases cdx25B2_fixedShellObs_subset_noOwnBase_union_retBase t.1 t.2.1 hF with hNo | hOwn
    · exact hU.1.2.2 (Or.inr hNo)
    · exact hU.2 hOwn
  refine ⟨e_foot, hefoot0, hefoot_32, hR3_cpt, hR3_Vinj, ?_, ?_, ?_, hR3_fix, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (hR3_sub_Ur3 hz).1.2.1
  · rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hB; exact (hR3_sub_Ur3 hz).1.2.2 (Or.inl hB)
  · intro l
    by_cases hl : l = t.1
    · subst l; exact hR3_fix.mono_right fun _ hx => Or.inl (Or.inl (Or.inl (Or.inr hx)))
    · exact hR3_fix.mono_right fun _ hx => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
        (Or.inr (mem_iUnion.mpr ⟨⟨l, hl⟩, S1.stage1_thickening_eq l ▸ Or.inl hx⟩)))))))
  · intro m
    exact hR3_fix.mono_right fun _ hx => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hx⟩))
  · intro e ell α ψ v he0 he_f hell0 hell8 hv hcase z
    have hInU : z ∈ U_foot := by
      rcases hcase with hR1 | ⟨hα1, hα2, hψ⟩
      · apply hdr1_sub
        refine ⟨(WithLp.toLp 2 ![α, ψ], v), ⟨?_, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩
        exact Metric.closedBall_subset_closedBall (by nlinarith) hR1
      · let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
        let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        obtain ⟨v₀, hv₀, hDist⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ) (φ := Φ) he0.le hv
        have hz_eq : z = torusThickMap Θ.1 Φ.1 v := by
          dsimp [z, Θ, Φ]; simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]
        rw [hz_eq]
        exact hafoot_sub (Metric.mem_thickening_iff.mpr
          ⟨_, (cdx25B2_torusPt_mem_seamFoot hα1 hα2 hψ hv₀).1, hDist.trans_lt (by linarith)⟩)
    exact ⟨hInU.1, hInU.2.1, fun h => hInU.2.2 (Or.inl h), fun h => hInU.2.2 (Or.inr h)⟩

/-- Any closed set `Z` disjoint from `(S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D`
(such as `Set.range Sph_big.D_sph.disc.framing`) is cleared on Regions 1 & 2 for all `0 < e ≤ e_Z`. -/
theorem cdx25B2_seamFoot_clear_closed
    (D : CdxUltra25SelectedWideBodyData Sel)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {Z : Set M} (hZ_cl : IsClosed Z)
    (hZ_disj : Disjoint ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) Z) :
    let p₀ : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, (0 : ℝ)]
    ∃ e_Z : ℝ, 0 < e_Z ∧
      ∀ {e ell α ψ : ℝ} {v : Euc 2}, 0 < e → e ≤ e_Z → 0 < ell → ell ≤ 1 / 8 →
        ‖v‖ ≤ 1 + 2 * e →
        (WithLp.toLp 2 ![α, ψ] ∈ Metric.closedBall p₀ (5 * ell * e) ∨
          (2 ≤ α ∧ α ≤ s31cMerTubeSeamAlpha ∧ |ψ| ≤ 1 / 8)) →
        (S1.t t.1).torusMap t.2.1
          (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∉ Z := by
  intro p₀
  obtain ⟨_, _, hS2, _⟩ := cdx25B2_sin_seamAlpha_gt_eighth
  let U_Z : Set Euc4 := (S1.t t.1).torusOpenDom t.2.1 ∩ (S1.t t.1).torusMap t.2.1 ⁻¹' Zᶜ
  have hUZ_open : IsOpen U_Z :=
    ((S1.t t.1).htor_cd t.2.1).continuousOn.isOpen_inter_preimage ((S1.t t.1).htor_open t.2.1) hZ_cl.isOpen_compl
  have hMod_UZ : modelPuncturedTorus4D ⊆ U_Z := fun z hz =>
    ⟨(S1.t t.1).htor_dom t.2.1 hz, fun h => Set.disjoint_left.mp hZ_disj ⟨z, hz, rfl⟩ h⟩
  obtain ⟨a_Z, haZ0, haZ_sub⟩ := v0_isCompact_modelPuncturedTorus4D.exists_thickening_subset_open hUZ_open hMod_UZ
  let U_r1 : Set Euc4 := s31cMerTubeChart4D false ⁻¹' U_Z
  have hUr1_open : IsOpen U_r1 := hUZ_open.preimage (s31cMerTubeChart4D_contDiff false).continuous
  have hUr1_disc : euc2ProdToEuc4 '' ({p₀} ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆ U_r1 := by
    rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
    rw [show q = p₀ from hq]
    apply hMod_UZ
    have hpt := (cdx25B2_torusPt_mem_seamFoot (α := s31cMerTubeSeamAlpha) (ψ := 0) (v := v)
      hS2.le le_rfl (by norm_num) (mem_closedBall_zero_iff.mp hv)).1.1
    simpa [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt, p₀] using hpt
  obtain ⟨d_r1, hdr1_0, hdr1_sub⟩ := cdx25B2_prod_box_subset_open p₀ hUr1_open hUr1_disc
  let e_Z : ℝ := min (a_Z / 2) (d_r1 / 2)
  refine ⟨e_Z, lt_min (half_pos haZ0) (half_pos hdr1_0), fun {e ell α ψ v} he0 heZ hell0 hell8 hv hcase => ?_⟩
  have he_a : e < a_Z := by have : e_Z ≤ a_Z / 2 := min_le_left _ _; linarith
  have he_d : 2 * e ≤ d_r1 := by have : e_Z ≤ d_r1 / 2 := min_le_right _ _; linarith
  rcases hcase with hR1 | ⟨hα1, hα2, hψ⟩
  · exact (hdr1_sub ⟨(WithLp.toLp 2 ![α, ψ], v),
      ⟨Metric.closedBall_subset_closedBall (by nlinarith) hR1, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩).2
  · let Θ : BoundaryS1 := ⟨rotAngle2D α torusAntiE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    let Φ : BoundaryS1 := ⟨rotAngle2D ψ torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    obtain ⟨v₀, hv₀, hDist⟩ := r2b_torusThickMap_dist_v_proj (θ := Θ) (φ := Φ) he0.le hv
    have hEq : s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) =
        torusThickMap Θ.1 Φ.1 v := by simp [Θ, Φ, s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]
    rw [hEq]
    exact (haZ_sub (Metric.mem_thickening_iff.mpr
      ⟨_, (cdx25B2_torusPt_mem_seamFoot hα1 hα2 hψ hv₀).1.1, hDist.trans_lt he_a⟩)).2

end SeamFootMargin

#print axioms cdx25B2_torus_full_corridor_euc4
#print axioms cdx25B2_fixedShellObs_subset_noOwnBase_union_retBase
#print axioms cdx25B2_seamFoot_clear_margin
#print axioms cdx25B2_seamFoot_clear_closed

end Poincare4DModern.Core
