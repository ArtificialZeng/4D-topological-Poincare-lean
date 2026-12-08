import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A1B_TopUnpinchAndJoin4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A2_TorusStaircaseAndTurn4D

/-!
# ChildB Wire — Module 04T: Complete Stage-1 Torus Descent-to-Seam Connector (`Cdx25B2RegularAnnulus Euc4`)
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04T_TorusMiddleConnector4D`)

Joins `ChildBWire_04A2.childBWire_torus_staircase_and_turn4D` (4-leg vertical-first staircase +
90° `+α → +r` quarter-turn) with `ChildBWire_04A1B.childBWire_torus_topAdapter4D` (unpinch +
flatten + polar collar) inside the open descent box
`childBWire_descentOpenBox τ φ δ_desc (1 + μ / 4) (1 + ε_s - (1 + d) * ε_t0)` via `cdx25B2_join_annuli`.

Exports ONE single Euclidean `Cdx25B2RegularAnnulus Euc4` connecting:
- inner boundary (`‖u‖ = 1`): `s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit + sgnVal * δ_w * w 1, δ_w * w 0], r_end • u))`
  (matching the outer boundary of `ChildBWire_04S2.childBWire_seamBridge_regularAnnulus4D` with `q_ex = ![α_exit, 0]` and `L_end w = ![sgnVal * w 1, w 0]`),
- outer boundary (`‖u‖ = 3/2`): exact thinned `s2bShellPinched false` departure
  (matching the inner boundary of `Cdx25B_92.cdx25B_actual_sphereClearExit_into_descentReserve`),
with full 4-box corridor containment (`radialDescentBand`, `horizReserve`, `farReserve`, `Box4`)
and strict open-annulus clearance from the wide shell exit `s2bShellPinched false '' {‖v_raw‖ ≤ 1 + d}`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section TorusMiddleConnector

/-- Explicit isometric frame map `L_end w = ![sgnVal * w 1, w 0]` matching the seam-side
inner boundary of `childBWire_torus_staircase_and_turn4D`. -/
def childBWireSeamFrameCLM (sgn : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 ![childBWireSgnVal sgn * w 1, w 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }

lemma childBWireSeamFrameCLM_apply (sgn : Bool) (w : Euc 2) :
    childBWireSeamFrameCLM sgn w = WithLp.toLp 2 ![childBWireSgnVal sgn * w 1, w 0] := rfl

lemma childBWireSeamFrameCLM_norm (sgn : Bool) (w : Euc 2) :
    ‖childBWireSeamFrameCLM sgn w‖ = ‖w‖ := by
  have hsq : ‖childBWireSeamFrameCLM sgn w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [childBWireSeamFrameCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hs := childBWireSgnVal_sq sgn
    linear_combination (w 1 ^ 2) * hs
  nlinarith only [hsq, norm_nonneg (childBWireSeamFrameCLM sgn w), norm_nonneg w]

lemma childBWireSeamFrameCLM_bijective (sgn : Bool) :
    Function.Bijective (childBWireSeamFrameCLM sgn) := by
  refine ⟨fun x y h => ?_, fun y => ⟨WithLp.toLp 2 ![y 1, childBWireSgnVal sgn * y 0], ?_⟩⟩
  · have h0 := congrArg (fun v : Euc 2 => v 0) h
    have h1 := congrArg (fun v : Euc 2 => v 1) h
    simp only [childBWireSeamFrameCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i; fin_cases i
    · exact h1
    · exact mul_left_cancel₀ (childBWireSgnVal_ne_zero sgn) h0
  · ext i; fin_cases i
    · change childBWireSgnVal sgn * (childBWireSgnVal sgn * y 0) = y 0
      rw [← mul_assoc, ← sq, childBWireSgnVal_sq sgn, one_mul]
    · rfl

/-- **Complete Stage-1 Torus Descent-to-Seam Connector (`childBWire_torus_descent_to_seam_connector4D`)**:
Joins `04A2` (`T_stair`) and `04A1B` (`T_topAdapter`) into ONE `Cdx25B2RegularAnnulus Euc4`
with exact seam-side boundary `q_ex + δ_w • childBWireSeamFrameCLM sgn w` and exact wide-shell
top boundary at `(d, σ)`. -/
theorem childBWire_torus_descent_to_seam_connector4D
    {τ φ s ε_s ε_t0 ε_t1 μ τ_m d σ δ_desc e_seam L_push δ_w_max : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ ε_s)
    (hτm0 : 0 < τ_m) (hτm64 : τ_m ≤ 1 / 64)
    (hτ_lo : (3 / 4 : ℝ) * τ_m ≤ τ) (hτ_hi : |τ| ≤ 1 / 16)
    (hφ_hi : |φ| ≤ 1 / 16)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hδdesc0 : 0 < δ_desc) (hδdesc_le : δ_desc ≤ τ_m / 64)
    (hAng : ε_t1 * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < d / 16)
    (he0 : 0 < e_seam) (he_hi : 4 * e_seam < μ / 8)
    (hLp0 : 0 < L_push) (hLp_ang : L_push ≤ s31cMerTubeSeamAngle / 8)
    (hLp_eps : L_push ≤ e_seam / 2)
    (hδwmax0 : 0 < δ_w_max) :
    let R_bot : ℝ := 1 + (5 / 4 : ℝ) * d
    ∃ (α_exit r_end δ_w : ℝ) (T : Cdx25B2RegularAnnulus Euc4),
      s31cMerTubeSeamAlpha + (3 / 4 : ℝ) * L_push ≤ α_exit ∧
      α_exit ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push ∧
      1 + (3 / 2 : ℝ) * e_seam ≤ r_end ∧
      r_end ≤ 1 + 2 * e_seam ∧
      0 < δ_w ∧ δ_w ≤ δ_w_max ∧ δ_w < δ_desc ∧ δ_w ≤ e_seam / 8 ∧ δ_w ≤ L_push / 8 ∧
      (∀ q : attachingRegion,
        T.F (handleToEuc4 q.1) =
          s31cMerTubeChart4D false (euc2ProdToEuc4
            (WithLp.toLp 2 ![α_exit, 0] + δ_w • childBWireSeamFrameCLM sgn q.1.2.1,
             r_end • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        T.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
              q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      (∀ z ∈ T.F '' cdx25B_annulus,
        z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∨
        z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
          δ_w (1 + e_seam / 2) r_end) ∧
      (∀ z ∈ T.F '' cdx25B_openAnnulus,
        (z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∧
          ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0) ∨
        z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
          δ_w (1 + e_seam / 2) r_end ∨
        ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ R_bot ∧
          z = s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
              (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) := by
  intro R_bot
  have hμ16 : μ ≤ 1 / 16 := hμ_le.trans (by linarith [hp.hεs_le])
  have hδdesc16 : δ_desc ≤ 1 / 16 := by linarith
  have hRbot_eq : 1 + (1 + (1 / 4 : ℝ)) * d = R_bot := by dsimp only [R_bot]; ring
  have hRbot_le : R_bot ≤ 2 := by dsimp only [R_bot]; linarith
  have hεt0_le : ε_t0 ≤ ε_s / 16 := by linarith [hp.hεt0_le, hp.hεt1_le]
  have hgap : 1 + μ / 2 < 1 + ε_s - ε_t0 * R_bot := by
    have hprod : ε_t0 * R_bot ≤ ε_s / 8 := by
      have : ε_t0 * R_bot ≤ (ε_s / 16) * 2 :=
        mul_le_mul hεt0_le hRbot_le (by dsimp only [R_bot]; linarith) (by linarith [hp.hεs0])
      linarith
    linarith [hp.hεs0]
  let r_flat : ℝ := (1 + μ / 2 + (1 + ε_s - ε_t0 * R_bot)) / 2
  have hrflat_lo : 1 + μ / 2 < r_flat := by dsimp only [r_flat]; linarith
  have hrflat_hi : r_flat < 1 + ε_s - ε_t0 * R_bot := by dsimp only [r_flat]; linarith
  have hrflat_32 : r_flat ≤ 1 + 1 / 32 := by
    have hnn : 0 ≤ ε_t0 * R_bot := mul_nonneg hp.hεt0_pos.le (by dsimp only [R_bot]; linarith)
    dsimp only [r_flat]; linarith [hp.hεs_le, hμ_le]
  -- 1. Staircase + quarter-turn (`04A2`):
  obtain ⟨α_exit, r_end, δ_w, A_st, hαlo, hαhi, hrlo, hrhi, hδw0, hδwmax, hδw_desc, hδwe, hδwLp,
      hSt_in, hSt_out, hSt_open, hSt_ann⟩ :=
    childBWire_torus_staircase_and_turn4D sgn hμ0 hμ16 hτm0 hτm64 hτ_lo hτ_hi hφ_hi
      hrflat_lo hrflat_32 hδdesc0 hδdesc_le he0 he_hi hLp0 hLp_ang hLp_eps hδwmax0
  -- 2. Top adapter (`04A1B`) with `d_ex = 1/4`, `δ_top = δ_w`:
  have hCos' : (σ / 8) ^ 2 / 2 < min (d / 4) ((1 / 4 : ℝ) * d / 4) := by
    rw [min_eq_right (by linarith)]; linarith
  obtain ⟨A_top, hTop_in, hTop_out, hTop_ann, hTop_open⟩ :=
    childBWire_torus_topAdapter4D (d_ex := 1 / 4) hp sgn hμ0
      (hτ_hi.trans (by norm_num)) (hφ_hi.trans (by norm_num)) hd0 hd16 hσ0 hσ1
      (by norm_num) le_rfl hδdesc0 hδdesc16 hδw0 hδw_desc hrflat_lo
      (by rwa [hRbot_eq]) (by rwa [hRbot_eq]) hPhi hCos'
  -- 3. Join `A_st` and `A_top` inside `V_join := childBWire_descentOpenBox τ φ δ_desc (1 + μ/4) (1 + ε_s - (1 + d)*ε_t0)`:
  let V_join : Set Euc4 := childBWire_descentOpenBox τ φ δ_desc (1 + μ / 4) (1 + ε_s - (1 + d) * ε_t0)
  have hV_open : IsOpen V_join := childBWire_descentOpenBox_isOpen _ _ _ _ _
  have hrflat_lt_top : r_flat < 1 + ε_s - (1 + d) * ε_t0 := by
    have h1 : (1 + d) * ε_t0 < ε_t0 * R_bot := by dsimp only [R_bot]; nlinarith only [hp.hεt0_pos, hd0]
    linarith
  have hSep : Disjoint (A_st.F '' cdx25B_openAnnulus) (A_top.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    linarith [hSt_open z hz1, (hTop_ann z hz2).2]
  have hSeam_V : ∀ q : attachingRegion, A_top.F (handleToEuc4 q.1) ∈ V_join := fun q => by
    rw [hTop_in q]
    have hw0_abs : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1_abs : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hα_lt : |(τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1) - τ| < δ_desc := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul, abs_of_pos hδw0]
      exact (mul_le_of_le_one_right hδw0.le hw1_abs).trans_lt hδw_desc
    have hψ_lt : |(φ + δ_w * q.1.2.1 0) - φ| < δ_desc := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hδw0]
      exact (mul_le_of_le_one_right hδw0.le hw0_abs).trans_lt hδw_desc
    have hα_abs : |τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1| ≤ 1 / 2 := by
      have := abs_add_le ((τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1) - τ) τ
      rw [sub_add_cancel] at this; linarith
    have hψ_abs : |φ + δ_w * q.1.2.1 0| ≤ 1 / 2 := by
      have := abs_add_le ((φ + δ_w * q.1.2.1 0) - φ) φ
      rw [sub_add_cancel] at this; linarith
    have htop2 : 1 + ε_s - (1 + d) * ε_t0 ≤ 2 := by nlinarith only [hp.hεs_le, hp.hεt0_pos, hd0]
    exact childBWire_merTubeChart4D_mem_descentOpenBox (mem_sphere_zero_iff_norm.mp q.2)
      hα_abs hψ_abs hα_lt hψ_lt (by linarith) (by linarith) hrflat_lt_top htop2
  obtain ⟨T, hTin, hTout, hTann, hTopen⟩ :=
    cdx25B2_join_annuli A_st A_top hV_open (fun q => (hSt_out q).trans (hTop_in q).symm) hSep hSeam_V
  have hBand_mono : ∀ {a' b' : ℝ}, 1 + μ / 4 ≤ a' → b' ≤ 1 + ε_s - ε_t0 →
      cdxUltra25_radialDescentBand τ φ δ_desc a' b' ⊆
        cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) :=
    fun ha hb z ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ => ⟨α, ψ, v, h1, h2, ha.trans h3, h4.trans hb, h5⟩
  have hTop_lt_sh : 1 + ε_s - (1 + d) * ε_t0 ≤ 1 + ε_s - ε_t0 := by nlinarith only [hp.hεt0_pos, hd0]
  have hSt_in_fmt : ∀ q : attachingRegion,
      T.F (handleToEuc4 q.1) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_exit, 0] + δ_w • childBWireSeamFrameCLM sgn q.1.2.1, r_end • q.1.1.1)) := by
    intro q
    rw [hTin q, hSt_in q]
    refine congrArg (s31cMerTubeChart4D false) (congrArg euc2ProdToEuc4 (Prod.ext ?_ rfl))
    ext i; fin_cases i
    · change α_exit + childBWireSgnVal sgn * δ_w * q.1.2.1 1 = α_exit + δ_w * (childBWireSgnVal sgn * q.1.2.1 1)
      ring
    · change δ_w * q.1.2.1 0 = 0 + δ_w * q.1.2.1 0; ring
  refine ⟨α_exit, r_end, δ_w, T, hαlo, hαhi, hrlo, hrhi, hδw0, hδwmax, hδw_desc, hδwe, hδwLp,
    hSt_in_fmt, fun q => (hTout q).trans (hTop_out q), ?_, ?_⟩
  · intro z hz
    rcases hTann hz with (hzSt | hzV) | hzTop
    · rcases hSt_ann z hzSt with h1 | h2 | h3 | h4
      · exact Or.inl (hBand_mono le_rfl (hrflat_lt_top.le.trans hTop_lt_sh) h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    · exact Or.inl (hBand_mono le_rfl hTop_lt_sh (childBWire_descentOpenBox_subset hzV).1)
    · exact Or.inl (hBand_mono (by linarith) le_rfl (hTop_ann z hzTop).1)
  · intro z hz
    rcases hTopen hz with (hzSt | hzV) | hzTop
    · rcases hSt_ann z hzSt with h1 | h2 | h3 | h4
      · left
        refine ⟨hBand_mono le_rfl (hrflat_lt_top.le.trans hTop_lt_sh) h1, ?_⟩
        obtain ⟨α, ψ, v, _, _, hva, hvb, rfl⟩ := h1
        have hvn : ‖v‖ < 2 := hvb.trans_lt (by linarith)
        have hv_i (i : Fin 2) : |v i| < 2 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt hvn
        have hI := torusThickInv_leftInverse_open
          (show ‖rotAngle2D α torusAntiE0‖ = 1 by rw [norm_rotAngle2D, norm_torusAntiE0])
          (show ‖rotAngle2D ψ torusBaseE0‖ = 1 by rw [norm_rotAngle2D, norm_torusBaseE0])
          (hv_i 0) (hv_i 1)
        rw [hI.2.2.1]; exact hvb.trans_lt hrflat_lt_top
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · left
      obtain ⟨hb, _, hhi⟩ := childBWire_descentOpenBox_subset hzV
      exact ⟨hBand_mono le_rfl hTop_lt_sh hb, hhi⟩
    · rcases hTop_open z hzTop with hlt | hpol
      · have hzTop_ann : z ∈ A_top.F '' cdx25B_annulus := by
          rcases hzTop with ⟨w, hw, rfl⟩
          exact ⟨w, ⟨hw.1, hw.2.1.le, hw.2.2⟩, rfl⟩
        exact Or.inl ⟨hBand_mono (by linarith) le_rfl (hTop_ann z hzTop_ann).1, hlt⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rwa [hRbot_eq] at hpol))))

end TorusMiddleConnector

#print axioms childBWireSeamFrameCLM_bijective
#print axioms childBWire_torus_descent_to_seam_connector4D

end Poincare4DModern.Core
