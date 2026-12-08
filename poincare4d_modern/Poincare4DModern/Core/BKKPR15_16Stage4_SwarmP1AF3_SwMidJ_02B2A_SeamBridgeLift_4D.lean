import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02B1B_Box4AndVinjMargins_4D

/-!
# Slot 3 Same-`D` Middle Segment `J` — Module SwMidJ_02B2A: Torus Interface & Lifted Seam Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02B2A_SeamBridgeLift_4D`)

Exports `SwMidJTorusConnectorProp`, `swMidJ_shell_exit_mem_parOpenDom`, and
`swMidJ_lift_seamBridge_and_sep`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Torus Connector Interface & Elementary Cone / Domain Helpers -/

section ConnectorInterfaceAndHelpers

/-- Exact Euclidean 4D Stage-1 torus descent-to-seam connector contract matching
`ChildBWire_04T.childBWire_torus_descent_to_seam_connector4D` verbatim. -/
def SwMidJTorusConnectorProp : Prop :=
  ∀ {τ φ s ε_s ε_t0 ε_t1 μ τ_m d σ δ_desc e_seam L_push δ_w_max : ℝ}
    (_hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool),
    0 < μ → μ ≤ ε_s →
    0 < τ_m → τ_m ≤ 1 / 64 →
    (3 / 4 : ℝ) * τ_m ≤ τ → |τ| ≤ 1 / 32 → |φ| ≤ 1 / 64 →
    0 < d → d ≤ 1 / 16 →
    0 < σ → σ ≤ 1 →
    0 < δ_desc → δ_desc ≤ τ_m / 64 →
    ε_t1 * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc →
    σ / 8 < δ_desc →
    (σ / 8) ^ 2 / 2 < d / 16 →
    0 < e_seam → 4 * e_seam < μ / 8 →
    0 < L_push → L_push ≤ s31cMerTubeSeamAngle / 8 → L_push ≤ e_seam / 2 →
    0 < δ_w_max →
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
            (WithLp.toLp 2 ![α_exit, 0] + δ_w • swMidJSeamFrameCLM sgn q.1.2.1,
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
          (2 * δ_w) (1 + e_seam / 2) r_end) ∧
      (∀ z ∈ T.F '' cdx25B_openAnnulus,
        (z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∧
          ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0) ∨
        z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
        z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
          (2 * δ_w) (1 + e_seam / 2) r_end ∨
        ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ R_bot ∧
          z = s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
            (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
              (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0)))

/-- Forward-cone stability under convex segments and small perturbations. -/
private lemma swMidJ_cone_segment_and_perturb
    {a u₁ u₂ c p : Euc 2} {z_s : BoundaryS1} {θ_sec m_cone ρ : ℝ}
    (hθ0 : 0 < θ_sec) (hθ1 : θ_sec ≤ 1 / 4) (hm0 : 0 < m_cone)
    (h1_in : m_cone ≤ inner ℝ z_s.1 (u₁ - a))
    (h1_cone : 2 * θ_sec * ‖u₁ - a‖ ≤ inner ℝ z_s.1 (u₁ - a))
    (h2_in : m_cone ≤ inner ℝ z_s.1 (u₂ - a))
    (h2_cone : 2 * θ_sec * ‖u₂ - a‖ ≤ inner ℝ z_s.1 (u₂ - a))
    (hc : c ∈ segment ℝ u₁ u₂)
    (hdist : ‖p - c‖ ≤ ρ) (hρ : 4 * ρ ≤ m_cone) :
    (3 / 4 : ℝ) * m_cone ≤ inner ℝ z_s.1 (p - a) ∧
    0 < ‖p - a‖ ∧
    θ_sec * ‖p - a‖ ≤ inner ℝ z_s.1 (p - a) := by
  rcases hc with ⟨s, t, hs, ht, hst, rfl⟩
  have hca : s • u₁ + t • u₂ - a = s • (u₁ - a) + t • (u₂ - a) := by
    have : a = (s + t) • a := by rw [hst, one_smul]
    conv_lhs => rw [this]
    module
  have hc_in : m_cone ≤ inner ℝ z_s.1 (s • u₁ + t • u₂ - a) := by
    rw [hca, inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left h1_in hs
    have h2 := mul_le_mul_of_nonneg_left h2_in ht
    nlinarith only [h1, h2, hst]
  have hc_cone : 2 * θ_sec * ‖s • u₁ + t • u₂ - a‖ ≤ inner ℝ z_s.1 (s • u₁ + t • u₂ - a) := by
    rw [hca, inner_add_right, inner_smul_right, inner_smul_right]
    have htri : ‖s • (u₁ - a) + t • (u₂ - a)‖ ≤ s * ‖u₁ - a‖ + t * ‖u₂ - a‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul s (u₁ - a), norm_smul t (u₂ - a), Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    have h1 := mul_le_mul_of_nonneg_left h1_cone hs
    have h2 := mul_le_mul_of_nonneg_left h2_cone ht
    nlinarith only [h1, h2, mul_le_mul_of_nonneg_left htri (by linarith : (0 : ℝ) ≤ 2 * θ_sec)]
  have hdiff_in : |inner ℝ z_s.1 (p - (s • u₁ + t • u₂))| ≤ ρ := by
    calc |inner ℝ z_s.1 (p - (s • u₁ + t • u₂))|
        ≤ ‖z_s.1‖ * ‖p - (s • u₁ + t • u₂)‖ := abs_real_inner_le_norm _ _
      _ = ‖p - (s • u₁ + t • u₂)‖ := by rw [norm_eq_one_of_boundaryS1 z_s, one_mul]
      _ ≤ ρ := hdist
  have hpin_eq : inner ℝ z_s.1 (p - a) =
      inner ℝ z_s.1 (s • u₁ + t • u₂ - a) + inner ℝ z_s.1 (p - (s • u₁ + t • u₂)) := by
    rw [← inner_add_right]; congr 1; abel
  have hpin_lo : (3 / 4 : ℝ) * m_cone ≤ inner ℝ z_s.1 (p - a) := by
    linarith [hpin_eq, (abs_le.mp hdiff_in).1, hc_in, hρ]
  have hp_pos : 0 < ‖p - a‖ := by
    have h1 : inner ℝ z_s.1 (p - a) ≤ ‖z_s.1‖ * ‖p - a‖ := real_inner_le_norm _ _
    rw [norm_eq_one_of_boundaryS1 z_s, one_mul] at h1
    linarith
  have hnorm_p : ‖p - a‖ ≤ ‖s • u₁ + t • u₂ - a‖ + ρ := by
    have h1 := norm_add_le (s • u₁ + t • u₂ - a) (p - (s • u₁ + t • u₂))
    rw [show (s • u₁ + t • u₂ - a) + (p - (s • u₁ + t • u₂)) = p - a by abel] at h1
    linarith
  refine ⟨hpin_lo, hp_pos, ?_⟩
  have h1 : θ_sec * ‖p - a‖ ≤ θ_sec * ‖s • u₁ + t • u₂ - a‖ + θ_sec * ρ := by nlinarith only [hnorm_p, hθ0]
  have h2 : θ_sec * ‖s • u₁ + t • u₂ - a‖ ≤ (1 / 2 : ℝ) * inner ℝ z_s.1 (s • u₁ + t • u₂ - a) := by linarith
  have h3 : (1 + θ_sec) * ρ ≤ (1 / 2 : ℝ) * m_cone := by nlinarith only [hθ1, hρ, norm_nonneg (p - (s • u₁ + t • u₂)), hdist]
  linarith [hpin_eq, (abs_le.mp hdiff_in).1, hc_in, h1, h2, h3]

/-- Any exit-ring point `torusThickMap (rotAngle2D α torusAntiE0) u (R • rotAngle2D β torusAntiE0)`
with `|α| ≤ 1/8`, `‖u‖ = 1`, `0 ≤ R < 2` lies in `swarmParTorusOpenDom`. -/
lemma swMidJ_shell_exit_mem_parOpenDom
    {u : Euc 2} {α β R : ℝ} (hu : ‖u‖ = 1) (hα : |α| ≤ 1 / 8) (hR0 : 0 ≤ R) (hR2 : R < 2) :
    torusThickMap (rotAngle2D α torusAntiE0) u (R • rotAngle2D β torusAntiE0) ∈ swarmParTorusOpenDom := by
  have hθ : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv_norm : ‖R • rotAngle2D β torusAntiE0‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg hR0, norm_rotAngle2D, norm_torusAntiE0, mul_one]
  have hv0 : |(R • rotAngle2D β torusAntiE0) 0| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)).trans_eq hv_norm).trans_lt hR2
  have hv1 : |(R • rotAngle2D β torusAntiE0) 1| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (1 : Fin 2)).trans_eq hv_norm).trans_lt hR2
  have hInv := torusThickInv_leftInverse_open hθ hu hv0 hv1
  refine ⟨hInv.2.2.2, ?_⟩
  rw [hInv.1]
  have hcos : 0 ≤ Real.cos α := (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp hα).1, Real.pi_gt_three],
     by linarith [(abs_le.mp hα).2, Real.pi_gt_three]⟩).le
  have hnorm_sq : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
    rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, sub_zero]
    linarith [Real.cos_sq_add_sin_sq α,
      show (-Real.cos α - 1) ^ 2 + (-Real.sin α) ^ 2 =
        (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 + 2 * Real.cos α by ring]
  nlinarith only [hnorm_sq, hcos, sq_nonneg ‖torusThickInvPhi (torusThickMap (rotAngle2D α torusAntiE0) u (R • rotAngle2D β torusAntiE0)) - torusBaseE0‖]

end ConnectorInterfaceAndHelpers

/-! ## Section 2: Lifted Seam Bridge `B_seam` & 3-Region `Box4` Separation -/

section LiftedSeamBridge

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

set_option maxHeartbeats 3500000 in
/-- Lifts the Euclidean seam bridge `C` through `F_base` on `U_nat` to `B_seam : Cdx25B2RegularAnnulus M`,
verifying containment in `F_base '' D_box ⊆ J.Room t`, forward-cone clearance of `directChildCarrierObs`,
`Kobs ∪ Zexact`, `Set.range Sph`, `A_flip ⊥ B_seam`, and 3-region `B_seam (open) ⊥ Box4`. -/
theorem swMidJ_lift_seamBridge_and_sep
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (J.D.B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1)
    {U_nat W_tr : Set Euc4} {Φ_tr : Euc4 → Euc4}
    {δ_0 ε_0 c_A M_T M_st κ_sec r_half ε_sec δ_in : ℝ}
    {U_far4 : Set M} {d_box src : ℝ} {a_exit : Euc 2} {δ_out R_out : ℝ}
    (A : Cdx25B2RegularAnnulus M)
    {e_box4 ell e_seam L_push α_exit r_end δ_w δ_tor : ℝ}
    {flipW : Bool} (L_end : Euc 2 →L[ℝ] Euc 2) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖)
    (C : Cdx25B2RegularAnnulus Euc4)
    (hUnat_open : IsOpen U_nat)
    (hUnat_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1)) U_nat)
    (hUnat_bij : ∀ q ∈ U_nat, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1) q) ∘
        (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
          (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1)) q))
    (hUnat_inj : Set.InjOn
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1)) U_nat)
    (hWtr_open : IsOpen W_tr) (hΦ_cd : ContDiffOn ℝ ∞ Φ_tr W_tr) (hΦ_inj : Set.InjOn Φ_tr W_tr)
    (hΦ_compat : ∀ q ∈ W_tr, Φ_tr q ∈ U_nat ∧
      (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1) (Φ_tr q) =
      (S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 (s31cMerTubeChart4D false q))
    (hΦ_seam : ∀ v ∈ ClosedD2,
      Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)) =
        euc2ProdToEuc4 ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
          (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
            (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
          (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
            (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1, v))
    (hδ0 : 0 < δ_0) (hε0 : 0 < ε_0) (hcA : 0 < c_A) (hMT1 : 1 ≤ M_T) (hMst1 : 1 ≤ M_st) (hκ0 : 0 < κ_sec)
    (hBox_Wtr : childBAnnProdBox (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) (2 * δ_0) (1 + 2 * ε_0) ⊆ W_tr)
    (hHess : ∀ q ∈ childBAnnProdBox (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) δ_0 (1 + ε_0),
      ‖fderiv ℝ (fderiv ℝ Φ_tr) q‖ ≤ M_T)
    (hDeriv_est : ∀ q_1 ∈ Metric.closedBall (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]) δ_0,
      ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
        ‖euc4FstCLM.comp ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4)‖ ≤
          M_T * (‖q_1 - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_1, v))) -
          ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
            (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
              (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1)‖ ≤
          2 * M_T * (‖q_1 - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + (max 0 (‖v‖ - 1)) ^ 2) ∧
        ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q_1, v))) - v‖ ≤
          2 * M_T * (‖q_1 - WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]‖ + (max 0 (‖v‖ - 1)) ^ 2))
    (hκ_bd : ∀ v ∈ ClosedD2,
      κ_sec ≤ inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)))
        (childBAnnInl4 (WithLp.toLp 2 ![1, 0]))))
        (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1 ∧
      inner ℝ (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0], v)))
        (childBAnnInl4 (WithLp.toLp 2 ![0, 1]))))
        (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1 = 0)
    (hForward : ∀ u : Euc 2, 0 < ‖u - ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
        (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
        (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1)‖ →
      ‖u - ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
        (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
        (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1)‖ ≤ r_half →
      (min (1 / 2 : ℝ) (κ_sec / (6 * M_T)) / 2) *
        ‖u - ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
          (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
            (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
          (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
            (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1)‖ ≤
        inner ℝ (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1
          (u - ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
            (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
            (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
              (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
            (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
              (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1)) →
      ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_sec →
        (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
          (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1) (euc2ProdToEuc4 (u, v)) ∉
            S1.B.swarmRetainedBase S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1 ∧
        (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
          (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1) (euc2ProdToEuc4 (u, v)) ∉
            (S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap
              (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 '' modelPuncturedTorus4D)
    (hδin0 : 0 < δ_in) (hδin_δ0 : δ_in ≤ δ_0 / 2) (hδin_κ : δ_in ≤ κ_sec / (4 * M_T))
    (hdbox0 : 0 < d_box) (hdbox_rh : d_box ≤ r_half / 2) (hdbox_εs : d_box ≤ ε_sec / 2) (hdbox_ε0 : d_box ≤ ε_0 / 2)
    (hDbox_Unat : childBAnnProdBox ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
        (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
        (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1)
      d_box (1 + d_box) ⊆ U_nat)
    (hDbox_Room : (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
      (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1) ''
      childBAnnProdBox ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
        (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
        (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1)
      d_box (1 + d_box) ⊆ J.Room (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1))
    (hDbox_fixed : Disjoint ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
      (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1) ''
      childBAnnProdBox ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
        (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
        (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1)
      d_box (1 + d_box)) (cdx25B2_seamFixedObs J.D.B (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1 Sph))
    (hDbox_oth : Disjoint ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
      (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1) ''
      childBAnnProdBox ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
        (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
        (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1)
      d_box (1 + d_box))
      (⋃ m : {m : Fin (S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).g //
        m ≠ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1},
        (S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap m.1 '' modelPuncturedTorus4D))
    (hDbox_far4 : Disjoint ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
      (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1) ''
      childBAnnProdBox ((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
        (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
        (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1)
      d_box (1 + d_box)) U_far4)
    (hsrc0 : 0 < src) (hsrc_lt : src < d_box / 2) (hδout0 : 0 < δ_out) (hRout1 : 1 < R_out)
    (hRout_dbox : R_out < 1 + d_box / 2)
    (hFaceBall : ∀ w : Euc 2, ‖w‖ ≤ 1 → a_exit + δ_out • w ∈ Metric.ball
      (((S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).u
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 +
        (S1.δ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).1
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 •
        (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1) +
        src • (((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).seamParam
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1).symm (s31cMerTubeSeamPt false)).1)
      (src / 4))
    (hA_open : A.F '' cdx25B_openAnnulus ⊆
      (S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1) ''
        (U_nat ∩ {q | R_out < ‖(euc4ToEuc2Prod q).2‖}))
    (hFar4_box : ∀ α ψ : ℝ, ∀ v : Euc 2,
      (2 : ℝ) ≤ α → α ≤ s31cMerTubeSeamAlpha - δ_in → |ψ| ≤ e_box4 / 2 →
      1 ≤ ‖v‖ → ‖v‖ ≤ 1 + e_box4 →
      (S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1
        (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∈ U_far4)
    (he4_pos : 0 < e_box4) (hell0 : 0 < ell) (hell4 : ell ≤ 1 / 4) (hell_MT : ell ≤ 1 / (128 * M_T))
    (he0 : 0 < e_seam) (hLp_eq : L_push = ell * e_seam)
    (h4e_Rout : 1 + 4 * e_seam < R_out) (h2e_e4 : 2 * e_seam ≤ e_box4) (h2e_ε0 : 2 * e_seam ≤ ε_0)
    (hLp_δ0 : (5 / 4 : ℝ) * L_push ≤ δ_0 / 2)
    (he_ell : e_seam ≤ ell / 64) (he_κell : e_seam ≤ κ_sec * ell / (88 * M_T))
    (he_κMT : e_seam ≤ κ_sec / (8 * M_T)) (he_MstMT : e_seam ≤ 1 / (1024 * M_st * M_T))
    (h3MT_src : 3 * M_T * ell * e_seam ≤ src / 2) (h3MT_dbox : 3 * M_T * ell * e_seam ≤ d_box / 4)
    (hκell_src : (1 / 2 : ℝ) * κ_sec * ell * e_seam ≤ (3 / 4 : ℝ) * src)
    (hα_lo : s31cMerTubeSeamAlpha + (3 / 4 : ℝ) * L_push ≤ α_exit)
    (hα_hi : α_exit ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push)
    (hrend_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end) (hrend_hi : r_end ≤ 1 + 2 * e_seam)
    (hδw0 : 0 < δ_w) (hδw_Lp : δ_w ≤ L_push / 8) (hδw_e : δ_w ≤ e_seam / 8)
    (hδtor0 : 0 < δ_tor) (hδtor_le : δ_tor ≤ δ_w)
    (hδtor_cone : δ_tor ≤ κ_sec * ell * e_seam / (32 * M_T))
    (hδtor_eMT : δ_tor ≤ e_seam / (32 * M_T))
    (hδtor_dbox : 2 * M_T * δ_tor ≤ d_box / 8)
    (hC_in : ∀ q : attachingRegion, C.F (handleToEuc4 q.1) =
      euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1))
    (hC_out : ∀ q : attachingRegion, C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      Φ_tr (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0] + δ_tor • L_end q.1.2.1, r_end • q.1.1.1)))
    (hC_ann : ∀ y ∈ C.F '' cdx25B_annulus,
      let q_ex : Euc 2 := WithLp.toLp 2 ![α_exit, 0]
      let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
      let r_mid_1 : ℝ := 1 + 3 * e_seam
      let r_mid : ℝ := 1 + 4 * e_seam
      let p := euc4ToEuc2Prod y
      ‖p.2‖ ≤ R_out ∧
      r_end - (2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor) ≤ ‖p.2‖ ∧
      ((r_mid ≤ ‖p.2‖ ∧ p.1 ∈ Metric.closedBall a_exit δ_out) ∨
       (r_mid_1 < ‖p.2‖ ∧
         ∃ v_m : Euc 2, ‖v_m‖ = r_mid ∧
           ∃ c ∈ segment ℝ a_exit (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v_m)))),
             ‖p.1 - c‖ ≤ 2 * M_T * δ_tor) ∨
       (∃ v_z : Euc 2, r_end ≤ ‖v_z‖ ∧ ‖v_z‖ ≤ r_mid ∧
         ‖p.1 - euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor ∧
         ‖p.2 - v_z‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor ∧
         ‖p.2‖ ≤ r_mid)))
    (hC_open : ∀ y ∈ C.F '' cdx25B_openAnnulus,
      let q_ex : Euc 2 := WithLp.toLp 2 ![α_exit, 0]
      let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
      let r_mid_1 : ℝ := 1 + 3 * e_seam
      let r_mid : ℝ := 1 + 4 * e_seam
      let p := euc4ToEuc2Prod y
      r_mid_1 < ‖p.2‖ ∨
      (∃ v_z : Euc 2, r_end + (r_mid_1 - r_end) / 4 < ‖v_z‖ ∧ ‖v_z‖ ≤ r_mid ∧
        ‖p.1 - euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v_z)))‖ ≤ 2 * M_T * δ_tor ∧
        ‖p.2 - v_z‖ ≤ 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor) ∨
      (∃ v_z w : Euc 2, r_end < ‖v_z‖ ∧ ‖v_z‖ ≤ r_end + (r_mid_1 - r_end) / 4 ∧ ‖w‖ ≤ 1 ∧
        y = Φ_tr (euc2ProdToEuc4 (q_ex + δ_tor • L_end w, v_z)))) :
    let p : S2BPuncIdx Sel := ⟨x, (J.D.B.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let z_s : BoundaryS1 := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a : Euc 2 := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
    let F_base : Euc4 → M := (S1.B.base t.1).F (S1.ρ t.1)
    let Box4 : Set Euc4 :=
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end
    ∃ B_seam : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, B_seam.F (handleToEuc4 q.1) =
        F_base (euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1))) ∧
      (∀ q : attachingRegion, B_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_exit, 0] + δ_tor • L_end q.1.2.1, r_end • q.1.1.1)))) ∧
      B_seam.F '' cdx25B_annulus ⊆ F_base '' childBAnnProdBox a d_box (1 + d_box) ∧
      B_seam.F '' cdx25B_annulus ⊆ J.Room t ∧
      Disjoint (A.F '' cdx25B_openAnnulus) (B_seam.F '' cdx25B_annulus) ∧
      Disjoint (B_seam.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs J.D.B x) ∧
      Disjoint (B_seam.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (B_seam.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
      Disjoint (B_seam.F '' cdx25B_openAnnulus) ((S1.t t.1).torusMap t.2.1 '' Box4) := by
  intro p t z_s a F_base Box4
  let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  let q_ex : Euc 2 := WithLp.toLp 2 ![α_exit, 0]
  let r_mid_1 : ℝ := 1 + 3 * e_seam
  let r_mid : ℝ := 1 + 4 * e_seam
  let θ_sec : ℝ := min (1 / 2 : ℝ) (κ_sec / (6 * M_T)) / 2
  let m_cone : ℝ := (1 / 2 : ℝ) * κ_sec * ell * e_seam
  have hMT_pos : 0 < M_T := by linarith
  have hθ0 : 0 < θ_sec := half_pos (lt_min (by norm_num) (div_pos hκ0 (by linarith)))
  have hθ1 : θ_sec ≤ 1 / 4 := by dsimp only [θ_sec]; linarith [min_le_left (1 / 2 : ℝ) (κ_sec / (6 * M_T))]
  have hθ_κ : 2 * θ_sec ≤ κ_sec / (6 * M_T) := by dsimp only [θ_sec]; linarith [min_le_right (1 / 2 : ℝ) (κ_sec / (6 * M_T))]
  have hm0 : 0 < m_cone := by dsimp only [m_cone]; positivity
  have hqex_dist : ‖q_ex - p_0‖ = α_exit - s31cMerTubeSeamAlpha := by
    have hsq : ‖q_ex - p_0‖ ^ 2 = (α_exit - s31cMerTubeSeamAlpha) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q_ex, p_0, Real.norm_eq_abs, sq_abs]
    nlinarith only [hsq, norm_nonneg (q_ex - p_0), hα_lo, show 0 < L_push by rw [hLp_eq]; positivity]
  have hqex_ball : q_ex ∈ Metric.closedBall p_0 δ_0 := by
    rw [Metric.mem_closedBall, dist_eq_norm, hqex_dist]; linarith [hα_hi, hLp_δ0, hδ0]
  have hLp_pos : 0 < L_push := by rw [hLp_eq]; positivity
  -- Forward-cone bounds for any `u ∈ closedBall a_exit δ_out`:
  have hBall_cone : ∀ u ∈ Metric.closedBall a_exit δ_out,
      ‖u - a‖ ≤ d_box ∧ (3 / 4 : ℝ) * src ≤ inner ℝ z_s.1 (u - a) ∧
      2 * θ_sec * ‖u - a‖ ≤ inner ℝ z_s.1 (u - a) := fun u hu => by
    have hmem : u ∈ Metric.ball (a + src • z_s.1) (src / 4) := by
      have hw : ‖δ_out⁻¹ • (u - a_exit)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδout0.le)]
        have hd : ‖u - a_exit‖ ≤ δ_out := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
        exact (inv_mul_le_iff₀ hδout0).mpr (by linarith)
      have heq : a_exit + δ_out • (δ_out⁻¹ • (u - a_exit)) = u := by
        rw [smul_smul, mul_inv_cancel₀ hδout0.ne', one_smul, add_sub_cancel]
      rw [← heq]; exact hFaceBall _ hw
    have hd : ‖(u - a) - src • z_s.1‖ < src / 4 := by
      have := Metric.mem_ball.mp hmem; rw [dist_eq_norm] at this
      rwa [show u - (a + src • z_s.1) = (u - a) - src • z_s.1 by abel] at this
    have hnorm_u : ‖u - a‖ < (5 / 4 : ℝ) * src := by
      have htri := norm_add_le (src • z_s.1) ((u - a) - src • z_s.1)
      rw [add_sub_cancel, norm_smul, Real.norm_of_nonneg hsrc0.le, norm_eq_one_of_boundaryS1 z_s, mul_one] at htri
      linarith
    have hinn : (3 / 4 : ℝ) * src < inner ℝ z_s.1 (u - a) := by
      have h1 : inner ℝ z_s.1 (u - a) = src + inner ℝ z_s.1 ((u - a) - src • z_s.1) := by
        have : u - a = src • z_s.1 + ((u - a) - src • z_s.1) := by abel
        conv_lhs => rw [this]
        rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_one_of_boundaryS1 z_s]; ring
      have h2 : |inner ℝ z_s.1 ((u - a) - src • z_s.1)| < src / 4 := by
        calc |inner ℝ z_s.1 ((u - a) - src • z_s.1)|
            ≤ ‖z_s.1‖ * ‖(u - a) - src • z_s.1‖ := abs_real_inner_le_norm _ _
          _ = ‖(u - a) - src • z_s.1‖ := by rw [norm_eq_one_of_boundaryS1 z_s, one_mul]
          _ < src / 4 := hd
      linarith [h1, (abs_le.mp h2.le).1]
    exact ⟨by linarith [hnorm_u, hsrc_lt], hinn.le, by nlinarith only [hnorm_u, hinn, hθ1, hsrc0, norm_nonneg (u - a)]⟩
  -- Forward-cone bounds for `T₁(q_ex, v)` whenever `1 ≤ ‖v‖ ≤ r_mid`:
  have hT1_cone : ∀ v : Euc 2, 1 ≤ ‖v‖ → ‖v‖ ≤ r_mid →
      ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v))) - a‖ ≤ 3 * M_T * ell * e_seam ∧
      m_cone ≤ inner ℝ z_s.1 (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v))) - a) ∧
      2 * θ_sec * ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v))) - a‖ ≤
        inner ℝ z_s.1 (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v))) - a) := fun v hv1 hv2 => by
    have hv_ball : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) :=
      mem_closedBall_zero_iff.mpr (by dsimp only [r_mid] at hv2; linarith [h4e_Rout, hRout_dbox, hdbox_ε0])
    have hnorm_T1 : ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v))) - a‖ ≤ 3 * M_T * ell * e_seam := by
      have h1 := (hDeriv_est q_ex hqex_ball v hv_ball).2.1
      rw [max_eq_right (by linarith), hqex_dist] at h1
      have h2 : (‖v‖ - 1) ^ 2 ≤ 16 * e_seam ^ 2 := by dsimp only [r_mid] at hv2; nlinarith only [hv1, hv2, he0]
      have h3 : 16 * e_seam ^ 2 ≤ (1 / 4 : ℝ) * ell * e_seam := by nlinarith only [he_ell, he0]
      have h4 : α_exit - s31cMerTubeSeamAlpha + (‖v‖ - 1) ^ 2 ≤ (3 / 2 : ℝ) * ell * e_seam := by
        rw [hLp_eq] at hα_hi; linarith
      exact h1.trans (by nlinarith only [hMT_pos, h4])
    have hFwd := (swMidJ_seam_T1_inner_bounds hWtr_open hΦ_cd hδ0 hε0 hMT1 hBox_Wtr hΦ_seam hHess
      (fun q₁ hq₁ v₁ hv₁ => (hDeriv_est q₁ hq₁ v₁ hv₁).1) hκ_bd hqex_ball hv1
      (mem_closedBall_zero_iff.mp hv_ball)).1 (by linarith [hα_lo, hLp_pos])
    have herr_le : M_T * ‖q_ex - p_0‖ ^ 2 + M_T * (‖q_ex - p_0‖ + (‖v‖ - 1)) * (‖v‖ - 1) ≤
        (1 / 4 : ℝ) * κ_sec * ell * e_seam := by
      have h1 : ‖q_ex - p_0‖ ≤ (5 / 4 : ℝ) * ell * e_seam := by rw [hqex_dist, ← hLp_eq]; linarith
      have hsq1 : ‖q_ex - p_0‖ ^ 2 ≤ 2 * e_seam ^ 2 := by
        have h' : ‖q_ex - p_0‖ ≤ e_seam := by nlinarith only [h1, hell4, he0]
        nlinarith only [h', norm_nonneg (q_ex - p_0), he0]
      have hsq2 : (‖q_ex - p_0‖ + (‖v‖ - 1)) * (‖v‖ - 1) ≤ 20 * e_seam ^ 2 := by
        have h' : ‖q_ex - p_0‖ ≤ e_seam := by nlinarith only [h1, hell4, he0]
        dsimp only [r_mid] at hv2
        nlinarith only [h', hv1, hv2, norm_nonneg (q_ex - p_0), he0]
      have h22 : 22 * M_T * e_seam ^ 2 ≤ (1 / 4 : ℝ) * κ_sec * ell * e_seam := by
        have hbd : 88 * M_T * e_seam ≤ κ_sec * ell := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 88 * M_T)).mp he_κell; linarith
        nlinarith only [hbd, he0]
      nlinarith only [hsq1, hsq2, h22, hMT_pos]
    have hin_lo : m_cone ≤ inner ℝ z_s.1 (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v))) - a) := by
      have hmain : (3 / 4 : ℝ) * κ_sec * ell * e_seam ≤ κ_sec * (α_exit - s31cMerTubeSeamAlpha) := by
        rw [hLp_eq] at hα_lo; nlinarith only [hκ0, hα_lo]
      dsimp only [m_cone]; linarith [hFwd, herr_le, hmain]
    refine ⟨hnorm_T1, hin_lo, ?_⟩
    have hprod : 2 * θ_sec * (3 * M_T * ell * e_seam) ≤ m_cone := by
      have h1 : 2 * θ_sec * (3 * M_T) ≤ κ_sec / 2 := by
        have h2 : (κ_sec / (6 * M_T)) * (3 * M_T) = κ_sec / 2 := by field_simp [hMT_pos.ne']; ring
        nlinarith only [hθ_κ, h2, hMT_pos]
      dsimp only [m_cone]
      have hnn : 0 ≤ ell * e_seam := by positivity
      have := mul_le_mul_of_nonneg_right h1 hnn
      linarith
    have hmul := mul_le_mul_of_nonneg_left hnorm_T1 (by linarith : (0 : ℝ) ≤ 2 * θ_sec)
    linarith
  -- Error bound `2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1)^2) + M_T * δ_tor < (1/8) * e_seam`:
  have hBC_err : 2 * M_T * (‖q_ex - p_0‖ + (r_mid - 1) ^ 2) + M_T * δ_tor ≤ (1 / 8 : ℝ) * e_seam := by
    have h1 : 2 * M_T * ‖q_ex - p_0‖ ≤ (5 / 256 : ℝ) * e_seam := by
      rw [hqex_dist]; rw [hLp_eq] at hα_hi
      have h' : M_T * ell ≤ 1 / 128 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * M_T)).mp hell_MT; linarith
      nlinarith only [hα_hi, mul_le_mul_of_nonneg_right h' he0.le, hMT_pos]
    have h2 : 2 * M_T * (r_mid - 1) ^ 2 ≤ (1 / 32 : ℝ) * e_seam := by
      have hr : r_mid - 1 = 4 * e_seam := by dsimp only [r_mid]; ring
      rw [hr]
      have h' : 1024 * M_T * e_seam ≤ 1 := by
        have h'' : 1024 * M_st * M_T * e_seam ≤ 1 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1024 * M_st * M_T)).mp he_MstMT; linarith
        nlinarith only [h'', hMst1, mul_pos hMT_pos he0]
      nlinarith only [h', he0]
    have h3 : M_T * δ_tor ≤ (1 / 32 : ℝ) * e_seam := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * M_T)).mp hδtor_eMT; linarith
    linarith
  -- Every point `y ∈ C.F '' cdx25B_annulus` lies in `childBAnnProdBox a d_box (1 + d_box)` and in the forward cone:
  have hC_prop : ∀ y ∈ C.F '' cdx25B_annulus,
      let q := euc4ToEuc2Prod y
      y ∈ childBAnnProdBox a d_box (1 + d_box) ∧
      1 < ‖q.2‖ ∧ ‖q.2‖ ≤ R_out ∧
      (3 / 4 : ℝ) * m_cone ≤ inner ℝ z_s.1 (q.1 - a) ∧
      0 < ‖q.1 - a‖ ∧ θ_sec * ‖q.1 - a‖ ≤ inner ℝ z_s.1 (q.1 - a) := fun y hy => by
    obtain ⟨hhi, hlo, hzones⟩ := hC_ann y hy
    have hp2_gt1 : 1 < ‖(euc4ToEuc2Prod y).2‖ := by linarith [hlo, hrend_lo, hBC_err, he0]
    have hρ_cone : 4 * (2 * M_T * δ_tor) ≤ m_cone := by
      have h1 : 32 * M_T * δ_tor ≤ κ_sec * ell * e_seam := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * M_T)).mp hδtor_cone; linarith
      dsimp only [m_cone]; linarith
    have hq1_cone : ‖(euc4ToEuc2Prod y).1 - a‖ ≤ d_box ∧
        (3 / 4 : ℝ) * m_cone ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod y).1 - a) ∧
        0 < ‖(euc4ToEuc2Prod y).1 - a‖ ∧
        θ_sec * ‖(euc4ToEuc2Prod y).1 - a‖ ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod y).1 - a) := by
      rcases hzones with ⟨_, hball⟩ | ⟨_, v_m, hvm, c, hc, hpc⟩ | ⟨v_z, hvz1, hvz2, hp1, _, _⟩
      · obtain ⟨hnb, hin, hco⟩ := hBall_cone (euc4ToEuc2Prod y).1 hball
        have hin' : m_cone ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod y).1 - a) := by
          dsimp only [m_cone]; linarith [hin, hκell_src]
        have hpos : 0 < ‖(euc4ToEuc2Prod y).1 - a‖ := by
          have h1 := real_inner_le_norm z_s.1 ((euc4ToEuc2Prod y).1 - a)
          rw [norm_eq_one_of_boundaryS1 z_s, one_mul] at h1; linarith
        exact ⟨hnb, by linarith [hin', hm0], hpos, by linarith [hco, mul_nonneg hθ0.le (norm_nonneg ((euc4ToEuc2Prod y).1 - a))]⟩
      · obtain ⟨hnb1, hin1, hco1⟩ := hBall_cone a_exit (mem_closedBall_self hδout0.le)
        obtain ⟨hnb2, hin2, hco2⟩ := hT1_cone v_m (by rw [hvm]; dsimp only [r_mid]; linarith) (by rw [hvm])
        have hin1' : m_cone ≤ inner ℝ z_s.1 (a_exit - a) := by dsimp only [m_cone]; linarith [hin1, hκell_src]
        obtain ⟨hpi, hppos, hpcone⟩ := swMidJ_cone_segment_and_perturb hθ0 hθ1 hm0 hin1' hco1 hin2 hco2 hc hpc hρ_cone
        have hnb_c : ‖c - a‖ ≤ (5 / 8 : ℝ) * d_box := by
          rcases hc with ⟨s, t', hs, ht', hst, rfl⟩
          have hca : s • a_exit + t' • euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v_m))) - a =
              s • (a_exit - a) + t' • (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v_m))) - a) := by
            have : a = (s + t') • a := by rw [hst, one_smul]
            conv_lhs => rw [this]; module
          rw [hca]
          have htri : ‖s • (a_exit - a) + t' • (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v_m))) - a)‖ ≤
              s * ‖a_exit - a‖ + t' * ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v_m))) - a‖ := by
            refine (norm_add_le _ _).trans ?_; rw [norm_smul s (a_exit - a), norm_smul t' _, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht']
          have hae_le : ‖a_exit - a‖ ≤ (5 / 8 : ℝ) * d_box := by
            have h1 := Metric.mem_ball.mp (by
              have := hFaceBall 0 (by simp); rwa [smul_zero, add_zero] at this)
            rw [dist_eq_norm, show a_exit - (a + src • z_s.1) = (a_exit - a) - src • z_s.1 by abel] at h1
            have htri2 := norm_add_le (src • z_s.1) ((a_exit - a) - src • z_s.1)
            rw [add_sub_cancel, norm_smul, Real.norm_of_nonneg hsrc0.le, norm_eq_one_of_boundaryS1 z_s, mul_one] at htri2
            linarith [htri2, h1, hsrc_lt]
          nlinarith only [htri, hae_le, hnb2, h3MT_dbox, hst, hs, ht', hdbox0]
        have hnb_p : ‖(euc4ToEuc2Prod y).1 - a‖ ≤ d_box := by
          have htri := norm_add_le (c - a) ((euc4ToEuc2Prod y).1 - c)
          rw [show (c - a) + ((euc4ToEuc2Prod y).1 - c) = (euc4ToEuc2Prod y).1 - a by abel] at htri
          linarith [htri, hnb_c, hpc, hδtor_dbox]
        exact ⟨hnb_p, hpi, hppos, hpcone⟩
      · obtain ⟨hnb2, hin2, hco2⟩ := hT1_cone v_z (by linarith [hvz1, hrend_lo, he0]) hvz2
        obtain ⟨hpi, hppos, hpcone⟩ := swMidJ_cone_segment_and_perturb hθ0 hθ1 hm0 hin2 hco2 hin2 hco2
          (left_mem_segment ℝ _ _) hp1 hρ_cone
        have hnb_p : ‖(euc4ToEuc2Prod y).1 - a‖ ≤ d_box := by
          have htri := norm_add_le (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v_z))) - a)
            ((euc4ToEuc2Prod y).1 - euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v_z))))
          rw [show (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v_z))) - a) +
              ((euc4ToEuc2Prod y).1 - euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_ex, v_z)))) =
              (euc4ToEuc2Prod y).1 - a by abel] at htri
          linarith [htri, hnb2, h3MT_dbox, hp1, hδtor_dbox, hdbox0]
        exact ⟨hnb_p, hpi, hppos, hpcone⟩
    refine ⟨?_, hp2_gt1, hhi, hq1_cone.2.1, hq1_cone.2.2.1, hq1_cone.2.2.2⟩
    refine ⟨euc4ToEuc2Prod y, ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hq1_cone.1),
      mem_closedBall_zero_iff.mpr (by linarith [hhi, hRout_dbox, hdbox0])⟩, euc2ProdToEuc4_euc4ToEuc2Prod y⟩
  have hC_sub_Unat : C.F '' cdx25B_annulus ⊆ U_nat := fun y hy => hDbox_Unat (hC_prop y hy).1
  let B_seam : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular C hUnat_open hUnat_cd hUnat_bij hUnat_inj hC_sub_Unat
  have hB_in : ∀ q : attachingRegion, B_seam.F (handleToEuc4 q.1) =
      F_base (euc2ProdToEuc4 (a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1)) := fun q => by
    change F_base (C.F (handleToEuc4 q.1)) = _; rw [hC_in q]
  have hB_out : ∀ q : attachingRegion, B_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4
        (q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) := fun q => by
    change F_base (C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hC_out q]
    have hq_mem : q_ex + δ_tor • L_end q.1.2.1 ∈ Metric.closedBall p_0 (2 * δ_0) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
      have h1 : ‖δ_tor • L_end q.1.2.1‖ ≤ δ_tor := by
        rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
        exact mul_le_of_le_one_right hδtor0.le (mem_closedBall_zero_iff.mp q.1.2.2)
      have h2 := norm_add_le (q_ex - p_0) (δ_tor • L_end q.1.2.1)
      have h3 : ‖q_ex - p_0‖ ≤ δ_0 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex_ball
      linarith [h1, h2, h3, hδtor_le, hδw_Lp, hLp_δ0]
    have hv_mem : r_end • q.1.1.1 ∈ Metric.closedBall (0 : Euc 2) (1 + 2 * ε_0) := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [hrend_lo, he0]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith [hrend_hi, h2e_ε0, hε0]
    exact (hΦ_compat _ (hBox_Wtr ⟨(q_ex + δ_tor • L_end q.1.2.1, r_end • q.1.1.1), ⟨hq_mem, hv_mem⟩, rfl⟩)).2
  have hB_Dbox : B_seam.F '' cdx25B_annulus ⊆ F_base '' childBAnnProdBox a d_box (1 + d_box) := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨C.F z, (hC_prop _ ⟨z, hz, rfl⟩).1, rfl⟩
  have hB_ret_and_tor : Disjoint (B_seam.F '' cdx25B_annulus) (S1.B.swarmRetainedBase S1.ρ t.1) ∧
      Disjoint (B_seam.F '' cdx25B_annulus) ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) := by
    refine ⟨Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ hmem
      obtain ⟨hD, hv1, hv2, _, hu_pos, hu_cone⟩ := hC_prop (C.F z) ⟨z, hz, rfl⟩
      have hu_rh : ‖(euc4ToEuc2Prod (C.F z)).1 - a‖ ≤ r_half := by
        obtain ⟨⟨u, v⟩, ⟨hu, _⟩, hEq⟩ := hD
        have hu' : (euc4ToEuc2Prod (C.F z)).1 = u := by rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hu']; linarith [show ‖u - a‖ ≤ d_box by simpa [Metric.mem_closedBall, dist_eq_norm] using hu, hdbox_rh, hdbox0]
      have hv_ε : ‖(euc4ToEuc2Prod (C.F z)).2‖ ≤ 1 + ε_sec := by linarith [hv2, hRout_dbox, hdbox_εs, hdbox0]
      have hF := hForward (euc4ToEuc2Prod (C.F z)).1 hu_pos hu_rh hu_cone (euc4ToEuc2Prod (C.F z)).2 hv1 hv_ε
      have hrew : euc2ProdToEuc4 ((euc4ToEuc2Prod (C.F z)).1, (euc4ToEuc2Prod (C.F z)).2) = C.F z :=
        euc2ProdToEuc4_euc4ToEuc2Prod (C.F z)
      rw [hrew] at hF; exact hF.1 hmem
    · rintro _ ⟨z, hz, rfl⟩ hmem
      obtain ⟨hD, hv1, hv2, _, hu_pos, hu_cone⟩ := hC_prop (C.F z) ⟨z, hz, rfl⟩
      have hu_rh : ‖(euc4ToEuc2Prod (C.F z)).1 - a‖ ≤ r_half := by
        obtain ⟨⟨u, v⟩, ⟨hu, _⟩, hEq⟩ := hD
        have hu' : (euc4ToEuc2Prod (C.F z)).1 = u := by rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hu']; linarith [show ‖u - a‖ ≤ d_box by simpa [Metric.mem_closedBall, dist_eq_norm] using hu, hdbox_rh, hdbox0]
      have hv_ε : ‖(euc4ToEuc2Prod (C.F z)).2‖ ≤ 1 + ε_sec := by linarith [hv2, hRout_dbox, hdbox_εs, hdbox0]
      have hF := hForward (euc4ToEuc2Prod (C.F z)).1 hu_pos hu_rh hu_cone (euc4ToEuc2Prod (C.F z)).2 hv1 hv_ε
      have hrew : euc2ProdToEuc4 ((euc4ToEuc2Prod (C.F z)).1, (euc4ToEuc2Prod (C.F z)).2) = C.F z :=
        euc2ProdToEuc4_euc4ToEuc2Prod (C.F z)
      rw [hrew] at hF; exact hF.2 hmem
  obtain ⟨hB_car, hB_exact, hB_sph⟩ := swMidJ_clear_carrier_and_exact_of_seamFixedObs J.D.B x t Sph
    (hDbox_fixed.mono_left hB_Dbox) (hDbox_oth.mono_left hB_Dbox) hB_ret_and_tor.1 hB_ret_and_tor.2
  have hSep_AB : Disjoint (A.F '' cdx25B_openAnnulus) (B_seam.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro pt hA ⟨z, hz, rfl⟩
    obtain ⟨qA, ⟨hqA_U, hqA_gt⟩, hEq⟩ := hA_open hA
    have hq_eq : qA = C.F z := hUnat_inj hqA_U (hC_sub_Unat ⟨z, hz, rfl⟩) hEq
    subst hq_eq
    linarith [hqA_gt, (hC_prop _ ⟨z, hz, rfl⟩).2.2.1]
  -- 3-region proof of `Disjoint (B_seam.F '' cdx25B_openAnnulus) ((S1.t t.1).torusMap t.2.1 '' Box4)`:
  have hSep_BBox4 : Disjoint (B_seam.F '' cdx25B_openAnnulus) ((S1.t t.1).torusMap t.2.1 '' Box4) := by
    rw [Set.disjoint_left]
    rintro pt ⟨z, hz, rfl⟩ ⟨w4, hw4, hEq⟩
    obtain ⟨α_4, ψ_4, v_4, hα4_lo, hα4_hi, hψ4, hv4_lo, hv4_hi, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hw4
    have hchart4 : torusThickMap (rotAngle2D α_4 torusAntiE0) (rotAngle2D ψ_4 torusBaseE0) v_4 =
        s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α_4, ψ_4], v_4)) := by
      rw [s31cMerTubeChart4D_apply]; rfl
    rw [hchart4] at hEq
    have hz_cl : z ∈ cdx25B_annulus := ⟨hz.1, hz.2.1.le, hz.2.2⟩
    by_cases hfar : α_4 ≤ s31cMerTubeSeamAlpha - δ_in
    · -- Region (i): `2 ≤ α_4 ≤ α_seam - δ_in` ⇒ `pt ∈ U_far4`, disjoint from `F_base '' D_box`!
      have hψ4_e4 : |ψ_4| ≤ e_box4 / 2 := by
        have h1 : δ_w ≤ e_seam / 8 := hδw_e
        linarith [hψ4, h1, h2e_e4]
      have hmem_far := hFar4_box α_4 ψ_4 v_4 hα4_lo hfar hψ4_e4 (by linarith) (by linarith [hv4_hi, hrend_hi, h2e_e4])
      rw [hEq] at hmem_far
      exact Set.disjoint_left.mp hDbox_far4 (hB_Dbox ⟨z, hz_cl, rfl⟩) hmem_far
    · push Not at hfar
      let q_4 : Euc 2 := WithLp.toLp 2 ![α_4, ψ_4]
      have hq4_sq : ‖q_4 - p_0‖ ^ 2 = (α_4 - s31cMerTubeSeamAlpha) ^ 2 + ψ_4 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q_4, p_0, Real.norm_eq_abs, sq_abs]
      have hq4_le : ‖q_4 - p_0‖ ≤ |α_4 - s31cMerTubeSeamAlpha| + |ψ_4| := by
        nlinarith only [hq4_sq, sq_abs (α_4 - s31cMerTubeSeamAlpha), sq_abs ψ_4,
          abs_nonneg (α_4 - s31cMerTubeSeamAlpha), abs_nonneg ψ_4, norm_nonneg (q_4 - p_0)]
      have hq4_ball : q_4 ∈ Metric.closedBall p_0 δ_0 := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have habs : |α_4 - s31cMerTubeSeamAlpha| ≤ δ_0 / 2 + δ_w :=
          abs_le.mpr ⟨by linarith [hfar, hδin_δ0, hδw0], by linarith [hα4_hi, hLp_δ0]⟩
        have h3δw : 3 * δ_w ≤ δ_0 / 2 := by linarith [hδw_Lp, hLp_δ0]
        linarith [hq4_le, habs, hψ4, h3δw]
      have hv4_ball : v_4 ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) :=
        mem_closedBall_zero_iff.mpr (by linarith [hv4_hi, hrend_hi, h2e_ε0])
      have hqv4_Wtr : euc2ProdToEuc4 (q_4, v_4) ∈ W_tr := hBox_Wtr ⟨(q_4, v_4),
        ⟨Metric.closedBall_subset_closedBall (by linarith) hq4_ball,
         Metric.closedBall_subset_closedBall (by linarith) hv4_ball⟩, rfl⟩
      have hCz_eq : C.F z = Φ_tr (euc2ProdToEuc4 (q_4, v_4)) :=
        hUnat_inj (hC_sub_Unat ⟨z, hz_cl, rfl⟩) (hΦ_compat _ hqv4_Wtr).1
          (hEq.symm.trans (hΦ_compat _ hqv4_Wtr).2.symm)
      by_cases hinw : α_4 ≤ s31cMerTubeSeamAlpha
      · -- Region (ii): `α_seam - δ_in < α_4 ≤ α_seam` ⇒ inward bound `inner z_s (T₁ - a) ≤ 7*M_T*e_seam^2 < (3/4)*m_cone`!
        let Δ : ℝ := s31cMerTubeSeamAlpha - α_4
        have hΔ0 : 0 ≤ Δ := by dsimp only [Δ]; linarith
        have hΔ_le : Δ ≤ δ_in := by dsimp only [Δ]; linarith
        have hInw := (swMidJ_seam_T1_inner_bounds hWtr_open hΦ_cd hδ0 hε0 hMT1 hBox_Wtr hΦ_seam hHess
          (fun q₁ hq₁ v₁ hv₁ => (hDeriv_est q₁ hq₁ v₁ hv₁).1) hκ_bd hq4_ball (by linarith)
          (mem_closedBall_zero_iff.mp hv4_ball)).2 hinw
        have hT1_1 : M_T * (α_4 - s31cMerTubeSeamAlpha) ^ 2 ≤ (κ_sec / 4) * Δ := by
          have h1 : M_T * δ_in ≤ κ_sec / 4 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M_T)).mp hδin_κ; linarith
          have h2 : (α_4 - s31cMerTubeSeamAlpha) ^ 2 = Δ ^ 2 := by dsimp only [Δ]; ring
          rw [h2]; nlinarith only [h1, hΔ_le, hΔ0, hMT_pos]
        have hT1_2 : M_T * ψ_4 ^ 2 ≤ M_T * e_seam ^ 2 := by
          have h' : |ψ_4| ≤ e_seam := by linarith [hψ4, hδw_e, he0]
          nlinarith only [sq_abs ψ_4, abs_nonneg ψ_4, h', he0, hMT_pos]
        have hT1_3 : M_T * ‖q_4 - p_0‖ * (‖v_4‖ - 1) ≤ (κ_sec / 4) * Δ + 2 * M_T * e_seam ^ 2 := by
          have habs : |α_4 - s31cMerTubeSeamAlpha| = Δ := by rw [abs_of_nonpos (by dsimp only [Δ]; linarith)]; dsimp only [Δ]; ring
          have hq4' : ‖q_4 - p_0‖ ≤ Δ + e_seam := by linarith [hq4_le, habs, hψ4, hδw_e, he0]
          have hv4' : ‖v_4‖ - 1 ≤ 2 * e_seam := by linarith [hv4_hi, hrend_hi]
          have h1 : M_T * ‖q_4 - p_0‖ * (‖v_4‖ - 1) ≤ M_T * (Δ + e_seam) * (2 * e_seam) := by
            have hmul := mul_le_mul hq4' hv4' (by linarith) (by positivity)
            have := mul_le_mul_of_nonneg_left hmul hMT_pos.le; linarith
          have h2 : 2 * M_T * e_seam ≤ κ_sec / 4 := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M_T)).mp he_κMT; linarith
          nlinarith only [h1, h2, hΔ0, he0, hMT_pos]
        have hT1_4 : M_T * (‖v_4‖ - 1) ^ 2 ≤ 4 * M_T * e_seam ^ 2 := by nlinarith only [hv4_lo, hv4_hi, hrend_hi, he0, hMT_pos]
        have hInw_tot : inner ℝ z_s.1 ((euc4ToEuc2Prod (C.F z)).1 - a) ≤ 7 * M_T * e_seam ^ 2 := by
          rw [hCz_eq]
          have hrew : M_T * ‖q_4 - p_0‖ ^ 2 + M_T * (‖q_4 - p_0‖ + (‖v_4‖ - 1)) * (‖v_4‖ - 1) =
              M_T * (α_4 - s31cMerTubeSeamAlpha) ^ 2 + M_T * ψ_4 ^ 2 +
                M_T * ‖q_4 - p_0‖ * (‖v_4‖ - 1) + M_T * (‖v_4‖ - 1) ^ 2 := by
            rw [hq4_sq]; ring
          change inner ℝ z_s.1 (euc4FstCLM (Φ_tr (euc2ProdToEuc4 (q_4, v_4))) - a) ≤ _
          linarith [hInw, hrew, hT1_1, hT1_2, hT1_3, hT1_4, hΔ0, hκ0]
        have hLow_B : (3 / 4 : ℝ) * m_cone ≤ inner ℝ z_s.1 ((euc4ToEuc2Prod (C.F z)).1 - a) :=
          (hC_prop _ ⟨z, hz_cl, rfl⟩).2.2.2.1
        have h7_lt : 7 * M_T * e_seam ^ 2 < (3 / 4 : ℝ) * m_cone := by
          have hbd : 88 * M_T * e_seam ≤ κ_sec * ell := by
            have := (le_div_iff₀ (by positivity : (0 : ℝ) < 88 * M_T)).mp he_κell; linarith
          dsimp only [m_cone]; nlinarith only [hbd, he0, mul_pos hκ0 hell0]
        linarith
      · -- Region (iii): `α_seam < α_4 ≤ α_seam + (5/4)*L_push + δ_w` ⇒ compare with 3 open branches of `C`:
        push Not at hinw
        have hq4_sm : ‖q_4 - p_0‖ ≤ 2 * ell * e_seam := by
          have habs : |α_4 - s31cMerTubeSeamAlpha| ≤ (5 / 4 : ℝ) * L_push + δ_w :=
            abs_le.mpr ⟨by linarith [hLp_pos, hδw0], by linarith⟩
          rw [← hLp_eq]; linarith [hq4_le, habs, hψ4, hδw_Lp]
        have hT2_err : ‖(euc4ToEuc2Prod (C.F z)).2 - v_4‖ ≤ (1 / 16 : ℝ) * e_seam := by
          rw [hCz_eq]
          have h1 := (hDeriv_est q_4 hq4_ball v_4 hv4_ball).2.2
          rw [max_eq_right (by linarith)] at h1
          have h2 : 2 * M_T * ‖q_4 - p_0‖ ≤ (1 / 32 : ℝ) * e_seam := by
            have h' : M_T * ell ≤ 1 / 128 := by
              have := (le_div_iff₀ (by positivity : (0 : ℝ) < 128 * M_T)).mp hell_MT; linarith
            nlinarith only [hq4_sm, mul_le_mul_of_nonneg_right h' he0.le, hMT_pos]
          have h3 : 2 * M_T * (‖v_4‖ - 1) ^ 2 ≤ (1 / 32 : ℝ) * e_seam := by
            have hsq : (‖v_4‖ - 1) ^ 2 ≤ 4 * e_seam ^ 2 := by nlinarith only [hv4_lo, hv4_hi, hrend_hi, he0]
            have h' : 1024 * M_T * e_seam ≤ 1 := by
              have h'' : 1024 * M_st * M_T * e_seam ≤ 1 := by
                have := (le_div_iff₀ (by positivity : (0 : ℝ) < 1024 * M_st * M_T)).mp he_MstMT; linarith
              nlinarith only [h'', hMst1, mul_pos hMT_pos he0]
            nlinarith only [hsq, h', hMT_pos, he0]
          change ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q_4, v_4))) - v_4‖ ≤ _
          linarith
        have hp2_hi : ‖(euc4ToEuc2Prod (C.F z)).2‖ ≤ r_end + (1 / 16 : ℝ) * e_seam := by
          have htri := norm_add_le v_4 ((euc4ToEuc2Prod (C.F z)).2 - v_4)
          rw [add_sub_cancel] at htri; linarith [htri, hv4_hi, hT2_err]
        rcases hC_open (C.F z) ⟨z, hz, rfl⟩ with hbrA | ⟨v_z, hvz_lo, _, _, hp2_vz⟩ | ⟨v_z, w_z, hvz_lo, hvz_hi, hwz, hExact⟩
        · dsimp only [r_mid_1] at hbrA; linarith [hbrA, hp2_hi, hrend_hi, he0]
        · have htri := norm_sub_norm_le v_z (euc4ToEuc2Prod (C.F z)).2
          rw [norm_sub_rev] at htri
          dsimp only [r_mid_1] at hvz_lo
          linarith [htri, hp2_vz, hBC_err, hvz_lo, hp2_hi, hrend_hi, he0]
        · have hqex_w_Wtr : euc2ProdToEuc4 (q_ex + δ_tor • L_end w_z, v_z) ∈ W_tr := by
            refine hBox_Wtr ⟨(q_ex + δ_tor • L_end w_z, v_z), ⟨?_, ?_⟩, rfl⟩
            · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
              have h1 : ‖δ_tor • L_end w_z‖ ≤ δ_tor := by
                rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]
                exact mul_le_of_le_one_right hδtor0.le hwz
              have h2 := norm_add_le (q_ex - p_0) (δ_tor • L_end w_z)
              have h3 : ‖q_ex - p_0‖ ≤ δ_0 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hqex_ball
              linarith [h1, h2, h3, hδtor_le, hδw_Lp, hLp_δ0]
            · exact mem_closedBall_zero_iff.mpr (by
                dsimp only [r_mid_1] at hvz_hi; linarith [hvz_hi, h4e_Rout, hRout_dbox, hdbox_ε0, hε0])
          have hpair_eq := hΦ_inj hqv4_Wtr hqex_w_Wtr (hCz_eq.symm.trans hExact)
          have hv_eq : v_4 = v_z := by
            simpa only [childBAnn_euc4Snd_mk] using congrArg euc4SndCLM hpair_eq
          rw [hv_eq] at hv4_hi; linarith [hv4_hi, hvz_lo]
  exact ⟨B_seam, hB_in, hB_out, hB_Dbox, hB_Dbox.trans hDbox_Room, hSep_AB, hB_car, hB_exact, hB_sph, hSep_BBox4⟩

end LiftedSeamBridge


#print axioms Poincare4DModern.Core.SwMidJTorusConnectorProp
#print axioms Poincare4DModern.Core.swMidJ_shell_exit_mem_parOpenDom
#print axioms Poincare4DModern.Core.swMidJ_lift_seamBridge_and_sep

end Poincare4DModern.Core
