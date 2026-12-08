import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02B2A_SeamBridgeLift_4D

/-!
# Slot 3 Same-`D` Middle Segment `J` — Module SwMidJ_02B2B: Lifted Torus Connector & 5-Branch Exit Separation
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ_02B2B_TorusConnectorLift_4D`)

Exports `swMidJ_lift_torusConnector_and_sep`.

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

/-! ## Section 3: Lifted Torus Connector `T_tor_M` & 5-Branch Exit Separation -/

section LiftedTorusConnector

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
/-- Thins a Euclidean torus connector `T_tor` to `δ_tor = σ_seam * δ_w` via
`cdxUltra25_relative_regularMeridianThin`, lifts it through `(S1.t t.1).torusMap t.2.1 ∘ T_tap`,
and proves exact boundary matches, full carrier/exact/sphere/`A` clearances, and 5-branch
`Disjoint (T_tor_M.F '' cdx25B_openAnnulus) (E'.F '' cdx25B_annulus)`. -/
theorem swMidJ_lift_torusConnector_and_sep
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    (J : SwMidJJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (J.D.B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1)
    (A E' : Cdx25B2RegularAnnulus M)
    (hSph_extra : Disjoint (Set.range Sph.D_sph.disc.framing)
      (swMidJ_corridorReserve J ⟨x, (J.D.B.branch x).puncEquiv j⟩))
    (hA_extra : Disjoint (A.F '' cdx25B_annulus)
      (swMidJ_corridorReserve J ⟨x, (J.D.B.branch x).puncEquiv j⟩))
    {e_box4 d σ d_vinj e_seam L_push α_exit r_end δ_w σ_seam : ℝ}
    (T_tor : Cdx25B2RegularAnnulus Euc4)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16) (hd_vinj : d ≤ d_vinj)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hCos : (σ / 8) ^ 2 / 2 < d / 16)
    (he0 : 0 < e_seam) (h4e_μ : 4 * e_seam < J.D.W.old.ε_min_tor
      (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1) / 8)
    (hLp0 : 0 < L_push) (hrend_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end) (hrend_hi : r_end ≤ 1 + 2 * e_seam)
    (hδw0 : 0 < δ_w) (hδw_Lp : δ_w ≤ L_push / 8) (hδw_e : δ_w ≤ e_seam / 8)
    (hσs0 : 0 < σ_seam) (hσs1 : σ_seam ≤ 1)
    (hBox4_sub_Kenv : cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w)
        (2 * δ_w) (1 + e_seam / 2) r_end ⊆
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4))
    (hKenv_Vinj : cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4) ⊆
      J.D.V.V_inj (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1))
    (hKenv_Room : (S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4) ⊆
      J.Room (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1))
    (hKenv_seamFix : Disjoint ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4))
      (cdx25B2_seamFixedObs J.D.B (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1 Sph))
    (hKenv_oth : Disjoint ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4))
      (⋃ m : {m : Fin (S1.C (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).g //
        m ≠ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1},
        (S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap m.1 '' modelPuncturedTorus4D))
    (hKenv_A : Disjoint ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4))
      (A.F '' cdx25B_annulus))
    (hBox4_ret : Disjoint ((S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap
        (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 ''
        cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end)
      (S1.B.swarmRetainedBase S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1))
    (hWide_Vinj : ∀ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 → ‖w‖ ≤ 1 → 1 ≤ R → R ≤ 1 + d_vinj →
      cdxUltra25_widePinchedA
        (J.D.W.old.τ_star ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.W.old.φ_star ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.W.old.s_star ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.W.old.ε_s ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.W.old.ε_t0 ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.W.old.ε_t1 ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.GN.glued ⟨x, (J.D.B.branch x).puncEquiv j⟩).sgnV1
        (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0) u
          (R • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0)) ∈
        J.D.V.V_inj (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1))
    (hE_in : ∀ q : attachingRegion, E'.F (handleToEuc4 q.1) =
      cdxUltra25_widePlanTEnd J.D.W.old ⟨x, (J.D.B.branch x).puncEquiv j⟩
        (J.D.GN.glued ⟨x, (J.D.B.branch x).puncEquiv j⟩).sgnV1
        (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
          q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)))
    (hE_param : ∀ pt ∈ E'.F '' cdx25B_annulus, ∃ (u w : Euc 2) (R : ℝ),
      ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 ≤ R ∧ R ≤ 1 + d ∧
      pt = cdxUltra25_widePlanTEnd J.D.W.old ⟨x, (J.D.B.branch x).puncEquiv j⟩
        (J.D.GN.glued ⟨x, (J.D.B.branch x).puncEquiv j⟩).sgnV1
        (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0)
          u (R • rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0)))
    (hE_openCar : Disjoint (E'.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs J.D.B x))
    (hE_disj_HFK : Disjoint (E'.F '' cdx25B_annulus)
      (cdx25B2_horizReserve S1 (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1)
          (sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1)
          (J.D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1)) ∪
        cdx25B2_farReserve S1 (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1)
          (J.D.W.old.ε_min_tor (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1)) ∪
        (S1.t (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1).torusMap
          (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).2.1 ''
          cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + e_box4 / 2) (e_box4 / 2) 1 (1 + e_box4)))
    (hT_in : ∀ q : attachingRegion, T_tor.F (handleToEuc4 q.1) =
      s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![α_exit, 0] + δ_w • swMidJSeamFrameCLM
          (J.D.GN.glued ⟨x, (J.D.B.branch x).puncEquiv j⟩).sgnV1 q.1.2.1, r_end • q.1.1.1)))
    (hT_out : ∀ q : attachingRegion, T_tor.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      s2bShellPinched false
        (J.D.W.old.τ_star ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.W.old.φ_star ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.W.old.s_star ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.W.old.ε_s ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.W.old.ε_t0 ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.W.old.ε_t1 ⟨x, (J.D.B.branch x).puncEquiv j⟩)
        (J.D.GN.glued ⟨x, (J.D.B.branch x).puncEquiv j⟩).sgnV1
        (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
          q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0)))
    (hT_ann : ∀ z ∈ T_tor.F '' cdx25B_annulus,
      let p : S2BPuncIdx Sel := ⟨x, (J.D.B.branch x).puncEquiv j⟩
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
      let μ := J.D.W.old.ε_min_tor t
      z ∈ cdxUltra25_radialDescentBand (J.D.W.old.τ_star p) (J.D.W.old.φ_star p) (τ_m / 64)
            (1 + μ / 4) (1 + J.D.W.old.ε_s p - J.D.W.old.ε_t0 p) ∨
      z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end)
    (hT_open : ∀ z ∈ T_tor.F '' cdx25B_openAnnulus,
      let p : S2BPuncIdx Sel := ⟨x, (J.D.B.branch x).puncEquiv j⟩
      let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
      let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
      let μ := J.D.W.old.ε_min_tor t
      (z ∈ cdxUltra25_radialDescentBand (J.D.W.old.τ_star p) (J.D.W.old.φ_star p) (τ_m / 64)
            (1 + μ / 4) (1 + J.D.W.old.ε_s p - J.D.W.old.ε_t0 p) ∧
        ‖torusThickInvV z‖ < 1 + J.D.W.old.ε_s p - (1 + d) * J.D.W.old.ε_t0 p) ∨
      z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end ∨
      ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ 1 + (5 / 4 : ℝ) * d ∧
        z = s2bShellPinched false (J.D.W.old.τ_star p) (J.D.W.old.φ_star p) (J.D.W.old.s_star p)
          (J.D.W.old.ε_s p) (J.D.W.old.ε_t0 p) (J.D.W.old.ε_t1 p) (J.D.GN.glued p).sgnV1
          (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
            (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) :
    let p : S2BPuncIdx Sel := ⟨x, (J.D.B.branch x).puncEquiv j⟩
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let sgn := (J.D.GN.glued p).sgnV1
    let Box4 : Set Euc4 :=
      cdx25B2_torusBox4D 2 (s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end
    ∃ T_tor_M : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, T_tor_M.F (handleToEuc4 q.1) =
        (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![α_exit, 0] + (σ_seam * δ_w) • swMidJSeamFrameCLM sgn q.1.2.1, r_end • q.1.1.1)))) ∧
      (∀ q : attachingRegion, T_tor_M.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        E'.F (handleToEuc4 q.1)) ∧
      T_tor_M.F '' cdx25B_annulus ⊆ swMidJ_corridorReserve J p ∪ (S1.t t.1).torusMap t.2.1 '' Box4 ∧
      T_tor_M.F '' cdx25B_annulus ⊆ J.Room t ∧
      Disjoint (A.F '' cdx25B_annulus) (T_tor_M.F '' cdx25B_annulus) ∧
      Disjoint (T_tor_M.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs J.D.B x) ∧
      Disjoint (T_tor_M.F '' cdx25B_annulus) (stage3WhitneyObstacle P Qv.Q.S.F' ∪
        ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (T_tor_M.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
      Disjoint (T_tor_M.F '' cdx25B_openAnnulus) (E'.F '' cdx25B_annulus) := by
  intro p t sgn Box4
  let τ := J.D.W.old.τ_star p
  let φ := J.D.W.old.φ_star p
  let s := J.D.W.old.s_star p
  let ε_s := J.D.W.old.ε_s p
  let ε_t0 := J.D.W.old.ε_t0 p
  let ε_t1 := J.D.W.old.ε_t1 p
  let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1
  let μ := J.D.W.old.ε_min_tor t
  have hhp := J.D.W.old.hp_params p
  have hμ0 : 0 < μ := J.D.W.old.hεmin_pos t
  have hμ_le : μ ≤ ε_s := by linarith [J.D.W.old.hεmin_le p, hhp.hεt0_pos]
  have hεt0_le : ε_t0 ≤ ε_s / 16 := by linarith [hhp.hεt0_le, hhp.hεt1_le]
  let T_tap : Euc4 → Euc4 := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)
  have hlo_nn : 0 ≤ 1 + μ / 4 := by linarith
  have hlo_lt : 1 + μ / 4 < 1 + μ / 2 := by linarith
  obtain ⟨T_thin, hTh_full, hTh_open, hTh_out, hTh_in⟩ :=
    cdxUltra25_relative_regularMeridianThin T_tor hσs0 hσs1
  -- Helpers: `‖torusThickInvV z‖` on `torusBox4D` and on `s2bShellPinched`:
  have hBox_open_and_id : ∀ {α_lo α_hi ψ_lim r_lo r_hi : ℝ} {z : Euc4},
      r_hi ≤ 1 + μ / 4 → z ∈ cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi →
      z ∈ torusThickOpenDom ∧ ‖torusThickInvV z‖ ≤ r_hi ∧ r_lo ≤ ‖torusThickInvV z‖ ∧ T_tap z = z := by
    intro α_lo α_hi ψ_lim r_lo r_hi z hrhi hz
    obtain ⟨α, ψ, v, _, _, _, hv1, hv2, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
    have hlt2 : ‖v‖ < 2 := by linarith [hv2, hrhi, hμ_le, hhp.hεs_le]
    have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt hlt2
    have hv1' : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hlt2
    have hInv := torusThickInv_leftInverse_open
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv0 hv1'
    refine ⟨hInv.2.2.2, by rw [hInv.2.2.1]; exact hv2, by rw [hInv.2.2.1]; exact hv1, ?_⟩
    exact cdxUltra25_radialTaperTwist_eq_id _ hlo_nn hlo_lt (by rw [hInv.2.2.1]; linarith)
  have hPinch_V_and_wide : ∀ {u : Euc 2} {θ₀ θ₁ R : ℝ},
      ‖u‖ = 1 → 0 ≤ R → R ≤ 1 + (5 / 4 : ℝ) * d →
      let z := s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap (rotAngle2D θ₀ torusAntiE0) u (R • rotAngle2D θ₁ torusAntiE0))
      z ∈ torusThickOpenDom ∧
      ‖torusThickInvV z‖ = 1 + ε_s - ε_t0 * R * Real.cos θ₁ ∧
      1 + ε_s - R * ε_t0 ≤ ‖torusThickInvV z‖ ∧
      T_tap z = cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap (rotAngle2D θ₀ torusAntiE0) u (R • rotAngle2D θ₁ torusAntiE0)) := by
    intro u θ₀ θ₁ R hu hR0 hRhi z
    have hR2 : R < 2 := by linarith [hRhi, hd16]
    have hz_eq := childBWire_shellPinched_exit_eq τ φ s ε_s ε_t0 ε_t1 sgn hu hR0 hR2
    rw [s31cMerTubeChart4D_apply] at hz_eq
    have hrad_lo : 1 + ε_s - R * ε_t0 ≤ 1 + ε_s - ε_t0 * R * Real.cos θ₁ := by
      have hcos := (abs_le.mp (Real.abs_cos_le_one θ₁)).2
      nlinarith only [hhp.hεt0_pos, hR0, hcos]
    have hrad_pos : 0 ≤ 1 + ε_s - ε_t0 * R * Real.cos θ₁ := by nlinarith only [hrad_lo, hεt0_le, hhp.hεs0, hR2]
    have hrad_lt2 : 1 + ε_s - ε_t0 * R * Real.cos θ₁ < 2 := by
      have hcos := (abs_le.mp (Real.abs_cos_le_one θ₁)).1
      nlinarith only [hhp.hεt0_pos, hεt0_le, hhp.hεs_le, hR0, hR2, hcos]
    have hu_iso : ‖s31cCircleIso false s 1 u‖ = 1 := by
      rw [s31cCircleIso_one, norm_rotAngle2D, norm_s2bPinch2D, hu]
    have hnv : ‖(1 + ε_s - ε_t0 * R * Real.cos θ₁) • s31cCircleIso false s 1 u‖ =
        1 + ε_s - ε_t0 * R * Real.cos θ₁ := by
      rw [norm_smul, Real.norm_of_nonneg hrad_pos, hu_iso, mul_one]
    have hv0 : |((1 + ε_s - ε_t0 * R * Real.cos θ₁) • s31cCircleIso false s 1 u) 0| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)).trans_eq hnv).trans_lt hrad_lt2
    have hv1 : |((1 + ε_s - ε_t0 * R * Real.cos θ₁) • s31cCircleIso false s 1 u) 1| < 2 :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (1 : Fin 2)).trans_eq hnv).trans_lt hrad_lt2
    have hInv := torusThickInv_leftInverse_open
      (by simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0])
      (by simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusBaseE0]) hv0 hv1
    have hV_eq : ‖torusThickInvV z‖ = 1 + ε_s - ε_t0 * R * Real.cos θ₁ := by
      change ‖torusThickInvV _‖ = _; rw [hz_eq, hInv.2.2.1, hnv]
    have hge_hi : 1 + μ / 2 ≤ ‖torusThickInvV z‖ := by
      rw [hV_eq]; nlinarith only [hrad_lo, hεt0_le, hμ_le, hhp.hεs0, hR2]
    refine ⟨by change _ ∈ _; rw [hz_eq]; exact hInv.2.2.2, hV_eq, by rw [hV_eq]; exact hrad_lo, ?_⟩
    exact cdxUltra25_radialTaperTwist_eq_wide _ hlo_nn hlo_lt hge_hi
  -- Open domain `V_tor := torusThickOpenDom ∩ T_tap ⁻¹' J.D.V.V_inj t` for `cdx25B2_postcomp_regular`:
  let V_tor : Set Euc4 := torusThickOpenDom ∩ T_tap ⁻¹' J.D.V.V_inj t
  have hVtor_open : IsOpen V_tor :=
    (cdxUltra25_radialTaperTwist_smooth _ _ _).continuousOn.isOpen_inter_preimage
      isOpen_torusThickOpenDom (J.D.V.hVinj_open t)
  let F_tor : Euc4 → M := (S1.t t.1).torusMap t.2.1 ∘ T_tap
  have hFtor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_tor V_tor :=
    (((S1.t t.1).htor_cd t.2.1).mono (J.D.V.hVinj_dom t)).comp
      (contMDiffOn_iff_contDiffOn.mpr ((cdxUltra25_radialTaperTwist_smooth _ _ _).mono inter_subset_left))
      (fun _ hz => hz.2)
  have hFtor_bij : ∀ z ∈ V_tor, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_tor z) ∘ F_tor) z) := fun z hz => by
    have hTap_diff : DifferentiableAt ℝ T_tap z :=
      ((cdxUltra25_radialTaperTwist_smooth _ _ _).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz.1)).differentiableAt (by simp)
    have hTor_diff : DifferentiableAt ℝ (chartAt Euc4 ((S1.t t.1).torusMap t.2.1 (T_tap z)) ∘ (S1.t t.1).torusMap t.2.1) (T_tap z) := by
      have hmd := (((S1.t t.1).htor_cd t.2.1).contMDiffAt
        (((S1.t t.1).htor_open t.2.1).mem_nhds (J.D.V.hVinj_dom t hz.2)))
      have hc := (contMDiffAt_iff.mp hmd).2
      have hcd := hc.contDiffAt (by exact Filter.univ_mem)
      exact (hcd.differentiableAt (by simp)).congr_of_eventuallyEq (by
        filter_upwards with y; simp [chartAt_self_eq, extChartAt_self_eq])
    have hcomp_eq : (chartAt Euc4 (F_tor z) ∘ F_tor) =
        (chartAt Euc4 ((S1.t t.1).torusMap t.2.1 (T_tap z)) ∘ (S1.t t.1).torusMap t.2.1) ∘ T_tap := rfl
    rw [hcomp_eq, fderiv_comp z hTor_diff hTap_diff]
    exact ((S1.t t.1).htor_bij t.2.1 (T_tap z) (J.D.V.hVinj_dom t hz.2)).comp
      (cdxUltra25_radialTaperTwist_bijective_fderiv _ _ _ hz.1)
  have hFtor_inj : Set.InjOn F_tor V_tor := fun z₁ hz₁ z₂ hz₂ hEq =>
    (cdxUltra25_radialTaperTwist_leftInverse _ _ _).injective (J.D.V.hVinj_inj t hz₁.2 hz₂.2 hEq)
  have hTthin_Vtor : T_thin.F '' cdx25B_annulus ⊆ V_tor := by
    intro z hz
    rcases hT_ann z (hTh_full hz) with hV | hH | hF | hB4
    · have hcr := cdxUltra25_radialDescentBand_coordinates (by linarith) (by linarith [hhp.hεs_le, hhp.hεt0_pos]) hV
      exact ⟨hcr.1.1, J.hVert_Vinj p ⟨z, hV, rfl⟩⟩
    · obtain ⟨ho, _, _, hid⟩ := hBox_open_and_id le_rfl hH
      exact ⟨ho, by rw [hid]; exact J.hHoriz_Vinj p hH⟩
    · obtain ⟨ho, _, _, hid⟩ := hBox_open_and_id le_rfl hF
      exact ⟨ho, by rw [hid]; exact J.hFar_Vinj p (cdx25B2_torusBox4D_mem_iff.mpr (by
        obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hEq⟩ := cdx25B2_torusBox4D_mem_iff.mp hF
        exact ⟨α, ψ, v, h1, h2, h3, by linarith, h5, hEq⟩))⟩
    · obtain ⟨ho, _, _, hid⟩ := hBox_open_and_id (by linarith [hrend_hi, h4e_μ]) hB4
      exact ⟨ho, by rw [hid]; exact hKenv_Vinj (hBox4_sub_Kenv hB4)⟩
  let T_tor_M : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular T_thin hVtor_open hFtor_cd hFtor_bij hFtor_inj hTthin_Vtor
  -- Boundaries of `T_tor_M`:
  have hM_in : ∀ q : attachingRegion, T_tor_M.F (handleToEuc4 q.1) =
      (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![α_exit, 0] + (σ_seam * δ_w) • swMidJSeamFrameCLM sgn q.1.2.1, r_end • q.1.1.1))) := fun q => by
    let q' : attachingRegion := ⟨(q.1.1, ⟨σ_seam • q.1.2.1,
      mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hσs0.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hσs1).trans (mem_closedBall_zero_iff.mp q.1.2.2))⟩), q.2⟩
    change (S1.t t.1).torusMap t.2.1 (T_tap (T_thin.F (handleToEuc4 q.1))) = _
    have hin_eq : T_thin.F (handleToEuc4 q.1) = T_tor.F (handleToEuc4 q'.1) := hTh_in q
    rw [hin_eq, hT_in q']
    have hsm : δ_w • swMidJSeamFrameCLM sgn (σ_seam • q.1.2.1) = (σ_seam * δ_w) • swMidJSeamFrameCLM sgn q.1.2.1 := by
      rw [map_smul, smul_smul, mul_comm]
    change (S1.t t.1).torusMap t.2.1 (T_tap (s31cMerTubeChart4D false (euc2ProdToEuc4
      (WithLp.toLp 2 ![α_exit, 0] + δ_w • swMidJSeamFrameCLM sgn (σ_seam • q.1.2.1), r_end • q.1.1.1)))) = _
    rw [hsm]
    have hv_norm : ‖r_end • q.1.1.1‖ = r_end := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hrend_lo, he0]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hlt2 : ‖r_end • q.1.1.1‖ < 2 := by rw [hv_norm]; linarith [hrend_hi, h4e_μ, hμ_le, hhp.hεs_le]
    have hv0 : |(r_end • q.1.1.1) 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)).trans_lt hlt2
    have hv1 : |(r_end • q.1.1.1) 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (1 : Fin 2)).trans_lt hlt2
    have hq_vec : WithLp.toLp 2 ![α_exit, 0] + (σ_seam * δ_w) • swMidJSeamFrameCLM sgn q.1.2.1 =
        WithLp.toLp 2 ![(WithLp.toLp 2 ![α_exit, 0] + (σ_seam * δ_w) • swMidJSeamFrameCLM sgn q.1.2.1) 0,
                        (WithLp.toLp 2 ![α_exit, 0] + (σ_seam * δ_w) • swMidJSeamFrameCLM sgn q.1.2.1) 1] := by
      ext i; fin_cases i <;> rfl
    have hT_id : T_tap (s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![α_exit, 0] + (σ_seam * δ_w) • swMidJSeamFrameCLM sgn q.1.2.1, r_end • q.1.1.1))) =
        s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![α_exit, 0] + (σ_seam * δ_w) • swMidJSeamFrameCLM sgn q.1.2.1, r_end • q.1.1.1)) := by
      rw [hq_vec, s31cMerTubeChart4D_apply]
      have hInv := torusThickInv_leftInverse_open
        (by simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusAntiE0])
        (by simp [s31cMerTubeTorusPt, norm_rotAngle2D, norm_torusBaseE0]) hv0 hv1
      exact cdxUltra25_radialTaperTwist_eq_id _ hlo_nn hlo_lt (by rw [hInv.2.2.1, hv_norm]; linarith [hrend_hi, h4e_μ])
    rw [hT_id]
  have hM_out : ∀ q : attachingRegion, T_tor_M.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      E'.F (handleToEuc4 q.1) := fun q => by
    change (S1.t t.1).torusMap t.2.1 (T_tap (T_thin.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hTh_out q, hT_out q, (hPinch_V_and_wide (mem_sphere_zero_iff_norm.mp q.2) (by linarith) (by linarith)).2.2.2, hE_in q]
    rfl
  -- Containment in `swMidJ_corridorReserve J p ∪ torusMap '' Box4` and `J.Room t`:
  have hM_res : T_tor_M.F '' cdx25B_annulus ⊆ swMidJ_corridorReserve J p ∪ (S1.t t.1).torusMap t.2.1 '' Box4 := by
    rintro _ ⟨z, hz, rfl⟩
    change (S1.t t.1).torusMap t.2.1 (T_tap (T_thin.F z)) ∈ _
    rcases hT_ann (T_thin.F z) (hTh_full ⟨z, hz, rfl⟩) with hV | hH | hF | hB4
    · exact Or.inl (Or.inl (Or.inl ⟨T_tap (T_thin.F z), ⟨T_thin.F z, hV, rfl⟩, rfl⟩))
    · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id le_rfl hH
      rw [hid]; exact Or.inl (Or.inl (Or.inr ⟨T_thin.F z, hH, rfl⟩))
    · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id le_rfl hF
      rw [hid]
      exact Or.inl (Or.inr ⟨T_thin.F z, cdx25B2_torusBox4D_mem_iff.mpr (by
        obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hEq⟩ := cdx25B2_torusBox4D_mem_iff.mp hF
        exact ⟨α, ψ, v, h1, h2, h3, by linarith, h5, hEq⟩), rfl⟩)
    · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id (by linarith [hrend_hi, h4e_μ]) hB4
      rw [hid]; exact Or.inr ⟨T_thin.F z, hB4, rfl⟩
  have hM_room : T_tor_M.F '' cdx25B_annulus ⊆ J.Room t :=
    hM_res.trans (union_subset
      (union_subset (union_subset (J.hVert_sub_Room p) (J.hHoriz_sub_Room p)) (J.hFar_sub_Room p))
      ((Set.image_mono hBox4_sub_Kenv).trans hKenv_Room))
  have hM_A : Disjoint (A.F '' cdx25B_annulus) (T_tor_M.F '' cdx25B_annulus) :=
    (hA_extra.union_right (hKenv_A.symm.mono_right (Set.image_mono hBox4_sub_Kenv))).mono_right hM_res
  have hM_sph : Disjoint (T_tor_M.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) :=
    (hSph_extra.symm.union_left ((hKenv_seamFix.mono_left (Set.image_mono hBox4_sub_Kenv)).mono_right subset_union_right)).mono_left hM_res
  -- Clearance of `cdxUltra25_directChildCarrierObs J.D.B x` and `Kobs ∪ ⋃ m, exactDualCore m`:
  have hBox4_not_mod : Disjoint ((S1.t t.1).torusMap t.2.1 '' Box4) ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz_eq := J.D.V.hVinj_inj t (hKenv_Vinj (hBox4_sub_Kenv hz₁)) (J.D.V.hMod_Vinj t hz₂) hEq.symm
    obtain ⟨α, ψ, v, _, _, _, hv1, hv2, h1⟩ := cdx25B2_torusBox4D_mem_iff.mp hz₁
    have hchart : torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v =
        s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by rw [s31cMerTubeChart4D_apply]; rfl
    exact swMidJ_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one false α ψ (by linarith)
      (by linarith [hv2, hrend_hi, h4e_μ, hμ_le, hhp.hεs_le]) (hchart ▸ h1 ▸ hz_eq ▸ hz₂)
  obtain ⟨hBox4_car, hBox4_exact, _⟩ := swMidJ_clear_carrier_and_exact_of_seamFixedObs J.D.B x t Sph
    (hKenv_seamFix.mono_left (Set.image_mono hBox4_sub_Kenv))
    (hKenv_oth.mono_left (Set.image_mono hBox4_sub_Kenv)) hBox4_ret hBox4_not_mod
  have hFar_hi_not_mod : Disjoint ((S1.t t.1).torusMap t.2.1 ''
      cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4))
      ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hz₁_far : z₁ ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) := by
      obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz₁
      exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2, h3, by linarith, h5, rfl⟩
    have hz_eq := J.D.V.hVinj_inj t (J.hFar_Vinj p hz₁_far) (J.D.V.hMod_Vinj t hz₂) hEq.symm
    obtain ⟨α, ψ, v, _, _, _, hv1, hv2, h1⟩ := cdx25B2_torusBox4D_mem_iff.mp hz₁
    have hchart : torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v =
        s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by rw [s31cMerTubeChart4D_apply]; rfl
    exact swMidJ_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one false α ψ (by linarith)
      (by linarith [hv2, hμ_le, hhp.hεs_le]) (hchart ▸ h1 ▸ hz_eq ▸ hz₂)
  obtain ⟨hH_car, hH_exact⟩ := swMidJ_clear_carrier_and_exact_of_fixedShellObs J.D.B x t (J.hHoriz_body p)
    ((J.hHoriz_stage p).mono_right (fun _ h => S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, h⟩)))
    (J.hHoriz_fix p)
  obtain ⟨hF_car, hF_exact⟩ := swMidJ_clear_carrier_and_exact_of_fixedShellObs J.D.B x t
    ((J.hFar_body p).mono_left (Set.image_mono fun z hz => by
      obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2, h3, by linarith, h5, rfl⟩))
    hFar_hi_not_mod
    ((J.hFar_fix p).mono_left (Set.image_mono fun z hz => by
      obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := cdx25B2_torusBox4D_mem_iff.mp hz
      exact cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2, h3, by linarith, h5, rfl⟩))
  have hM_exact : Disjoint (T_tor_M.F '' cdx25B_annulus)
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    rw [Set.disjoint_left]
    rintro pt ⟨z, hz, rfl⟩ hEx
    rcases hT_ann (T_thin.F z) (hTh_full ⟨z, hz, rfl⟩) with hV | hH | hF | hB4
    · have hV_mem : (S1.t t.1).torusMap t.2.1 (T_tap (T_thin.F z)) ∈ cdxUltra25_selectedDescentReserve J.D.W p τ_m :=
        ⟨T_tap (T_thin.F z), ⟨T_thin.F z, hV, rfl⟩, rfl⟩
      rcases hEx with hK | hEd
      · exact Set.disjoint_left.mp (J.hVert_fix p) hV_mem
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK)))))))))
      · obtain ⟨m, hm⟩ := mem_iUnion.mp hEd
        exact Set.disjoint_left.mp (J.hVert_exact p m) hV_mem hm
    · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id le_rfl hH
      exact Set.disjoint_left.mp hH_exact ⟨T_thin.F z, hH, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hEx
    · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id le_rfl hF
      exact Set.disjoint_left.mp hF_exact ⟨T_thin.F z, hF, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hEx
    · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id (by linarith [hrend_hi, h4e_μ]) hB4
      exact Set.disjoint_left.mp hBox4_exact ⟨T_thin.F z, hB4, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hEx
  have hM_car : Disjoint (T_tor_M.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs J.D.B x) := by
    rw [Set.disjoint_left]
    rintro pt ⟨z, hz, rfl⟩ hCar
    by_cases hopen : z ∈ cdx25B_openAnnulus
    · rcases hT_open (T_thin.F z) (hTh_open ⟨z, hopen, rfl⟩) with ⟨hV, hV_lt⟩ | hH | hF | hB4 | ⟨u, w, R, hu, hw, hRlo, hRhi, hPin⟩
      · have hV_sub : T_thin.F z ∈ cdxUltra25_radialDescentBand τ φ (τ_m / 64) (1 + μ / 4) (1 + ε_s - (1 + d) * ε_t0) := by
          obtain ⟨α, ψ, v, h1, h2, h3, h4, hEq⟩ := hV
          have hlt2 : ‖v‖ < 2 := by linarith [h4, hhp.hεs_le, hhp.hεt0_pos]
          have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt hlt2
          have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hlt2
          have hInv := torusThickInv_leftInverse_open
            (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv0 hv1
          rw [hEq, hInv.2.2.1] at hV_lt
          exact ⟨α, ψ, v, h1, h2, h3, hV_lt.le, hEq⟩
        have hb_lt : 1 + ε_s - (1 + d) * ε_t0 < 1 + ε_s - ε_t0 := by nlinarith only [hd0, hhp.hεt0_pos]
        have hV_car := (swMidJ_clear_carrier_and_exact_of_fixedShellObs J.D.B x t (J.hVert_strict_body p hb_lt)
          ((J.hVert_stage p).mono_left (Set.image_mono (Set.image_mono (fun y ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ =>
            ⟨α, ψ, v, h1, h2, h3, h4.trans hb_lt.le, h5⟩))) |>.mono_right
            (fun _ h => S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, h⟩)))
          ((J.hVert_fix p).mono_left (Set.image_mono (Set.image_mono (fun y ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ =>
            ⟨α, ψ, v, h1, h2, h3, h4.trans hb_lt.le, h5⟩))))).1
        exact Set.disjoint_left.mp hV_car ⟨T_tap (T_thin.F z), ⟨T_thin.F z, hV_sub, rfl⟩, rfl⟩ hCar
      · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id le_rfl hH
        exact Set.disjoint_left.mp hH_car ⟨T_thin.F z, hH, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
      · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id le_rfl hF
        exact Set.disjoint_left.mp hF_car ⟨T_thin.F z, hF, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
      · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id (by linarith [hrend_hi, h4e_μ]) hB4
        exact Set.disjoint_left.mp hBox4_car ⟨T_thin.F z, hB4, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
      · -- Branch 5: `T_thin.F z ∈ Vert ∪ Horiz ∪ Far ∪ Box4` and if `Vert`, `‖torusThickInvV‖ ≤ 1 + ε_s - (1 + (7/8)*d)*ε_t0 < 1 + ε_s - ε_t0`!
        rcases hT_ann (T_thin.F z) (hTh_full ⟨z, hz, rfl⟩) with hV | hH | hF | hB4
        · have hV_eq := (hPinch_V_and_wide hu (by linarith) hRhi).2.1
          rw [← hPin] at hV_eq
          have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w (1 : Fin 2)).trans hw
          have hcos_ge : 1 - d / 16 ≤ Real.cos ((σ / 8) * w 1) := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := (σ / 8) * w 1)
            have h2 : ((σ / 8) * w 1) ^ 2 ≤ (σ / 8) ^ 2 := by
              have h1w : |w 1| ^ 2 ≤ 1 := by nlinarith only [hw1, abs_nonneg (w 1)]
              nlinarith only [h1w, sq_abs (w 1), sq_nonneg (σ / 8)]
            linarith [h1, h2, hCos]
          have hRcos : 1 + (7 / 8 : ℝ) * d ≤ R * Real.cos ((σ / 8) * w 1) := by
            nlinarith only [hRlo, hcos_ge, hd0, hd16]
          have hV_bd : ‖torusThickInvV (T_thin.F z)‖ ≤ 1 + ε_s - (1 + (7 / 8 : ℝ) * d) * ε_t0 := by
            rw [hV_eq]; nlinarith only [hRcos, hhp.hεt0_pos]
          have hV_sub : T_thin.F z ∈ cdxUltra25_radialDescentBand τ φ (τ_m / 64) (1 + μ / 4)
              (1 + ε_s - (1 + (7 / 8 : ℝ) * d) * ε_t0) := by
            obtain ⟨α, ψ, v, h1, h2, h3, h4, hEq⟩ := hV
            have hlt2 : ‖v‖ < 2 := by linarith [h4, hhp.hεs_le, hhp.hεt0_pos]
            have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt hlt2
            have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hlt2
            have hInv := torusThickInv_leftInverse_open
              (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hv0 hv1
            rw [hEq, hInv.2.2.1] at hV_bd
            exact ⟨α, ψ, v, h1, h2, h3, hV_bd, hEq⟩
          have hb_lt : 1 + ε_s - (1 + (7 / 8 : ℝ) * d) * ε_t0 < 1 + ε_s - ε_t0 := by nlinarith only [hd0, hhp.hεt0_pos]
          have hV_car := (swMidJ_clear_carrier_and_exact_of_fixedShellObs J.D.B x t (J.hVert_strict_body p hb_lt)
            ((J.hVert_stage p).mono_left (Set.image_mono (Set.image_mono (fun y ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ =>
              ⟨α, ψ, v, h1, h2, h3, h4.trans hb_lt.le, h5⟩))) |>.mono_right
              (fun _ h => S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, h⟩)))
            ((J.hVert_fix p).mono_left (Set.image_mono (Set.image_mono (fun y ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ =>
              ⟨α, ψ, v, h1, h2, h3, h4.trans hb_lt.le, h5⟩))))).1
          exact Set.disjoint_left.mp hV_car ⟨T_tap (T_thin.F z), ⟨T_thin.F z, hV_sub, rfl⟩, rfl⟩ hCar
        · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id le_rfl hH
          exact Set.disjoint_left.mp hH_car ⟨T_thin.F z, hH, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
        · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id le_rfl hF
          exact Set.disjoint_left.mp hF_car ⟨T_thin.F z, hF, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
        · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id (by linarith [hrend_hi, h4e_μ]) hB4
          exact Set.disjoint_left.mp hBox4_car ⟨T_thin.F z, hB4, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩ hCar
    · -- Outer boundary `‖(euc4ToEuc2Prod z).1‖ = 3/2`: equals `E'.F (handleToEuc4 q.1) ∈ E'.F '' openAnnulus`!
      have hn32 : ‖(euc4ToEuc2Prod z).1‖ = 3 / 2 := le_antisymm hz.2.1 (not_lt.mp fun hlt => hopen ⟨hz.1, hlt, hz.2.2⟩)
      let u1 : Euc 2 := (2 / 3 : ℝ) • (euc4ToEuc2Prod z).1
      have hu1 : ‖u1‖ = 1 := by dsimp only [u1]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hn32]; norm_num
      let q : attachingRegion := ⟨(⟨u1, mem_closedBall_zero_iff.mpr hu1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hz_eq : z = euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) := by
        have : (3 / 2 : ℝ) • q.1.1.1 = (euc4ToEuc2Prod z).1 := by dsimp only [q, u1]; rw [smul_smul]; norm_num
        rw [this]; exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
      have hpt_E : T_tor_M.F z = E'.F (handleToEuc4 q.1) := by rw [hz_eq]; exact hM_out q
      have hmem_Eopen : E'.F (handleToEuc4 q.1) ∈ E'.F '' cdx25B_openAnnulus := by
        refine ⟨handleToEuc4 q.1, ⟨?_, ?_, ?_⟩, rfl⟩
        · change 1 ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1‖
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]
        · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1‖ < 3 / 2
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, hu1]; norm_num
        · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).2‖ ≤ 1
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2.2
      exact Set.disjoint_left.mp hE_openCar (hpt_E ▸ hmem_Eopen) hCar
  -- 5-branch proof of `Disjoint (T_tor_M.F '' cdx25B_openAnnulus) (E'.F '' cdx25B_annulus)`:
  have hSep_TE : Disjoint (T_tor_M.F '' cdx25B_openAnnulus) (E'.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro pt ⟨z, hz, rfl⟩ hE
    obtain ⟨u_E, w_E, R_E, huE, hwE, hRE1, hRE2, hEqE⟩ := hE_param _ hE
    let z_E_raw : Euc4 := torusThickMap (rotAngle2D ((1 / 8 : ℝ) * w_E 0) torusAntiE0)
      u_E (R_E • rotAngle2D ((1 / 8 : ℝ) * w_E 1) torusAntiE0)
    let z_E_pin : Euc4 := s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn z_E_raw
    have hE_Vinj : cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn z_E_raw ∈ J.D.V.V_inj t :=
      hWide_Vinj u_E w_E R_E huE hwE hRE1 (by linarith)
    have hE_pin := hPinch_V_and_wide huE (by linarith) (by linarith : R_E ≤ 1 + (5 / 4 : ℝ) * d)
    have hE_ge : 1 + ε_s - (1 + d) * ε_t0 ≤ ‖torusThickInvV z_E_pin‖ := by
      have h1 : 1 + ε_s - R_E * ε_t0 ≤ ‖torusThickInvV z_E_pin‖ := hE_pin.2.2.1
      nlinarith only [h1, hRE2, hhp.hεt0_pos]
    rcases hT_open (T_thin.F z) (hTh_open ⟨z, hz, rfl⟩) with ⟨hV, hV_lt⟩ | hH | hF | hB4 | ⟨u_T, w_T, R_T, huT, hwT, hRT1, hRT2, hPin⟩
    · -- Branch 1: `V_inj` + `T_tap` injectivity contradicts `‖torusThickInvV‖` separation!
      have hT_Vinj : T_tap (T_thin.F z) ∈ J.D.V.V_inj t := J.hVert_Vinj p ⟨T_thin.F z, hV, rfl⟩
      have hTap_eq : T_tap (T_thin.F z) = T_tap z_E_pin := by
        rw [hE_pin.2.2.2]
        exact J.D.V.hVinj_inj t hT_Vinj hE_Vinj hEqE
      have hz_eq : T_thin.F z = z_E_pin := (cdxUltra25_radialTaperTwist_leftInverse _ _ _).injective hTap_eq
      rw [hz_eq] at hV_lt; linarith
    · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id le_rfl hH
      exact Set.disjoint_left.mp hE_disj_HFK hE
        (Or.inl (Or.inl ⟨T_thin.F z, hH, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩))
    · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id le_rfl hF
      exact Set.disjoint_left.mp hE_disj_HFK hE
        (Or.inl (Or.inr ⟨T_thin.F z, cdx25B2_torusBox4D_mem_iff.mpr (by
          obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hEq⟩ := cdx25B2_torusBox4D_mem_iff.mp hF
          exact ⟨α, ψ, v, h1, h2, h3, by linarith, h5, hEq⟩), by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩))
    · obtain ⟨_, _, _, hid⟩ := hBox_open_and_id (by linarith [hrend_hi, h4e_μ]) hB4
      exact Set.disjoint_left.mp hE_disj_HFK hE
        (Or.inr ⟨T_thin.F z, hBox4_sub_Kenv hB4, by change (S1.t t.1).torusMap t.2.1 _ = _; rw [hid]⟩)
    · -- Branch 5: `J.D.W.regular` injectivity on `swarmParTorusOpenDom` forces `R_T = R_E`, contradicting `R_E ≤ 1 + d < R_T`!
      let z_T_raw : Euc4 := torusThickMap (rotAngle2D ((σ / 8) * w_T 0) torusAntiE0)
        u_T (R_T • rotAngle2D ((σ / 8) * w_T 1) torusAntiE0)
      have hT_pin := hPinch_V_and_wide huT (by linarith) hRT2
      have hFend_eq : cdxUltra25_widePlanTEnd J.D.W.old p sgn z_T_raw =
          cdxUltra25_widePlanTEnd J.D.W.old p sgn z_E_raw := by
        change (S1.t t.1).torusMap t.2.1 (T_tap (T_thin.F z)) = _ at hEqE
        rw [hPin, hT_pin.2.2.2] at hEqE
        exact hEqE
      have hαT : |(σ / 8) * w_T 0| ≤ 1 / 8 := by
        have hw0 : |w_T 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w_T (0 : Fin 2)).trans hwT
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < σ / 8)]
        nlinarith only [hw0, hσ0, hσ1]
      have hαE : |(1 / 8 : ℝ) * w_E 0| ≤ 1 / 8 := by
        have hw0 : |w_E 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w_E (0 : Fin 2)).trans hwE
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
      have hT_dom : z_T_raw ∈ swarmParTorusOpenDom :=
        swMidJ_shell_exit_mem_parOpenDom huT hαT (by linarith) (by linarith [hRT2, hd16])
      have hE_dom : z_E_raw ∈ swarmParTorusOpenDom :=
        swMidJ_shell_exit_mem_parOpenDom huE hαE (by linarith) (by linarith [hRE2, hd16])
      have hraw_eq : z_T_raw = z_E_raw := (J.D.W.regular p sgn).2.2.1 hT_dom hE_dom hFend_eq
      have hRT_norm : ‖torusThickInvV z_T_raw‖ = R_T := by
        have hnv : ‖R_T • rotAngle2D ((σ / 8) * w_T 1) torusAntiE0‖ = R_T := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
        have hv0 : |(R_T • rotAngle2D ((σ / 8) * w_T 1) torusAntiE0) 0| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)).trans_eq hnv).trans_lt (by linarith [hRT2, hd16])
        have hv1 : |(R_T • rotAngle2D ((σ / 8) * w_T 1) torusAntiE0) 1| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (1 : Fin 2)).trans_eq hnv).trans_lt (by linarith [hRT2, hd16])
        rw [(torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0]) huT hv0 hv1).2.2.1, hnv]
      have hRE_norm : ‖torusThickInvV z_E_raw‖ = R_E := by
        have hnv : ‖R_E • rotAngle2D ((1 / 8 : ℝ) * w_E 1) torusAntiE0‖ = R_E := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_rotAngle2D, norm_torusAntiE0, mul_one]
        have hv0 : |(R_E • rotAngle2D ((1 / 8 : ℝ) * w_E 1) torusAntiE0) 0| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)).trans_eq hnv).trans_lt (by linarith [hRE2, hd16])
        have hv1 : |(R_E • rotAngle2D ((1 / 8 : ℝ) * w_E 1) torusAntiE0) 1| < 2 :=
          ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (1 : Fin 2)).trans_eq hnv).trans_lt (by linarith [hRE2, hd16])
        rw [(torusThickInv_leftInverse_open (by rw [norm_rotAngle2D, norm_torusAntiE0]) huE hv0 hv1).2.2.1, hnv]
      have hR_eq : R_T = R_E := by rw [← hRT_norm, ← hRE_norm, hraw_eq]
      linarith
  exact ⟨T_tor_M, hM_in, hM_out, hM_res, hM_room, hM_A, hM_car, hM_exact, hM_sph, hSep_TE⟩

end LiftedTorusConnector


#print axioms Poincare4DModern.Core.swMidJ_lift_torusConnector_and_sep

end Poincare4DModern.Core
