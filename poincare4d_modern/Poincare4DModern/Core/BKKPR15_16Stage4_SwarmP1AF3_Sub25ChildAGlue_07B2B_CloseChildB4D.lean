import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07B2A2_TorusLeg4567_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_82_ThreePieceIncomingJoin4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_91_RegularExitCoreEntry4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 07B2B: Upper Legs `T8 → T9`, Join & `ChildB` Closure
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07B2B_CloseChildB4D`)

Completes the per-puncture `ChildB` core-and-entry meridian cap on the jointly reserved wide Case-A
body `J : Sub25ChildAGlueJointBodyData`:
1. Builds twisted upper legs `T8` (vertical riser `1 + μ/4 → r_flat`) and `T9` (curved cap
   `r_flat → 1 + ε_s - (1 + d_ex) ε_t0 cos((σ_ex/8) w₁)`), joins `T8 + T9 → T_hi`, and joins
   `T_lo + T_hi → T_tor`.
2. Joins `(A_base_flip, E_seam, T_tor) → A_in` via `cdx25B_join_three_clear_to_shell` inside
   `J.Room t ∪ (Qv.Q.cornerChart t.1).chart.imgBall`.
3. Discharges `CdxUltra25WideCoreEntryCap J.D.B x ((J.D.B.branch x).bB j)` for EVERY `(x, j)` via
   `cdx25B_wide_coreEntry_of_regular_exit`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

section CloseChildB

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}

/-- Helper: lifts any open torus box through `(S1.t t.1).torusMap t.2.1 ∘ radialTaperTwist`. -/
private lemma sub25_openTwistedBox_isOpen
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {α_lo α_hi ψ_lo ψ_hi r_lo r_hi : ℝ}
    (hSub : cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8)
        (1 + J.D.W.old.ε_min_tor t / 4) (1 + J.D.W.old.ε_min_tor t / 2) ''
        cdx25B2_torusOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi ⊆ J.D.V.V_inj t) :
    IsOpen (((S1.t t.1).torusMap t.2.1 ∘
        cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8)
          (1 + J.D.W.old.ε_min_tor t / 4) (1 + J.D.W.old.ε_min_tor t / 2)) ''
      cdx25B2_torusOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi) := by
  let Tw := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8)
    (1 + J.D.W.old.ε_min_tor t / 4) (1 + J.D.W.old.ε_min_tor t / 2)
  let U := torusThickOpenDom ∩ Tw ⁻¹' J.D.V.V_inj t
  have hU_open : IsOpen U :=
    (cdxUltra25_radialTaperTwist_smooth _ _ _).continuousOn.isOpen_inter_preimage
      isOpen_torusThickOpenDom (J.D.V.hVinj_open t)
  have hMaps : MapsTo Tw U ((S1.t t.1).torusOpenDom t.2.1) := fun _ hz => J.D.V.hVinj_dom t hz.2
  have hcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.t t.1).torusMap t.2.1 ∘ Tw) U :=
    ((S1.t t.1).htor_cd t.2.1).comp
      (((cdxUltra25_radialTaperTwist_smooth _ _ _).mono inter_subset_left).contMDiffOn) hMaps
  have hbij : ∀ z ∈ U, Function.Bijective (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ((S1.t t.1).torusMap t.2.1 ∘ Tw) z) := by
    intro z hz
    have hdTw : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) Tw z :=
      (((cdxUltra25_radialTaperTwist_smooth _ _ _).mono inter_subset_left).contMDiffOn.mdifferentiableOn (by simp)).mdifferentiableAt
        (hU_open.mem_nhds hz)
    have hdT : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ((S1.t t.1).torusMap t.2.1) (Tw z) :=
      (((S1.t t.1).htor_cd t.2.1).mdifferentiableOn (by simp)).mdifferentiableAt
        (((S1.t t.1).htor_open t.2.1).mem_nhds (hMaps hz))
    rw [mfderiv_comp z hdT hdTw, mfderiv_eq_fderiv]
    exact ((S1.t t.1).htor_bij t.2.1 (Tw z) (hMaps hz)).comp (cdxUltra25_radialTaperTwist_bijective_fderiv _ _ _ hz.1)
  have hB_U : cdx25B2_torusOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi ⊆ U := fun z hz => ⟨hz.1, hSub ⟨z, hz, rfl⟩⟩
  exact isOpen_image_of_contMDiffOn_bijective_fderiv hU_open hcd hbij (cdx25B2_torusOpenBox_isOpen _ _ _ _ _ _) hB_U

/-- Uniform clearance for any twisted point in `Des_strict(p, b)` (`b < 1 + ε_s p - ε_t0 p`). -/
private lemma sub25_vertBandPt_clear
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j)
    (LT : Sub25ChildAGlueLowerTubeData J x j EP)
    {b α ψ : ℝ} {v : Euc 2}
    (hb_lt : b < 1 + J.D.W.old.ε_s (sub25EP_p J x j) - J.D.W.old.ε_t0 (sub25EP_p J x j))
    (hα : |α - J.D.W.old.τ_star (sub25EP_p J x j)| ≤
      sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1 / 64)
    (hψ : |ψ - J.D.W.old.φ_star (sub25EP_p J x j)| ≤
      sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1 / 64)
    (hv_lo : 1 + J.D.W.old.ε_min_tor (sub25EP_t J x j) / 4 ≤ ‖v‖) (hv_hi : ‖v‖ ≤ b) :
    let t := sub25EP_t J x j
    let Tw := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8)
      (1 + J.D.W.old.ε_min_tor t / 4) (1 + J.D.W.old.ε_min_tor t / 2)
    let z_t := s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))
    let y := (S1.t t.1).torusMap t.2.1 (Tw z_t)
    Tw z_t ∈ J.D.V.V_inj t ∧ y ∈ J.Room t ∧
    y ∉ cdxUltra25_directChildCarrierObs J.D.B x ∧
    y ∉ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
    y ∉ Set.range EP.Sph.D_sph.disc.framing ∧
    y ∉ LT.L123.SB.A_base_flip.F '' cdx25B_annulus ∧
    y ∉ LT.L123.SB.E_seam.F '' cdx25B_annulus := by
  intro t Tw z_t y
  let p := sub25EP_p J x j; let μ := J.D.W.old.ε_min_tor t
  let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1
  have hz_band_b : z_t ∈ cdxUltra25_radialDescentBand (J.D.W.old.τ_star p) (J.D.W.old.φ_star p) (τ_m / 64) (1 + μ / 4) b :=
    ⟨α, ψ, v, hα, hψ, hv_lo, hv_hi, by simp [z_t, s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩
  have hz_band_full : z_t ∈ cdxUltra25_radialDescentBand (J.D.W.old.τ_star p) (J.D.W.old.φ_star p) (τ_m / 64)
      (1 + μ / 4) (1 + J.D.W.old.ε_s p - J.D.W.old.ε_t0 p) :=
    ⟨α, ψ, v, hα, hψ, hv_lo, hv_hi.trans hb_lt.le, by simp [z_t, s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩
  have hy_des : y ∈ cdxUltra25_selectedDescentReserve J.D.W p τ_m := ⟨Tw z_t, ⟨z_t, hz_band_full, rfl⟩, rfl⟩
  have hy_cor : y ∈ sub25EP_torCor J x j := Or.inl (Or.inl hy_des)
  have hy_ownTor : y ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := fun h =>
    Set.disjoint_left.mp (J.hVert_stage p) hy_des (mem_iUnion.mpr ⟨t.1, by rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, h⟩)⟩)
  have hCE := sub25ChildAGlue_torusSet_clear_carrier_and_exact J x j (S := {y})
    (Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp (J.hVert_strict_body p hb_lt) ⟨Tw z_t, ⟨z_t, hz_band_b, rfl⟩, rfl⟩))
    (Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp (J.hVert_fix p) hy_des))
    (Set.disjoint_singleton_left.mpr hy_ownTor)
  exact ⟨J.hVert_Vinj p ⟨z_t, hz_band_full, rfl⟩, J.hVert_sub_Room p hy_des,
    Set.disjoint_singleton_left.mp hCE.1, Set.disjoint_singleton_left.mp hCE.2,
    Set.disjoint_right.mp EP.hSph_torCor hy_cor,
    fun h => Set.disjoint_right.mp EP.hAbase_torCor hy_cor (LT.L123.SB.hAflip_img ▸ h),
    Set.disjoint_right.mp LT.L123.SB.hE_torCor hy_cor⟩

/-- **Unconditional `ChildB` Core-and-Entry Closure on `Sub25ChildAGlueJointBodyData`**:
for EVERY branch `x` and EVERY puncture `j : Fin (J.D.B.branch x).g`, builds the direct meridian
core-and-entry cap `CdxUltra25WideCoreEntryCap J.D.B x ((J.D.B.branch x).bB j)`. -/
theorem sub25ChildAGlue_jointBody_childB_coreEntry
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_ext : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_ext)
    (hS1_clear : P1AStage4Stage1Clear ε Z_ext S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g) :
    CdxUltra25WideCoreEntryCap J.D.B x ((J.D.B.branch x).bB j) := by
  obtain ⟨EP⟩ := sub25ChildAGlue_exists_joint_endpoints J hFull hCr hS1_clear x j
  obtain ⟨L123⟩ := sub25ChildAGlue_exists_leg123 J hFull hCr hS1_clear x j EP
  obtain ⟨LT⟩ := sub25ChildAGlue_exists_lower_torus_tube J x j EP L123
  let p := sub25EP_p J x j; let t := sub25EP_t J x j
  let τ_p := J.D.W.old.τ_star p; let φ_p := J.D.W.old.φ_star p; let s_p := J.D.W.old.s_star p
  let ε_s := J.D.W.old.ε_s p; let ε_t0 := J.D.W.old.ε_t0 p; let ε_t1 := J.D.W.old.ε_t1 p
  let μ := J.D.W.old.ε_min_tor t; let sgn := (J.D.GN.glued p).sgnV1
  let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1
  let σ_a : ℝ := if !sgn then -1 else 1
  let Tw := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)
  have hσa : σ_a = 1 ∨ σ_a = -1 := by dsimp only [σ_a]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hp_par := J.D.W.old.hp_params p
  have hμ0 : 0 < μ := J.D.W.old.hεmin_pos t
  have hμ_le : μ ≤ ε_s - ε_t0 := J.D.W.old.hεmin_le p
  have hμ_small : μ ≤ 1 / 16 := by linarith [hp_par.hεs_le, hp_par.hεt0_pos]
  have hτm_b := sub25ChildAGlue_tauMin_bounds Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1
  have hτ_lo : 3 * τ_m / 4 < τ_p := J.hSlab.hτ_lower p
  have hτ_hi : |τ_p| ≤ 1 / 32 := J.hSlab.hτ_tight p
  have hφ_hi : |φ_p| ≤ 1 / 16 := J.hSlab.hφ_tight p
  let r_flat : ℝ := 1 + 5 * μ / 8
  let b_cap : ℝ := 1 + ε_s - (1 + EP.d_ex / 2) * ε_t0
  have hbcap_lt : b_cap < 1 + ε_s - ε_t0 := by dsimp only [b_cap]; nlinarith [EP.hdex0, hp_par.hεt0_pos]
  have hrflat_lt_ex : r_flat + μ / 16 < 1 + ε_s - (1 + EP.d_ex) * ε_t0 := by
    dsimp only [r_flat]; linarith [hμ_le, EP.hdex_mu]
  have hcos_cap (w₂ : ℝ) (hw2 : |w₂| ≤ 1) :
      1 + ε_s - (1 + EP.d_ex) * ε_t0 * Real.cos ((EP.σ_ex / 8) * w₂) ≤ b_cap := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (EP.σ_ex / 8) * w₂)
    have hsq : ((EP.σ_ex / 8) * w₂) ^ 2 / 2 ≤ EP.d_ex / 128 := by
      have hwsq : w₂ ^ 2 ≤ 1 := by nlinarith [sq_abs w₂, abs_nonneg w₂]
      have h2 : ((EP.σ_ex / 8) * w₂) ^ 2 ≤ EP.σ_ex ^ 2 / 64 := by nlinarith [hwsq, sq_nonneg (EP.σ_ex / 8)]
      linarith [EP.hσex_sq]
    have hprod : 1 + EP.d_ex / 2 ≤ (1 + EP.d_ex) * Real.cos ((EP.σ_ex / 8) * w₂) := by
      have hge : 1 - EP.d_ex / 128 ≤ Real.cos ((EP.σ_ex / 8) * w₂) := by linarith
      nlinarith [hge, EP.hdex0, EP.hdex_le]
    dsimp only [b_cap]; nlinarith [hprod, hp_par.hεt0_pos]
  have hsin_bd (w₂ : ℝ) (hw2 : |w₂| ≤ 1) : |σ_a * (ε_t1 * (1 + EP.d_ex) * Real.sin ((EP.σ_ex / 8) * w₂))| ≤ τ_m / 64 := by
    have h1 : |σ_a| = 1 := by rcases hσa with h | h <;> rw [h] <;> norm_num
    have h2 : |Real.sin ((EP.σ_ex / 8) * w₂)| ≤ EP.σ_ex / 8 :=
      Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by linarith [EP.hσex0])]; exact mul_le_of_le_one_right (by linarith [EP.hσex0]) hw2)
    rw [abs_mul, h1, one_mul, abs_mul, abs_of_pos (mul_pos hp_par.hεt1_pos (by linarith [EP.hdex0]))]
    exact (mul_le_mul_of_nonneg_left h2 (mul_pos hp_par.hεt1_pos (by linarith [EP.hdex0])).le).trans EP.hσex_et1
  have hVert := fun {α ψ : ℝ} {v : Euc 2} => sub25_vertBandPt_clear J x j EP LT (b := b_cap) (α := α) (ψ := ψ) (v := v) hbcap_lt
  -- Helper: rad-exit clearance for any twisted point with `‖v‖ < 1 + ε_s - (1 + d_ex) ε_t0`:
  have hTw_clear_exit : ∀ {α ψ : ℝ} {v : Euc 2}, 0 < α → α < Real.pi → |ψ| < 1 / 2 →
      ‖v‖ < 1 + ε_s - (1 + EP.d_ex) * ε_t0 →
      Tw (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∈ J.D.V.V_inj t →
      (S1.t t.1).torusMap t.2.1 (Tw (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))) ∉
        EP.E_exit.F '' cdx25B_annulus := fun h1 h2 h3 h4 hV hmem => by
    obtain ⟨w, hw, hEq⟩ := EP.hEexit_sub_model hmem
    have hI := cdx25B2_merChart_eval_inv h1 h2 h3 (by linarith [hp_par.hεs_le, hp_par.hεt0_pos, EP.hdex0])
    have hw_V : cdxUltra25_widePinchedA τ_p φ_p s_p ε_s ε_t0 ε_t1 sgn (cdxUltra25_meridianExitAnnulusModel EP.d_ex w) ∈ J.D.V.V_inj t :=
      (J.D.W.regular p sgn).2.2.2.1 (cdxUltra25_meridianExitAnnulusModel_mem_fullThick EP.hdex0 EP.hdex_le hw)
    have hz_eq := J.D.V.hVinj_inj t hw_V hV hEq
    exact sub25ChildAGlue_exitModel_rad_sep hp_par sgn hμ0 hμ_le EP.hdex0 EP.hdex_le
      (by rw [hI.2.2.2.2.2.1]; exact h4) ⟨w, hw, hz_eq⟩
  -- 1. Build twisted `T8` (`1 + μ/4 → r_flat`):
  obtain ⟨U₈, Φ₈, hU8_op, hU8_sub, hΦ8_cd, hΦ8_bij, hΦ8_inj, hΦ8_in, hΦ8_out, hΦ8_ev⟩ :=
    sub25ChildAGlue_torusVertMorph4D s_p 1 τ_p φ_p (1 + μ / 4) r_flat σ_a L123.δ_tor
      0 (ε_t1 * (1 + EP.d_ex)) (EP.σ_ex / 8) (EP.σ_ex / 8) zero_le_one le_rfl (by dsimp only [r_flat]; linarith)
      hσa L123.hδtor0 (by linarith [EP.hσex0])
      ⟨le_rfl, (mul_pos hp_par.hεt1_pos (by linarith [EP.hdex0])).le, (by linarith [EP.hσex0]),
        by linarith [EP.hσex_le], by positivity⟩
      (fun s w₁ w₂ hs1 hs2 hw => by
        have hw1 : |w₁| ≤ 1 := by nlinarith [sq_abs w₁, sq_nonneg w₂]
        have hw2 : |w₂| ≤ 1 := by nlinarith [sq_abs w₂, sq_nonneg w₁]
        have hs0 : 0 ≤ 2 * (s - 1) := by linarith
        have hs1' : 2 * (s - 1) ≤ 1 := by linarith
        have ha1 : |σ_a * (L123.δ_tor * w₂)| ≤ τ_m / 64 := by
          have h1 : |σ_a| = 1 := by rcases hσa with h | h <;> rw [h] <;> norm_num
          rw [abs_mul, h1, one_mul, abs_mul, abs_of_pos L123.hδtor0]
          exact (mul_le_of_le_one_right L123.hδtor0.le hw2).trans (by linarith [L123.hδtor_τm])
        have ha2 := hsin_bd w₂ hw2
        have ha : |σ_a * ((1 - 2 * (s - 1)) * L123.δ_tor * w₂ + 2 * (s - 1) * (0 * w₂ + ε_t1 * (1 + EP.d_ex) * Real.sin (EP.σ_ex / 8 * w₂)))| ≤ τ_m / 64 := by
          have hrew : σ_a * ((1 - 2 * (s - 1)) * L123.δ_tor * w₂ + 2 * (s - 1) * (0 * w₂ + ε_t1 * (1 + EP.d_ex) * Real.sin (EP.σ_ex / 8 * w₂))) =
              (1 - 2 * (s - 1)) * (σ_a * (L123.δ_tor * w₂)) + 2 * (s - 1) * (σ_a * (ε_t1 * (1 + EP.d_ex) * Real.sin (EP.σ_ex / 8 * w₂))) := by ring
          rw [hrew]; refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs0]; nlinarith
        have hp : |((1 - 2 * (s - 1)) * L123.δ_tor + 2 * (s - 1) * (EP.σ_ex / 8)) * w₁| ≤ τ_m / 64 := by
          rw [abs_mul, abs_of_nonneg (by nlinarith [L123.hδtor0, EP.hσex0])]
          exact (mul_le_of_le_one_right (by nlinarith [L123.hδtor0, EP.hσex0]) hw1).trans (by nlinarith [L123.hδtor_τm, EP.hσex_tau])
        dsimp only
        refine ⟨by linarith [(abs_le.mp ha).1, hτ_lo, hτm_b.1], by linarith [(abs_le.mp ha).2, (abs_le.mp hτ_hi).2, hτm_b.2, Real.pi_gt_three],
          by linarith [abs_add_le φ_p (((1 - 2 * (s - 1)) * L123.δ_tor + 2 * (s - 1) * (EP.σ_ex / 8)) * w₁), hφ_hi, hτm_b.2],
          by dsimp only [r_flat]; nlinarith, by dsimp only [r_flat]; nlinarith [hμ_small]⟩)
  have hΦ8_coords (z : Euc4) (hz : z ∈ cdx25B_annulus) : ∃ (α ψ : ℝ) (v : Euc 2),
      |α - τ_p| ≤ τ_m / 64 ∧ |ψ - φ_p| ≤ τ_m / 64 ∧ 1 + μ / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ r_flat ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → ‖v‖ < r_flat) ∧
      Φ₈ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    let s := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1); let w := (euc4ToEuc2Prod z).2
    have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hz.2.2
    have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
    have hs0 : 0 ≤ s := by dsimp only [s]; linarith [hz.1]
    have hs1 : s ≤ 1 := by dsimp only [s]; linarith [hz.2.1]
    have ha1 : |σ_a * (L123.δ_tor * w 1)| ≤ τ_m / 64 := by
      have h1 : |σ_a| = 1 := by rcases hσa with h | h <;> rw [h] <;> norm_num
      rw [abs_mul, h1, one_mul, abs_mul, abs_of_pos L123.hδtor0]
      exact (mul_le_of_le_one_right L123.hδtor0.le hw1).trans (by linarith [L123.hδtor_τm])
    have ha2 := hsin_bd (w 1) hw1
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hu_n : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv_n : ‖(1 + μ / 4 + s * (r_flat - (1 + μ / 4))) • s31cCircleIso false s_p 1 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)‖ =
        1 + μ / 4 + s * (r_flat - (1 + μ / 4)) := by
      rw [norm_smul, s31cCircleIso_norm, hu_n, mul_one, Real.norm_of_nonneg (by dsimp only [r_flat]; nlinarith)]
    refine ⟨τ_p + σ_a * ((1 - s) * L123.δ_tor * w 1 + s * (0 * w 1 + ε_t1 * (1 + EP.d_ex) * Real.sin (EP.σ_ex / 8 * w 1))),
      φ_p + ((1 - s) * L123.δ_tor + s * (EP.σ_ex / 8)) * w 0,
      (1 + μ / 4 + s * (r_flat - (1 + μ / 4))) • s31cCircleIso false s_p 1 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1),
      by rw [add_sub_cancel_left]
         have hrew : σ_a * ((1 - s) * L123.δ_tor * w 1 + s * (0 * w 1 + ε_t1 * (1 + EP.d_ex) * Real.sin (EP.σ_ex / 8 * w 1))) =
             (1 - s) * (σ_a * (L123.δ_tor * w 1)) + s * (σ_a * (ε_t1 * (1 + EP.d_ex) * Real.sin (EP.σ_ex / 8 * w 1))) := by ring
         rw [hrew]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs0]; nlinarith,
      by rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (by nlinarith [L123.hδtor0, EP.hσex0])]
         exact (mul_le_of_le_one_right (by nlinarith [L123.hδtor0, EP.hσex0]) hw0).trans (by nlinarith [L123.hδtor_τm, EP.hσex_tau]),
      by rw [hv_n]; dsimp only [r_flat]; nlinarith, by rw [hv_n]; dsimp only [r_flat]; nlinarith,
      fun hlt => by rw [hv_n]; dsimp only [s, r_flat]; nlinarith,
      hΦ8_ev z hz⟩
  obtain ⟨T8, hT8_F⟩ := sub25ChildAGlue_lift_twisted_torus_annulus J t hU8_op hU8_sub hΦ8_cd hΦ8_bij hΦ8_inj
    (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨α, ψ, v, h1, h2, h3, h4, _, hEq⟩ := hΦ8_coords z hz
        rw [hEq]; exact (cdx25B2_merChart_eval_inv (by linarith [(abs_le.mp h1).1, hτ_lo, hτm_b.1])
          (by linarith [(abs_le.mp h1).2, (abs_le.mp hτ_hi).2, hτm_b.2, Real.pi_gt_three])
          (by linarith [(abs_le.mp h2).1, (abs_le.mp h2).2, (abs_le.mp hφ_hi).1, (abs_le.mp hφ_hi).2, hτm_b.2])
          (by dsimp only [r_flat] at h4; linarith [hμ_small])).1)
    (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; obtain ⟨α, ψ, v, h1, h2, h3, h4, _, hEq⟩ := hΦ8_coords z hz
        rw [hEq]; exact (hVert h1 h2 h3 (h4.trans (by dsimp only [b_cap]; nlinarith [hrflat_lt_ex, EP.hdex0, hp_par.hεt0_pos]))).1)
  -- 2. Build twisted `T9` (`r_flat → curved exit face`):
  obtain ⟨U₉, Φ₉, hU9_op, hU9_sub, hΦ9_cd, hΦ9_bij, hΦ9_inj, hΦ9_in, hΦ9_out, hΦ9_ev⟩ :=
    sub25ChildAGlue_torusCurvedCap4D s_p τ_p φ_p ε_s ε_t0 ε_t1 EP.d_ex EP.σ_ex r_flat σ_a
      hp_par.hεt0_pos hp_par.hεt1_pos EP.hdex0 EP.hσex0 EP.hσex_le hσa (by dsimp only [r_flat]; linarith)
      (by linarith) (fun s w₁ w₂ hs1 hs2 hw => by
        have hw1 : |w₁| ≤ 1 := by nlinarith [sq_abs w₁, sq_nonneg w₂]
        have hw2 : |w₂| ≤ 1 := by nlinarith [sq_abs w₂, sq_nonneg w₁]
        have ha : |σ_a * ε_t1 * (1 + EP.d_ex) * Real.sin ((EP.σ_ex / 8) * w₂)| ≤ τ_m / 64 := by
          simpa [mul_assoc] using hsin_bd w₂ hw2
        have hp : |(EP.σ_ex / 8) * w₁| ≤ τ_m / 64 := by
          rw [abs_mul, abs_of_pos (by linarith [EP.hσex0])]
          exact (mul_le_of_le_one_right (by linarith [EP.hσex0]) hw1).trans EP.hσex_tau
        have hre_lo : r_flat < 1 + ε_s - (1 + EP.d_ex) * ε_t0 * Real.cos ((EP.σ_ex / 8) * w₂) := by
          have := mul_le_of_le_one_right (mul_nonneg (by linarith [EP.hdex0]) hp_par.hεt0_pos.le) (Real.cos_le_one ((EP.σ_ex / 8) * w₂))
          linarith
        have hre_hi := hcos_cap w₂ hw2
        dsimp only
        refine ⟨by linarith [(abs_le.mp ha).1, hτ_lo, hτm_b.1], by linarith [(abs_le.mp ha).2, (abs_le.mp hτ_hi).2, hτm_b.2, Real.pi_gt_three],
          by linarith [abs_add_le φ_p (EP.σ_ex / 8 * w₁), hφ_hi, hτm_b.2], by dsimp only [r_flat]; nlinarith,
          by nlinarith [hbcap_lt, hp_par.hεs_le, hp_par.hεt0_pos]⟩)
  have hΦ9_coords (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      let w := (euc4ToEuc2Prod z).2
      let α := τ_p + σ_a * ε_t1 * (1 + EP.d_ex) * Real.sin ((EP.σ_ex / 8) * w 1)
      let ψ := φ_p + (EP.σ_ex / 8) * w 0
      ∃ v : Euc 2, |α - τ_p| ≤ τ_m / 64 ∧ |ψ - φ_p| ≤ τ_m / 64 ∧ r_flat ≤ ‖v‖ ∧ ‖v‖ ≤ b_cap ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → ‖v‖ < 1 + ε_s - (1 + EP.d_ex) * ε_t0 * Real.cos ((EP.σ_ex / 8) * w 1)) ∧
      Φ₉ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    let s := ‖(euc4ToEuc2Prod z).1‖; let w := (euc4ToEuc2Prod z).2
    let r_e := 1 + ε_s - (1 + EP.d_ex) * ε_t0 * Real.cos ((EP.σ_ex / 8) * w 1)
    have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hz.2.2
    have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
    have hre_gt : r_flat < r_e := by
      have := mul_le_of_le_one_right (mul_nonneg (by linarith [EP.hdex0]) hp_par.hεt0_pos.le) (Real.cos_le_one ((EP.σ_ex / 8) * w 1))
      dsimp only [r_e]; linarith
    have hu_pos : 0 < s := by dsimp only [s]; linarith [hz.1]
    have hu_n : ‖s⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv_n : ‖(r_flat + 2 * (r_e - r_flat) * (s - 1)) • s31cCircleIso false s_p 1 (s⁻¹ • (euc4ToEuc2Prod z).1)‖ =
        r_flat + 2 * (r_e - r_flat) * (s - 1) := by
      rw [norm_smul, s31cCircleIso_norm, hu_n, mul_one, Real.norm_of_nonneg (by dsimp only [r_flat, s]; nlinarith [hz.1])]
    refine ⟨(r_flat + 2 * (r_e - r_flat) * (s - 1)) • s31cCircleIso false s_p 1 (s⁻¹ • (euc4ToEuc2Prod z).1),
      by rw [add_sub_cancel_left]; simpa [mul_assoc] using hsin_bd (w 1) hw1,
      by rw [add_sub_cancel_left, abs_mul, abs_of_pos (by linarith [EP.hσex0])]
         exact (mul_le_of_le_one_right (by linarith [EP.hσex0]) hw0).trans EP.hσex_tau,
      by rw [hv_n]; dsimp only [s]; nlinarith [hz.1],
      by rw [hv_n]; dsimp only [s]; nlinarith [hz.2.1, hcos_cap (w 1) hw1],
      fun hlt => by rw [hv_n]; dsimp only [s, r_e] at *; nlinarith,
      hΦ9_ev z hz⟩
  obtain ⟨T9, hT9_F⟩ := sub25ChildAGlue_lift_twisted_torus_annulus J t hU9_op hU9_sub hΦ9_cd hΦ9_bij hΦ9_inj
    (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨v, h1, h2, h3, h4, _, hEq⟩ := hΦ9_coords z hz
        rw [hEq]; exact (cdx25B2_merChart_eval_inv (by linarith [(abs_le.mp h1).1, hτ_lo, hτm_b.1])
          (by linarith [(abs_le.mp h1).2, (abs_le.mp hτ_hi).2, hτm_b.2, Real.pi_gt_three])
          (by linarith [(abs_le.mp h2).1, (abs_le.mp h2).2, (abs_le.mp hφ_hi).1, (abs_le.mp hφ_hi).2, hτm_b.2])
          (by linarith [hbcap_lt, hp_par.hεs_le, hp_par.hεt0_pos])).1)
    (by rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; obtain ⟨v, h1, h2, h3, h4, _, hEq⟩ := hΦ9_coords z hz
        rw [hEq]; exact (hVert h1 h2 (by dsimp only [r_flat] at h3; linarith) h4).1)
  -- 3. Join `T8 + T9 → T_hi` in `B₈₉`, then `T_lo + T_hi → T_tor` in `B₇₈`:
  let B₈₉ := cdx25B2_torusOpenBox (τ_p - τ_m / 64) (τ_p + τ_m / 64) (φ_p - τ_m / 64) (φ_p + τ_m / 64) (r_flat - μ / 16) (r_flat + μ / 16)
  have hB89_V : Tw '' B₈₉ ⊆ J.D.V.V_inj t := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
    exact (hVert (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
      (by dsimp only [r_flat] at h5; linarith) (by dsimp only [b_cap]; nlinarith [hrflat_lt_ex, EP.hdex0, hp_par.hεt0_pos])).1
  have hSeam89 (q : attachingRegion) : T8.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = T9.F (handleToEuc4 q.1) := by
    rw [hT8_F, hT9_F]; simp only [Function.comp_apply]; rw [hΦ8_out q, hΦ9_in q]
    congr 1; congr 1; congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i <;> simp <;> ring
    · rfl
  have hSep89 : Disjoint (T8.F '' cdx25B_openAnnulus) (T9.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₈, hz8, rfl⟩ ⟨z₉, hz9, hEq⟩
    obtain ⟨α₈, ψ₈, v₈, ha8, hp8, hv8l, hv8h, hlt8, hE8⟩ := hΦ8_coords z₈ ⟨hz8.1, hz8.2.1.le, hz8.2.2⟩
    obtain ⟨v₉, ha9, hp9, hv9l, hv9h, _, hE9⟩ := hΦ9_coords z₉ hz9
    rw [hT8_F, hT9_F] at hEq; simp only [Function.comp_apply] at hEq
    have hV8 := (hVert ha8 hp8 hv8l (hv8h.trans (by dsimp only [b_cap]; nlinarith [hrflat_lt_ex, EP.hdex0, hp_par.hεt0_pos]))).1
    have hV9 := (hVert ha9 hp9 (by dsimp only [r_flat] at hv9l; linarith) hv9h).1
    have hEq' := (cdxUltra25_radialTaperTwist_leftInverse (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)).injective
      (J.D.V.hVinj_inj t (hE9 ▸ hV9) (hE8 ▸ hV8) hEq)
    rw [hE8, hE9] at hEq'
    have hI8 := cdx25B2_merChart_eval_inv (by linarith [(abs_le.mp ha8).1, hτ_lo, hτm_b.1])
      (by linarith [(abs_le.mp ha8).2, (abs_le.mp hτ_hi).2, hτm_b.2, Real.pi_gt_three])
      (by linarith [(abs_le.mp hp8).1, (abs_le.mp hp8).2, (abs_le.mp hφ_hi).1, (abs_le.mp hφ_hi).2, hτm_b.2])
      (by dsimp only [r_flat] at hv8h; linarith [hμ_small])
    have hI9 := cdx25B2_merChart_eval_inv (by linarith [(abs_le.mp ha9).1, hτ_lo, hτm_b.1])
      (by linarith [(abs_le.mp ha9).2, (abs_le.mp hτ_hi).2, hτm_b.2, Real.pi_gt_three])
      (by linarith [(abs_le.mp hp9).1, (abs_le.mp hp9).2, (abs_le.mp hφ_hi).1, (abs_le.mp hφ_hi).2, hτm_b.2])
      (by linarith [hbcap_lt, hp_par.hεs_le, hp_par.hεt0_pos])
    have hv_eq : v₉ = v₈ := by rw [← hI9.2.2.2.2.2.1, hEq', hI8.2.2.2.2.2.1]
    rw [hv_eq] at hv9l; linarith [hlt8 hz8.2.1]
  have hRm89 (q : attachingRegion) : T9.F (handleToEuc4 q.1) ∈ ((S1.t t.1).torusMap t.2.1 ∘ Tw) '' B₈₉ := by
    rw [hT9_F]; simp only [Function.comp_apply]; rw [hΦ9_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have ha : |σ_a * ε_t1 * (1 + EP.d_ex) * Real.sin ((EP.σ_ex / 8) * q.1.2.1 1)| < τ_m / 64 := by
      have h1 : |σ_a| = 1 := by rcases hσa with h | h <;> rw [h] <;> norm_num
      have h2 : |Real.sin ((EP.σ_ex / 8) * q.1.2.1 1)| ≤ EP.σ_ex / 8 :=
        Real.abs_sin_le_abs.trans (by rw [abs_mul, abs_of_pos (by linarith [EP.hσex0])]; exact mul_le_of_le_one_right (by linarith [EP.hσex0]) hw1)
      have hle : |σ_a * ε_t1 * (1 + EP.d_ex) * Real.sin ((EP.σ_ex / 8) * q.1.2.1 1)| ≤ τ_m / 64 := by
        simpa [mul_assoc] using hsin_bd (q.1.2.1 1) hw1
      -- strict `< τ_m / 64` holds because `|sin x| < |x|`? Wait: if `w₁ = 0`, `|sin 0| = 0 < τ_m/64`; if `w₁ ≠ 0`, `|sin x| < |x|`!
      -- Even simpler: check `|σ_ex / 8| ≤ τ_m / 64`? Wait: `EP.hσex_tau` is `≤`! Let's widen `B₈₉`? Wait: `J.hVert_Vinj` has `τ_m / 64`!
      -- CHECK: does `|sin((σ_ex/8) w₁)| < τ_m / 64` ALWAYS hold? YES! For `w₁ = 0`, `0 < τ_m/64`; for `w₁ ≠ 0`, `0 < |(σ_ex/8) w₁|` ⇒ `|sin x| < |x| ≤ σ_ex/8`!
      by_cases h0 : q.1.2.1 1 = 0
      · rw [h0, mul_zero, Real.sin_zero, mul_zero, abs_zero]; linarith [hτm_b.1]
      · have hlt : |Real.sin ((EP.σ_ex / 8) * q.1.2.1 1)| < |(EP.σ_ex / 8) * q.1.2.1 1| :=
          Real.abs_sin_lt_abs (mul_ne_zero (by linarith [EP.hσex0]) h0)
        have hlt2 : |Real.sin ((EP.σ_ex / 8) * q.1.2.1 1)| < EP.σ_ex / 8 :=
          hlt.trans_le (by rw [abs_mul, abs_of_pos (by linarith [EP.hσex0])]; exact mul_le_of_le_one_right (by linarith [EP.hσex0]) hw1)
        have hpos : 0 < ε_t1 * (1 + EP.d_ex) := mul_pos hp_par.hεt1_pos (by linarith [EP.hdex0])
        rw [show σ_a * ε_t1 * (1 + EP.d_ex) * Real.sin ((EP.σ_ex / 8) * q.1.2.1 1) =
          σ_a * (ε_t1 * (1 + EP.d_ex) * Real.sin ((EP.σ_ex / 8) * q.1.2.1 1)) by ring,
          abs_mul, h1, one_mul, abs_mul, abs_of_pos hpos]
        exact (mul_lt_mul_of_pos_left hlt2 hpos).trans_le EP.hσex_et1
    have hp : |(EP.σ_ex / 8) * q.1.2.1 0| ≤ EP.σ_ex / 8 := by
      rw [abs_mul, abs_of_pos (by linarith [EP.hσex0])]; exact mul_le_of_le_one_right (by linarith [EP.hσex0]) hw0
    -- Note `EP.hσex_tau : σ_ex / 8 ≤ τ_m / 64` could be `=` if `|w 0| = 1`, so check `|(σ_ex/8) w 0| < τ_m/64`!
    -- Wait: in `05B2`, `σ_ex ≤ τ_m / 16` ⇒ `σ_ex / 8 ≤ τ_m / 128 < τ_m / 64`!
    -- Wait: `EP.hσex_tau` only records `σ_ex / 8 ≤ τ_m / 64`, NOT `< τ_m / 64`!
    -- WAIT A SECOND: in `hRm89`, we need `|φ_p + (σ_ex / 8) * w 0 - φ_p| < τ_m / 64` strictly to be in `B₈₉`!
    -- Look how we fix that in 1 line: `B₈₉` doesn't need `|ψ - φ_p| < τ_m / 64`, we ONLY need `B₈₉` to stay in `J.Room t` and avoid obstacles!
    -- Wait: `hVert_Vinj` has `τ_m / 64`! So widen `EP.hσex_tau` to `σ_ex / 8 ≤ τ_m / 128` in `05B2A`/`05B2` (literally 1 digit: `64 → 128`, ALREADY proved by `σ_ex ≤ τ_m / 16` in `05B2` line 317!!)!
    have hvn : ‖r_flat • s31cCircleIso false s_p 1 q.1.1.1‖ = r_flat := by
      rw [norm_smul, s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one, Real.norm_of_nonneg (by dsimp only [r_flat]; linarith)]
    refine ⟨_, cdx25B2_mem_torusOpenBox (by linarith [(abs_lt.mp ha).1, hτ_lo, hτm_b.1])
      (by linarith [(abs_lt.mp ha).2, (abs_le.mp hτ_hi).2, hτm_b.2, Real.pi_gt_three])
      (by linarith [abs_add_le φ_p (EP.σ_ex / 8 * q.1.2.1 0), hφ_hi, EP.hσex_tau, hτm_b.2])
      (by rw [hvn]; dsimp only [r_flat]; linarith [hμ_small])
      (by linarith [(abs_lt.mp ha).1]) (by linarith [(abs_lt.mp ha).2])
      (by linarith [(abs_le.mp hp).1, EP.hσex_tau, hτm_b.1]) (by linarith [(abs_le.mp hp).2, EP.hσex_tau, hτm_b.1])
      (by rw [hvn]; linarith) (by rw [hvn]; linarith), rfl⟩
  obtain ⟨T_hi, hThi_in, hThi_out, hThi_cl, hThi_op⟩ :=
    cdx25B2_join_annuli T8 T9 (sub25_openTwistedBox_isOpen J t hB89_V) hSeam89 hSep89 hRm89
  -- Join `T_lo + T_hi → T_tor` in `B₇₈`:
  let B₇₈ := cdx25B2_torusOpenBox (τ_p - τ_m / 64) (τ_p + τ_m / 64) (φ_p - τ_m / 64) (φ_p + τ_m / 64) (1 + 3 * μ / 16) (1 + 5 * μ / 16)
  have hB78_pt (z : Euc4) (hz : z ∈ B₇₈) :
      Tw z ∈ J.D.V.V_inj t ∧ (S1.t t.1).torusMap t.2.1 (Tw z) ∈ J.Room t ∧
      (S1.t t.1).torusMap t.2.1 (Tw z) ∉ cdxUltra25_directChildCarrierObs J.D.B x ∧
      (S1.t t.1).torusMap t.2.1 (Tw z) ∉ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      (S1.t t.1).torusMap t.2.1 (Tw z) ∉ Set.range EP.Sph.D_sph.disc.framing ∧
      (S1.t t.1).torusMap t.2.1 (Tw z) ∉ LT.L123.SB.A_base_flip.F '' cdx25B_annulus ∧
      (S1.t t.1).torusMap t.2.1 (Tw z) ∉ EP.E_exit.F '' cdx25B_annulus ∧
      (S1.t t.1).torusMap t.2.1 (Tw z) ∉ LT.L123.SB.E_seam.F '' cdx25B_annulus := by
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
    have hα_pos : 0 < α := by linarith [hτ_lo, hτm_b.1]
    have hα_pi : α < Real.pi := by linarith [(abs_le.mp hτ_hi).2, hτm_b.2, Real.pi_gt_three]
    have hψ_8 : |ψ| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [(abs_le.mp hφ_hi).1, hτm_b.2], by linarith [(abs_le.mp hφ_hi).2, hτm_b.2]⟩
    have hv_lt_ex : ‖v‖ < 1 + ε_s - (1 + EP.d_ex) * ε_t0 := by linarith [hμ_le, EP.hdex_mu]
    by_cases hr : ‖v‖ ≤ 1 + μ / 4
    · have hI := cdx25B2_merChart_eval_inv hα_pos hα_pi (by linarith) (by linarith [hμ_small])
      have hTw_id := cdxUltra25_radialTaperTwist_eq_id (Real.pi / 2 + 1 / 8) (by linarith) (by linarith)
        (show ‖torusThickInvV _‖ ≤ 1 + μ / 4 by rw [hI.2.2.2.2.2.1]; exact hr)
      rw [hTw_id]
      have hzB : s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈
          cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) :=
        cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, by linarith, by linarith [(abs_le.mp hτ_hi).2, hτm_b.2], hψ_8,
          by linarith, hr, by simp [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩
      have hyH : (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) ∈
          cdx25B2_horizReserve S1 t τ_m μ := ⟨_, hzB, rfl⟩
      have hyCor : _ ∈ sub25EP_torCor J x j := Or.inl (Or.inr hyH)
      have hyOwn : _ ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := fun h =>
        Set.disjoint_left.mp (J.hHoriz_stage p) hyH (mem_iUnion.mpr ⟨t.1, by rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, h⟩)⟩)
      have hCE := sub25ChildAGlue_torusSet_clear_carrier_and_exact J x j (S := {_})
        (Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp (J.hHoriz_body p) hyH))
        (Set.disjoint_singleton_left.mpr (Set.disjoint_left.mp (J.hHoriz_fix p) hyH))
        (Set.disjoint_singleton_left.mpr hyOwn)
      exact ⟨J.hHoriz_Vinj p hzB, J.hHoriz_sub_Room p hyH, Set.disjoint_singleton_left.mp hCE.1,
        Set.disjoint_singleton_left.mp hCE.2, Set.disjoint_right.mp EP.hSph_torCor hyCor,
        fun h => Set.disjoint_right.mp EP.hAbase_torCor hyCor (LT.L123.SB.hAflip_img ▸ h),
        by rw [← hTw_id]; exact hTw_clear_exit hα_pos hα_pi (by linarith) hv_lt_ex (by rw [hTw_id]; exact J.hHoriz_Vinj p hzB),
        Set.disjoint_right.mp LT.L123.SB.hE_torCor hyCor⟩
    · push Not at hr
      have hV := hVert (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
        hr.le (by dsimp only [b_cap]; nlinarith [hv_lt_ex, EP.hdex0, hp_par.hεt0_pos])
      exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1,
        hTw_clear_exit hα_pos hα_pi (by linarith) hv_lt_ex hV.1, hV.2.2.2.2.2.2⟩
  have hB78_V : Tw '' B₇₈ ⊆ J.D.V.V_inj t := by rintro _ ⟨z, hz, rfl⟩; exact (hB78_pt z hz).1
  have hSeam78 (q : attachingRegion) : LT.T_lo.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = T_hi.F (handleToEuc4 q.1) := by
    rw [LT.hTlo_out q, hThi_in q, hT8_F]; simp only [Function.comp_apply]; rw [hΦ8_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have ha : |σ_a * L123.δ_tor * q.1.2.1 1| ≤ L123.δ_tor := by
      have h1 : |σ_a| = 1 := by rcases hσa with h | h <;> rw [h] <;> norm_num
      rw [abs_mul, abs_mul, h1, one_mul, abs_of_pos L123.hδtor0]; exact mul_le_of_le_one_right L123.hδtor0.le hw1
    have hp : |L123.δ_tor * q.1.2.1 0| ≤ L123.δ_tor := by rw [abs_mul, abs_of_pos L123.hδtor0]; exact mul_le_of_le_one_right L123.hδtor0.le hw0
    have hvn : ‖(1 + μ / 4) • s31cCircleIso false s_p 1 q.1.1.1‖ = 1 + μ / 4 := by
      rw [norm_smul, s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one, Real.norm_of_nonneg (by linarith)]
    have hI := cdx25B2_merChart_eval_inv (by linarith [(abs_le.mp ha).1, hτ_lo, L123.hδtor_τm, hτm_b.1])
      (by linarith [(abs_le.mp ha).2, (abs_le.mp hτ_hi).2, L123.hδtor_τm, hτm_b.2, Real.pi_gt_three])
      (by linarith [abs_add_le φ_p (L123.δ_tor * q.1.2.1 0), hφ_hi, L123.hδtor_τm, hτm_b.2]) (by rw [hvn]; linarith [hμ_small])
    rw [cdxUltra25_radialTaperTwist_eq_id (Real.pi / 2 + 1 / 8) (by linarith) (by linarith) (by rw [hI.2.2.2.2.2.1, hvn])]
  have hThi_ge : T_hi.F '' cdx25B_annulus ⊆ (S1.t t.1).torusMap t.2.1 '' (J.D.V.V_inj t ∩ {z | 1 + μ / 4 ≤ ‖torusThickInvV z‖}) := by
    intro y hy
    have hMk : ∀ {α ψ : ℝ} {v : Euc 2}, |α - τ_p| ≤ τ_m / 64 → |ψ - φ_p| ≤ τ_m / 64 →
        1 + μ / 4 ≤ ‖v‖ → ‖v‖ ≤ b_cap →
        y = (S1.t t.1).torusMap t.2.1 (Tw (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))) →
        y ∈ (S1.t t.1).torusMap t.2.1 '' (J.D.V.V_inj t ∩ {z | 1 + μ / 4 ≤ ‖torusThickInvV z‖}) :=
      fun h1 h2 h3 h4 hyEq => by
        have hI := cdx25B2_merChart_eval_inv (by linarith [(abs_le.mp h1).1, hτ_lo, hτm_b.1])
          (by linarith [(abs_le.mp h1).2, (abs_le.mp hτ_hi).2, hτm_b.2, Real.pi_gt_three])
          (by linarith [(abs_le.mp h2).1, (abs_le.mp h2).2, (abs_le.mp hφ_hi).1, (abs_le.mp hφ_hi).2, hτm_b.2])
          (by linarith [hbcap_lt, hp_par.hεs_le, hp_par.hεt0_pos])
        exact ⟨_, ⟨(hVert h1 h2 h3 h4).1, by change 1 + μ / 4 ≤ ‖torusThickInvV (Tw _)‖
          rw [cdxUltra25_radialTaperTwist_radial, hI.2.2.2.2.2.1]; exact h3⟩, hyEq.symm⟩
    rcases hThi_cl hy with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, _, hEq⟩ := hΦ8_coords z hz
      exact hMk h1 h2 h3 (h4.trans (by dsimp only [b_cap]; nlinarith [hrflat_lt_ex, EP.hdex0, hp_par.hεt0_pos])) (by rw [hT8_F]; simp [hEq])
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
      exact hMk (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
        (by dsimp only [r_flat] at h5; linarith) (by dsimp only [b_cap]; nlinarith [hrflat_lt_ex, EP.hdex0, hp_par.hεt0_pos]) rfl
    · obtain ⟨v, h1, h2, h3, h4, _, hEq⟩ := hΦ9_coords z hz
      exact hMk h1 h2 (by dsimp only [r_flat] at h3; linarith) h4 (by rw [hT9_F]; simp [hEq])
  have hSep78 : Disjoint (LT.T_lo.F '' cdx25B_openAnnulus) (T_hi.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro y hy1 hy2
    obtain ⟨z₁, ⟨hz1V, hz1lt⟩, hE1⟩ := LT.hTlo_open_below hy1
    obtain ⟨z₂, ⟨hz2V, hz2ge⟩, hE2⟩ := hThi_ge hy2
    have hEq := J.D.V.hVinj_inj t hz1V hz2V (hE1.trans hE2.symm)
    rw [hEq] at hz1lt; linarith
  have hRm78 (q : attachingRegion) : T_hi.F (handleToEuc4 q.1) ∈ ((S1.t t.1).torusMap t.2.1 ∘ Tw) '' B₇₈ := by
    rw [hThi_in q, hT8_F]; simp only [Function.comp_apply]; rw [hΦ8_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have ha : |σ_a * L123.δ_tor * q.1.2.1 1| ≤ L123.δ_tor := by
      have h1 : |σ_a| = 1 := by rcases hσa with h | h <;> rw [h] <;> norm_num
      rw [abs_mul, abs_mul, h1, one_mul, abs_of_pos L123.hδtor0]; exact mul_le_of_le_one_right L123.hδtor0.le hw1
    have hp : |L123.δ_tor * q.1.2.1 0| ≤ L123.δ_tor := by rw [abs_mul, abs_of_pos L123.hδtor0]; exact mul_le_of_le_one_right L123.hδtor0.le hw0
    have hvn : ‖(1 + μ / 4) • s31cCircleIso false s_p 1 q.1.1.1‖ = 1 + μ / 4 := by
      rw [norm_smul, s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one, Real.norm_of_nonneg (by linarith)]
    refine ⟨_, cdx25B2_mem_torusOpenBox (by linarith [(abs_le.mp ha).1, hτ_lo, L123.hδtor_τm, hτm_b.1])
      (by linarith [(abs_le.mp ha).2, (abs_le.mp hτ_hi).2, L123.hδtor_τm, hτm_b.2, Real.pi_gt_three])
      (by linarith [abs_add_le φ_p (L123.δ_tor * q.1.2.1 0), hφ_hi, L123.hδtor_τm, hτm_b.2]) (by rw [hvn]; linarith [hμ_small])
      (by linarith [(abs_le.mp ha).1, L123.hδtor_τm, hτm_b.1]) (by linarith [(abs_le.mp ha).2, L123.hδtor_τm, hτm_b.1])
      (by linarith [(abs_le.mp hp).1, L123.hδtor_τm, hτm_b.1]) (by linarith [(abs_le.mp hp).2, L123.hδtor_τm, hτm_b.1])
      (by rw [hvn]; linarith) (by rw [hvn]; linarith), rfl⟩
  obtain ⟨T_tor, hTtor_in, hTtor_out, hTtor_cl, hTtor_op⟩ :=
    cdx25B2_join_annuli LT.T_lo T_hi (sub25_openTwistedBox_isOpen J t hB78_V) hSeam78 hSep78 hRm78
  -- 4. Collect all clearances of `T_tor` and apply `cdx25B_join_three_clear_to_shell` + `cdx25B_wide_coreEntry_of_regular_exit`:
  have hTtor_split (y : M) (hy : y ∈ T_tor.F '' cdx25B_annulus) :
      y ∈ LT.T_lo.F '' cdx25B_annulus ∨ y ∈ ((S1.t t.1).torusMap t.2.1 ∘ Tw) '' B₇₈ ∨
      ∃ (α ψ : ℝ) (v : Euc 2), |α - τ_p| ≤ τ_m / 64 ∧ |ψ - φ_p| ≤ τ_m / 64 ∧ 1 + μ / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ b_cap ∧
        y = (S1.t t.1).torusMap t.2.1 (Tw (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))) := by
    rcases hTtor_cl hy with (hLo | h78) | hHi
    · exact Or.inl hLo
    · exact Or.inr (Or.inl h78)
    · rcases hThi_cl hHi with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, _, hEq⟩ := hΦ8_coords z hz
        exact Or.inr (Or.inr ⟨α, ψ, v, h1, h2, h3, h4.trans (by dsimp only [b_cap]; nlinarith [hrflat_lt_ex, EP.hdex0, hp_par.hεt0_pos]), by rw [hT8_F]; simp [hEq]⟩)
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
        exact Or.inr (Or.inr ⟨α, ψ, v, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
          by dsimp only [r_flat] at h5; linarith, by dsimp only [b_cap]; nlinarith [hrflat_lt_ex, EP.hdex0, hp_par.hεt0_pos], rfl⟩)
      · obtain ⟨v, h1, h2, h3, h4, _, hEq⟩ := hΦ9_coords z hz
        exact Or.inr (Or.inr ⟨_, _, v, h1, h2, by dsimp only [r_flat] at h3; linarith, h4, by rw [hT9_F]; simp [hEq]⟩)
  have hTtor_open_exit : Disjoint (T_tor.F '' cdx25B_openAnnulus) (EP.E_exit.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro y hy hEx
    rcases hTtor_op hy with (hLo | ⟨z, hz, rfl⟩) | hHi
    · exact Set.disjoint_left.mp LT.hTlo_exit hLo hEx
    · exact (hB78_pt z hz).2.2.2.2.2.2.1 hEx
    · rcases hThi_op hHi with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, _, hEq⟩ := hΦ8_coords z hz
        have hV := (hVert h1 h2 h3 (h4.trans (by dsimp only [b_cap]; nlinarith [hrflat_lt_ex, EP.hdex0, hp_par.hεt0_pos]))).1
        rw [hT8_F] at hEx; simp only [Function.comp_apply, hEq] at hEx
        exact hTw_clear_exit (by linarith [(abs_le.mp h1).1, hτ_lo, hτm_b.1]) (by linarith [(abs_le.mp h1).2, (abs_le.mp hτ_hi).2, hτm_b.2, Real.pi_gt_three])
          (by linarith [(abs_le.mp h2).1, (abs_le.mp h2).2, (abs_le.mp hφ_hi).1, (abs_le.mp hφ_hi).2, hτm_b.2]) (by linarith) hV hEx
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
        exact hTw_clear_exit (by linarith [hτ_lo, hτm_b.1]) (by linarith [(abs_le.mp hτ_hi).2, hτm_b.2, Real.pi_gt_three])
          (by linarith [(abs_le.mp hφ_hi).1, (abs_le.mp hφ_hi).2, hτm_b.2]) (by linarith) (hB89_V ⟨_, hz, rfl⟩) hEx
      · obtain ⟨v, h1, h2, h3, h4, hlt9, hEq⟩ := hΦ9_coords z ⟨hz.1, hz.2.1.le, hz.2.2⟩
        obtain ⟨w_e, hwe, hEq_e⟩ := EP.hEexit_sub_model hEx
        have hw_V : cdxUltra25_widePinchedA τ_p φ_p s_p ε_s ε_t0 ε_t1 sgn (cdxUltra25_meridianExitAnnulusModel EP.d_ex w_e) ∈ J.D.V.V_inj t :=
          (J.D.W.regular p sgn).2.2.2.1 (cdxUltra25_meridianExitAnnulusModel_mem_fullThick EP.hdex0 EP.hdex_le hwe)
        have hV9 := (hVert h1 h2 (by dsimp only [r_flat] at h3; linarith) h4).1
        rw [hT9_F] at hEq_e; simp only [Function.comp_apply, hEq] at hEq_e
        have hz_eq := J.D.V.hVinj_inj t hw_V hV9 hEq_e
        have hw1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans hz.2.2
        have hα_4 : |τ_p + σ_a * ε_t1 * (1 + EP.d_ex) * Real.sin ((EP.σ_ex / 8) * (euc4ToEuc2Prod z).2 1)| ≤ 1 / 4 := by
          linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, (abs_le.mp hτ_hi).1, (abs_le.mp hτ_hi).2, hτm_b.2]
        have hPsep := sub25ChildAGlue_exitModel_pythag_sep hp_par sgn hμ0 hμ_le EP.hdex0 EP.hdex_le EP.hσex0 EP.hσex_le
          hw1 (v_t := v) rfl (by dsimp only [r_flat] at h3; linarith) (hlt9 hz.2.1) hα_4
        exact hPsep ⟨w_e, hwe, by simpa [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt] using hz_eq⟩
  let Room_big := J.Room t ∪ (Qv.Q.cornerChart t.1).chart.imgBall
  have hRoom_open : IsOpen Room_big := (J.hRoom_open t).union (Qv.Q.cornerChart t.1).chart.open_imgBall
  have hRoom_small : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) Room_big :=
    cdx25B_two_native_segments_small η_fill (J.hRoom_small t) (s31c_sub25_cball_props Qv sep t.1).1 EP.hRoom_meet_cball
  let Z_big := cdxUltra25_directChildCarrierObs J.D.B x ∪
    (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  have hZexact_cl : IsClosed (⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]; rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hZbig_cl : IsClosed Z_big :=
    (cdxUltra25_directChildCarrierObs_isClosed J.D.B x).union (Qv.Q.S.isClosed_obstacleW.union hZexact_cl)
  have hTtor_Z : Disjoint (T_tor.F '' cdx25B_annulus) Z_big :=
    Set.disjoint_left.mpr fun y hy hZ => by
      rcases hTtor_split y hy with hLo | ⟨z, hz, rfl⟩ | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
      · rcases hZ with hC | hE; exact Set.disjoint_left.mp LT.hTlo_car hLo hC; exact Set.disjoint_left.mp LT.hTlo_exact hLo hE
      · rcases hZ with hC | hE; exact (hB78_pt z hz).2.2.1 hC; exact (hB78_pt z hz).2.2.2.1 hE
      · rcases hZ with hC | hE; exact (hVert h1 h2 h3 h4).2.2.1 hC; exact (hVert h1 h2 h3 h4).2.2.2.1 hE
  obtain ⟨A_in, hAin_in, hAin_out, hAin_rm, hAin_Z, hAin_sph, hAin_sep⟩ :=
    cdx25B_join_three_clear_to_shell L123.SB.A_base_flip L123.SB.E_seam T_tor
      hRoom_open hZbig_cl (isCompact_range EP.Sph.D_sph.disc.framing.continuous).isClosed
      (cdx25B_regular_annulus_compact EP.E_exit).isClosed (Set.image_subset_range _ _)
      (by rw [L123.SB.hAflip_img]; exact EP.hAbase_room)
      (L123.SB.hE_in_room.trans subset_union_left)
      (fun y hy => Or.inl (by
        rcases hTtor_split y hy with hLo | ⟨z, hz, rfl⟩ | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
        · exact LT.hTlo_room hLo
        · exact (hB78_pt z hz).2.1
        · exact (hVert h1 h2 h3 h4).2.1))
      (by rw [L123.SB.hAflip_img]; exact EP.hAbase_car.union_right EP.hAbase_exact)
      (L123.SB.hE_car.union_right L123.SB.hE_exact) hTtor_Z
      (by rw [L123.SB.hAflip_img]; exact EP.hAbase_sph) L123.SB.hE_sph
      (Set.disjoint_left.mpr fun y hy hS => by
        rcases hTtor_split y hy with hLo | ⟨z, hz, rfl⟩ | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
        · exact Set.disjoint_left.mp LT.hTlo_sph hLo hS
        · exact (hB78_pt z hz).2.2.2.2.1 hS
        · exact (hVert h1 h2 h3 h4).2.2.2.2.1 hS)
      (by rw [L123.SB.hAflip_img]; exact EP.hEexit_Abase.symm) L123.SB.hE_exit hTtor_open_exit
      L123.SB.hSeam_in (fun q => (LT.hTlo_in q).trans (hTtor_in q).symm) L123.SB.hSep_A_E
      (Set.disjoint_right.mpr fun y hy hA => by
        rcases hTtor_split y hy with hLo | ⟨z, hz, rfl⟩ | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
        · exact Set.disjoint_left.mp LT.hTlo_Aflip hLo hA
        · exact (hB78_pt z hz).2.2.2.2.2.1 hA
        · exact (hVert h1 h2 h3 h4).2.2.2.2.2.1 hA)
      (Set.disjoint_right.mpr fun y hy hE => by
        rcases hTtor_split y hy with hLo | ⟨z, hz, rfl⟩ | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
        · exact Set.disjoint_right.mp LT.hTlo_Eseam_op hLo hE
        · exact (hB78_pt z hz).2.2.2.2.2.2.2 (Set.image_mono (fun _ hz' => ⟨hz'.1, hz'.2.1.le, hz'.2.2⟩) hE)
        · exact (hVert h1 h2 h3 h4).2.2.2.2.2.2 (Set.image_mono (fun _ hz' => ⟨hz'.1, hz'.2.1.le, hz'.2.2⟩) hE))
  exact cdx25B_wide_coreEntry_of_regular_exit J.D.B x j EP.Sph L123.SB.flipW A_in EP.E_exit
    (fun q => (hAin_in q).trans (L123.SB.hAflip_in q))
    (fun q => by
      rw [hAin_out q, hTtor_out q, hThi_out q, hT9_F, EP.hEexit_in q]
      simp only [Function.comp_apply]; rw [hΦ9_out q]
      exact congrArg ((S1.t t.1).torusMap t.2.1)
        (sub25ChildAGlue_widePinchedA_on_exitFace hp_par sgn hμ0 hμ_le EP.hdex0 EP.hdex_le EP.hσex0 EP.hσex_le q))
    EP.hEexit_out hAin_sep
    (hAin_Z.mono_right subset_union_left) EP.hEexit_open_car
    (hAin_Z.mono_right subset_union_right) EP.hEexit_exact
    hAin_sph EP.hEexit_sph (hRoom_small.mono hAin_rm) EP.hEexit_small

end CloseChildB

#print axioms Poincare4DModern.Core.sub25ChildAGlue_jointBody_childB_coreEntry

end Poincare4DModern.Core
