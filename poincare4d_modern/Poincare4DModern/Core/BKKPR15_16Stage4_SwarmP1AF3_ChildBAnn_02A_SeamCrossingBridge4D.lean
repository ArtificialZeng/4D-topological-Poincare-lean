import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A7_SeamBridgeModelInstantiate4D

/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 02A: Stage-1 Base-to-Torus Seam-Crossing Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_02A_SeamCrossingBridge4D`)

Assembles the universal Stage-1 base-to-torus seam-crossing bridge
`childBAnn_stage1_baseToTorus_bridge4D` from `02A4`, `02A5`, `01_FramingBridge4D`, `02A6`, and `02A7`:
- chooses orientation parity `flipW : Bool` uniformly over `closedBall p_0 δ_0`,
- commits a compact envelope `K_env ⊆ W ∪ (Qv.Q.cornerChart k).chart.imgBall` clearing all fixed,
  Stage-1, dual-core, sphere-interior, and seam-drop obstacles (and `v5cStage1ExtObstacle S1 x.1`
  given arrival-cylinder closed-local-fill clearance),
- for ANY `(α_exit, r_end, δ_tor)` in the committed box, returns a `C^∞` embedded regular 4D annulus
  `C_bridge` + open seam room `V_tor ⊆ K_env` around the outer torus boundary, with
  `C_bridge.F '' cdx25B_openAnnulus` disjoint from `G_tor '' childBAnnProdBox p_0 (2 * L_push) r_end`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Stage1SeamCrossingBridge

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
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

set_option maxHeartbeats 1200000 in
/-- **Universal Stage-1 Base-to-Torus Seam-Crossing Bridge (`childBAnn_stage1_baseToTorus_bridge4D`)**. -/
theorem childBAnn_stage1_baseToTorus_bridge4D
    (Body : Extra05ESub25BodyData G) (k : Qv.Q.S.κ)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) own.Z_own_probe)
    (hRetNS : ∀ m : Qv.Q.S.κ, m ≠ k →
      Disjoint (S1.B.swarmRetainedBase S1.ρ k) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (j : Fin (S1.C k).g) (hPar : S1.isParTorus k j) (isB : Bool)
    (L_end : Euc 2 →L[ℝ] Euc 2) (hLend_bij : Function.Bijective L_end) (hLend_norm : ∀ w : Euc 2, ‖L_end w‖ = ‖w‖)
    {W : Set M} (hW : IsOpen W) (hRoom : S1.B.swarmRetainedBase S1.ρ k ⊆ W)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) W) :
    let G_tor : Euc4 → M := (S1.t k).torusMap j ∘ s31cMerTubeChart4D isB
    let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
    ∃ (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (Body.branch y).bodyEnv) k)
      (flipW : Bool) (ε_seam L_push δ_tor_max : ℝ) (K_env : Set M),
      Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
      discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
      Sph'.x_hit = Sph.x_hit ∧ Sph'.Φ_str = Sph.Φ_str ∧
      Sph'.ε_punc = Sph.ε_punc ∧ Sph'.ρ_punc < Sph.ρ_punc ∧
      0 < ε_seam ∧ 0 < L_push ∧ 0 < δ_tor_max ∧
      IsCompact K_env ∧
      K_env ⊆ W ∪ (Qv.Q.cornerChart k).chart.imgBall ∧
      (W ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty ∧
      (((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) '' cdx25B_turnArrival Sph ⊆ W → K_env ⊆ W) ∧
      Disjoint (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) K_env ∧
      Disjoint K_env (stage3WhitneyObstacle P Qv.Q.S.F') ∧
      Disjoint K_env (⋃ y, (Body.branch y).bodyEnv) ∧
      Disjoint K_env (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
      Disjoint K_env (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) ∧
      Disjoint K_env (G_tor '' (euc2ProdToEuc4 '' ({p_0} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 6 * ε_seam)))) ∧
      (∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
        Disjoint (((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) '' cdx25B_turnArrival Sph)
          (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) →
        Disjoint K_env (SwarmV5Close.v5cStage1ExtObstacle S1 x.1)) ∧
      (∀ (α_exit r_end δ_tor : ℝ),
        s31cMerTubeSeamAlpha + (3 / 4 : ℝ) * L_push ≤ α_exit →
        α_exit ≤ s31cMerTubeSeamAlpha + (5 / 4 : ℝ) * L_push →
        1 + (3 / 2 : ℝ) * ε_seam ≤ r_end →
        r_end ≤ 1 + 2 * ε_seam →
        0 < δ_tor → δ_tor ≤ δ_tor_max →
        ∃ (C_bridge : Cdx25B2RegularAnnulus M) (V_tor : Set M),
          IsOpen V_tor ∧ V_tor ⊆ K_env ∧
          (∀ q : attachingRegion,
            C_bridge.F (handleToEuc4 q.1) = (s31cFramedDiskBoundaryFlip Sph'.b_punc flipW).map q) ∧
          (∀ q : attachingRegion,
            C_bridge.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              G_tor (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0] + δ_tor • L_end q.1.2.1, r_end • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            G_tor (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0] + δ_tor • L_end q.1.2.1, r_end • q.1.1.1)) ∈ V_tor) ∧
          C_bridge.F '' cdx25B_annulus ⊆ K_env ∧
          Disjoint (C_bridge.F '' cdx25B_openAnnulus)
            (G_tor '' childBAnnProdBox p_0 (2 * L_push) r_end)) := by
  classical
  intro G_tor p_0
  let F_base : Euc4 → M := (S1.B.base k).F (S1.ρ k)
  let z_seam : BoundaryS1 := ((S1.t k).seamParam j).symm (s31cMerTubeSeamPt isB)
  let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_seam.1
  -- 1. Transition chart, forward sector (`02A4`), smooth transition bound (`02A0`), fixed-obstacle disc (`02A5`):
  obtain ⟨V_F, W_tr, Φ_tr, δ_0, ε_0, c_A, M_T, κ_sec, hVF_open, hVF_sub, hAret_VF, hFbase_inj,
    hWtr_open, _, hΦtr_cd, _, hΦtr_inj, hΦtr_compat, hΦtr_seam,
    hδ0, hε0, _, hcA, hMT1, hκ0, hBox_Wtr, hBox_est, hDeriv_bd, hκ_sec, hSector⟩ :=
    childBAnn_stage1_seamTransition_and_sector S1 k j isB
  obtain ⟨M_st, hMst1, hMst⟩ := childBAnn_smoothTransition_deriv_bound
  let A_ret : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖}
  have hAret_cpt : IsCompact A_ret := by
    have hcl : IsClosed A_ret := by
      rw [show A_ret = {u : Euc 2 | ‖u‖ ≤ 1} ∩ ⋂ m : Fin (S1.C k).g, {u : Euc 2 | (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} by
        ext u; simp only [A_ret, mem_inter_iff, mem_iInter, mem_ofPred_eq]]
      exact (isClosed_le continuous_norm continuous_const).inter
        (isClosed_iInter fun m => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
    exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hcl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  obtain ⟨ε_VF, hεVF0, hεVF_sub⟩ := childBAnn_tube_thickening_snd hAret_cpt hVF_open hAret_VF
  obtain ⟨U_ret, hUret_open, hUret_sub, _, _, hFstr_inj⟩ := Sph.hFstr_open_dom
  have hu_seam_ret : u_seam ∈ A_ret := by
    have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
    have hu_dj : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
      dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]
    refine ⟨((norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one]; exact ((S1.C k).size_in (S1.δ k) j).le)), fun m => ?_⟩
    by_cases hmj : m = j
    · rw [hmj, hu_dj]
    · have hg := (S1.C k).size_gap (S1.δ k) (Ne.symm hmj)
      have htri := norm_add_le ((S1.C k).u j - u_seam) (u_seam - (S1.C k).u m)
      rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k).u j) u_seam, hu_dj] at htri; linarith only [hg, htri]
  obtain ⟨r_Uret, hrUret0, hrUret_sub⟩ := childBAnn_tube_thickening_fst hUret_open
    (show euc2ProdToEuc4 '' ({u_seam} ×ˢ Metric.closedBall (0 : Euc 2) (1 + Sph.ε_punc)) ⊆ U_ret by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; rw [mem_singleton_iff] at hu; subst hu
      exact hUret_sub ⟨(u_seam, v), ⟨hu_seam_ret, Metric.closedBall_subset_closedBall (by linarith only [Sph.hε_pos]) hv⟩, rfl⟩)
  have hκ_le_MT : κ_sec ≤ M_T := by
    let e_0 : Euc 2 := WithLp.toLp 2 ![1, 0]
    have he0 : ‖e_0‖ = 1 := by
      have hsq : ‖e_0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e_0]
      nlinarith only [hsq, norm_nonneg e_0]
    have hcs := real_inner_le_norm (euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, 0))) (childBAnnInl4 e_0))) z_seam.1
    rw [norm_eq_one_of_boundaryS1 z_seam, mul_one] at hcs
    have h0b : euc2ProdToEuc4 (p_0, 0) ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0) :=
      ⟨(p_0, 0), ⟨mem_closedBall_self hδ0.le, mem_closedBall_self (by linarith only [hε0])⟩, rfl⟩
    have h2 : ‖euc4FstCLM ((fderiv ℝ Φ_tr (euc2ProdToEuc4 (p_0, 0))) (childBAnnInl4 e_0))‖ ≤ M_T :=
      (ContinuousLinearMap.le_opNorm (euc4FstCLM.comp ((fderiv ℝ Φ_tr _).comp childBAnnInl4)) e_0).trans
        ((mul_le_mul ((childBAnn_opNorm_fst_inl _).trans (hBox_est _ h0b).2.2.1) he0.le (norm_nonneg _) (by linarith only [hMT1])).trans_eq (mul_one _))
    linarith only [(hκ_sec 0 (mem_closedBall_self zero_le_one)).1, hcs, h2]
  let θ_sec : ℝ := κ_sec / (8 * M_T)
  have hθ0 : 0 < θ_sec := by dsimp only [θ_sec]; positivity
  have hθ_le : θ_sec ≤ 1 / 8 := by
    dsimp only [θ_sec]; rw [div_le_div_iff₀ (by linarith only [hMT1]) (by norm_num : (0 : ℝ) < 8)]; linarith only [hκ_le_MT]
  obtain ⟨r_half, ε_sec, hrhalf0, hεsec0, hεsec_le, hBox_VF, hFwd_sec⟩ := hSector θ_sec hθ0 (by linarith only [hθ_le])
  obtain ⟨r_fix, ε_fix, hrfix0, hεfix0, hεfix_le, hBox_disj, hFix_clr⟩ :=
    childBAnn_seamDisc_clear_allFixed Body k Sph hFull own hOwn hRetNS hCL j hPar z_seam hW hRoom isClosed_empty (disjoint_empty _)
  -- 2. Choose `r_lim`, `ε_cap`, `T_base`, construct `A` (`02A5`), pick `flipW` (`02A6`), and build `C_base` (`01`):
  let r_lim : ℝ := min (min r_half r_fix) r_Uret
  have hrlim0 : 0 < r_lim := lt_min (lt_min hrhalf0 hrfix0) hrUret0
  have hrlim_half : r_lim ≤ r_half := (min_le_left _ _).trans (min_le_left _ _)
  have hrlim_fix : r_lim ≤ r_fix := (min_le_left _ _).trans (min_le_right _ _)
  have hrlim_Uret : r_lim ≤ r_Uret := min_le_right _ _
  let ε_cap : ℝ := min (min (min (ε_sec / 2) (ε_fix / 2)) (ε_VF / 2))
    (min (min (r_lim / 4) (δ_0 / 4))
      (min (min (1 / (144 * M_st * M_T)) (c_A / (64 * M_T ^ 2))) (κ_sec / (8192 * M_st * M_T ^ 2))))
  have hεcap0 : 0 < ε_cap := by dsimp only [ε_cap]; positivity
  have hεcap_sec : ε_cap ≤ ε_sec / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεcap_fix : ε_cap ≤ ε_fix / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεcap_VF : ε_cap ≤ ε_VF / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεcap_rlim : ε_cap ≤ r_lim / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεcap_δ0 : ε_cap ≤ δ_0 / 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεcap_B2 : ε_cap ≤ 1 / (144 * M_st * M_T) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεcap_B1 : ε_cap ≤ c_A / (64 * M_T ^ 2) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεcap_κ : ε_cap ≤ κ_sec / (8192 * M_st * M_T ^ 2) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  let T_base : ℝ := r_lim / 4
  have hTbase0 : 0 < T_base := by dsimp only [T_base]; positivity
  obtain ⟨Sph', hx', hΦ', hε', hρ', hcore', hmap', hOpen', A, hA, hAR_lt, hCusp, hHsnd, hHfix, hVdom, hBand_strict⟩ :=
    childBAnn_baseTurnReady_with_cuspClear Body k Sph hFull own hOwn hRetNS hCL j z_seam hW hRoom hSmall
      hTbase0 (by dsimp only [T_base]; linarith only [hrlim_fix, hrlim0])
      hεcap0 (by linarith only [hεcap_fix, hεfix_le, hεfix0]) hrfix0 (by positivity : (0 : ℝ) < 16 * M_T) hBox_disj
  obtain ⟨flipW, hFlip_det⟩ := childBAnn_pick_flipW_det_pos Φ_tr hWtr_open hδ0 hε0 hΦtr_cd hBox_Wtr
    (fun q hq => (hBox_est q hq).2.1) L_end hLend_bij
  obtain ⟨_, a_exit, δ_out, R_out, C_base, hδout0, hRout1, hRout_eq, ha_exit_ball, hExitBall_sub, _,
    hCbase_in, hCbase_out, hCbase_sub, hCbase_open⟩ :=
    childBAnn_lifted_vertical_baseBridge4D Body k Sph' j z_seam T_base W A hA (by linarith only [hA.2.1] : 0 < A.t / 4) flipW
  -- 3. Parameters & compact seam envelope `K_env := C_base '' cdx25B_annulus ∪ F_base '' K_seam`:
  let h : ℝ := R_out - 1
  have hh0 : 0 < h := by dsimp only [h]; linarith only [hRout1]
  have hh_cap : h < ε_cap := by dsimp only [h]; linarith only [hRout_eq, hAR_lt, hA.2.2.2.2.1]
  have hh_ε : h ≤ ε_0 := by linarith only [hh_cap, hεcap_sec, hεsec_le, hεsec0]
  let ε_seam : ℝ := h / 8; let L_push : ℝ := h / (512 * M_st * M_T)
  have hεseam0 : 0 < ε_seam := by dsimp only [ε_seam]; positivity
  have hLpush0 : 0 < L_push := by dsimp only [L_push]; positivity
  let a_seam : Euc 2 := (S1.C k).u j + ((S1.δ k).1 j + A.t) • z_seam.1
  have ha_seam_eq : a_seam = u_seam + A.t • z_seam.1 := by dsimp only [a_seam, u_seam]; rw [add_smul]; abel
  let r_min : ℝ := min ((3 / 4 : ℝ) * A.t) ((9 / 16 : ℝ) * κ_sec * L_push)
  have hrmin0 : 0 < r_min := lt_min (by linarith only [hA.2.1]) (by positivity)
  let δ_tor_max : ℝ := min (min (δ_0 / 4) ((min (r_lim / 4) ((θ_sec / 2) * r_min)) / (2 * M_T)))
    (min (min (c_A / (4 * M_T)) (min (1 / (16 * M_T)) (h / (64 * M_T))))
      (min (h / (64 * M_st * M_T)) (min (c_A / (192 * M_T ^ 2)) (h / (16 * M_st)))))
  have hδmax0 : 0 < δ_tor_max := by dsimp only [δ_tor_max]; positivity
  let R_top : ℝ := R_out + A.e_band / 2
  have hRtop_lt : R_top < 1 + ε_cap := by dsimp only [R_top]; linarith only [hRout_eq, hAR_lt, hA.2.2.2.2.1]
  let U_cone : Set (Euc 2) := {u : Euc 2 | r_min / 2 ≤ ‖u - u_seam‖ ∧ ‖u - u_seam‖ ≤ r_lim ∧ θ_sec * ‖u - u_seam‖ ≤ inner ℝ z_seam.1 (u - u_seam)}
  let V_rad : Set (Euc 2) := {v : Euc 2 | 1 + h / 16 ≤ ‖v‖ ∧ ‖v‖ ≤ R_top}
  let K_seam : Set Euc4 := euc2ProdToEuc4 '' (U_cone ×ˢ V_rad)
  have hKseam_sub_VF : K_seam ⊆ V_F := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hBox_VF ⟨(u, v), ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact hu.2.1.trans hrlim_half,
      mem_closedBall_zero_iff.mpr (by linarith only [hv.2, hRtop_lt, hεcap_sec, hεsec0])⟩, rfl⟩
  have hKseam_cpt : IsCompact K_seam := by
    have hUcl : IsClosed U_cone := (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      ((isClosed_le (continuous_id.sub continuous_const).norm continuous_const).inter
        (isClosed_le (continuous_const.mul (continuous_id.sub continuous_const).norm) (continuous_const.inner (continuous_id.sub continuous_const))))
    have hUcpt : IsCompact U_cone := (isCompact_closedBall u_seam r_lim).of_isClosed_subset hUcl fun u hu => by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hu.2.1
    have hVcpt : IsCompact V_rad := (isCompact_closedBall (0 : Euc 2) R_top).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun v hv => mem_closedBall_zero_iff.mpr hv.2
    exact (hUcpt.prod hVcpt).image euc2ProdToEuc4CLM.continuous
  let K_env : Set M := C_base.F '' cdx25B_annulus ∪ F_base '' K_seam
  have hKenv_cpt : IsCompact K_env :=
    (childBAnn_isCompact_cdx25B_annulus.image_of_continuousOn (C_base.hcd.continuousOn.mono C_base.hSub)).union
      (hKseam_cpt.image_of_continuousOn (((S1.B.base k).contMDiff_F (S1.ρ k)).continuousOn.mono (hKseam_sub_VF.trans hVF_sub)))
  -- 4. Obstacle clearances on `F_base '' K_seam` and `K_env`:
  have hKseam_props : ∀ u ∈ U_cone, ∀ v ∈ V_rad,
      u ∈ cdx25B_strictBase S1 k ∧ u ∈ Metric.closedBall u_seam r_fix ∧ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_fix) ∧
      F_base (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ k ∧
      F_base (euc2ProdToEuc4 (u, v)) ∉ (S1.t k).torusMap j '' modelPuncturedTorus4D := fun u hu v hv => by
    have hsec := hFwd_sec u (by linarith only [hu.1, hrmin0]) (hu.2.1.trans hrlim_half) hu.2.2
    exact ⟨hsec.1, by rw [Metric.mem_closedBall, dist_eq_norm]; exact hu.2.1.trans hrlim_fix,
      mem_closedBall_zero_iff.mpr (by linarith only [hv.2, hRtop_lt, hεcap_fix, hεfix0]),
      (hsec.2 v (by linarith only [hv.1, hh0]) (by linarith only [hv.2, hRtop_lt, hεcap_sec, hεsec0])).1,
      (hsec.2 v (by linarith only [hv.1, hh0]) (by linarith only [hv.2, hRtop_lt, hεcap_sec, hεsec0])).2⟩
  have hKseam_stage1 : Disjoint (F_base '' K_seam) (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hmem
    obtain ⟨l, hl⟩ := mem_iUnion.mp hmem; obtain ⟨_, hu_fix, hv_fix, hnotRet, hnotTorJ⟩ := hKseam_props u hu v hv
    by_cases hlk : l = k
    · subst l; rw [S1.stage1_thickening_eq k] at hl
      rcases hl with hret | htor
      · exact hnotRet hret
      · obtain ⟨m, hm⟩ := mem_iUnion.mp htor
        by_cases hmj : m = j
        · subst m; exact hnotTorJ hm
        · exact (hFix_clr u hu_fix v hv_fix).2.2.2.2.1 m hmj hm
    · exact (hFix_clr u hu_fix v hv_fix).2.2.2.1 l hlk hl
  have hKseam_local : Disjoint (F_base '' K_seam) (cdx25B_allLocalAndCollar S1 k) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hmem
    obtain ⟨_, hu_fix, hv_fix, _, _⟩ := hKseam_props u hu v hv; exact (hFix_clr u hu_fix v hv_fix).2.2.1 hmem
  have hKseam_W : F_base '' K_seam ⊆ W := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩; obtain ⟨_, hu_fix, hv_fix, _, _⟩ := hKseam_props u hu v hv; exact (hFix_clr u hu_fix v hv_fix).1
  have hKseam_sph : Disjoint (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (F_base '' K_seam) := by
    refine (Sph.hOpen_disj_innerShell.mono_left hOpen').mono_right ?_
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    obtain ⟨hstr, hu_fix, _, _, _⟩ := hKseam_props u hu v hv
    have hu_not_box : u ∉ Metric.ball Sph.x_hit.1 Sph.r_str_box := fun hb =>
      Set.disjoint_left.mp hBox_disj hu_fix (Metric.ball_subset_closedBall hb)
    refine ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨⟨hstr.1.le, fun m => (hstr.2 m).le⟩,
      by linarith only [hv.1, hh0], by linarith only [hv.2, hRtop_lt, hεcap_fix, hεfix_le, hεfix0]⟩, rfl⟩, ?_⟩
    change F_base (Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u, v))) = F_base (euc2ProdToEuc4 (u, v)); rw [Sph.hΦ_fix_out u v hu_not_box]
  obtain ⟨hFrel, hAt0, hAtT, hAd0, hAe0, hARlo, hARhi, _, hAΨb, _, hArrEq, _, hAU_dom, _, _, hAF_inj,
    hBand_clr, hBand_sph, hArr_sph, hArr_obs⟩ := hA
  have hBand_W : A.Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band ⊆ W := fun y hy => by
    by_contra hn; exact Set.disjoint_left.mp hBand_clr hy (Or.inl (Or.inl (Or.inl (Or.inr hn))))
  have hArr_sub_Sph : A.Frel '' cdx25B_turnArrival Sph' ⊆ (F_base ∘ Sph.Φ_str.toEquiv) '' cdx25B_turnArrival Sph := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    refine ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨Metric.closedBall_subset_closedBall hρ'.le (hx' ▸ hu), hv.1, hε' ▸ hv.2⟩, rfl⟩, ?_⟩
    rw [hFrel, Function.comp_apply, Function.comp_apply, hArrEq u v hu, hΦ']
  have hArr_cball : A.Frel '' cdx25B_turnArrival Sph' ⊆ (Qv.Q.cornerChart k).chart.imgBall := hArr_sub_Sph.trans Sph.hArr_sub_cball
  have hKenv_room : K_env ⊆ W ∪ (Qv.Q.cornerChart k).chart.imgBall := union_subset
    (hCbase_sub.trans (by rw [Set.image_union]; exact union_subset (hArr_cball.trans subset_union_right) (hBand_W.trans subset_union_left)))
    (hKseam_W.trans subset_union_left)
  have hKenv_W_of : ((F_base ∘ Sph.Φ_str.toEquiv) '' cdx25B_turnArrival Sph ⊆ W) → K_env ⊆ W := fun hAW =>
    union_subset (hCbase_sub.trans (by rw [Set.image_union]; exact union_subset (hArr_sub_Sph.trans hAW) hBand_W)) hKseam_W
  have hW_meet_cball : (W ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty := by
    let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [e0, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]; norm_num
      nlinarith only [hsq, norm_nonneg e0]
    have hRe0 : ‖A.R • e0‖ = A.R := by rw [norm_smul, Real.norm_of_nonneg (by linarith only [hARlo, hAe0]), he0, mul_one]
    refine ⟨A.Frel (euc2ProdToEuc4 (Sph'.x_hit.1, A.R • e0)),
      hBand_W ⟨_, ⟨(Sph'.x_hit.1, A.R • e0), ⟨⟨WithLp.toLp 2 ![(1 / 4 : ℝ), A.y],
        ⟨by simp; linarith only [hAd0], by simp; linarith only [hAd0]⟩, hAΨb⟩, by rw [hRe0]; linarith only [hAe0], by rw [hRe0]; linarith only [hAe0]⟩, rfl⟩, rfl⟩,
      hArr_cball ⟨_, ⟨(Sph'.x_hit.1, A.R • e0), ⟨mem_closedBall_self Sph'.hρ_pos.le,
        by rw [hRe0]; linarith only [hARlo, hAe0], by rw [hRe0]; linarith only [hARhi, hAe0]⟩, rfl⟩, rfl⟩⟩
  have hCbase_split : ∀ S : Set M, Disjoint (A.Frel '' cdx25B_turnArrival Sph') S →
      Disjoint (A.Frel '' cdx25B_turnBand A.Ψ A.y A.d A.R A.e_band) S → Disjoint (C_base.F '' cdx25B_annulus) S :=
    fun _ h1 h2 => (h1.union_left h2).mono_left (hCbase_sub.trans (by rw [Set.image_union]))
  have hKenv_sph : Disjoint (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) K_env :=
    Disjoint.union_right (hCbase_split _ hArr_sph hBand_sph).symm hKseam_sph
  have hKenv_K : Disjoint K_env (stage3WhitneyObstacle P Qv.Q.S.F') := Disjoint.union_left
    (hCbase_split _ (hArr_obs.mono_right (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      (hBand_clr.mono_right ((subset_union_left.trans (subset_union_left.trans subset_union_left)).trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
    (Set.disjoint_left.mpr fun _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hm => by
      obtain ⟨_, hu_fix, hv_fix, _, _⟩ := hKseam_props u hu v hv; exact (hFix_clr u hu_fix v hv_fix).2.1 (Or.inl (Or.inl (Or.inl hm))))
  have hKenv_body : Disjoint K_env (⋃ y, (Body.branch y).bodyEnv) := Disjoint.union_left
    (hCbase_split _ (hArr_obs.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      (hBand_clr.mono_right ((subset_union_right.trans (subset_union_left.trans subset_union_left)).trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))))
    (Set.disjoint_left.mpr fun _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hm => by
      obtain ⟨_, hu_fix, hv_fix, _, _⟩ := hKseam_props u hu v hv; exact (hFix_clr u hu_fix v hv_fix).2.1 (Or.inl (Or.inl (Or.inr hm))))
  have hKenv_stage1 : Disjoint K_env (⋃ l, (S1.T l).stage.toThickened.thickening) := Disjoint.union_left
    (hCbase_split _ (hArr_obs.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      (hBand_clr.mono_right (subset_union_right.trans subset_union_left))) hKseam_stage1
  have hKenv_exact : Disjoint K_env (⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∪ Set.range (sep.M_B1 m).disc.core) := by
    refine Disjoint.union_left (hCbase_split _ ?_ ?_) ?_
    · refine disjoint_iUnion_right.mpr fun m => (hArr_obs.mono_right ((Set.subset_iUnion _ m).trans subset_union_right)).mono_right ?_
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
    · refine disjoint_iUnion_right.mpr fun m => Disjoint.union_right ?_ ?_
      · by_cases hmk : m = k
        · subst m; exact hBand_clr.mono_right subset_union_right
        · exact hBand_clr.mono_right (((Set.subset_iUnion (fun m' : {m' : Qv.Q.S.κ // m' ≠ k} =>
            SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m'.1) ⟨m, hmk⟩).trans subset_union_right).trans
            (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      · exact hBand_clr.mono_right (((subset_union_right.trans (Set.subset_iUnion (fun m' : Qv.Q.S.κ =>
          Set.range (sep.M_A1 m').disc.core ∪ Set.range (sep.M_B1 m').disc.core) m)).trans
          (subset_union_right.trans subset_union_left)).trans
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
    · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hm
      obtain ⟨m, hm'⟩ := mem_iUnion.mp hm; obtain ⟨hstr, hu_fix, hv_fix, _, _⟩ := hKseam_props u hu v hv
      rcases hm' with hns | hcore
      · by_cases hmk : m = k
        · subst m; exact (hFix_clr u hu_fix v hv_fix).2.2.2.2.2.2 hstr hns
        · exact (hFix_clr u hu_fix v hv_fix).2.1 (Or.inr (mem_iUnion.mpr ⟨⟨m, hmk⟩, hns⟩))
      · exact (hFix_clr u hu_fix v hv_fix).2.1 (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hcore⟩)))
  have hKenv_ext : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
      Disjoint ((F_base ∘ Sph.Φ_str.toEquiv) '' cdx25B_turnArrival Sph) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) →
      Disjoint K_env (SwarmV5Close.v5cStage1ExtObstacle S1 x.1) := fun x hArr_ext =>
    Disjoint.union_left
      (hCbase_split _ (hArr_ext.mono_left hArr_sub_Sph)
        (childBAnn_disj_v5cStage1ExtObstacle_of_stage1_local k x
          (hBand_clr.mono_right (subset_union_right.trans subset_union_left))
          (hBand_clr.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)))))
      (childBAnn_disj_v5cStage1ExtObstacle_of_stage1_local k x hKseam_stage1 hKseam_local)
  -- 5. Shared `C_base` disjointness + seam-drop disjointness:
  have hCbase_disj_pt : ∀ z' : Euc4, z' ∈ V_F → ‖euc4FstCLM z' - u_seam‖ ≤ r_lim → ‖euc4SndCLM z'‖ < R_out →
      F_base z' ∉ C_base.F '' cdx25B_annulus := fun z' hz'_VF hz'_u hz'_v hmem => by
    obtain ⟨q, hq, hqEq⟩ := hCbase_sub hmem
    rcases hq with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ | ⟨⟨u, v⟩, ⟨⟨p, hp, rfl⟩, hv⟩, rfl⟩
    · have hz'_Uret : z' ∈ U_ret := hrUret_sub ⟨euc4ToEuc2Prod z', ⟨by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz'_u.trans hrlim_Uret,
        mem_closedBall_zero_iff.mpr (by linarith only [hz'_v, hh_cap, hεcap_fix, hεfix_le, hεfix0])⟩, euc2ProdToEuc4_euc4ToEuc2Prod z'⟩
      have hq_Uret : euc2ProdToEuc4 (u, v) ∈ U_ret :=
        hUret_sub ⟨(u, v), ⟨⟨(Sph.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith only [hρ', Sph.hρ_lt_box, Sph.hρ_pos]) (hx' ▸ hu))).1.le,
          fun m => ((Sph.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith only [hρ', Sph.hρ_lt_box, Sph.hρ_pos]) (hx' ▸ hu))).2 m).le⟩,
          mem_closedBall_zero_iff.mpr (by linarith only [hε' ▸ hv.2, Sph.hε_pos])⟩, rfl⟩
      have hu'_not_box : euc4FstCLM z' ∉ Metric.ball Sph.x_hit.1 Sph.r_str_box := fun hb =>
        Set.disjoint_left.mp hBox_disj (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hz'_u.trans hrlim_fix) (Metric.ball_subset_closedBall hb)
      have hFstr_eq : (F_base ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4 (u, v)) = (F_base ∘ Sph.Φ_str.toEquiv) z' := by
        rw [Function.comp_apply, Function.comp_apply, ← hΦ', ← hArrEq u v hu]
        have hfix_z' : Sph.Φ_str.toEquiv z' = z' := by conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z']; exact Sph.hΦ_fix_out _ _ hu'_not_box
        rw [hfix_z']; exact hFrel ▸ hqEq
      have hEq4 : euc2ProdToEuc4 (u, v) = z' := hFstr_inj hq_Uret hz'_Uret hFstr_eq
      have hu_eq : u = euc4FstCLM z' := by simpa only [childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hEq4
      exact Set.disjoint_left.mp hBox_disj (by rw [Metric.mem_closedBall, dist_eq_norm, ← hu_eq]; exact hz'_u.trans hrlim_fix)
        (Metric.closedBall_subset_closedBall (by linarith only [hρ', Sph.hρ_lt_box, Sph.hρ_pos]) (hx' ▸ hu))
    · have hstr' := cdx25B_fixed_compl_preserves A.H (cdx25B_strictBase S1 k) hHsnd hHfix _ v (hBand_strict p hp.1 hp.2)
      have hHq_VF : A.H.toEquiv (euc2ProdToEuc4 (A.Ψ.toEquiv p, v)) ∈ V_F :=
        hεVF_sub ⟨euc4ToEuc2Prod (A.H.toEquiv (euc2ProdToEuc4 (A.Ψ.toEquiv p, v))),
          ⟨⟨hstr'.1.le, fun m => (hstr'.2 m).le⟩, mem_closedBall_zero_iff.mpr (by
            change ‖euc4SndCLM (A.H.toEquiv (euc2ProdToEuc4 (A.Ψ.toEquiv p, v)))‖ ≤ 1 + ε_VF
            rw [hHsnd, childBAnn_euc4Snd_mk]; linarith only [hv.2, hAR_lt, hAe0, hεcap_VF, hεVF0])⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod _⟩
      have hEq4 : A.H.toEquiv (euc2ProdToEuc4 (A.Ψ.toEquiv p, v)) = z' :=
        hFbase_inj hHq_VF hz'_VF (by rw [hFrel, Function.comp_apply] at hqEq; exact hqEq)
      have hv_eq : ‖v‖ = ‖euc4SndCLM z'‖ := by
        have := congrArg (fun x => ‖euc4SndCLM x‖) hEq4; rwa [hHsnd, childBAnn_euc4Snd_mk] at this
      linarith only [hv.1, hRout_eq, hv_eq, hz'_v]
  have hKenv_seamDrop : Disjoint K_env (G_tor '' (euc2ProdToEuc4 '' ({p_0} ×ˢ Metric.closedBall (0 : Euc 2) (1 + 6 * ε_seam)))) := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨q_1, v_1⟩, ⟨hq1, hv1⟩, rfl⟩, rfl⟩
    rw [mem_singleton_iff] at hq1; subst hq1
    have hq_box : euc2ProdToEuc4 (p_0, v_1) ∈ childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) :=
      ⟨(p_0, v_1), ⟨mem_closedBall_self (by linarith only [hδ0]),
        Metric.closedBall_subset_closedBall (by dsimp only [ε_seam]; linarith only [hh_ε, hε0, hh0]) hv1⟩, rfl⟩
    obtain ⟨hz'_VF, hz'_eq⟩ := hΦtr_compat _ (hBox_Wtr hq_box)
    have hEst := hDeriv_bd p_0 (mem_closedBall_self hδ0.le) v_1
      (Metric.closedBall_subset_closedBall (by dsimp only [ε_seam]; linarith only [hh_ε, hh0]) hv1)
    rw [sub_self, norm_zero, zero_add] at hEst
    have hmax_le : max 0 (‖v_1‖ - 1) ≤ h := max_le hh0.le (by dsimp only [ε_seam] at hv1; linarith only [mem_closedBall_zero_iff.mp hv1, hh0])
    have hsq_le : (max 0 (‖v_1‖ - 1)) ^ 2 ≤ h ^ 2 := by nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖v_1‖ - 1), hh0]
    have h2Mh2_rmin : 2 * M_T * h ^ 2 < r_min / 2 := by
      have h1 : 2 * M_T * h ^ 2 < (3 / 8 : ℝ) * A.t := by dsimp only [h]; rw [hRout_eq]; linarith only [hCusp, hAt0]
      have h2 : 2 * M_T * h ^ 2 < (9 / 32 : ℝ) * κ_sec * L_push := by
        have ha := mul_le_mul_of_nonneg_left (hh_cap.le.trans hεcap_κ) (by positivity : (0 : ℝ) ≤ 2 * M_T)
        have hb : 2 * M_T * (κ_sec / (8192 * M_st * M_T ^ 2)) = κ_sec / (4096 * M_st * M_T) := by
          field_simp [show M_T ≠ 0 by linarith only [hMT1], show M_st ≠ 0 by linarith only [hMst1]]; ring
        have hc : (κ_sec / (4096 * M_st * M_T)) * h = (κ_sec / 8) * L_push := by
          dsimp only [L_push]; field_simp [show M_T ≠ 0 by linarith only [hMT1], show M_st ≠ 0 by linarith only [hMst1]]; ring
        nlinarith only [ha, hb, hc, hh0, hκ0, hLpush0]
      dsimp only [r_min]; exact lt_min (by linarith only [h1]) (by linarith only [h2])
    have h2Mh2_h16 : 2 * M_T * h ^ 2 ≤ h / 16 := by
      have ha := mul_le_mul_of_nonneg_left (hh_cap.le.trans hεcap_B2) (by positivity : (0 : ℝ) ≤ 2 * M_T)
      have hb : 2 * M_T * (1 / (144 * M_st * M_T)) = 1 / (72 * M_st) := by
        field_simp [show M_T ≠ 0 by linarith only [hMT1], show M_st ≠ 0 by linarith only [hMst1]]; ring
      have hc : 1 / (72 * M_st) ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [hMst1])
      nlinarith only [ha, hb, hc, hh0]
    have hu'_lt : ‖euc4FstCLM (Φ_tr (euc2ProdToEuc4 (p_0, v_1))) - u_seam‖ < r_min / 2 :=
      (hEst.2.2.1.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity))).trans_lt h2Mh2_rmin
    have hv'_lt : ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (p_0, v_1)))‖ < R_out := by
      have htri := norm_add_le (euc4SndCLM (Φ_tr (euc2ProdToEuc4 (p_0, v_1))) - v_1) v_1; rw [sub_add_cancel] at htri
      have hv1_le : ‖v_1‖ ≤ 1 + (3 / 4 : ℝ) * h := by dsimp only [ε_seam] at hv1; linarith only [mem_closedBall_zero_iff.mp hv1]
      dsimp only [h] at hv1_le h2Mh2_h16; linarith only [htri, hv1_le, hEst.2.2.2.trans (mul_le_mul_of_nonneg_left hsq_le (by positivity)), h2Mh2_h16, hh0]
    rw [← hz'_eq] at hy
    rcases hy with hCb | ⟨_, ⟨⟨u_s, v_s⟩, ⟨hu_s, hv_s⟩, rfl⟩, hEq⟩
    · exact hCbase_disj_pt _ hz'_VF (by
        have hrmin_le : r_min ≤ r_lim := (min_le_left _ _).trans (by dsimp only [T_base] at hAtT; linarith only [hAtT, hAt0, hrlim0])
        linarith only [hu'_lt, hrmin_le, hrmin0]) hv'_lt hCb
    · have hEq4 : euc2ProdToEuc4 (u_s, v_s) = Φ_tr (euc2ProdToEuc4 (p_0, v_1)) :=
        hFbase_inj (hKseam_sub_VF ⟨(u_s, v_s), ⟨hu_s, hv_s⟩, rfl⟩) hz'_VF hEq
      have hu_eq : u_s = euc4FstCLM (Φ_tr (euc2ProdToEuc4 (p_0, v_1))) := by simpa only [childBAnn_euc4Fst_mk] using congrArg euc4FstCLM hEq4
      rw [hu_eq] at hu_s; linarith only [hu_s.1, hu'_lt]
  -- 6. Open seam rooms `V_join ⊆ F_base '' K_seam` and `V_tor := F_base '' U_seam_int ⊆ F_base '' K_seam`:
  let U_join_4 : Set Euc4 := euc2ProdToEuc4 '' (Metric.ball a_seam (A.t / 4) ×ˢ {v : Euc 2 | R_out - h / 8 < ‖v‖ ∧ ‖v‖ < R_top})
  have hUjoin_open : IsOpen U_join_4 := by
    have hEq : U_join_4 = euc4FstCLM ⁻¹' Metric.ball a_seam (A.t / 4) ∩
        (euc4SndCLM ⁻¹' {v : Euc 2 | R_out - h / 8 < ‖v‖ ∧ ‖v‖ < R_top}) := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact ⟨by simpa only [mem_preimage, childBAnn_euc4Fst_mk] using hu, by simpa only [mem_preimage, childBAnn_euc4Snd_mk] using hv⟩
      · rintro ⟨hu, hv⟩; exact ⟨euc4ToEuc2Prod z, ⟨hu, hv⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    rw [hEq]
    exact (Metric.isOpen_ball.preimage euc4FstCLM.continuous).inter
      (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).preimage euc4SndCLM.continuous)
  have hUjoin_sub_K : U_join_4 ⊆ K_seam := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hd : ‖u - a_seam‖ < A.t / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hsub : u - u_seam = A.t • z_seam.1 + (u - a_seam) := by rw [ha_seam_eq]; abel
    have hcs := abs_real_inner_le_norm z_seam.1 (u - a_seam); rw [norm_eq_one_of_boundaryS1 z_seam, one_mul] at hcs
    have hinner : (3 / 4 : ℝ) * A.t ≤ inner ℝ z_seam.1 (u - u_seam) := by
      rw [hsub, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_one_of_boundaryS1 z_seam]
      linarith only [(abs_le.mp hcs).1, hd, hAt0]
    have hhi : ‖u - u_seam‖ ≤ (5 / 4 : ℝ) * A.t := by
      rw [hsub]; have htri := norm_add_le (A.t • z_seam.1) (u - a_seam)
      rw [norm_smul, Real.norm_of_nonneg hAt0.le, norm_eq_one_of_boundaryS1 z_seam, mul_one] at htri; linarith only [htri, hd]
    have hlo : (3 / 4 : ℝ) * A.t ≤ ‖u - u_seam‖ := by
      have hcs2 := real_inner_le_norm z_seam.1 (u - u_seam); rw [norm_eq_one_of_boundaryS1 z_seam, one_mul] at hcs2; linarith only [hinner, hcs2]
    exact ⟨(u, v), ⟨⟨by linarith only [hlo, min_le_left ((3 / 4 : ℝ) * A.t) ((9 / 16 : ℝ) * κ_sec * L_push), hrmin0],
      by dsimp only [T_base] at hAtT; linarith only [hhi, hAtT, hAt0], by nlinarith only [hinner, hhi, hθ_le, hAt0, hθ0]⟩,
      ⟨by dsimp only [h] at hv; linarith only [hv.1, hh0], hv.2.le⟩⟩, rfl⟩
  let V_join : Set M := F_base '' U_join_4
  have hVjoin_open : IsOpen V_join :=
    isOpen_image_of_contMDiffOn_bijective_fderiv ((S1.B.base k).isOpen_UF (S1.ρ k))
      ((S1.B.base k).contMDiff_F (S1.ρ k)) ((S1.B.base k).bij_fderiv_F (S1.ρ k))
      hUjoin_open (hUjoin_sub_K.trans (hKseam_sub_VF.trans hVF_sub))
  -- 7. Universal builder using `childBAnn_seamBridge_model4D_in_cone` (`02A7`):
  refine ⟨Sph', flipW, ε_seam, L_push, δ_tor_max, K_env, hcore', hmap', hx', hΦ', hε', hρ',
    hεseam0, hLpush0, hδmax0, hKenv_cpt, hKenv_room, hW_meet_cball, hKenv_W_of, hKenv_sph, hKenv_K,
    hKenv_body, hKenv_stage1, hKenv_exact, hKenv_seamDrop, hKenv_ext, ?_⟩
  intro α_exit r_end δ_tor hα_lo hα_hi hrend_lo hrend_hi hδtor0 hδtor_le
  obtain ⟨U_4, Φ_seam, hU4_open, hU4_sub, hΦ_cd, hΦ_bij, hΦ_inj, hΦ_bdy1, hΦ_bdy32, hΦ_in_int, hΦ_disj_box⟩ :=
    childBAnn_seamBridge_model4D_in_cone Φ_tr hWtr_open hΦtr_cd hΦtr_inj hBox_Wtr hΦtr_seam
      hδ0 hε0 hcA hMT1 hMst1 hMst hκ0 hκ_le_MT hrlim0 hAt0 (by dsimp only [T_base] at hAtT; exact hAtT)
      hδout0 hRout1 (by dsimp only [R_top]; linarith only [hAe0]) hh_cap (by linarith only [hεcap_sec, hεsec_le, hεsec0])
      hεcap_rlim hεcap_δ0 hεcap_B2 hεcap_B1 hεcap_κ ha_seam_eq ha_exit_ball hExitBall_sub
      hBox_est (fun q1 hq1 v hv => ⟨(hDeriv_bd q1 hq1 v hv).1, (hDeriv_bd q1 hq1 v hv).2.1, (hDeriv_bd q1 hq1 v hv).2.2.2⟩)
      (fun v hv => (hκ_sec v hv).1) flipW L_end hLend_bij hLend_norm hFlip_det rfl
      hα_lo hα_hi hrend_lo hrend_hi hδtor0 hδtor_le
  have hΦ_in_K : ∀ z ∈ cdx25B_annulus, Φ_seam z ∈ K_seam ∧ ‖(euc4ToEuc2Prod (Φ_seam z)).2‖ ≤ R_out := fun z hz => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hΦ_in_int z hz
    exact ⟨⟨euc4ToEuc2Prod (Φ_seam z), ⟨⟨h1.le, h2.le, h3.le⟩, ⟨h4.le, by dsimp only [R_top]; linarith only [h5, hAe0]⟩⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod _⟩, h5⟩
  obtain ⟨hW_open, hW_cd, hW_bij⟩ := cdx25B2_precomp_regular hU4_open hVF_open
    (((S1.B.base k).contMDiff_F (S1.ρ k)).mono hVF_sub) (fun z hz => (S1.B.base k).bij_fderiv_F (S1.ρ k) z (hVF_sub hz))
    hΦ_cd hΦ_bij
  let Ann_seam : Cdx25B2RegularAnnulus M :=
    { U := U_4 ∩ Φ_seam ⁻¹' V_F, F := F_base ∘ Φ_seam, hU := hW_open,
      hSub := fun z hz => ⟨hU4_sub hz, hKseam_sub_VF (hΦ_in_K z hz).1⟩, hcd := hW_cd, hbij := hW_bij,
      hinj := fun z₁ hz₁ z₂ hz₂ hEq => hΦ_inj hz₁ hz₂ (hFbase_inj (hKseam_sub_VF (hΦ_in_K z₁ hz₁).1) (hKseam_sub_VF (hΦ_in_K z₂ hz₂).1) hEq) }
  have hSeam_join : ∀ q : attachingRegion, C_base.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Ann_seam.F (handleToEuc4 q.1) :=
    fun q => by rw [hCbase_out q]; change _ = F_base (Φ_seam (handleToEuc4 q.1)); rw [hΦ_bdy1 q]
  have hRoom_join : ∀ q : attachingRegion, Ann_seam.F (handleToEuc4 q.1) ∈ V_join := fun q => by
    change F_base (Φ_seam (handleToEuc4 q.1)) ∈ F_base '' U_join_4; refine ⟨Φ_seam (handleToEuc4 q.1), ?_, rfl⟩; rw [hΦ_bdy1 q]
    have hq_ball := hExitBall_sub (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδout0.le, tgReflY2D_norm]; exact mul_le_of_le_one_right hδout0.le (mem_closedBall_zero_iff.mp q.1.2.2))
    have hnorm : ‖R_out • q.1.1.1‖ = R_out := by rw [norm_smul, Real.norm_of_nonneg (by linarith only [hRout1]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    exact ⟨(a_exit + δ_out • tgReflY2D flipW q.1.2.1, R_out • q.1.1.1), ⟨hq_ball, by rw [hnorm]; linarith only [hh0], by rw [hnorm]; dsimp only [R_top]; linarith only [hAe0]⟩, rfl⟩
  have hDisj_join : Disjoint (C_base.F '' cdx25B_openAnnulus) (Ann_seam.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro y hy1 ⟨z₂, hz₂, rfl⟩
    obtain ⟨q₁, ⟨hq₁_mem, hq₁_v⟩, hq₁_eq⟩ := hCbase_open hy1
    obtain ⟨⟨⟨u₂, v₂⟩, ⟨hu₂, hv₂⟩, hEq2⟩, hv₂_le'⟩ := hΦ_in_K z₂ hz₂
    have hv₂_le : ‖v₂‖ ≤ R_out := by rw [← hEq2, euc4ToEuc2Prod_euc2ProdToEuc4] at hv₂_le'; exact hv₂_le'
    have hHsnd_symm := cdx25B_normal_preserving_symm A.H hHsnd
    have hHfix_symm := cdx25B_fixed_compl_symm A.H (cdx25B_strictBase S1 k) hHfix
    have hw2_mem : A.H.toEquiv.symm (Φ_seam z₂) ∈ A.U := by
      rw [← hEq2]
      refine hVdom ⟨(euc4FstCLM (A.H.toEquiv.symm (euc2ProdToEuc4 (u₂, v₂))), v₂),
        ⟨cdx25B_fixed_compl_preserves A.H.symm (cdx25B_strictBase S1 k) hHsnd_symm hHfix_symm u₂ v₂ (hKseam_props u₂ hu₂ v₂ hv₂).1,
         mem_closedBall_zero_iff.mpr (by linarith only [hv₂_le, hh_cap, hεcap_fix, hεfix_le, hεfix0, hε', Sph'.hε_pos])⟩,
        (cdx25B_normal_preserving_apply A.H.symm hHsnd_symm u₂ v₂).symm⟩
    have hEq_U : q₁ = A.H.toEquiv.symm (Φ_seam z₂) := hAF_inj (hAU_dom hq₁_mem.symm) hw2_mem (by rw [hq₁_eq, hFrel, Function.comp_apply, Equiv.apply_symm_apply]; rfl)
    have hv_eq : ‖(euc4ToEuc2Prod q₁).2‖ = ‖v₂‖ := by change ‖euc4SndCLM q₁‖ = ‖v₂‖; rw [hEq_U, hHsnd_symm, ← hEq2, childBAnn_euc4Snd_mk]
    linarith only [hq₁_v, hv_eq, hv₂_le]
  obtain ⟨C_bridge, hCb_in, hCb_out, hCb_sub, hCb_open⟩ := cdx25B2_join_annuli C_base Ann_seam hVjoin_open hSeam_join hDisj_join hRoom_join
  let U_seam_int : Set Euc4 := {z : Euc4 | r_min / 2 < ‖euc4FstCLM z - u_seam‖ ∧ ‖euc4FstCLM z - u_seam‖ < r_lim ∧
    θ_sec * ‖euc4FstCLM z - u_seam‖ < inner ℝ z_seam.1 (euc4FstCLM z - u_seam) ∧
    1 + h / 16 < ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ < R_top}
  have hUseam_int_open : IsOpen U_seam_int :=
    (isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm).inter
      ((isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
        ((isOpen_lt (continuous_const.mul (euc4FstCLM.continuous.sub continuous_const).norm)
          (continuous_const.inner (euc4FstCLM.continuous.sub continuous_const))).inter
          ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
            (isOpen_lt euc4SndCLM.continuous.norm continuous_const))))
  have hUseam_int_sub : U_seam_int ⊆ K_seam := fun z hz =>
    ⟨euc4ToEuc2Prod z, ⟨⟨hz.1.le, hz.2.1.le, hz.2.2.1.le⟩, ⟨hz.2.2.2.1.le, hz.2.2.2.2.le⟩⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  let V_tor : Set M := F_base '' U_seam_int
  have hVtor_open : IsOpen V_tor :=
    isOpen_image_of_contMDiffOn_bijective_fderiv ((S1.B.base k).isOpen_UF (S1.ρ k))
      ((S1.B.base k).contMDiff_F (S1.ρ k)) ((S1.B.base k).bij_fderiv_F (S1.ρ k))
      hUseam_int_open (hUseam_int_sub.trans (hKseam_sub_VF.trans hVF_sub))
  have hBdy_Wtr : ∀ q : attachingRegion,
      euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0] + δ_tor • L_end q.1.2.1, r_end • q.1.1.1) ∈ W_tr := fun q => by
    refine hBox_Wtr ⟨(WithLp.toLp 2 ![α_exit, 0] + δ_tor • L_end q.1.2.1, r_end • q.1.1.1), ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_right_comm]
      have h1 : ‖δ_tor • L_end q.1.2.1‖ ≤ δ_tor := by rw [norm_smul, Real.norm_of_nonneg hδtor0.le, hLend_norm]; exact mul_le_of_le_one_right hδtor0.le (mem_closedBall_zero_iff.mp q.1.2.2)
      have h2 : ‖WithLp.toLp 2 ![α_exit, 0] - p_0‖ = α_exit - s31cMerTubeSeamAlpha := by
        have hsq : ‖WithLp.toLp 2 ![α_exit, 0] - p_0‖ ^ 2 = (α_exit - s31cMerTubeSeamAlpha) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p_0]
        nlinarith only [hsq, hα_lo, hLpush0, norm_nonneg (WithLp.toLp 2 ![α_exit, 0] - p_0)]
      have hLp_h : L_push ≤ h / 512 := by dsimp only [L_push]; exact div_le_div_of_nonneg_left hh0.le (by norm_num) (by nlinarith only [hMst1, hMT1])
      have hδ_δ0 : δ_tor ≤ δ_0 / 4 := hδtor_le.trans ((min_le_left _ _).trans (min_le_left _ _))
      exact (norm_add_le _ _).trans (by linarith only [h1, h2, hα_hi, hLp_h, hh_cap, hεcap_δ0, hδ_δ0, hh0, hδ0])
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by dsimp only [ε_seam] at hrend_lo; linarith only [hrend_lo, hh0]),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
      dsimp only [ε_seam] at hrend_hi; linarith only [hrend_hi, hh_ε, hε0, hh0]
  have hBdy_in_Vtor : ∀ q : attachingRegion,
      G_tor (euc2ProdToEuc4 (WithLp.toLp 2 ![α_exit, 0] + δ_tor • L_end q.1.2.1, r_end • q.1.1.1)) ∈ V_tor := fun q => by
    rw [← (hΦtr_compat _ (hBdy_Wtr q)).2, ← hΦ_bdy32 q]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hΦ_in_int _ (cdx25B2_param_mem (by norm_num) le_rfl q)
    exact ⟨Φ_seam (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)), ⟨h1, h2, h3, h4, by dsimp only [R_top]; linarith only [h5, hAe0]⟩, rfl⟩
  refine ⟨C_bridge, V_tor, hVtor_open, (Set.image_mono hUseam_int_sub).trans subset_union_right,
    fun q => (hCb_in q).trans (hCbase_in q),
    fun q => by rw [hCb_out q]; change F_base (Φ_seam _) = _; rw [hΦ_bdy32 q]; exact (hΦtr_compat _ (hBdy_Wtr q)).2,
    hBdy_in_Vtor,
    hCb_sub.trans (union_subset (union_subset subset_union_left ((Set.image_mono hUjoin_sub_K).trans subset_union_right))
      fun _ ⟨z, hz, rfl⟩ => Or.inr ⟨Φ_seam z, (hΦ_in_K z hz).1, rfl⟩), ?_⟩
  rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨q_1, v_1⟩, ⟨hq1, hv1⟩, rfl⟩, rfl⟩
  have hq1_dist : ‖q_1 - p_0‖ ≤ 2 * L_push := by simpa [Metric.mem_closedBall, dist_eq_norm] using hq1
  have hLp_h : L_push ≤ h / 512 := by dsimp only [L_push]; exact div_le_div_of_nonneg_left hh0.le (by norm_num) (by nlinarith only [hMst1, hMT1])
  have hq1_δ0 : q_1 ∈ Metric.closedBall p_0 δ_0 := by
    rw [Metric.mem_closedBall, dist_eq_norm]; linarith only [hq1_dist, hLp_h, hh_cap, hεcap_δ0, hh0, hδ0]
  have hv1_ε0 : v_1 ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) :=
    Metric.closedBall_subset_closedBall (by dsimp only [ε_seam] at hrend_hi; linarith only [hrend_hi, hh_ε, hh0]) hv1
  have hq_Wtr : euc2ProdToEuc4 (q_1, v_1) ∈ W_tr :=
    hBox_Wtr ⟨(q_1, v_1), ⟨Metric.closedBall_subset_closedBall (by linarith only [hδ0]) hq1_δ0,
      Metric.closedBall_subset_closedBall (by linarith only [hε0]) hv1_ε0⟩, rfl⟩
  obtain ⟨hz'_VF, hz'_eq⟩ := hΦtr_compat _ hq_Wtr
  have hEst := hDeriv_bd q_1 hq1_δ0 v_1 hv1_ε0
  have hmax_le : max 0 (‖v_1‖ - 1) ≤ h / 4 := max_le (by positivity) (by dsimp only [ε_seam] at hrend_hi; linarith only [mem_closedBall_zero_iff.mp hv1, hrend_hi])
  have h2MT_err : 2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v_1‖ - 1)) ^ 2) ≤ h / 64 := by
    have h1 : 2 * M_T * ‖q_1 - p_0‖ ≤ h / 128 := by
      have ha := mul_le_mul_of_nonneg_left hq1_dist (by positivity : (0 : ℝ) ≤ 2 * M_T)
      have hb : 2 * M_T * (2 * L_push) = h / (128 * M_st) := by
        dsimp only [L_push]; field_simp [show M_T ≠ 0 by linarith only [hMT1], show M_st ≠ 0 by linarith only [hMst1]]; ring
      exact (ha.trans_eq hb).trans (div_le_div_of_nonneg_left hh0.le (by norm_num) (by nlinarith only [hMst1]))
    have h2 : 2 * M_T * (max 0 (‖v_1‖ - 1)) ^ 2 ≤ h / 128 := by
      have ha : (max 0 (‖v_1‖ - 1)) ^ 2 ≤ h ^ 2 / 16 := by nlinarith only [hmax_le, le_max_left (0 : ℝ) (‖v_1‖ - 1), hh0]
      have hb := mul_le_mul_of_nonneg_left (hh_cap.le.trans hεcap_B2) (by positivity : (0 : ℝ) ≤ 2 * M_T)
      have hc : 2 * M_T * (1 / (144 * M_st * M_T)) = 1 / (72 * M_st) := by
        field_simp [show M_T ≠ 0 by linarith only [hMT1], show M_st ≠ 0 by linarith only [hMst1]]; ring
      have hd : 1 / (72 * M_st) ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [hMst1])
      nlinarith only [ha, hb, hc, hd, hh0]
    linarith only [h1, h2]
  have hv'_le : ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q_1, v_1)))‖ ≤ r_end + h / 64 := by
    have htri := norm_add_le (euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q_1, v_1))) - v_1) v_1; rw [sub_add_cancel] at htri
    linarith only [htri, mem_closedBall_zero_iff.mp hv1, hEst.2.2.2, h2MT_err]
  rw [← hz'_eq] at hy
  rcases hCb_open hy with (hCb | ⟨_, ⟨⟨u_j, v_j⟩, ⟨hu_j, hv_j⟩, rfl⟩, hEq⟩) | ⟨z_s, hz_s, hEq⟩
  · exact hCbase_disj_pt _ hz'_VF (hEst.2.2.1.trans (h2MT_err.trans (by linarith only [hh_cap, hεcap_rlim, hh0])))
      (by dsimp only [ε_seam] at hrend_hi; dsimp only [h] at hv'_le ⊢; linarith only [hv'_le, hrend_hi, hh0]) hCb
  · have hEq4 : euc2ProdToEuc4 (u_j, v_j) = Φ_tr (euc2ProdToEuc4 (q_1, v_1)) :=
      hFbase_inj (hKseam_sub_VF (hUjoin_sub_K ⟨(u_j, v_j), ⟨hu_j, hv_j⟩, rfl⟩)) hz'_VF hEq
    have hv_eq : ‖v_j‖ = ‖euc4SndCLM (Φ_tr (euc2ProdToEuc4 (q_1, v_1)))‖ := by simpa only [childBAnn_euc4Snd_mk] using congrArg (fun x => ‖euc4SndCLM x‖) hEq4
    dsimp only [ε_seam] at hrend_hi; dsimp only [h] at hv_j hv'_le; linarith only [hv_j.1, hv_eq, hv'_le, hrend_hi, hh0]
  · have hEq4 : Φ_seam z_s = Φ_tr (euc2ProdToEuc4 (q_1, v_1)) :=
      hFbase_inj (hKseam_sub_VF (hΦ_in_K z_s ⟨hz_s.1, hz_s.2.1.le, hz_s.2.2⟩).1) hz'_VF hEq
    exact Set.disjoint_left.mp hΦ_disj_box ⟨z_s, hz_s, hEq4⟩ ⟨_, ⟨(q_1, v_1), ⟨hq1, hv1⟩, rfl⟩, rfl⟩

end Stage1SeamCrossingBridge

#print axioms childBAnn_stage1_baseToTorus_bridge4D

end Poincare4DModern.Core
