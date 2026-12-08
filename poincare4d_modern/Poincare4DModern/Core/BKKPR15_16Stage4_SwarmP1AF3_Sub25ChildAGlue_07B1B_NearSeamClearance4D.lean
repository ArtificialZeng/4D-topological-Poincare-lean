import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07B1_TorusCorridorMargin4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 07B1B: Zero-Gap Near-Seam Pointwise Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07B1B_NearSeamClearance4D`)

Proves `sub25ChildAGlue_nearSeam_torusPt_clear`: EVERY torus point of `T1..T3`
(`1/4 ≤ α ≤ α_seam - qdist + δ_tor`, `|ψ| ≤ δ_tor`, `1 + e ≤ ‖v‖ ≤ r_end`) stays inside
`J.D.V.V_inj t` and `J.Room t` and avoids `cdxUltra25_directChildCarrierObs`, Whitney + exact
dual cores, `Sph`, `A_base_flip`, `E_exit`, AND `E_seam '' openAnnulus` across Zones 1a/1b/2a/2b.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

section NearSeamClearance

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

private lemma sub25_seamBox_convex (p₀ : Euc 2) (δ r_b : ℝ) :
    Convex ℝ (s31cSeamBox p₀ δ r_b) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  refine ⟨?_, ?_⟩
  · rw [map_add, map_smul, map_smul]
    have hdec : (a • euc4FstCLM x₁ + b • euc4FstCLM x₂) - p₀ =
        a • (euc4FstCLM x₁ - p₀) + b • (euc4FstCLM x₂ - p₀) := by
      calc _ = (a • euc4FstCLM x₁ + b • euc4FstCLM x₂) - (a + b) • p₀ := by rw [hab, one_smul]
        _ = _ := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hdec]
    calc ‖_‖ ≤ ‖a • (euc4FstCLM x₁ - p₀)‖ + ‖b • (euc4FstCLM x₂ - p₀)‖ := norm_add_le _ _
      _ = a * ‖euc4FstCLM x₁ - p₀‖ + b * ‖euc4FstCLM x₂ - p₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * δ + b * δ := add_le_add (mul_le_mul_of_nonneg_left hx₁.1 ha) (mul_le_mul_of_nonneg_left hx₂.1 hb)
      _ = δ := by linear_combination δ * hab
  · rw [map_add, map_smul, map_smul]
    calc ‖_‖ ≤ ‖a • euc4SndCLM x₁‖ + ‖b • euc4SndCLM x₂‖ := norm_add_le _ _
      _ = a * ‖euc4SndCLM x₁‖ + b * ‖euc4SndCLM x₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * r_b + b * r_b := add_le_add (mul_le_mul_of_nonneg_left hx₁.2 ha) (mul_le_mul_of_nonneg_left hx₂.2 hb)
      _ = r_b := by linear_combination r_b * hab

private lemma sub25_q_sub_seamP0_le (α ψ : ℝ) :
    ‖WithLp.toLp 2 ![α, ψ] - s31cSeamP0‖ ≤ |α - s31cMerTubeSeamAlpha| + |ψ| := by
  have hsq : ‖WithLp.toLp 2 ![α, ψ] - s31cSeamP0‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [s31cSeamP0, Real.norm_eq_abs, sq_abs]
  nlinarith [hsq, sq_abs (α - s31cMerTubeSeamAlpha), sq_abs ψ,
    norm_nonneg (WithLp.toLp 2 ![α, ψ] - s31cSeamP0), abs_nonneg (α - s31cMerTubeSeamAlpha), abs_nonneg ψ]

/-- Master pointwise clearance for EVERY point of `T1..T3` (`1/4 ≤ α ≤ α_seam - qdist + δ_tor`,
`|ψ| ≤ δ_tor`, `1 + e ≤ ‖v‖ ≤ r_end`): clears all carrier obstacles, exact cores, `Sph`,
`A_base_flip`, `E_exit`, AND `E_seam '' openAnnulus` with zero gap across Zones 1a/1b/2a/2b. -/
theorem sub25ChildAGlue_nearSeam_torusPt_clear
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j)
    {e_foot ε_off e r_end qdist δ_tor : ℝ}
    (hef0 : 0 < e_foot) (hεoff0 : 0 < ε_off) (hεoff_le : ε_off ≤ EP.δ_near / 4)
    (hef_le : e_foot ≤ min (EP.ε_near / 4) (min (EP.Est.ε₀ / 4) (J.D.W.old.ε_min_tor (sub25EP_t J x j) / 16)))
    (hFootV : cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - sub25ChildAGlue_deltaCut J x j EP)
        (1 / 8) 1 (1 + 2 * e_foot) ⊆ J.D.V.V_inj (sub25EP_t J x j))
    (hFootRoom : (S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1 ''
        cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - sub25ChildAGlue_deltaCut J x j EP)
        (1 / 8) 1 (1 + 2 * e_foot) ⊆ J.Room (sub25EP_t J x j))
    (hFootDisj : Disjoint ((S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1 ''
        cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - sub25ChildAGlue_deltaCut J x j EP)
        (1 / 8) 1 (1 + 2 * e_foot))
        ((⋃ y, (J.D.B.branch y).bodyEnv) ∪ cdxUltra25_fixedShellObs sep (sub25EP_t J x j).1 (sub25EP_t J x j).2.1 ∪
          Set.range EP.Sph.D_sph.disc.framing ∪ EP.A_base.F '' cdx25B_annulus))
    (hOffDisj : Disjoint ((S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1 ''
        cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - EP.δ_near + ε_off) (1 / 8) 1 (1 + 2 * e_foot))
        ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) ''
          childBAnnProdBox (sub25EP_a J x j) EP.d_box (1 + EP.d_box)))
    (he0 : 0 < e) (he_foot : e ≤ e_foot) (hr_hi : r_end ≤ 1 + 2 * e)
    (hqdist_le : qdist ≤ EP.δ_near / 2)
    (he_cone : 2 * EP.M_Tu * e < 1 / (16 * (20 * EP.M_Tu / EP.c_Au ^ 2)) - EP.d_box)
    (he_gap : 3 * EP.M_Tu * e ≤ (3 / 32 : ℝ) * EP.c_Au * sub25ChildAGlue_deltaCut J x j EP)
    (he_z2 : e ≤ min (min (EP.c_out / (256 * EP.M_Tu ^ 2)) (1 / (256 * EP.M_Tu)))
        (min (min (EP.d_box / (16 * EP.Est.M_T)) ((EP.R_out - 1) / (32 * EP.Est.M_T))) (1 / 2)))
    (hδtor0 : 0 < δ_tor)
    (hδtor_le : δ_tor ≤ min (min (ε_off / 4) (1 / 16))
        (min (qdist / 6) (min (e / (128 * EP.M_Tu)) (sub25ChildAGlue_deltaCut J x j EP / 4))))
    (SB : Sub25ChildAGlueSeamBridgeData J x j EP e r_end qdist δ_tor
        (min (min (EP.c_out / (64 * EP.M_Tu)) (EP.c_Au / (16 * EP.M_Tu))) (1 / 8) * e))
    {α ψ : ℝ} {v : Euc 2}
    (hα_lo : 1 / 4 ≤ α) (hα_hi : α ≤ s31cMerTubeSeamAlpha - qdist + δ_tor)
    (hψ : |ψ| ≤ 2 * δ_tor) (hv_lo : 1 + e ≤ ‖v‖) (hv_hi : ‖v‖ ≤ r_end) :
    let t := sub25EP_t J x j
    let z_t := s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))
    let y := (S1.t t.1).torusMap t.2.1 z_t
    z_t ∈ J.D.V.V_inj t ∧ y ∈ J.Room t ∧
    y ∉ cdxUltra25_directChildCarrierObs J.D.B x ∧
    y ∉ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
    y ∉ Set.range EP.Sph.D_sph.disc.framing ∧
    y ∉ SB.A_base_flip.F '' cdx25B_annulus ∧
    y ∉ EP.E_exit.F '' cdx25B_annulus ∧
    y ∉ SB.E_seam.F '' cdx25B_openAnnulus := by
  intro t z_t y
  let p := sub25EP_p J x j; let a_s := sub25EP_a J x j; let z_s := sub25EP_z J x j
  let F_base := (S1.B.base t.1).F (S1.ρ t.1)
  let c_η : ℝ := min (min (EP.c_out / (64 * EP.M_Tu)) (EP.c_Au / (16 * EP.M_Tu))) (1 / 8)
  let η_cut : ℝ := c_η * e
  let δ_cut : ℝ := sub25ChildAGlue_deltaCut J x j EP
  have hMT0 : 0 < EP.Est.M_T := by linarith [EP.Est.hM]
  have hMTu0 : 0 < EP.M_Tu := by linarith [EP.hMTu1]
  have hδcut0 : 0 < δ_cut :=
    lt_min (half_pos EP.hδnear0) (lt_min (div_pos EP.hcout0 (by positivity))
      (lt_min (div_pos EP.hdbox0 (by positivity)) (div_pos (by linarith [EP.hRout1]) (by positivity))))
  have hδcut_near : δ_cut ≤ EP.δ_near / 2 := min_le_left _ _
  have hδcut_out : δ_cut ≤ EP.c_out / (16 * EP.M_Tu) := (min_le_right _ _).trans (min_le_left _ _)
  have hδcut_dbox : δ_cut ≤ EP.d_box / (8 * EP.Est.M_T) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδcut_Rout : δ_cut ≤ (EP.R_out - 1) / (16 * EP.Est.M_T) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ_εoff : δ_tor ≤ ε_off / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_8 : δ_tor ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_q3 : δ_tor ≤ qdist / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_sep : δ_tor ≤ e / (128 * EP.M_Tu) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_cut : δ_tor ≤ δ_cut / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have he_cout : e ≤ EP.c_out / (256 * EP.M_Tu ^ 2) := (he_z2.trans (min_le_left _ _)).trans (min_le_left _ _)
  have he_MTu : e ≤ 1 / (256 * EP.M_Tu) := (he_z2.trans (min_le_left _ _)).trans (min_le_right _ _)
  have he_dbox : e ≤ EP.d_box / (16 * EP.Est.M_T) := (he_z2.trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have he_Rout : e ≤ (EP.R_out - 1) / (32 * EP.Est.M_T) := (he_z2.trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have he_half : e ≤ 1 / 2 := (he_z2.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hv_le_ef : ‖v‖ ≤ 1 + 2 * e_foot := by linarith
  have hv_le_2e : ‖v‖ ≤ 1 + 2 * e := by linarith
  have hv_lt2 : ‖v‖ < 2 := by linarith [hef_le.trans (min_le_left _ _), EP.hεnear_le_u, EP.hεu_le]
  have hSeamP := sub25ChildAGlue_seamAlpha_props
  have hα_lt_seam : α < s31cMerTubeSeamAlpha := by linarith
  have hz_not_mod : z_t ∉ modelPuncturedTorus4D := by
    rintro ⟨⟨⟨θ₀, φ₀⟩, w₀⟩, _, hEq⟩
    have hI1 := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₀) (norm_eq_one_of_boundaryS1 φ₀)
      (mem_closedBall_zero_iff.mp w₀.2)
    have hI2 := cdx25B2_merChart_eval_inv (by linarith) (by linarith [hSeamP.2.2]) (by linarith) hv_lt2
    have hv_eq : w₀.1 = v := by rw [← hI1.2.2.1, ← hI2.2.2.2.2.2.1]; exact congrArg torusThickInvV hEq
    have := mem_closedBall_zero_iff.mp w₀.2; rw [hv_eq] at this; linarith
  have hy_not_exit : z_t ∈ J.D.V.V_inj t → y ∉ EP.E_exit.F '' cdx25B_annulus := by
    intro hzV hmem
    obtain ⟨w, hw, hEq⟩ := EP.hEexit_sub_model hmem
    have hμ_le := J.D.W.old.hεmin_le p
    have hI := cdx25B2_merChart_eval_inv (by linarith) (by linarith [hSeamP.2.2]) (by linarith) hv_lt2
    have hTw_id := cdxUltra25_radialTaperTwist_eq_id (Real.pi / 2 + 1 / 8)
      (by linarith [J.D.W.old.hεmin_pos t]) (by linarith [J.D.W.old.hεmin_pos t])
      (show ‖torusThickInvV z_t‖ ≤ 1 + J.D.W.old.ε_min_tor t / 4 by
        rw [hI.2.2.2.2.2.1]; linarith [hef_le.trans ((min_le_right _ _).trans (min_le_right _ _))])
    have hw_V : cdxUltra25_widePinchedA (J.D.W.old.τ_star p) (J.D.W.old.φ_star p) (J.D.W.old.s_star p)
        (J.D.W.old.ε_s p) (J.D.W.old.ε_t0 p) (J.D.W.old.ε_t1 p) (J.D.GN.glued p).sgnV1
        (cdxUltra25_meridianExitAnnulusModel EP.d_ex w) ∈ J.D.V.V_inj t :=
      (J.D.W.regular p (J.D.GN.glued p).sgnV1).2.2.2.1
        (cdxUltra25_meridianExitAnnulusModel_mem_fullThick EP.hdex0 EP.hdex_le hw)
    have hz_eq := J.D.V.hVinj_inj t hw_V hzV hEq
    have hlt_exit : ‖torusThickInvV z_t‖ < 1 + J.D.W.old.ε_s p - (1 + EP.d_ex) * J.D.W.old.ε_t0 p := by
      rw [hI.2.2.2.2.2.1]; linarith [hef_le.trans ((min_le_right _ _).trans (min_le_right _ _)), hμ_le, EP.hdex_mu]
    exact sub25ChildAGlue_exitModel_rad_sep (J.D.W.old.hp_params p) (J.D.GN.glued p).sgnV1
      (J.D.W.old.hεmin_pos t) hμ_le EP.hdex0 EP.hdex_le hlt_exit ⟨w, hw, hz_eq.trans hTw_id.symm⟩
  -- Split between Zone 1 (`α ≤ α_seam - δ_cut`) and Zone 2 (`α_seam - δ_cut < α`):
  by_cases hZ1 : α ≤ s31cMerTubeSeamAlpha - δ_cut
  · have hzt_box : z_t ∈ cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - δ_cut) (1 / 8) 1 (1 + 2 * e_foot) :=
      cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, hα_lo, hZ1, by linarith, by linarith, hv_le_ef, by
        simp [z_t, s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩
    have hzV : z_t ∈ J.D.V.V_inj t := hFootV hzt_box
    have hyRm : y ∈ J.Room t := hFootRoom ⟨z_t, hzt_box, rfl⟩
    have hyDisj : y ∉ (⋃ z, (J.D.B.branch z).bodyEnv) ∪ cdxUltra25_fixedShellObs sep t.1 t.2.1 ∪
        Set.range EP.Sph.D_sph.disc.framing ∪ EP.A_base.F '' cdx25B_annulus :=
      Set.disjoint_left.mp hFootDisj ⟨z_t, hzt_box, rfl⟩
    have hy_ownTor : y ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := by
      rintro ⟨w, hw, hEq⟩; exact hz_not_mod (J.D.V.hVinj_inj t (J.D.V.hMod_Vinj t hw) hzV hEq ▸ hw)
    have hCE := sub25ChildAGlue_torusSet_clear_carrier_and_exact J x j (S := {y})
      (Set.disjoint_singleton_left.mpr fun h => hyDisj (Or.inl (Or.inl (Or.inl h))))
      (Set.disjoint_singleton_left.mpr fun h => hyDisj (Or.inl (Or.inl (Or.inr h))))
      (Set.disjoint_singleton_left.mpr hy_ownTor)
    refine ⟨hzV, hyRm, Set.disjoint_singleton_left.mp hCE.1, Set.disjoint_singleton_left.mp hCE.2,
      fun h => hyDisj (Or.inl (Or.inr h)), fun h => hyDisj (Or.inr (SB.hAflip_img ▸ h)), hy_not_exit hzV, ?_⟩
    intro hEop
    obtain ⟨z, ⟨hzBox, hzCone, _⟩, hFz⟩ := SB.hE_open_sep hEop
    by_cases hZ1a : α ≤ s31cMerTubeSeamAlpha - EP.δ_near + ε_off
    · have hzt_off : z_t ∈ cdx25B2_torusBox4D (1 / 4) (s31cMerTubeSeamAlpha - EP.δ_near + ε_off) (1 / 8) 1 (1 + 2 * e_foot) :=
        cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, hα_lo, hZ1a, by linarith, by linarith, hv_le_ef, by
          simp [z_t, s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩
      exact Set.disjoint_left.mp hOffDisj ⟨z_t, hzt_off, rfl⟩ ⟨z, hzBox, hFz⟩
    · push Not at hZ1a
      let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
      have hq_norm : ‖q - s31cSeamP0‖ ≤ EP.δ_near := by
        have hle := sub25_q_sub_seamP0_le α ψ
        have habs : |α - s31cMerTubeSeamAlpha| = s31cMerTubeSeamAlpha - α := by rw [abs_of_nonpos (by linarith)]; ring
        linarith
      have hq_ge : δ_cut ≤ ‖q - s31cSeamP0‖ := by
        have h0 : |q 0 - s31cMerTubeSeamAlpha| ≤ ‖q - s31cSeamP0‖ := by
          simpa [s31cSeamP0, Real.norm_eq_abs] using PiLp.norm_apply_le (q - s31cSeamP0) (0 : Fin 2)
        have hq0 : q 0 = α := rfl; rw [hq0] at h0; linarith [(abs_le.mp h0).1]
      have hqv_box : euc2ProdToEuc4 (q, v) ∈ s31cSeamBox s31cSeamP0 EP.δ_u (1 + EP.ε_u) :=
        ⟨by rw [s31c_euc4Fst_euc2Prod]; exact hq_norm.trans EP.hδnear_le_u,
         by rw [s31c_euc4Snd_euc2Prod]; linarith [hef_le.trans (min_le_left _ _), EP.hεnear_le_u]⟩
      have hTcomp := EP.hTtr_compat _ (EP.hBox_u_Wtr hqv_box)
      have hz_eq : z = EP.Ttr (euc2ProdToEuc4 (q, v)) := EP.hU_inj (EP.hBox_U hzBox) hTcomp.1 (hFz.trans hTcomp.2.symm)
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv_pos : 0 < ‖v‖ := by linarith
      have hv0_norm : ‖v₀‖ = 1 := by
        dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
      have hqv0_box : euc2ProdToEuc4 (q, v₀) ∈ s31cSeamBox s31cSeamP0 EP.δ_u (1 + EP.ε_u) :=
        ⟨by rw [s31c_euc4Fst_euc2Prod]; exact hq_norm.trans EP.hδnear_le_u,
         by rw [s31c_euc4Snd_euc2Prod, hv0_norm]; linarith [EP.hεu0]⟩
      have hMVT := (sub25_seamBox_convex s31cSeamP0 EP.δ_u (1 + EP.ε_u)).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => ((EP.hTtr_cd.differentiableOn (by simp)).differentiableAt (EP.hWtr_open.mem_nhds (EP.hBox_u_Wtr hw))))
        EP.hBd_u hqv0_box hqv_box
      have hdiff_v : ‖euc2ProdToEuc4 (q, v) - euc2ProdToEuc4 (q, v₀)‖ = ‖v‖ - 1 := by
        have h1 : euc2ProdToEuc4 (q, v) - euc2ProdToEuc4 (q, v₀) = euc2ProdToEuc4 (0, (‖v‖ - 1) • v₀) := by
          have hvEq : v - v₀ = (‖v‖ - 1) • v₀ := by
            dsimp only [v₀]; rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
          rw [← hvEq]; ext i; fin_cases i <;> simp [euc2ProdToEuc4]
        rw [h1]
        have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), (‖v‖ - 1) • v₀)‖ ^ 2 = (‖v‖ - 1) ^ 2 := by
          rw [v0_euc4_norm_sq_split]
          change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ^ 2 + ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ^ 2 = _
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero, zero_pow two_ne_zero, zero_add, norm_smul,
            Real.norm_of_nonneg (by linarith), hv0_norm, mul_one]
        nlinarith [hsq, norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), (‖v‖ - 1) • v₀))]
      let u_b := (euc4ToEuc2Prod z).1; let u_p := euc4FstCLM (EP.Ttr (euc2ProdToEuc4 (q, v₀)))
      have hub_up : ‖u_b - u_p‖ ≤ 2 * EP.M_Tu * e := by
        have h1 : u_b - u_p = euc4FstCLM (EP.Ttr (euc2ProdToEuc4 (q, v)) - EP.Ttr (euc2ProdToEuc4 (q, v₀))) := by
          rw [map_sub, hz_eq]; rfl
        rw [h1]
        have h2 := (ContinuousLinearMap.le_opNorm euc4FstCLM
          (EP.Ttr (euc2ProdToEuc4 (q, v)) - EP.Ttr (euc2ProdToEuc4 (q, v₀)))).trans
          (mul_le_of_le_one_left (norm_nonneg _) s31c_euc4FstCLM_opNorm_le)
        rw [hdiff_v] at hMVT; nlinarith [h2, hMVT, hv_le_2e, hMTu0]
      have hMod0 : s31cMerTubeChart4D false (euc2ProdToEuc4 (q, v₀)) ∈ modelPuncturedTorus4D := by
        have hθn : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        have hφn : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hgt : (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
            ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2 := by
          have hnorm : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
            rw [rotAngle2D_torusAntiE0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one,
              Real.norm_eq_abs, sq_abs, sub_zero]
            linarith [Real.cos_sq_add_sin_sq α, show (-Real.cos α - 1) ^ 2 + (-Real.sin α) ^ 2 =
              (Real.cos α ^ 2 + Real.sin α ^ 2) + 1 + 2 * Real.cos α by ring]
          have hc := Real.strictAntiOn_cos ⟨by linarith, by linarith [hSeamP.2.2]⟩
            ⟨by linarith [hSeamP.2.1], by linarith [hSeamP.2.2]⟩ (by linarith)
          nlinarith [hnorm, hc, hSeamP.1, sq_nonneg ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖]
        rw [s31cMerTubeChart4D_apply]
        exact ⟨⟨(⟨rotAngle2D α torusAntiE0, mem_sphere_zero_iff_norm.mpr hθn⟩,
          ⟨rotAngle2D ψ torusBaseE0, mem_sphere_zero_iff_norm.mpr hφn⟩),
          ⟨v₀, mem_closedBall_zero_iff.mpr hv0_norm.le⟩⟩, hgt, rfl⟩
      have hCone := sub25ChildAGlue_seam_modelTorus_cone_bound EP.hδu0 EP.hδu_le EP.hεu0 EP.hcAu0 EP.hMTu1
        EP.hWtr_open EP.hBox_u_Wtr EP.hTtr_cd EP.hTtr_seam EP.hBd_u EP.hLip_u EP.hAT_low_u
        (fun w hw => (EP.hTtr_jac w hw).1) (fun w hw => (EP.hTtr_jac w hw).2.2.1)
        (fun w hw => (EP.hTtr_jac w hw).2.2.2) (hq_norm.trans EP.hδnear_le_u) (hq_norm.trans EP.hδnear_le_cA)
        hv0_norm.le hMod0
      let C_cone := 20 * EP.M_Tu / EP.c_Au ^ 2
      have hup_lt : ‖u_p - a_s‖ < 1 / (16 * C_cone) := by
        have h1 : ‖u_b - a_s‖ < EP.d_box := by simpa [u_b, dist_eq_norm] using Metric.mem_ball.mp hzCone.1
        have htri := norm_add_le (u_b - a_s) (u_p - u_b); rw [add_sub_cancel, norm_sub_rev] at htri; linarith
      have hup_pos : 0 < ‖u_p - a_s‖ := lt_of_lt_of_le (mul_pos (half_pos EP.hcAu0) hδcut0)
        ((mul_le_mul_of_nonneg_left hq_ge (half_pos EP.hcAu0).le).trans hCone.1)
      have hq_sq : 5 * EP.M_Tu * ‖q - s31cSeamP0‖ ^ 2 < (1 / 16 : ℝ) * ‖u_p - a_s‖ := by
        have h1 : (EP.c_Au / 2) ^ 2 * ‖q - s31cSeamP0‖ ^ 2 ≤ ‖u_p - a_s‖ ^ 2 := by
          nlinarith [hCone.1, norm_nonneg (q - s31cSeamP0), EP.hcAu0]
        have h2 : ‖q - s31cSeamP0‖ ^ 2 ≤ (4 / EP.c_Au ^ 2) * ‖u_p - a_s‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos EP.hcAu0)]; linarith
        have h3 : 5 * EP.M_Tu * ‖q - s31cSeamP0‖ ^ 2 ≤ C_cone * ‖u_p - a_s‖ ^ 2 := by
          have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 5 * EP.M_Tu)
          convert this using 1; dsimp only [C_cone]; ring
        have hC0 : 0 < C_cone := by positivity
        have hCu : C_cone * ‖u_p - a_s‖ < 1 / 16 := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * C_cone)).mp hup_lt; linarith
        nlinarith [h3, hCu, hup_pos]
      have hCone_p : (3 / 32 : ℝ) * EP.c_Au * δ_cut < (1 / 4 : ℝ) * ‖u_p - a_s‖ - inner ℝ (u_p - a_s) z_s.1 := by
        have hlow := (mul_le_mul_of_nonneg_left hq_ge (half_pos EP.hcAu0).le).trans hCone.1
        nlinarith [hCone.2.2, hq_sq, hlow]
      have htri_u : ‖u_p - a_s‖ ≤ ‖u_b - a_s‖ + ‖u_b - u_p‖ := by
        have := norm_add_le (u_b - a_s) (u_p - u_b); rw [add_sub_cancel, norm_sub_rev] at this; exact this
      have hin_diff : inner ℝ (u_b - a_s) z_s.1 - inner ℝ (u_p - a_s) z_s.1 ≤ ‖u_b - u_p‖ := by
        rw [← inner_sub_left, sub_sub_sub_cancel_right]
        exact (real_inner_le_norm _ _).trans (by rw [norm_eq_one_of_boundaryS1 z_s, mul_one])
      have hη_le : η_cut ≤ (1 / 8 : ℝ) * e := by
        dsimp only [η_cut, c_η]; nlinarith [min_le_right (min (EP.c_out / (64 * EP.M_Tu)) (EP.c_Au / (16 * EP.M_Tu))) (1 / 8 : ℝ), he0]
      have hCone_b : (1 / 4 : ℝ) * ‖u_b - a_s‖ - inner ℝ (u_b - a_s) z_s.1 < η_cut := hzCone.2
      nlinarith [hCone_p, htri_u, hin_diff, hub_up, hη_le, hCone_b, he_gap, EP.hMTu1, he0]
  · -- Zone 2 (`α_seam - δ_cut < α ≤ α_seam - qdist + δ_tor`):
    push Not at hZ1
    let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
    have hq_norm_32 : ‖q - s31cSeamP0‖ ≤ (3 / 2 : ℝ) * δ_cut := by
      have hle := sub25_q_sub_seamP0_le α ψ
      have habs : |α - s31cMerTubeSeamAlpha| ≤ δ_cut := by rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    have hq_near : ‖q - s31cSeamP0‖ ≤ EP.δ_near := by linarith
    have hv_near : ‖v‖ ≤ 1 + EP.ε_near := by linarith [hef_le.trans (min_le_left _ _)]
    have hqv_near : euc2ProdToEuc4 (q, v) ∈ s31cSeamBox s31cSeamP0 EP.δ_near (1 + EP.ε_near) :=
      ⟨by rw [s31c_euc4Fst_euc2Prod]; exact hq_near, by rw [s31c_euc4Snd_euc2Prod]; exact hv_near⟩
    have hqv_Wtr : euc2ProdToEuc4 (q, v) ∈ EP.Wtr :=
      EP.hBox_u_Wtr ⟨by rw [s31c_euc4Fst_euc2Prod]; exact hq_near.trans EP.hδnear_le_u,
        by rw [s31c_euc4Snd_euc2Prod]; exact hv_near.trans (by linarith [EP.hεnear_le_u])⟩
    have hzV : z_t ∈ J.D.V.V_inj t := EP.hSeamBox_Vinj ⟨_, hqv_near, rfl⟩
    have hTcomp := EP.hTtr_compat _ hqv_Wtr
    have hT_tay := EP.Est.hTaylor q (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; linarith [EP.hδnear_le_est, EP.Est.hδ]))
      v (mem_closedBall_zero_iff.mpr (by linarith [hef_le.trans ((min_le_right _ _).trans (min_le_left _ _))]))
    have hρ_eq : max 0 (‖v‖ - 1) = ‖v‖ - 1 := max_eq_right (by linarith)
    have hρ_sq : (‖v‖ - 1) ^ 2 ≤ 2 * e := by nlinarith [hv_le_2e, hv_lo, he_half, he0]
    have hTu_bd : ‖euc4FstCLM (EP.Ttr (euc2ProdToEuc4 (q, v))) - a_s‖ ≤ EP.d_box := by
      have h1 := hT_tay.2.2.1; rw [hρ_eq] at h1
      have hMT_δ : 3 * EP.Est.M_T * δ_cut ≤ (3 / 8 : ℝ) * EP.d_box := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * EP.Est.M_T)).mp hδcut_dbox; linarith
      have hMT_e : 4 * EP.Est.M_T * e ≤ (1 / 4 : ℝ) * EP.d_box := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * EP.Est.M_T)).mp he_dbox; linarith
      nlinarith [h1, hq_norm_32, hρ_sq, hMT_δ, hMT_e, hMT0, EP.hdbox0]
    have hTv_lt : ‖euc4SndCLM (EP.Ttr (euc2ProdToEuc4 (q, v)))‖ < EP.R_out := by
      have h1 := hT_tay.2.2.2; rw [hρ_eq] at h1
      have hMT_δ : 3 * EP.Est.M_T * δ_cut ≤ (3 / 16 : ℝ) * (EP.R_out - 1) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * EP.Est.M_T)).mp hδcut_Rout; linarith
      have hMT_e : 4 * EP.Est.M_T * e ≤ (1 / 8 : ℝ) * (EP.R_out - 1) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * EP.Est.M_T)).mp he_Rout; linarith
      have h2e_R : 2 * e ≤ (1 / 16 : ℝ) * (EP.R_out - 1) := by nlinarith [hMT_e, EP.Est.hM, he0]
      have htri := norm_add_le (euc4SndCLM (EP.Ttr (euc2ProdToEuc4 (q, v))) - v) v
      rw [sub_add_cancel] at htri; nlinarith [htri, h1, hq_norm_32, hρ_sq, hMT_δ, hMT_e, h2e_R, hv_le_2e, hMT0, EP.hRout1]
    have hT_box : EP.Ttr (euc2ProdToEuc4 (q, v)) ∈ childBAnnProdBox a_s EP.d_box (1 + EP.d_box) :=
      ⟨euc4ToEuc2Prod (EP.Ttr (euc2ProdToEuc4 (q, v))),
        ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hTu_bd),
         mem_closedBall_zero_iff.mpr (by linarith [EP.hRout_box, EP.hdbox0])⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    have hy_in_box : y ∈ F_base '' childBAnnProdBox a_s EP.d_box (1 + EP.d_box) :=
      ⟨EP.Ttr (euc2ProdToEuc4 (q, v)), hT_box, hTcomp.2⟩
    have hy_sing_box : ({y} : Set M) ⊆ F_base '' childBAnnProdBox a_s EP.d_box (1 + EP.d_box) :=
      Set.singleton_subset_iff.mpr hy_in_box
    have hy_ret : y ∉ S1.B.swarmRetainedBase S1.ρ t.1 := by
      rintro ⟨_, ⟨hp, hret, rfl⟩, hEq⟩
      have hq_nat : handleToEuc4 hp ∈ EP.U_nat := by
        have h1 : handleToEuc4 hp ∈ cdx25B_nativeRetProduct (S1 := S1) t.1 1 :=
          ⟨(hp.1.1, hp.2.1), ⟨⟨mem_closedBall_zero_iff.mp hp.1.2, hret⟩, hp.2.2⟩, rfl⟩
        exact ((Set.image_mono (Set.prod_mono Subset.rfl
          (Metric.closedBall_subset_closedBall (by linarith [EP.Sph.hε_pos])))).trans EP.hU_ret) h1
      have hT_eq : EP.Ttr (euc2ProdToEuc4 (q, v)) = handleToEuc4 hp :=
        EP.hU_inj hTcomp.1 hq_nat (hTcomp.2.trans hEq.symm)
      have hInw := EP.hInward_ret q v hq_near (by linarith) hv_near (by change α < _; exact hα_lt_seam)
        (by change |ψ| ≤ (s31cMerTubeSeamAlpha - α) / 2; linarith)
      rcases hInw with hgt1 | hlt_δ
      · rw [hT_eq] at hgt1
        have hv1 : ‖euc4SndCLM (handleToEuc4 hp)‖ ≤ 1 := by
          change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
          rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp hp.2.2
        linarith
      · rw [hT_eq] at hlt_δ
        have hu_eq : euc4FstCLM (handleToEuc4 hp) = hp.1.1 := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hu_eq] at hlt_δ; linarith [hret]
    have hy_ownTor : y ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := by
      rintro ⟨w, hw, hEq⟩; exact hz_not_mod (J.D.V.hVinj_inj t (J.D.V.hMod_Vinj t hw) hzV hEq ▸ hw)
    have hy_car := Set.disjoint_singleton_left.mp (sub25ChildAGlue_seamBox_clear_carrier J x j EP hy_sing_box
      (Set.disjoint_singleton_left.mpr hy_ret) (Set.disjoint_singleton_left.mpr hy_ownTor))
    have hy_ex := Set.disjoint_singleton_left.mp (sub25ChildAGlue_seamBox_clear_exact J x j EP hy_sing_box)
    have hy_sph : y ∉ Set.range EP.Sph.D_sph.disc.framing :=
      Set.disjoint_left.mp (EP.hBox_fixed.mono_right subset_union_right) hy_in_box
    have hy_Aflip : y ∉ SB.A_base_flip.F '' cdx25B_annulus := by
      intro hA; rw [SB.hAflip_img] at hA
      obtain ⟨za, ⟨hzaU, hzaR⟩, hzaEq⟩ := EP.hAbase_cl_above hA
      have hEqz := EP.hU_inj hTcomp.1 hzaU (hTcomp.2.trans hzaEq.symm)
      rw [← hEqz] at hzaR; change EP.R_out ≤ ‖euc4SndCLM (EP.Ttr (euc2ProdToEuc4 (q, v)))‖ at hzaR; linarith
    refine ⟨hzV, EP.hBox_Room hy_in_box, hy_car, hy_ex, hy_sph, hy_Aflip, hy_not_exit hzV, ?_⟩
    -- Zone 2a / 2b clearance from `SB.E_seam '' openAnnulus`:
    intro hEop
    obtain ⟨z, ⟨hzBox, hzCone, hzCase⟩, hFz⟩ := SB.hE_open_sep hEop
    have hz_eq : z = EP.Ttr (euc2ProdToEuc4 (q, v)) := EP.hU_inj (EP.hBox_U hzBox) hTcomp.1 (hFz.trans hTcomp.2.symm)
    let δ_sep : ℝ := e / (16 * EP.M_Tu)
    by_cases hZ2a : α ≤ s31cMerTubeSeamAlpha - δ_sep
    · set s := s31cMerTubeSeamAlpha - α
      have hs_ge : δ_sep ≤ s := by dsimp only [s]; linarith
      have hs_lt : s < δ_cut := by dsimp only [s]; linarith
      have hψ_s4 : |ψ| ≤ s / 4 := by
        have : 2 * δ_tor ≤ δ_sep / 4 := by dsimp only [δ_sep]; linarith [hδ_sep]
        linarith
      have hq_54 : ‖q - s31cSeamP0‖ ≤ (5 / 4 : ℝ) * s := by
        have hle := sub25_q_sub_seamP0_le α ψ
        have habs : |α - s31cMerTubeSeamAlpha| = s := by rw [abs_of_nonpos (by linarith)]; dsimp only [s]; ring
        linarith
      have hInwU := (sub25ChildAGlue_seam_inward_T1_upper EP.hδu0 EP.hεu0 EP.hcout0 EP.hMTu1 EP.hWtr_open
        EP.hBox_u_Wtr EP.hTtr_cd EP.hTtr_seam EP.hBd_u EP.hLip_u (fun w hw => (EP.hTtr_jac w hw).1)
        (fun w hw => (EP.hTtr_jac w hw).2.2.1) EP.hOut_u (hq_near.trans EP.hδnear_le_u)
        (hv_near.trans (by linarith [EP.hεnear_le_u])) (by change α ≤ _; linarith)).1
      dsimp only at hInwU; rw [hρ_eq] at hInwU
      have hs0 : 0 < s := lt_of_lt_of_le (div_pos he0 (by positivity)) hs_ge
      have ht1 : EP.M_Tu * ‖q - s31cSeamP0‖ ^ 2 ≤ (1 / 8 : ℝ) * EP.c_out * s := by
        have hsq : ‖q - s31cSeamP0‖ ^ 2 ≤ 2 * s ^ 2 := by nlinarith [hq_54, norm_nonneg (q - s31cSeamP0), hs0]
        have hmc : 16 * EP.M_Tu * δ_cut ≤ EP.c_out := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * EP.M_Tu)).mp hδcut_out; linarith
        nlinarith [hsq, hmc, hs_lt, hs0, hMTu0]
      have ht2 : EP.M_Tu * (‖v‖ - 1) * ‖q - s31cSeamP0‖ ≤ (1 / 8 : ℝ) * EP.c_out * s := by
        have hmc : 256 * EP.M_Tu ^ 2 * e ≤ EP.c_out := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * EP.M_Tu ^ 2)).mp he_cout; linarith
        have hmc1 : 20 * EP.M_Tu * e ≤ EP.c_out := by nlinarith [hmc, EP.hMTu1, he0]
        nlinarith [hq_54, hv_le_2e, hv_lo, hmc1, hMTu0, hs0, norm_nonneg (q - s31cSeamP0)]
      have ht3 : EP.M_Tu * (‖v‖ - 1) ^ 2 ≤ (1 / 4 : ℝ) * EP.c_out * s := by
        have hmc : 256 * EP.M_Tu ^ 2 * e ≤ EP.c_out := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * EP.M_Tu ^ 2)).mp he_cout; linarith
        have h4 : 4 * EP.M_Tu * e ^ 2 ≤ (1 / 4 : ℝ) * EP.c_out * δ_sep := by
          dsimp only [δ_sep]; rw [mul_div_assoc', le_div_iff₀ (by positivity : (0 : ℝ) < 16 * EP.M_Tu)]
          nlinarith [hmc, he0]
        nlinarith [hv_le_2e, hv_lo, h4, hs_ge, hMTu0, EP.hcout0]
      have hUp : inner ℝ (euc4FstCLM (EP.Ttr (euc2ProdToEuc4 (q, v))) - a_s) z_s.1 ≤ -(1 / 2 : ℝ) * EP.c_out * δ_sep := by
        have hq0_eq : q 0 = α := rfl; rw [hq0_eq] at hInwU
        nlinarith [hInwU, ht1, ht2, ht3, hs_ge, EP.hcout0]
      have hη_bd : η_cut ≤ (1 / 4 : ℝ) * EP.c_out * δ_sep := by
        dsimp only [η_cut, c_η, δ_sep]
        have h1 : min (min (EP.c_out / (64 * EP.M_Tu)) (EP.c_Au / (16 * EP.M_Tu))) (1 / 8) ≤ EP.c_out / (64 * EP.M_Tu) :=
          (min_le_left _ _).trans (min_le_left _ _)
        have h2 : (1 / 4 : ℝ) * EP.c_out * (e / (16 * EP.M_Tu)) = (EP.c_out / (64 * EP.M_Tu)) * e := by ring
        nlinarith [h1, h2, he0]
      have hLo := sub25SeamConeSlice_inner_gt hzCone
      rw [hz_eq] at hLo; change -η_cut < inner ℝ (euc4FstCLM (EP.Ttr (euc2ProdToEuc4 (q, v))) - a_s) z_s.1 at hLo
      have hpos_rhs : 0 < EP.c_out * δ_sep := mul_pos EP.hcout0 (div_pos he0 (by positivity))
      linarith
    · -- Zone 2b (`α_seam - δ_sep < α`):
      push Not at hZ2a
      have hq_sep : EP.M_Tu * ‖q - s31cSeamP0‖ ≤ (5 / 64 : ℝ) * e := by
        have hle := sub25_q_sub_seamP0_le α ψ
        have habs : |α - s31cMerTubeSeamAlpha| ≤ δ_sep := by rw [abs_of_nonpos (by linarith)]; linarith
        have h1 : ‖q - s31cSeamP0‖ ≤ (5 / 64 : ℝ) * (e / EP.M_Tu) := by dsimp only [δ_sep] at habs; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hMTu0.le
        have hcancel : EP.M_Tu * ((5 / 64 : ℝ) * (e / EP.M_Tu)) = (5 / 64 : ℝ) * e := by field_simp [hMTu0.ne']
        linarith
      rcases hzCase with hBig | ⟨w, v_z, hw1, hvz_gt, hvz_le, hz_tr⟩
      · have hT2 := s31c_seamTrans_T2_approx EP.hδu0 EP.hεu0 hMTu0.le EP.hWtr_open EP.hBox_u_Wtr EP.hTtr_cd
          EP.hTtr_seam EP.hBd_u EP.hLip_u (fun u hu => (EP.hTtr_jac u hu).1)
          (hq_near.trans EP.hδnear_le_u) (hv_near.trans (by linarith [EP.hεnear_le_u]))
        dsimp only at hT2; rw [hρ_eq] at hT2
        have hme : 4 * EP.M_Tu * e ^ 2 ≤ (1 / 64 : ℝ) * e := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 256 * EP.M_Tu)).mp he_MTu; nlinarith [he0]
        have htri := norm_add_le (euc4SndCLM (EP.Ttr (euc2ProdToEuc4 (q, v))) - v) v
        rw [sub_add_cancel] at htri
        rw [hz_eq] at hBig; change r_end + 3 * e / 16 < ‖euc4SndCLM (EP.Ttr (euc2ProdToEuc4 (q, v)))‖ at hBig
        nlinarith [htri, hT2, hq_sep, hme, hv_le_2e, hv_lo, hv_hi, hMTu0, he0]
      · let q_z : Euc 2 := s31cSeamP0 + WithLp.toLp 2 ![-qdist, 0] +
          δ_tor • s31cSeamL (!(J.D.GN.glued p).sgnV1) w
        have hqz_Wtr : euc2ProdToEuc4 (q_z, v_z) ∈ EP.Wtr := by
          apply EP.hBox_u_Wtr; refine ⟨?_, ?_⟩
          · rw [s31c_euc4Fst_euc2Prod]
            have hdec : q_z - s31cSeamP0 = WithLp.toLp 2 ![-qdist, 0] + δ_tor • s31cSeamL (!(J.D.GN.glued p).sgnV1) w := by
              dsimp only [q_z]; abel
            rw [hdec]
            have h1 : ‖WithLp.toLp 2 ![-qdist, (0 : ℝ)]‖ = qdist := by
              rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, abs_of_pos (by linarith : 0 < qdist)]
            have h2 : ‖δ_tor • s31cSeamL (!(J.D.GN.glued p).sgnV1) w‖ ≤ δ_tor := by
              rw [norm_smul, Real.norm_of_nonneg hδtor0.le, s31cSeamL_norm]; exact mul_le_of_le_one_right hδtor0.le hw1
            have htri := norm_add_le (WithLp.toLp 2 ![-qdist, (0 : ℝ)]) (δ_tor • s31cSeamL (!(J.D.GN.glued p).sgnV1) w)
            linarith [htri, h1, h2, hqdist_le, hδ_cut, hδcut_near, EP.hδnear_le_u]
          · rw [s31c_euc4Snd_euc2Prod]; linarith [hvz_le, hr_hi, he_foot, hef_le.trans (min_le_left _ _), EP.hεnear_le_u]
        have hEq4 : euc2ProdToEuc4 (q, v) = euc2ProdToEuc4 (q_z, v_z) :=
          EP.hTtr_inj hqv_Wtr hqz_Wtr (hz_eq.symm.trans hz_tr)
        have hv_eq : v = v_z := by
          have := congrArg euc4SndCLM hEq4; simpa [s31c_euc4Snd_euc2Prod] using this
        rw [hv_eq] at hv_hi; linarith

end NearSeamClearance

#print axioms Poincare4DModern.Core.sub25ChildAGlue_nearSeam_torusPt_clear

end Poincare4DModern.Core
