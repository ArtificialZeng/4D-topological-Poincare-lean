import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07B2A1_TorusLeg123_4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 07B2A2: Riser & Horizontal Legs `T4 → T5 → T6 → T7`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07B2A2_TorusLeg4567_4D`)

Extends `Sub25ChildAGlueLeg123Data` (`L₁₃`) across the reserved torus corridors `cdx25B2_farReserve`
and `cdx25B2_horizReserve` (`T4` vertical riser at `α = 3/8`, `T5` quarter-turn into horizontal,
`T6` horizontal `-α` slide with `ψ : 0 → φ_p` and smooth circle isotopy `lam : 0 → 1`, `T7`
quarter-turn up to `(τ_p, φ_p, 1 + μ/4)`), producing `T_lo : Cdx25B2RegularAnnulus M` whose
open annulus stays strictly in `r < 1 + μ / 4`.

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

section Leg4567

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

/-- Uniform clearance for any point in `farReserve` or `horizReserve` with `1 < ‖v‖ ≤ 1 + μ/4`. -/
private lemma sub25_corridorPt_clear
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j)
    (L : Sub25ChildAGlueLeg123Data J x j EP)
    {α ψ : ℝ} {v : Euc 2}
    (hψ : |ψ| ≤ 1 / 8) (hv1 : 1 < ‖v‖) (hv_hi : ‖v‖ ≤ 1 + J.D.W.old.ε_min_tor (sub25EP_t J x j) / 4)
    (hReg : (1 / 4 ≤ α ∧ α ≤ 2) ∨
      (sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1 / 2 ≤ α ∧
        α ≤ 1 / 2 ∧ 1 + J.D.W.old.ε_min_tor (sub25EP_t J x j) / 8 ≤ ‖v‖)) :
    let t := sub25EP_t J x j
    let z_t := s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))
    let y := (S1.t t.1).torusMap t.2.1 z_t
    z_t ∈ J.D.V.V_inj t ∧ y ∈ J.Room t ∧
    y ∉ cdxUltra25_directChildCarrierObs J.D.B x ∧
    y ∉ (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
    y ∉ Set.range EP.Sph.D_sph.disc.framing ∧
    y ∉ L.SB.A_base_flip.F '' cdx25B_annulus ∧
    y ∉ EP.E_exit.F '' cdx25B_annulus ∧
    y ∉ L.SB.E_seam.F '' cdx25B_annulus := by
  intro t z_t y
  let p := sub25EP_p J x j; let μ := J.D.W.old.ε_min_tor t
  have hμ0 : 0 < μ := J.D.W.old.hεmin_pos t
  have hμ_le := J.D.W.old.hεmin_le p
  have hv_lt2 : ‖v‖ < 2 := by linarith [(J.D.W.old.hp_params p).hεs_le, (J.D.W.old.hp_params p).hεt0_pos]
  have hα_pos : 0 < α := by
    rcases hReg with ⟨h1, _⟩ | ⟨h1, _, _⟩
    · linarith
    · linarith [(sub25ChildAGlue_tauMin_bounds Sel _).1]
  have hα_pi : α < Real.pi := by
    rcases hReg with ⟨_, h2⟩ | ⟨_, h2, _⟩ <;> linarith [Real.pi_gt_three]
  have hCor : z_t ∈ J.D.V.V_inj t ∧ y ∈ J.Room t ∧ y ∈ sub25EP_torCor J x j ∧
      y ∉ (⋃ z, (J.D.B.branch z).bodyEnv) ∧ y ∉ cdxUltra25_fixedShellObs sep t.1 t.2.1 := by
    rcases hReg with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have hzB : z_t ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) :=
        cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2, hψ, hv1.le, hv_hi, by simp [z_t, s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩
      have hyF : y ∈ cdx25B2_farReserve S1 t μ := ⟨z_t, hzB, rfl⟩
      exact ⟨J.hFar_Vinj p hzB, J.hFar_sub_Room p hyF, Or.inr hyF,
        Set.disjoint_left.mp (J.hFar_body p) hyF, Set.disjoint_left.mp (J.hFar_fix p) hyF⟩
    · have hzB : z_t ∈ cdx25B2_torusBox4D (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2) (1 / 2) (1 / 8)
          (1 + μ / 8) (1 + μ / 4) :=
        cdx25B2_torusBox4D_mem_iff.mpr ⟨α, ψ, v, h1, h2, hψ, h3, hv_hi, by simp [z_t, s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]⟩
      have hyH : y ∈ cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) μ := ⟨z_t, hzB, rfl⟩
      exact ⟨J.hHoriz_Vinj p hzB, J.hHoriz_sub_Room p hyH, Or.inl (Or.inr hyH),
        Set.disjoint_left.mp (J.hHoriz_body p) hyH, Set.disjoint_left.mp (J.hHoriz_fix p) hyH⟩
  have hz_not_mod : z_t ∉ modelPuncturedTorus4D := by
    rintro ⟨⟨⟨θ₀, φ₀⟩, w₀⟩, _, hEq⟩
    have hI1 := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₀) (norm_eq_one_of_boundaryS1 φ₀)
      (mem_closedBall_zero_iff.mp w₀.2)
    have hI2 := cdx25B2_merChart_eval_inv hα_pos hα_pi (by linarith) hv_lt2
    have hv_eq : w₀.1 = v := by rw [← hI1.2.2.1, ← hI2.2.2.2.2.2.1]; exact congrArg torusThickInvV hEq
    have := mem_closedBall_zero_iff.mp w₀.2; rw [hv_eq] at this; linarith
  have hy_ownTor : y ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := by
    rintro ⟨w, hw, hEq⟩; exact hz_not_mod (J.D.V.hVinj_inj t (J.D.V.hMod_Vinj t hw) hCor.1 hEq ▸ hw)
  have hCE := sub25ChildAGlue_torusSet_clear_carrier_and_exact J x j (S := {y})
    (Set.disjoint_singleton_left.mpr hCor.2.2.2.1) (Set.disjoint_singleton_left.mpr hCor.2.2.2.2)
    (Set.disjoint_singleton_left.mpr hy_ownTor)
  have hy_exit : y ∉ EP.E_exit.F '' cdx25B_annulus := by
    intro hmem; obtain ⟨w, hw, hEq⟩ := EP.hEexit_sub_model hmem
    have hI := cdx25B2_merChart_eval_inv hα_pos hα_pi (by linarith) hv_lt2
    have hTw_id := cdxUltra25_radialTaperTwist_eq_id (Real.pi / 2 + 1 / 8)
      (by linarith) (by linarith) (show ‖torusThickInvV z_t‖ ≤ 1 + μ / 4 by rw [hI.2.2.2.2.2.1]; exact hv_hi)
    have hw_V : cdxUltra25_widePinchedA (J.D.W.old.τ_star p) (J.D.W.old.φ_star p) (J.D.W.old.s_star p)
        (J.D.W.old.ε_s p) (J.D.W.old.ε_t0 p) (J.D.W.old.ε_t1 p) (J.D.GN.glued p).sgnV1
        (cdxUltra25_meridianExitAnnulusModel EP.d_ex w) ∈ J.D.V.V_inj t :=
      (J.D.W.regular p (J.D.GN.glued p).sgnV1).2.2.2.1
        (cdxUltra25_meridianExitAnnulusModel_mem_fullThick EP.hdex0 EP.hdex_le hw)
    have hz_eq := J.D.V.hVinj_inj t hw_V hCor.1 hEq
    have hlt_exit : ‖torusThickInvV z_t‖ < 1 + J.D.W.old.ε_s p - (1 + EP.d_ex) * J.D.W.old.ε_t0 p := by
      rw [hI.2.2.2.2.2.1]; linarith [EP.hdex_mu]
    exact sub25ChildAGlue_exitModel_rad_sep (J.D.W.old.hp_params p) (J.D.GN.glued p).sgnV1
      hμ0 hμ_le EP.hdex0 EP.hdex_le hlt_exit ⟨w, hw, hz_eq.trans hTw_id.symm⟩
  exact ⟨hCor.1, hCor.2.1, Set.disjoint_singleton_left.mp hCE.1, Set.disjoint_singleton_left.mp hCE.2,
    Set.disjoint_right.mp EP.hSph_torCor hCor.2.2.1,
    fun h => Set.disjoint_right.mp EP.hAbase_torCor hCor.2.2.1 (L.SB.hAflip_img ▸ h),
    hy_exit, Set.disjoint_right.mp L.SB.hE_torCor hCor.2.2.1⟩

/-- Complete lower torus tube `T_lo` (`T1 → ... → T7`), ending cleanly at `(τ_p, φ_p, 1 + μ/4)`
with circle isotopy `lam = 1` and open-annulus radius strictly `< 1 + μ/4`. -/
structure Sub25ChildAGlueLowerTubeData
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j) where
  L123 : Sub25ChildAGlueLeg123Data J x j EP
  T_lo : Cdx25B2RegularAnnulus M
  hTlo_in : ∀ q : attachingRegion,
    L123.SB.E_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = T_lo.F (handleToEuc4 q.1)
  hTlo_out : ∀ q : attachingRegion,
    let p := sub25EP_p J x j; let t := sub25EP_t J x j
    let σ_a : ℝ := if !(J.D.GN.glued p).sgnV1 then -1 else 1
    T_lo.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4
        (WithLp.toLp 2 ![J.D.W.old.τ_star p + σ_a * L123.δ_tor * q.1.2.1 1,
          J.D.W.old.φ_star p + L123.δ_tor * q.1.2.1 0],
         (1 + J.D.W.old.ε_min_tor t / 4) • s31cCircleIso false (J.D.W.old.s_star p) 1 q.1.1.1)))
  hTlo_room : T_lo.F '' cdx25B_annulus ⊆ J.Room (sub25EP_t J x j)
  hTlo_car : Disjoint (T_lo.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs J.D.B x)
  hTlo_exact : Disjoint (T_lo.F '' cdx25B_annulus)
    (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hTlo_sph : Disjoint (T_lo.F '' cdx25B_annulus) (Set.range EP.Sph.D_sph.disc.framing)
  hTlo_Aflip : Disjoint (T_lo.F '' cdx25B_annulus) (L123.SB.A_base_flip.F '' cdx25B_annulus)
  hTlo_exit : Disjoint (T_lo.F '' cdx25B_annulus) (EP.E_exit.F '' cdx25B_annulus)
  hTlo_Eseam_op : Disjoint (L123.SB.E_seam.F '' cdx25B_openAnnulus) (T_lo.F '' cdx25B_annulus)
  hTlo_open_below : T_lo.F '' cdx25B_openAnnulus ⊆
    (S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1 ''
      (J.D.V.V_inj (sub25EP_t J x j) ∩ {z | ‖torusThickInvV z‖ < 1 + J.D.W.old.ε_min_tor (sub25EP_t J x j) / 4})

/-- Joins `L₁₃` with `T4 → T5 → T6 → T7` to build `Sub25ChildAGlueLowerTubeData`. -/
theorem sub25ChildAGlue_exists_lower_torus_tube
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j)
    (L : Sub25ChildAGlueLeg123Data J x j EP) :
    Nonempty (Sub25ChildAGlueLowerTubeData J x j EP) := by
  let p := sub25EP_p J x j; let t := sub25EP_t J x j
  let τ_p := J.D.W.old.τ_star p; let φ_p := J.D.W.old.φ_star p; let s_p := J.D.W.old.s_star p
  let μ := J.D.W.old.ε_min_tor t
  let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1
  let σ_a : ℝ := if !(J.D.GN.glued p).sgnV1 then -1 else 1
  have hσa : σ_a = 1 ∨ σ_a = -1 := by dsimp only [σ_a]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hnegσa : -σ_a = 1 ∨ -σ_a = -1 := by rcases hσa with h | h <;> rw [h] <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hμ0 : 0 < μ := J.D.W.old.hεmin_pos t
  have hμ_le := J.D.W.old.hεmin_le p
  have hμ_small : μ ≤ 1 / 16 := by linarith [(J.D.W.old.hp_params p).hεs_le, (J.D.W.old.hp_params p).hεt0_pos]
  have hτm_b := sub25ChildAGlue_tauMin_bounds Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1
  have hτ_lo : 3 * τ_m / 4 < τ_p := J.hSlab.hτ_lower p
  have hτ_hi : |τ_p| ≤ 1 / 32 := J.hSlab.hτ_tight p
  have hφ_hi : |φ_p| ≤ 1 / 16 := J.hSlab.hφ_tight p
  let R_3 : ℝ := min (τ_m / 256) (μ / 32)
  let r_hi : ℝ := 1 + μ / 4 - R_3
  have hR30 : 0 < R_3 := lt_min (by linarith [hτm_b.1]) (by positivity)
  have hR3_τm : R_3 ≤ τ_m / 256 := min_le_left _ _
  have hR3_μ : R_3 ≤ μ / 32 := min_le_right _ _
  have hδ_R3 : L.δ_tor ≤ R_3 / 4 := L.hδtor_R3
  have hrend_lt : L.r_end + L.e / 8 < r_hi - R_3 := by
    rw [L.hrend_eq]; dsimp only [r_hi]; linarith [L.he_mu, hR3_μ, L.he0]
  have hσ_abs (w : ℝ) (hw : |w| ≤ 1) : |σ_a * L.δ_tor * w| ≤ L.δ_tor := by
    rw [abs_mul, abs_mul, abs_of_pos L.hδtor0]
    have h1 : |σ_a| = 1 := by rcases hσa with h | h <;> rw [h] <;> norm_num
    rw [h1, one_mul]; exact mul_le_of_le_one_right L.hδtor0.le hw
  have hCor := fun {α ψ : ℝ} {v : Euc 2} => sub25_corridorPt_clear J x j EP L (α := α) (ψ := ψ) (v := v)
  -- 1. Build `T4` (vertical riser at `α = 3/8`, `r : r_end → r_hi - R_3`, `lam = 0`):
  obtain ⟨U₄, Φ₄, hU4_op, hU4_sub, hΦ4_cd, hΦ4_bij, hΦ4_inj, hΦ4_in, hΦ4_out, hΦ4_ev⟩ :=
    sub25ChildAGlue_torusVertMorph4D s_p 0 (3 / 8) 0 L.r_end (r_hi - R_3) σ_a L.δ_tor L.δ_tor 0 0 L.δ_tor
      le_rfl zero_le_one (by linarith [L.he0]) hσa L.hδtor0 L.hδtor0
      ⟨L.hδtor0.le, le_rfl, le_rfl, by norm_num, by linarith [L.hδtor0]⟩ (fun s w₁ w₂ hs1 hs2 hw => by
        have hw1 : |w₁| ≤ 1 := by nlinarith [sq_abs w₁, sq_nonneg w₂]
        have hw2 : |w₂| ≤ 1 := by nlinarith [sq_abs w₂, sq_nonneg w₁]
        have hαeq : (1 - 2 * (s - 1)) * L.δ_tor * w₂ + 2 * (s - 1) * (L.δ_tor * w₂ + 0 * Real.sin (0 * w₂)) = L.δ_tor * w₂ := by ring
        have hψeq : ((1 - 2 * (s - 1)) * L.δ_tor + 2 * (s - 1) * L.δ_tor) * w₁ = L.δ_tor * w₁ := by ring
        have ha : |σ_a * (L.δ_tor * w₂)| ≤ L.δ_tor := by rw [← mul_assoc]; exact hσ_abs w₂ hw2
        have hp : |L.δ_tor * w₁| ≤ L.δ_tor := by rw [abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw1
        dsimp only; rw [hαeq, hψeq, zero_add]
        refine ⟨by linarith [(abs_le.mp ha).1, L.hδtor_τm, hτm_b.2], by linarith [(abs_le.mp ha).2, L.hδtor_τm, hτm_b.2, Real.pi_gt_three],
          by linarith [L.hδtor_τm, hτm_b.2], by rw [L.hrend_eq]; nlinarith [L.he0], by dsimp only [r_hi]; nlinarith [L.he0, hμ_small]⟩)
  have hΦ4_coords (z : Euc4) (hz : z ∈ cdx25B_annulus) : ∃ (α ψ : ℝ) (v : Euc 2),
      3 / 8 - L.δ_tor ≤ α ∧ α ≤ 3 / 8 + L.δ_tor ∧ |ψ| ≤ L.δ_tor ∧ L.r_end ≤ ‖v‖ ∧ ‖v‖ ≤ r_hi - R_3 ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → ‖v‖ < r_hi - R_3) ∧
      Φ₄ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    let s := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1); let w := (euc4ToEuc2Prod z).2
    have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hz.2.2
    have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
    have ha := abs_le.mp (hσ_abs (w 1) hw1)
    have hαeq : (1 - s) * L.δ_tor * w 1 + s * (L.δ_tor * w 1 + 0 * Real.sin (0 * w 1)) = L.δ_tor * w 1 := by ring
    have hψeq : ((1 - s) * L.δ_tor + s * L.δ_tor) * w 0 = L.δ_tor * w 0 := by ring
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hu_n : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hr_n : ‖(L.r_end + s * (r_hi - R_3 - L.r_end)) • s31cCircleIso false s_p 0 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)‖ =
        L.r_end + s * (r_hi - R_3 - L.r_end) := by
      rw [norm_smul, s31cCircleIso_norm, hu_n, mul_one, Real.norm_of_nonneg (by rw [L.hrend_eq]; dsimp only [s]; nlinarith [hz.1, L.he0])]
    refine ⟨3 / 8 + σ_a * L.δ_tor * w 1, L.δ_tor * w 0,
      (L.r_end + s * (r_hi - R_3 - L.r_end)) • s31cCircleIso false s_p 0 (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1),
      by linarith [ha.1], by linarith [ha.2], by rw [abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw0,
      by rw [hr_n]; dsimp only [s]; nlinarith [hz.1, L.he0],
      by rw [hr_n]; dsimp only [s]; nlinarith [hz.2.1, L.he0],
      fun hlt => by rw [hr_n]; dsimp only [s]; nlinarith [L.he0],
      by have h := hΦ4_ev z hz; dsimp only at h; rw [hαeq, hψeq, zero_add] at h; simpa [mul_assoc] using h⟩
  obtain ⟨T4, hT4_F⟩ := sub25ChildAGlue_lift_torus_annulus J t hU4_op hU4_sub hΦ4_cd hΦ4_bij hΦ4_inj
    (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ4_coords z hz
        rw [hEq]; exact (hCor (by linarith [L.hδtor_τm, hτm_b.2]) (by rw [L.hrend_eq] at h4; linarith [L.he0])
          (by dsimp only [r_hi] at h5; linarith) (Or.inl ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1)
  -- 2. Build `T5` (`θ : 0 → π/2`, center `(3/8 - R_3, r_hi - R_3)`, `R_3`, `σ_r = σ_a`, `lam = 0`):
  obtain ⟨U₅, Φ₅, hU5_op, hU5_sub, hΦ5_cd, hΦ5_bij, hΦ5_inj, hΦ5_in, hΦ5_out, hΦ5_ev⟩ :=
    sub25ChildAGlue_torusQuarterArc4D s_p 0 (3 / 8 - R_3) 0 (r_hi - R_3) R_3 0 (Real.pi / 2) σ_a L.δ_tor
      le_rfl zero_le_one hR30 L.hδtor0 (by linarith) (half_pos Real.pi_pos).ne'
      (by rw [abs_of_pos (half_pos Real.pi_pos)]) hσa (fun s w₁ w₂ hs1 hs2 hw => by
        have hw1 : |w₁| ≤ 1 := by nlinarith [sq_abs w₁, sq_nonneg w₂]
        have hw2 : |w₂| ≤ 1 := by nlinarith [sq_abs w₂, sq_nonneg w₁]
        have hr_lo : R_3 - L.δ_tor ≤ R_3 + σ_a * L.δ_tor * w₂ := by have := abs_le.mp (hσ_abs w₂ hw2); linarith
        have hr_hi : R_3 + σ_a * L.δ_tor * w₂ ≤ R_3 + L.δ_tor := by have := abs_le.mp (hσ_abs w₂ hw2); linarith
        have hcos0 : 0 ≤ Real.cos (0 + 2 * (Real.pi / 2) * (s - 1)) := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
        have hsin0 : 0 ≤ Real.sin (0 + 2 * (Real.pi / 2) * (s - 1)) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hψ : |0 + L.δ_tor * w₁| ≤ L.δ_tor := by rw [zero_add, abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw1
        refine ⟨by linarith [hR3_τm, hτm_b.2, mul_nonneg (by linarith : 0 ≤ R_3 + σ_a * L.δ_tor * w₂) hcos0],
          by nlinarith [Real.cos_le_one (0 + 2 * (Real.pi / 2) * (s - 1)), hR3_τm, hτm_b.2, Real.pi_gt_three],
          by linarith [L.hδtor_τm, hτm_b.2], by dsimp only [r_hi]; nlinarith [hR3_μ],
          by dsimp only [r_hi]; nlinarith [Real.sin_le_one (0 + 2 * (Real.pi / 2) * (s - 1)), hμ_small]⟩)
  have hΦ5_coords (z : Euc4) (hz : z ∈ cdx25B_annulus) : ∃ (α ψ : ℝ) (v : Euc 2),
      3 / 8 - R_3 ≤ α ∧ α ≤ 3 / 8 + L.δ_tor ∧ |ψ| ≤ L.δ_tor ∧ r_hi - R_3 ≤ ‖v‖ ∧ ‖v‖ ≤ r_hi + L.δ_tor ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → 3 / 8 - R_3 < α) ∧
      Φ₅ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    let s := ‖(euc4ToEuc2Prod z).1‖; let w := (euc4ToEuc2Prod z).2
    let rad := R_3 + σ_a * L.δ_tor * w 1; let θ := 0 + 2 * (Real.pi / 2) * (s - 1)
    have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hz.2.2
    have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
    have hrad_lo : R_3 - L.δ_tor ≤ rad := by dsimp only [rad]; have := abs_le.mp (hσ_abs (w 1) hw1); linarith
    have hrad_hi : rad ≤ R_3 + L.δ_tor := by dsimp only [rad]; have := abs_le.mp (hσ_abs (w 1) hw1); linarith
    have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by dsimp only [θ]; linarith [hz.1, Real.pi_pos], by dsimp only [θ]; linarith [hz.2.1]⟩
    have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp only [θ]; linarith [hz.1]) (by dsimp only [θ]; linarith [hz.2.1])
    have hu_pos : 0 < s := by dsimp only [s]; linarith [hz.1]
    have hu_n : ‖s⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv_n : ‖(r_hi - R_3 + rad * Real.sin θ) • s31cCircleIso false s_p 0 (s⁻¹ • (euc4ToEuc2Prod z).1)‖ =
        r_hi - R_3 + rad * Real.sin θ := by
      rw [norm_smul, s31cCircleIso_norm, hu_n, mul_one, Real.norm_of_nonneg (by dsimp only [r_hi]; nlinarith [hR3_μ])]
    refine ⟨3 / 8 - R_3 + rad * Real.cos θ, 0 + L.δ_tor * w 0,
      (r_hi - R_3 + rad * Real.sin θ) • s31cCircleIso false s_p 0 (s⁻¹ • (euc4ToEuc2Prod z).1),
      by nlinarith, by nlinarith [Real.cos_le_one θ],
      by rw [zero_add, abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw0,
      by rw [hv_n]; nlinarith, by rw [hv_n]; nlinarith [Real.sin_le_one θ],
      fun hlt => by
        have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by dsimp only [θ, s]; linarith [hz.1, Real.pi_pos], by dsimp only [θ, s]; linarith⟩
        nlinarith,
      hΦ5_ev z hz⟩
  obtain ⟨T5, hT5_F⟩ := sub25ChildAGlue_lift_torus_annulus J t hU5_op hU5_sub hΦ5_cd hΦ5_bij hΦ5_inj
    (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ5_coords z hz
        rw [hEq]; exact (hCor (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h4; linarith [hR3_μ])
          (by dsimp only [r_hi] at h5; linarith) (Or.inl ⟨by linarith [hR3_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1)
  -- 3. Build `T6` (horizontal slide `α : 3/8 - R_3 → τ_p + R_3`, `ψ : 0 → φ_p`, `r = r_hi`, `lam : 0 → 1`):
  let lam6 : ℝ → ℝ := fun u => Real.smoothTransition (4 * (u - 9 / 8))
  have hlam6_cd : ContDiff ℝ ∞ lam6 := Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hlam6_bd (u : ℝ) : 0 ≤ lam6 u ∧ lam6 u ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hlam6_1 : lam6 1 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hlam6_32 : lam6 (3 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  obtain ⟨U₆, Φ₆, hU6_op, hU6_sub, hΦ6_cd, hΦ6_bij, hΦ6_inj, hΦ6_in, hΦ6_out, hΦ6_ev⟩ :=
    sub25ChildAGlue_torusHorizSlide4D s_p (3 / 8 - R_3) (τ_p + R_3) 0 φ_p r_hi σ_a L.δ_tor
      (by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2]) L.hδtor0 hσa hlam6_cd hlam6_bd
      (fun s w₁ w₂ hs1 hs2 hw => by
        have hw1 : |w₁| ≤ 1 := by nlinarith [sq_abs w₁, sq_nonneg w₂]
        have hw2 : |w₂| ≤ 1 := by nlinarith [sq_abs w₂, sq_nonneg w₁]
        have hr := abs_le.mp (hσ_abs w₂ hw2)
        have hψ1 : |0 + 2 * (φ_p - 0) * (s - 1)| ≤ 1 / 16 := by
          rw [zero_add, sub_zero, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_nonneg (by linarith : 0 ≤ s - 1)]; nlinarith [hφ_hi]
        have hψ2 : |L.δ_tor * w₁| ≤ L.δ_tor := by rw [abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw1
        have hψ := (abs_add_le _ _).trans (add_le_add hψ1 hψ2)
        refine ⟨by nlinarith [(abs_le.mp hτ_hi).1, (abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2],
          by nlinarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2, Real.pi_gt_three],
          by linarith [L.hδtor_τm, hτm_b.2], by dsimp only [r_hi]; linarith [hR3_μ], by dsimp only [r_hi]; linarith [hμ_small]⟩)
  have hΦ6_coords (z : Euc4) (hz : z ∈ cdx25B_annulus) : ∃ (α ψ : ℝ) (v : Euc 2),
      τ_p + R_3 ≤ α ∧ α ≤ 3 / 8 - R_3 ∧ |ψ| ≤ 1 / 8 ∧ r_hi - L.δ_tor ≤ ‖v‖ ∧ ‖v‖ ≤ r_hi + L.δ_tor ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → τ_p + R_3 < α) ∧
      Φ₆ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    let s := ‖(euc4ToEuc2Prod z).1‖; let w := (euc4ToEuc2Prod z).2
    have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hz.2.2
    have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
    have hr := abs_le.mp (hσ_abs (w 1) hw1)
    have hψ1 : |0 + 2 * (φ_p - 0) * (s - 1)| ≤ 1 / 16 := by
      rw [zero_add, sub_zero, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (by dsimp only [s]; linarith [hz.1])]; dsimp only [s]; nlinarith [hφ_hi, hz.2.1]
    have hψ2 : |L.δ_tor * w 0| ≤ L.δ_tor := by rw [abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw0
    have hu_pos : 0 < s := by dsimp only [s]; linarith [hz.1]
    have hu_n : ‖s⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv_n : ‖(r_hi + σ_a * L.δ_tor * w 1) • s31cCircleIso false s_p (lam6 s) (s⁻¹ • (euc4ToEuc2Prod z).1)‖ =
        r_hi + σ_a * L.δ_tor * w 1 := by
      rw [norm_smul, s31cCircleIso_norm, hu_n, mul_one, Real.norm_of_nonneg (by dsimp only [r_hi]; linarith [hR3_μ])]
    refine ⟨3 / 8 - R_3 + 2 * (τ_p + R_3 - (3 / 8 - R_3)) * (s - 1),
      0 + 2 * (φ_p - 0) * (s - 1) + L.δ_tor * w 0,
      (r_hi + σ_a * L.δ_tor * w 1) • s31cCircleIso false s_p (lam6 s) (s⁻¹ • (euc4ToEuc2Prod z).1),
      by nlinarith [hz.2.1, (abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2],
      by nlinarith [hz.1, (abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2],
      by have := (abs_add_le _ _).trans (add_le_add hψ1 hψ2); linarith [L.hδtor_τm, hτm_b.2],
      by rw [hv_n]; linarith, by rw [hv_n]; linarith,
      fun hlt => by dsimp only [s] at *; nlinarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2],
      hΦ6_ev z hz⟩
  obtain ⟨T6, hT6_F⟩ := sub25ChildAGlue_lift_torus_annulus J t hU6_op hU6_sub hΦ6_cd hΦ6_bij hΦ6_inj
    (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ6_coords z hz
        rw [hEq]; exact (hCor h3 (by dsimp only [r_hi] at h4; linarith [hR3_μ])
          (by dsimp only [r_hi] at h5; linarith) (Or.inr ⟨by linarith, by linarith, by dsimp only [r_hi] at h4; linarith [hR3_μ]⟩)).1)
  -- 4. Build `T7` (`θ : -π/2 → -π`, center `(τ_p + R_3, 1 + μ/4)`, `R_3`, `σ_r = -σ_a`, `lam = 1`):
  obtain ⟨U₇, Φ₇, hU7_op, hU7_sub, hΦ7_cd, hΦ7_bij, hΦ7_inj, hΦ7_in, hΦ7_out, hΦ7_ev⟩ :=
    sub25ChildAGlue_torusQuarterArc4D s_p 1 (τ_p + R_3) φ_p (1 + μ / 4) R_3 (-(Real.pi / 2)) (-(Real.pi / 2)) (-σ_a) L.δ_tor
      zero_le_one le_rfl hR30 L.hδtor0 (by linarith) (by linarith [Real.pi_pos])
      (by rw [abs_neg, abs_of_pos (half_pos Real.pi_pos)]) hnegσa (fun s w₁ w₂ hs1 hs2 hw => by
        have hw1 : |w₁| ≤ 1 := by nlinarith [sq_abs w₁, sq_nonneg w₂]
        have hw2 : |w₂| ≤ 1 := by nlinarith [sq_abs w₂, sq_nonneg w₁]
        have hr_lo : R_3 - L.δ_tor ≤ R_3 + (-σ_a) * L.δ_tor * w₂ := by have := abs_le.mp (hσ_abs w₂ hw2); linarith
        have hr_hi : R_3 + (-σ_a) * L.δ_tor * w₂ ≤ R_3 + L.δ_tor := by have := abs_le.mp (hσ_abs w₂ hw2); linarith
        have hcos0 : Real.cos (-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)) ≤ 0 := by
          have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)))
            (by linarith) (by linarith); rwa [Real.cos_neg] at this
        have hsin0 : Real.sin (-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)))
            (by linarith [Real.pi_pos]) (by linarith); rw [Real.sin_neg] at this; linarith
        have hψ : |φ_p + L.δ_tor * w₁| ≤ 1 / 8 := by
          have h2 : |L.δ_tor * w₁| ≤ L.δ_tor := by rw [abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw1
          linarith [abs_add_le φ_p (L.δ_tor * w₁), hφ_hi, L.hδtor_τm, hτm_b.2]
        refine ⟨by nlinarith [Real.neg_one_le_cos (-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)), hτ_lo, hR3_τm, hτm_b.1],
          by nlinarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2, Real.pi_gt_three],
          by linarith, by nlinarith [Real.neg_one_le_sin (-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)), hR3_μ],
          by nlinarith [hμ_small]⟩)
  have hΦ7_coords (z : Euc4) (hz : z ∈ cdx25B_annulus) : ∃ (α ψ : ℝ) (v : Euc 2),
      τ_p - L.δ_tor ≤ α ∧ α ≤ τ_p + R_3 ∧ |ψ| ≤ 1 / 8 ∧ 1 + μ / 8 ≤ ‖v‖ ∧ ‖v‖ ≤ 1 + μ / 4 ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → ‖v‖ < 1 + μ / 4) ∧
      Φ₇ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    let s := ‖(euc4ToEuc2Prod z).1‖; let w := (euc4ToEuc2Prod z).2
    let rad := R_3 + (-σ_a) * L.δ_tor * w 1; let θ := -(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)
    have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hz.2.2
    have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
    have hrad_lo : R_3 - L.δ_tor ≤ rad := by dsimp only [rad]; have := abs_le.mp (hσ_abs (w 1) hw1); linarith
    have hrad_hi : rad ≤ R_3 + L.δ_tor := by dsimp only [rad]; have := abs_le.mp (hσ_abs (w 1) hw1); linarith
    have hcos0 : Real.cos θ ≤ 0 := by
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -θ) (by dsimp only [θ]; linarith [hz.1]) (by dsimp only [θ]; linarith [hz.2.1])
      rwa [Real.cos_neg] at this
    have hsin0 : Real.sin θ ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -θ) (by dsimp only [θ]; linarith [hz.1, Real.pi_pos]) (by dsimp only [θ]; linarith [hz.2.1])
      rw [Real.sin_neg] at this; linarith
    have hu_pos : 0 < s := by dsimp only [s]; linarith [hz.1]
    have hu_n : ‖s⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv_n : ‖(1 + μ / 4 + rad * Real.sin θ) • s31cCircleIso false s_p 1 (s⁻¹ • (euc4ToEuc2Prod z).1)‖ =
        1 + μ / 4 + rad * Real.sin θ := by
      rw [norm_smul, s31cCircleIso_norm, hu_n, mul_one, Real.norm_of_nonneg (by nlinarith [Real.neg_one_le_sin θ, hR3_μ])]
    refine ⟨τ_p + R_3 + rad * Real.cos θ, φ_p + L.δ_tor * w 0,
      (1 + μ / 4 + rad * Real.sin θ) • s31cCircleIso false s_p 1 (s⁻¹ • (euc4ToEuc2Prod z).1),
      by nlinarith [Real.neg_one_le_cos θ], by nlinarith,
      by have h2 : |L.δ_tor * w 0| ≤ L.δ_tor := by rw [abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw0
         linarith [abs_add_le φ_p (L.δ_tor * w 0), hφ_hi, L.hδtor_τm, hτm_b.2],
      by rw [hv_n]; nlinarith [Real.neg_one_le_sin θ, hR3_μ], by rw [hv_n]; nlinarith,
      fun hlt => by
        rw [hv_n]
        have hs_neg : Real.sin θ < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (x := -θ) (by dsimp only [θ, s]; linarith [hz.1, Real.pi_pos]) (by dsimp only [θ, s]; linarith)
          rw [Real.sin_neg] at this; linarith
        nlinarith,
      hΦ7_ev z hz⟩
  obtain ⟨T7, hT7_F⟩ := sub25ChildAGlue_lift_torus_annulus J t hU7_op hU7_sub hΦ7_cd hΦ7_bij hΦ7_inj
    (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ7_coords z hz
        rw [hEq]; exact (hCor h3 (by linarith) h5 (Or.inr ⟨by linarith [L.hδtor_τm], by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2], h4⟩)).1)
  -- 5. Four joins inside explicit `cdx25B2_torusOpenBox` rooms (`B₃₄`, `B₄₅`, `B₅₆`, `B₆₇`):
  let B₃₄ := cdx25B2_torusOpenBox (3 / 8 - 2 * L.δ_tor) (3 / 8 + 2 * L.δ_tor) (-(2 * L.δ_tor)) (2 * L.δ_tor) (L.r_end - L.e / 8) (L.r_end + L.e / 8)
  have hB34_V : B₃₄ ⊆ J.D.V.V_inj t := fun z hz => by
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
    exact (hCor (abs_le.mpr ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)
      (by rw [L.hrend_eq] at h5; linarith [L.he0]) (by dsimp only [r_hi] at hrend_lt; linarith)
      (Or.inl ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1
  have hSeam34 (q : attachingRegion) : L.L₁₃.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = T4.F (handleToEuc4 q.1) := by
    rw [L.hL13_out q, hT4_F]; simp only [Function.comp_apply]; rw [hΦ4_in q]; simp
  have hSep34 : Disjoint (L.L₁₃.F '' cdx25B_openAnnulus) (T4.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro y hy1 ⟨z₄, hz4, hEq⟩
    obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, h4, h5, hdisj, hV1, hy1Eq⟩ := L.hL13_open_coords y hy1
    obtain ⟨α₄, ψ₄, v₄, ha4l, ha4h, hp4, hv4l, hv4h, _, hE4⟩ := hΦ4_coords z₄ hz4
    rw [hT4_F] at hEq; simp only [Function.comp_apply] at hEq
    have hV4 := (hCor (by linarith [L.hδtor_τm, hτm_b.2]) (by rw [L.hrend_eq] at hv4l; linarith [L.he0])
      (by dsimp only [r_hi] at hv4h; linarith) (Or.inl ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1
    have hEq' := J.D.V.hVinj_inj t (hE4 ▸ hV4) hV1 (hEq.trans hy1Eq); rw [hE4] at hEq'
    have hc := cdx25B2_merChart_eq_coords (by linarith [L.hδtor_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
      (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at hv4h; linarith [hμ_small])
      (by linarith) h2 h3 (by rw [L.hrend_eq] at h5; linarith [L.he_64]) hEq'
    rcases hdisj with hα_gt | hr_lt
    · linarith [hc.1, L.hδtor_R1]
    · rw [← hc.2.2] at hr_lt; linarith
  have hRm34 (q : attachingRegion) : T4.F (handleToEuc4 q.1) ∈ (S1.t t.1).torusMap t.2.1 '' B₃₄ := by
    rw [hT4_F]; simp only [Function.comp_apply]; rw [hΦ4_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have ha := abs_le.mp (hσ_abs (q.1.2.1 1) hw1)
    have hp : |0 + L.δ_tor * q.1.2.1 0| ≤ L.δ_tor := by rw [zero_add, abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw0
    have hvn : ‖L.r_end • s31cCircleIso false s_p 0 q.1.1.1‖ = L.r_end := by
      rw [norm_smul, s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one, Real.norm_of_nonneg (by rw [L.hrend_eq]; linarith [L.he0])]
    refine ⟨_, cdx25B2_mem_torusOpenBox (by linarith [L.hδtor_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
      (by linarith [L.hδtor_τm, hτm_b.2]) (by rw [hvn, L.hrend_eq]; linarith [L.he_64])
      (by linarith [L.hδtor0]) (by linarith [L.hδtor0]) (by linarith [(abs_le.mp hp).1, L.hδtor0]) (by linarith [(abs_le.mp hp).2, L.hδtor0])
      (by rw [hvn]; linarith [L.he0]) (by rw [hvn]; linarith [L.he0]), rfl⟩
  obtain ⟨L₁₄, hL14_in, hL14_out, hL14_cl, hL14_op⟩ :=
    cdx25B2_join_annuli L.L₁₃ T4 (sub25ChildAGlue_openTorusBox_isOpen J t hB34_V) hSeam34 hSep34 hRm34
  let B₄₅ := cdx25B2_torusOpenBox (3 / 8 - 2 * L.δ_tor) (3 / 8 + 2 * L.δ_tor) (-(2 * L.δ_tor)) (2 * L.δ_tor)
    (r_hi - R_3 - R_3 / 4) (r_hi - R_3 + R_3 / 4)
  have hB45_V : B₄₅ ⊆ J.D.V.V_inj t := fun z hz => by
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
    exact (hCor (abs_le.mpr ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)
      (by dsimp only [r_hi] at h5; linarith [hR3_μ]) (by dsimp only [r_hi] at h6; linarith)
      (Or.inl ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1
  have hSeam45 (q : attachingRegion) : L₁₄.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = T5.F (handleToEuc4 q.1) := by
    rw [hL14_out q, hT4_F, hT5_F]; simp only [Function.comp_apply]; rw [hΦ4_out q, hΦ5_in q]
    congr 1; congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i <;> simp [Real.cos_zero] <;> ring
    · simp [Real.sin_zero]
  have hL14_op_r : ∀ y ∈ L₁₄.F '' cdx25B_openAnnulus, ∃ (α ψ : ℝ) (v : Euc 2),
      0 < α ∧ α < Real.pi ∧ |ψ| < 1 / 2 ∧ 1 < ‖v‖ ∧ ‖v‖ < r_hi - R_3 ∧
      s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈ J.D.V.V_inj t ∧
      y = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := by
    intro y hy; rcases hL14_op hy with (h13 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hV, rfl⟩ := L.hL13_coords y h13
      exact ⟨α, ψ, v, by linarith, h2, h3, h4, by linarith [L.he0], hV, rfl⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
      exact ⟨α, ψ, v, by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three],
        by linarith [abs_lt.mpr ⟨h3, h4⟩, L.hδtor_τm, hτm_b.2], by rw [L.hrend_eq] at h5; linarith [L.he0],
        by linarith, hB34_V hz, rfl⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hlt, hEq⟩ := hΦ4_coords z ⟨hz.1, hz.2.1.le, hz.2.2⟩
      have hV := (hCor (by linarith [L.hδtor_τm, hτm_b.2]) (by rw [L.hrend_eq] at h4; linarith [L.he0])
        (by dsimp only [r_hi] at h5; linarith) (Or.inl ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1
      exact ⟨α, ψ, v, by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three],
        by linarith [L.hδtor_τm, hτm_b.2], by rw [L.hrend_eq] at h4; linarith [L.he0], hlt hz.2.1, hV, by rw [hT4_F]; simp [hEq]⟩
  have hSep45 : Disjoint (L₁₄.F '' cdx25B_openAnnulus) (T5.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro y hy1 ⟨z₅, hz5, hEq⟩
    obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, _, hr1, hV1, hy1Eq⟩ := hL14_op_r y hy1
    obtain ⟨α₅, ψ₅, v₅, ha5l, ha5h, hp5, hv5l, hv5h, _, hE5⟩ := hΦ5_coords z₅ hz5
    rw [hT5_F] at hEq; simp only [Function.comp_apply] at hEq
    have hV5 := (hCor (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at hv5l; linarith [hR3_μ])
      (by dsimp only [r_hi] at hv5h; linarith) (Or.inl ⟨by linarith [hR3_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1
    have hEq' := J.D.V.hVinj_inj t (hE5 ▸ hV5) hV1 (hEq.trans hy1Eq); rw [hE5] at hEq'
    have hc := cdx25B2_merChart_eq_coords (by linarith [hR3_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
      (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at hv5h; linarith [hμ_small])
      h1 h2 h3 (by dsimp only [r_hi] at hr1; linarith [hμ_small]) hEq'
    rw [hc.2.2] at hv5l; linarith
  have hRm45 (q : attachingRegion) : T5.F (handleToEuc4 q.1) ∈ (S1.t t.1).torusMap t.2.1 '' B₄₅ := by
    rw [hT5_F]; simp only [Function.comp_apply]; rw [hΦ5_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have ha := abs_le.mp (hσ_abs (q.1.2.1 1) hw1)
    have hp : |0 + L.δ_tor * q.1.2.1 0| ≤ L.δ_tor := by rw [zero_add, abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw0
    have hvn : ‖(r_hi - R_3 + (R_3 + σ_a * L.δ_tor * q.1.2.1 1) * Real.sin 0) • s31cCircleIso false s_p 0 q.1.1.1‖ = r_hi - R_3 := by
      rw [Real.sin_zero, mul_zero, add_zero, norm_smul, s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one,
        Real.norm_of_nonneg (by dsimp only [r_hi]; linarith [hR3_μ])]
    refine ⟨_, cdx25B2_mem_torusOpenBox (by simp [Real.cos_zero]; linarith [L.hδtor_τm, hτm_b.2])
      (by simp [Real.cos_zero]; linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
      (by linarith [L.hδtor_τm, hτm_b.2]) (by rw [hvn]; dsimp only [r_hi]; linarith [hμ_small])
      (by simp [Real.cos_zero]; linarith [L.hδtor0]) (by simp [Real.cos_zero]; linarith [L.hδtor0])
      (by linarith [(abs_le.mp hp).1, L.hδtor0]) (by linarith [(abs_le.mp hp).2, L.hδtor0])
      (by rw [hvn]; linarith) (by rw [hvn]; linarith), rfl⟩
  obtain ⟨L₁₅, hL15_in, hL15_out, hL15_cl, hL15_op⟩ :=
    cdx25B2_join_annuli L₁₄ T5 (sub25ChildAGlue_openTorusBox_isOpen J t hB45_V) hSeam45 hSep45 hRm45
  let B₅₆ := cdx25B2_torusOpenBox (3 / 8 - R_3 - R_3 / 4) (3 / 8 - R_3 + R_3 / 4) (-(2 * L.δ_tor)) (2 * L.δ_tor)
    (r_hi - R_3 / 2) (r_hi + R_3 / 2)
  have hB56_V : B₅₆ ⊆ J.D.V.V_inj t := fun z hz => by
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
    exact (hCor (abs_le.mpr ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)
      (by dsimp only [r_hi] at h5; linarith [hR3_μ]) (by dsimp only [r_hi] at h6; linarith)
      (Or.inr ⟨by linarith [hR3_τm, hτm_b.2], by linarith, by dsimp only [r_hi] at h5; linarith [hR3_μ]⟩)).1
  have hSeam56 (q : attachingRegion) : L₁₅.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = T6.F (handleToEuc4 q.1) := by
    rw [hL15_out q, hT5_F, hT6_F]; simp only [Function.comp_apply]; rw [hΦ5_out q, hΦ6_in q, hlam6_1]
    congr 1; congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i <;> simp [Real.cos_pi_div_two]
    · congr 1; simp [Real.sin_pi_div_two]; ring
  have hSep56 : Disjoint (L₁₅.F '' cdx25B_openAnnulus) (T6.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro y hy1 ⟨z₆, hz6, hEq⟩
    obtain ⟨α₆, ψ₆, v₆, ha6l, ha6h, hp6, hv6l, hv6h, _, hE6⟩ := hΦ6_coords z₆ hz6
    have hV6 := (hCor hp6 (by dsimp only [r_hi] at hv6l; linarith [hR3_μ]) (by dsimp only [r_hi] at hv6h; linarith)
      (Or.inr ⟨by linarith, by linarith, by dsimp only [r_hi] at hv6l; linarith [hR3_μ]⟩)).1
    rw [hT6_F] at hEq; simp only [Function.comp_apply] at hEq
    have hCmp : ∀ {α₁ ψ₁ : ℝ} {v₁ : Euc 2}, 0 < α₁ → α₁ < Real.pi → |ψ₁| < 1 / 2 → ‖v₁‖ < 2 →
        s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁)) ∈ J.D.V.V_inj t →
        y = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁))) →
        (‖v₁‖ < r_hi - 3 * R_3 / 4 ∨ 3 / 8 - R_3 < α₁) → False := fun h1 h2 h3 h4 hV hyEq hD => by
      have hEq' := J.D.V.hVinj_inj t (hE6 ▸ hV6) hV (hEq.trans hyEq); rw [hE6] at hEq'
      have hc := cdx25B2_merChart_eq_coords (by linarith [hτm_b.1]) (by linarith [Real.pi_gt_three])
        (by linarith) (by dsimp only [r_hi] at hv6h; linarith [hμ_small]) h1 h2 h3 h4 hEq'
      rcases hD with hr | ha
      · rw [← hc.2.2] at hr; linarith
      · linarith [hc.1]
    rcases hL15_op hy1 with (h14 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · rcases hL14_cl h14 with (h13 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, _, h5, hV, hyEq⟩ := L.hL13_coords y h13
        exact hCmp (by linarith) h2 h3 (by rw [L.hrend_eq] at h5; linarith [L.he_64]) hV hyEq (Or.inl (by linarith [L.he0]))
      · obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
        exact hCmp (by linarith [L.hδtor_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
          (by linarith [abs_lt.mpr ⟨h3, h4⟩, L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at hrend_lt; linarith [hμ_small])
          (hB34_V hz) rfl (Or.inl (by linarith))
      · obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, h4, h5, _, hE4⟩ := hΦ4_coords z hz
        have hV := (hCor (by linarith [L.hδtor_τm, hτm_b.2]) (by rw [L.hrend_eq] at h4; linarith [L.he0])
          (by dsimp only [r_hi] at h5; linarith) (Or.inl ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1
        exact hCmp (by linarith [L.hδtor_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
          (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h5; linarith [hμ_small])
          hV (by rw [hT4_F]; simp [hE4]) (Or.inl (by linarith))
    · obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
      exact hCmp (by linarith [L.hδtor_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
        (by linarith [abs_lt.mpr ⟨h3, h4⟩, L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h6; linarith [hμ_small])
        (hB45_V hz) rfl (Or.inl (by linarith))
    · obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, h4, h5, hgt, hE5⟩ := hΦ5_coords z ⟨hz.1, hz.2.1.le, hz.2.2⟩
      have hV := (hCor (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h4; linarith [hR3_μ])
        (by dsimp only [r_hi] at h5; linarith) (Or.inl ⟨by linarith [hR3_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1
      exact hCmp (by linarith [hR3_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
        (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h5; linarith [hμ_small])
        hV (by rw [hT5_F]; simp [hE5]) (Or.inr (hgt hz.2.1))
  have hRm56 (q : attachingRegion) : T6.F (handleToEuc4 q.1) ∈ (S1.t t.1).torusMap t.2.1 '' B₅₆ := by
    rw [hT6_F]; simp only [Function.comp_apply]; rw [hΦ6_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hr := abs_le.mp (hσ_abs (q.1.2.1 1) hw1)
    have hp : |0 + L.δ_tor * q.1.2.1 0| ≤ L.δ_tor := by rw [zero_add, abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw0
    have hvn : ‖(r_hi + σ_a * L.δ_tor * q.1.2.1 1) • s31cCircleIso false s_p (lam6 1) q.1.1.1‖ = r_hi + σ_a * L.δ_tor * q.1.2.1 1 := by
      rw [norm_smul, s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one, Real.norm_of_nonneg (by dsimp only [r_hi]; linarith [hR3_μ])]
    refine ⟨_, cdx25B2_mem_torusOpenBox (by linarith [hR3_τm, hτm_b.2]) (by linarith [Real.pi_gt_three])
      (by linarith [L.hδtor_τm, hτm_b.2]) (by rw [hvn]; dsimp only [r_hi]; linarith [hμ_small])
      (by linarith) (by linarith) (by linarith [(abs_le.mp hp).1, L.hδtor0]) (by linarith [(abs_le.mp hp).2, L.hδtor0])
      (by rw [hvn]; linarith) (by rw [hvn]; linarith), rfl⟩
  obtain ⟨L₁₆, hL16_in, hL16_out, hL16_cl, hL16_op⟩ :=
    cdx25B2_join_annuli L₁₅ T6 (sub25ChildAGlue_openTorusBox_isOpen J t hB56_V) hSeam56 hSep56 hRm56
  let B₆₇ := cdx25B2_torusOpenBox (τ_p + R_3 - R_3 / 4) (τ_p + R_3 + R_3 / 4) (φ_p - 2 * L.δ_tor) (φ_p + 2 * L.δ_tor)
    (r_hi - R_3 / 2) (r_hi + R_3 / 2)
  have hB67_V : B₆₇ ⊆ J.D.V.V_inj t := fun z hz => by
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
    exact (hCor (abs_le.mpr ⟨by linarith [(abs_le.mp hφ_hi).1, L.hδtor_τm, hτm_b.2], by linarith [(abs_le.mp hφ_hi).2, L.hδtor_τm, hτm_b.2]⟩)
      (by dsimp only [r_hi] at h5; linarith [hR3_μ]) (by dsimp only [r_hi] at h6; linarith)
      (Or.inr ⟨by linarith, by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2], by dsimp only [r_hi] at h5; linarith [hR3_μ]⟩)).1
  have hSeam67 (q : attachingRegion) : L₁₆.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = T7.F (handleToEuc4 q.1) := by
    rw [hL16_out q, hT6_F, hT7_F]; simp only [Function.comp_apply]; rw [hΦ6_out q, hΦ7_in q, hlam6_32]
    congr 1; congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i <;> simp [Real.cos_neg]
    · congr 1; simp [r_hi, Real.sin_neg]; ring
  have hSep67 : Disjoint (L₁₆.F '' cdx25B_openAnnulus) (T7.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro y hy1 ⟨z₇, hz7, hEq⟩
    obtain ⟨α₇, ψ₇, v₇, ha7l, ha7h, hp7, hv7l, hv7h, _, hE7⟩ := hΦ7_coords z₇ hz7
    have hV7 := (hCor hp7 (by linarith) hv7h (Or.inr ⟨by linarith [L.hδtor_τm], by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2], hv7l⟩)).1
    rw [hT7_F] at hEq; simp only [Function.comp_apply] at hEq
    have hCmp : ∀ {α₁ ψ₁ : ℝ} {v₁ : Euc 2}, τ_p + R_3 < α₁ → α₁ < Real.pi → |ψ₁| < 1 / 2 → ‖v₁‖ < 2 →
        s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁)) ∈ J.D.V.V_inj t →
        y = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁))) → False :=
      fun h1 h2 h3 h4 hV hyEq => by
        have hEq' := J.D.V.hVinj_inj t (hE7 ▸ hV7) hV (hEq.trans hyEq); rw [hE7] at hEq'
        have hc := cdx25B2_merChart_eq_coords (by linarith [L.hδtor_τm, hτm_b.1]) (by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2, Real.pi_gt_three])
          (by linarith) (by linarith [hμ_small]) (by linarith [hτm_b.1]) h2 h3 h4 hEq'
        linarith [hc.1]
    rcases hL16_op hy1 with (h15 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · rcases hL15_cl h15 with (h14 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · rcases hL14_cl h14 with (h13 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
        · obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, _, h5, hV, hyEq⟩ := L.hL13_coords y h13
          exact hCmp (by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2]) h2 h3 (by rw [L.hrend_eq] at h5; linarith [L.he_64]) hV hyEq
        · obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
          exact hCmp (by linarith [(abs_le.mp hτ_hi).2, hR3_τm, L.hδtor_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
            (by linarith [abs_lt.mpr ⟨h3, h4⟩, L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at hrend_lt; linarith [hμ_small]) (hB34_V hz) rfl
        · obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, h4, h5, _, hE4⟩ := hΦ4_coords z hz
          have hV := (hCor (by linarith [L.hδtor_τm, hτm_b.2]) (by rw [L.hrend_eq] at h4; linarith [L.he0])
            (by dsimp only [r_hi] at h5; linarith) (Or.inl ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1
          exact hCmp (by linarith [(abs_le.mp hτ_hi).2, hR3_τm, L.hδtor_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
            (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h5; linarith [hμ_small]) hV (by rw [hT4_F]; simp [hE4])
      · obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
        exact hCmp (by linarith [(abs_le.mp hτ_hi).2, hR3_τm, L.hδtor_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
          (by linarith [abs_lt.mpr ⟨h3, h4⟩, L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h6; linarith [hμ_small]) (hB45_V hz) rfl
      · obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, h4, h5, _, hE5⟩ := hΦ5_coords z hz
        have hV := (hCor (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h4; linarith [hR3_μ])
          (by dsimp only [r_hi] at h5; linarith) (Or.inl ⟨by linarith [hR3_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1
        exact hCmp (by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
          (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h5; linarith [hμ_small]) hV (by rw [hT5_F]; simp [hE5])
    · obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
      exact hCmp (by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2]) (by linarith [Real.pi_gt_three])
        (by linarith [abs_lt.mpr ⟨h3, h4⟩, L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h6; linarith [hμ_small]) (hB56_V hz) rfl
    · obtain ⟨α₁, ψ₁, v₁, _, h2, h3, h4, h5, hgt, hE6⟩ := hΦ6_coords z ⟨hz.1, hz.2.1.le, hz.2.2⟩
      have hV := (hCor h3 (by dsimp only [r_hi] at h4; linarith [hR3_μ]) (by dsimp only [r_hi] at h5; linarith)
        (Or.inr ⟨by linarith [hgt hz.2.1], by linarith, by dsimp only [r_hi] at h4; linarith [hR3_μ]⟩)).1
      exact hCmp (hgt hz.2.1) (by linarith [Real.pi_gt_three]) (by linarith) (by dsimp only [r_hi] at h5; linarith [hμ_small])
        hV (by rw [hT6_F]; simp [hE6])
  have hRm67 (q : attachingRegion) : T7.F (handleToEuc4 q.1) ∈ (S1.t t.1).torusMap t.2.1 '' B₆₇ := by
    rw [hT7_F]; simp only [Function.comp_apply]; rw [hΦ7_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hr := abs_le.mp (hσ_abs (q.1.2.1 1) hw1)
    have hp : |L.δ_tor * q.1.2.1 0| ≤ L.δ_tor := by rw [abs_mul, abs_of_pos L.hδtor0]; exact mul_le_of_le_one_right L.hδtor0.le hw0
    have hvn : ‖(1 + μ / 4 + (R_3 + -σ_a * L.δ_tor * q.1.2.1 1) * Real.sin (-(Real.pi / 2))) • s31cCircleIso false s_p 1 q.1.1.1‖ =
        r_hi + σ_a * L.δ_tor * q.1.2.1 1 := by
      rw [Real.sin_neg, Real.sin_pi_div_two, norm_smul, s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one,
        show 1 + μ / 4 + (R_3 + -σ_a * L.δ_tor * q.1.2.1 1) * (-1) = r_hi + σ_a * L.δ_tor * q.1.2.1 1 by dsimp only [r_hi]; ring,
        Real.norm_of_nonneg (by dsimp only [r_hi]; linarith [hR3_μ])]
    refine ⟨_, cdx25B2_mem_torusOpenBox (by simp [Real.cos_neg]; linarith [hτm_b.1])
      (by simp [Real.cos_neg]; linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2, Real.pi_gt_three])
      (by linarith [abs_add_le φ_p (L.δ_tor * q.1.2.1 0), hφ_hi, L.hδtor_τm, hτm_b.2])
      (by rw [hvn]; dsimp only [r_hi]; linarith [hμ_small])
      (by simp [Real.cos_neg]; linarith) (by simp [Real.cos_neg]; linarith)
      (by linarith [(abs_le.mp hp).1, L.hδtor0]) (by linarith [(abs_le.mp hp).2, L.hδtor0])
      (by rw [hvn]; linarith) (by rw [hvn]; linarith), rfl⟩
  obtain ⟨T_lo, hTlo_in', hTlo_out', hTlo_cl, hTlo_op⟩ :=
    cdx25B2_join_annuli L₁₆ T7 (sub25ChildAGlue_openTorusBox_isOpen J t hB67_V) hSeam67 hSep67 hRm67
  -- 6. Collect closed clearances (`L₁₃` + corridor pieces) & open-annulus bound `‖torusThickInvV z‖ < 1 + μ/4`:
  have hTlo_split (y : M) (hy : y ∈ T_lo.F '' cdx25B_annulus) :
      y ∈ L.L₁₃.F '' cdx25B_annulus ∨
      ∃ (α ψ : ℝ) (v : Euc 2), |ψ| ≤ 1 / 8 ∧ 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + μ / 4 ∧
        ((1 / 4 ≤ α ∧ α ≤ 2) ∨ (τ_m / 2 ≤ α ∧ α ≤ 1 / 2 ∧ 1 + μ / 8 ≤ ‖v‖)) ∧
        y = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := by
    rcases hTlo_cl hy with (h16 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · rcases hL16_cl h16 with (h15 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · rcases hL15_cl h15 with (h14 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
        · rcases hL14_cl h14 with (h13 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
          · exact Or.inl h13
          · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
            exact Or.inr ⟨α, ψ, v, abs_le.mpr ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩,
              by rw [L.hrend_eq] at h5; linarith [L.he0], by dsimp only [r_hi] at hrend_lt; linarith,
              Or.inl ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩, rfl⟩
          · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ4_coords z hz
            exact Or.inr ⟨α, ψ, v, by linarith [L.hδtor_τm, hτm_b.2], by rw [L.hrend_eq] at h4; linarith [L.he0],
              by dsimp only [r_hi] at h5; linarith, Or.inl ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩,
              by rw [hT4_F]; simp [hEq]⟩
        · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
          exact Or.inr ⟨α, ψ, v, abs_le.mpr ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩,
            by dsimp only [r_hi] at h5; linarith [hR3_μ], by dsimp only [r_hi] at h6; linarith,
            Or.inl ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩, rfl⟩
        · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ5_coords z hz
          exact Or.inr ⟨α, ψ, v, by linarith [L.hδtor_τm, hτm_b.2], by dsimp only [r_hi] at h4; linarith [hR3_μ],
            by dsimp only [r_hi] at h5; linarith, Or.inl ⟨by linarith [hR3_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩,
            by rw [hT5_F]; simp [hEq]⟩
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
        exact Or.inr ⟨α, ψ, v, abs_le.mpr ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩,
          by dsimp only [r_hi] at h5; linarith [hR3_μ], by dsimp only [r_hi] at h6; linarith,
          Or.inr ⟨by linarith [hR3_τm, hτm_b.2], by linarith, by dsimp only [r_hi] at h5; linarith [hR3_μ]⟩, rfl⟩
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ6_coords z hz
        exact Or.inr ⟨α, ψ, v, h3, by dsimp only [r_hi] at h4; linarith [hR3_μ], by dsimp only [r_hi] at h5; linarith,
          Or.inr ⟨by linarith, by linarith, by dsimp only [r_hi] at h4; linarith [hR3_μ]⟩, by rw [hT6_F]; simp [hEq]⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
      exact Or.inr ⟨α, ψ, v, abs_le.mpr ⟨by linarith [(abs_le.mp hφ_hi).1, L.hδtor_τm, hτm_b.2],
          by linarith [(abs_le.mp hφ_hi).2, L.hδtor_τm, hτm_b.2]⟩,
        by dsimp only [r_hi] at h5; linarith [hR3_μ], by dsimp only [r_hi] at h6; linarith,
        Or.inr ⟨by linarith, by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2], by dsimp only [r_hi] at h5; linarith [hR3_μ]⟩, rfl⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ7_coords z hz
      exact Or.inr ⟨α, ψ, v, h3, by linarith, h5, Or.inr ⟨by linarith [L.hδtor_τm], by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2], h4⟩,
        by rw [hT7_F]; simp [hEq]⟩
  have hTlo_op_below : T_lo.F '' cdx25B_openAnnulus ⊆ (S1.t t.1).torusMap t.2.1 '' (J.D.V.V_inj t ∩ {z | ‖torusThickInvV z‖ < 1 + μ / 4}) := by
    intro y hy
    have hPack : ∀ {α ψ : ℝ} {v : Euc 2}, 0 < α → α < Real.pi → |ψ| < 1 / 2 → ‖v‖ < 1 + μ / 4 →
        s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈ J.D.V.V_inj t →
        y = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) →
        y ∈ (S1.t t.1).torusMap t.2.1 '' (J.D.V.V_inj t ∩ {z | ‖torusThickInvV z‖ < 1 + μ / 4}) :=
      fun h1 h2 h3 h4 hV hyEq => by
        have hI := cdx25B2_merChart_eval_inv h1 h2 h3 (by linarith [hμ_small])
        exact ⟨_, ⟨hV, by change ‖torusThickInvV _‖ < _; rw [hI.2.2.2.2.2.1]; exact h4⟩, hyEq.symm⟩
    rcases hTlo_op hy with (h16 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · rcases hL16_cl h16 with (h15 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · rcases hL15_cl h15 with (h14 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
        · rcases hL14_cl h14 with (h13 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
          · obtain ⟨α, ψ, v, h1, h2, h3, _, h5, hV, hyEq⟩ := L.hL13_coords y h13
            exact hPack (by linarith) h2 h3 (by rw [L.hrend_eq] at h5; linarith [L.he_mu]) hV hyEq
          · obtain ⟨α, ψ, v, h1, h2, h3, h4, _, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
            exact hPack (by linarith [L.hδtor_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
              (by linarith [abs_lt.mpr ⟨h3, h4⟩, L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at hrend_lt; linarith) (hB34_V hz) rfl
          · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ4_coords z hz
            have hV := (hCor (by linarith [L.hδtor_τm, hτm_b.2]) (by rw [L.hrend_eq] at h4; linarith [L.he0])
              (by dsimp only [r_hi] at h5; linarith) (Or.inl ⟨by linarith [L.hδtor_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1
            exact hPack (by linarith [L.hδtor_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
              (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h5; linarith) hV (by rw [hT4_F]; simp [hEq])
        · obtain ⟨α, ψ, v, h1, h2, h3, h4, _, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
          exact hPack (by linarith [L.hδtor_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
            (by linarith [abs_lt.mpr ⟨h3, h4⟩, L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h6; linarith) (hB45_V hz) rfl
        · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ5_coords z hz
          have hV := (hCor (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h4; linarith [hR3_μ])
            (by dsimp only [r_hi] at h5; linarith) (Or.inl ⟨by linarith [hR3_τm, hτm_b.2], by linarith [L.hδtor_τm, hτm_b.2]⟩)).1
          exact hPack (by linarith [hR3_τm, hτm_b.2]) (by linarith [L.hδtor_τm, hτm_b.2, Real.pi_gt_three])
            (by linarith [L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h5; linarith) hV (by rw [hT5_F]; simp [hEq])
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, _, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
        exact hPack (by linarith [hR3_τm, hτm_b.2]) (by linarith [Real.pi_gt_three])
          (by linarith [abs_lt.mpr ⟨h3, h4⟩, L.hδtor_τm, hτm_b.2]) (by dsimp only [r_hi] at h6; linarith) (hB56_V hz) rfl
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ6_coords z hz
        have hV := (hCor h3 (by dsimp only [r_hi] at h4; linarith [hR3_μ]) (by dsimp only [r_hi] at h5; linarith)
          (Or.inr ⟨by linarith, by linarith, by dsimp only [r_hi] at h4; linarith [hR3_μ]⟩)).1
        exact hPack (by linarith [hτm_b.1]) (by linarith [Real.pi_gt_three]) (by linarith) (by dsimp only [r_hi] at h5; linarith) hV (by rw [hT6_F]; simp [hEq])
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, _, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
      exact hPack (by linarith [hτm_b.1]) (by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2, Real.pi_gt_three])
        (by linarith [abs_lt.mpr ⟨h3, h4⟩, (abs_le.mp hφ_hi).1, (abs_le.mp hφ_hi).2, L.hδtor_τm, hτm_b.2])
        (by dsimp only [r_hi] at h6; linarith) (hB67_V hz) rfl
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hlt, hEq⟩ := hΦ7_coords z ⟨hz.1, hz.2.1.le, hz.2.2⟩
      have hV := (hCor h3 (by linarith) h5 (Or.inr ⟨by linarith [L.hδtor_τm], by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2], h4⟩)).1
      exact hPack (by linarith [L.hδtor_τm, hτm_b.1]) (by linarith [(abs_le.mp hτ_hi).2, hR3_τm, hτm_b.2, Real.pi_gt_three])
        (by linarith) (hlt hz.2.1) hV (by rw [hT7_F]; simp [hEq])
  exact ⟨{
    L123 := L, T_lo := T_lo
    hTlo_in := fun q => (L.hL13_in q).trans ((hL14_in q).symm.trans ((hL15_in q).symm.trans ((hL16_in q).symm.trans (hTlo_in' q).symm)))
    hTlo_out := fun q => by
      rw [hTlo_out' q, hT7_F]; simp only [Function.comp_apply]; rw [hΦ7_out q]
      congr 1; congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
      · ext i; fin_cases i
        · simp only [Matrix.cons_val_zero, show -(Real.pi / 2) + -(Real.pi / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]; ring
        · simp only [Matrix.cons_val_one]
      · congr 1; simp only [show -(Real.pi / 2) + -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi]; ring
    hTlo_room := fun y hy => by
      rcases hTlo_split y hy with h | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
      · exact L.hL13_room h
      · exact (hCor h1 h2 h3 h4).2.1
    hTlo_car := Set.disjoint_left.mpr fun y hy => by
      rcases hTlo_split y hy with h | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
      · exact Set.disjoint_left.mp L.hL13_car h
      · exact (hCor h1 h2 h3 h4).2.2.1
    hTlo_exact := Set.disjoint_left.mpr fun y hy => by
      rcases hTlo_split y hy with h | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
      · exact Set.disjoint_left.mp L.hL13_exact h
      · exact (hCor h1 h2 h3 h4).2.2.2.1
    hTlo_sph := Set.disjoint_left.mpr fun y hy => by
      rcases hTlo_split y hy with h | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
      · exact Set.disjoint_left.mp L.hL13_sph h
      · exact (hCor h1 h2 h3 h4).2.2.2.2.1
    hTlo_Aflip := Set.disjoint_left.mpr fun y hy => by
      rcases hTlo_split y hy with h | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
      · exact Set.disjoint_left.mp L.hL13_Aflip h
      · exact (hCor h1 h2 h3 h4).2.2.2.2.2.1
    hTlo_exit := Set.disjoint_left.mpr fun y hy => by
      rcases hTlo_split y hy with h | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
      · exact Set.disjoint_left.mp L.hL13_exit h
      · exact (hCor h1 h2 h3 h4).2.2.2.2.2.2.1
    hTlo_Eseam_op := (Set.disjoint_left.mpr fun y hy => by
      rcases hTlo_split y hy with h | ⟨α, ψ, v, h1, h2, h3, h4, rfl⟩
      · exact Set.disjoint_right.mp L.hL13_Eseam_op h
      · exact fun hOp => (hCor h1 h2 h3 h4).2.2.2.2.2.2.2 (Set.image_mono (fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩) hOp)).symm
    hTlo_open_below := hTlo_op_below }⟩

end Leg4567

#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_lower_torus_tube

end Poincare4DModern.Core
