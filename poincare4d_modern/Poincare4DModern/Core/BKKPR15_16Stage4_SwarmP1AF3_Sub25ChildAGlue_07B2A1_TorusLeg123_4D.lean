import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07B1B_NearSeamClearance4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 07B2A1: Near-Seam Torus Legs `T1 → T2 → T3`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_07B2A1_TorusLeg123_4D`)

Chooses the unified `(e, r_end, qdist, δ_tor)` budget for one puncture `(x, j)` of `J`,
instantiates the seam bridge `SB` (`06B`), builds the three near-seam torus legs `T1, T2, T3`
(quarter-turn off `E_seam`, horizontal slide from `α_ex - R_1` to `3/8 + R_2`, quarter-turn up
to vertical riser `α = 3/8`, `r = r_end`), joins them into `L₁₃ : Cdx25B2RegularAnnulus M`, and
proves all clearances via `07B1B.sub25ChildAGlue_nearSeam_torusPt_clear`.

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

section Leg123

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

/-- Helper: lifts any open torus coordinate box inside `J.D.V.V_inj t` to an open subset of `M`. -/
theorem sub25ChildAGlue_openTorusBox_isOpen
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    {α_lo α_hi ψ_lo ψ_hi r_lo r_hi : ℝ}
    (hSub : cdx25B2_torusOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi ⊆ J.D.V.V_inj t) :
    IsOpen ((S1.t t.1).torusMap t.2.1 '' cdx25B2_torusOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi) :=
  isOpen_image_of_contMDiffOn_bijective_fderiv ((S1.t t.1).htor_open t.2.1) ((S1.t t.1).htor_cd t.2.1)
    ((S1.t t.1).htor_bij t.2.1) (cdx25B2_torusOpenBox_isOpen _ _ _ _ _ _) (hSub.trans (J.D.V.hVinj_dom t))

/-- Output of the near-seam torus legs `T1 → T2 → T3` joined into `L₁₃`. -/
structure Sub25ChildAGlueLeg123Data
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j) where
  e : ℝ
  r_end : ℝ
  qdist : ℝ
  δ_tor : ℝ
  he0 : 0 < e
  he_mu : e ≤ J.D.W.old.ε_min_tor (sub25EP_t J x j) / 32
  he_64 : e ≤ 1 / 64
  hrend_eq : r_end = 1 + 7 * e / 4
  hδtor0 : 0 < δ_tor
  hδtor_R1 : δ_tor ≤ e / 16
  hδtor_R3 : δ_tor ≤ min (sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1 / 256)
    (J.D.W.old.ε_min_tor (sub25EP_t J x j) / 32) / 4
  hδtor_σ : δ_tor ≤ EP.σ_ex / 16
  hδtor_τm : δ_tor ≤ sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1 / 256
  SB : Sub25ChildAGlueSeamBridgeData J x j EP e r_end qdist δ_tor
    (min (min (EP.c_out / (64 * EP.M_Tu)) (EP.c_Au / (16 * EP.M_Tu))) (1 / 8) * e)
  L₁₃ : Cdx25B2RegularAnnulus M
  hL13_in : ∀ q : attachingRegion,
    SB.E_seam.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = L₁₃.F (handleToEuc4 q.1)
  hL13_out : ∀ q : attachingRegion,
    let σ_a : ℝ := if !(J.D.GN.glued (sub25EP_p J x j)).sgnV1 then -1 else 1
    L₁₃.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
      (S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1
        (s31cMerTubeChart4D false (euc2ProdToEuc4
          (WithLp.toLp 2 ![(3 / 8 : ℝ) + σ_a * δ_tor * q.1.2.1 1, δ_tor * q.1.2.1 0],
           r_end • s31cCircleIso false (J.D.W.old.s_star (sub25EP_p J x j)) 0 q.1.1.1)))
  hL13_room : L₁₃.F '' cdx25B_annulus ⊆ J.Room (sub25EP_t J x j)
  hL13_car : Disjoint (L₁₃.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs J.D.B x)
  hL13_exact : Disjoint (L₁₃.F '' cdx25B_annulus)
    (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hL13_sph : Disjoint (L₁₃.F '' cdx25B_annulus) (Set.range EP.Sph.D_sph.disc.framing)
  hL13_Aflip : Disjoint (L₁₃.F '' cdx25B_annulus) (SB.A_base_flip.F '' cdx25B_annulus)
  hL13_exit : Disjoint (L₁₃.F '' cdx25B_annulus) (EP.E_exit.F '' cdx25B_annulus)
  hL13_Eseam_op : Disjoint (SB.E_seam.F '' cdx25B_openAnnulus) (L₁₃.F '' cdx25B_annulus)
  hL13_coords : ∀ y ∈ L₁₃.F '' cdx25B_annulus, ∃ (α ψ : ℝ) (v : Euc 2),
    1 / 4 ≤ α ∧ α < Real.pi ∧ |ψ| < 1 / 2 ∧ 1 < ‖v‖ ∧ ‖v‖ ≤ r_end ∧
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈ J.D.V.V_inj (sub25EP_t J x j) ∧
    y = (S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1
      (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))
  hL13_open_coords : ∀ y ∈ L₁₃.F '' cdx25B_openAnnulus, ∃ (α ψ : ℝ) (v : Euc 2),
    1 / 4 ≤ α ∧ α < Real.pi ∧ |ψ| < 1 / 2 ∧ 1 < ‖v‖ ∧ ‖v‖ ≤ r_end ∧
    (3 / 8 + e / 8 < α ∨ ‖v‖ < r_end) ∧
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈ J.D.V.V_inj (sub25EP_t J x j) ∧
    y = (S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1
      (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))

/-- Constructs `Sub25ChildAGlueLeg123Data` (`SB` + `T1 → T2 → T3`) for puncture `(x, j)` of `J`. -/
theorem sub25ChildAGlue_exists_leg123
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_ext : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_ext)
    (hS1_clear : P1AStage4Stage1Clear ε Z_ext S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j) :
    Nonempty (Sub25ChildAGlueLeg123Data J x j EP) := by
  let p := sub25EP_p J x j; let t := sub25EP_t J x j
  let s_p := J.D.W.old.s_star p; let μ := J.D.W.old.ε_min_tor t
  let τ_m := sub25ChildAGlue_tauMin Sel (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1
  let σ_a : ℝ := if !(J.D.GN.glued p).sgnV1 then -1 else 1
  have hσa : σ_a = 1 ∨ σ_a = -1 := by dsimp only [σ_a]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hnegσa : -σ_a = 1 ∨ -σ_a = -1 := by rcases hσa with h | h <;> rw [h] <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hμ0 : 0 < μ := J.D.W.old.hεmin_pos t
  have hτm0 : 0 < τ_m := (sub25ChildAGlue_tauMin_bounds Sel _).1
  have hMT0 : 0 < EP.Est.M_T := by linarith [EP.Est.hM]
  have hMTu0 : 0 < EP.M_Tu := by linarith [EP.hMTu1]
  let δ_cut := sub25ChildAGlue_deltaCut J x j EP
  have hδcut0 : 0 < δ_cut := lt_min (half_pos EP.hδnear0) (lt_min (div_pos EP.hcout0 (by positivity))
    (lt_min (div_pos EP.hdbox0 (by positivity)) (div_pos (by linarith [EP.hRout1]) (by positivity))))
  obtain ⟨ell, e_cap, hell0, hell_le, hecap0, hecap_δn, hecap_εn, hSB_ex⟩ :=
    sub25ChildAGlue_exists_seam_bridge J x j EP
  obtain ⟨e_foot, ε_off, hef0, hεoff0, hεoff_le, hef_le, hFootV, hFootRm, hFootDisj, hOffDisj⟩ :=
    sub25ChildAGlue_torus_foot_clear_margin J hFull hCr hS1_clear x j EP
  let Δ_cone : ℝ := 1 / (16 * (20 * EP.M_Tu / EP.c_Au ^ 2)) - EP.d_box
  have hΔcone0 : 0 < Δ_cone := sub_pos.mpr EP.hdbox_cone
  let e_z2 : ℝ := min (min (EP.c_out / (256 * EP.M_Tu ^ 2)) (1 / (256 * EP.M_Tu)))
    (min (min (EP.d_box / (16 * EP.Est.M_T)) ((EP.R_out - 1) / (32 * EP.Est.M_T))) (1 / 2))
  have hez2_0 : 0 < e_z2 :=
    lt_min (lt_min (div_pos EP.hcout0 (by positivity)) (div_pos zero_lt_one (by positivity)))
      (lt_min (lt_min (div_pos EP.hdbox0 (by positivity)) (div_pos (by linarith [EP.hRout1]) (by positivity))) (by norm_num))
  let e : ℝ := min (min e_cap e_foot)
    (min (min (Δ_cone / (4 * EP.M_Tu)) ((EP.c_Au * δ_cut) / (32 * EP.M_Tu)))
      (min e_z2 (min (μ / 32) (1 / 64))))
  have he0 : 0 < e :=
    lt_min (lt_min hecap0 hef0) (lt_min (lt_min (div_pos hΔcone0 (by positivity)) (div_pos (mul_pos EP.hcAu0 hδcut0) (by positivity)))
      (lt_min hez2_0 (lt_min (by positivity) (by norm_num))))
  have he_cap : e ≤ e_cap := (min_le_left _ _).trans (min_le_left _ _)
  have he_foot : e ≤ e_foot := (min_le_left _ _).trans (min_le_right _ _)
  have he_cone : 2 * EP.M_Tu * e < Δ_cone := by
    have h1 : e ≤ Δ_cone / (4 * EP.M_Tu) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * EP.M_Tu)).mp h1; linarith
  have he_gap : 3 * EP.M_Tu * e ≤ (3 / 32 : ℝ) * EP.c_Au * δ_cut := by
    have h1 : e ≤ (EP.c_Au * δ_cut) / (32 * EP.M_Tu) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 32 * EP.M_Tu)).mp h1; linarith
  have he_z2_le : e ≤ e_z2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_mu : e ≤ μ / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he_64 : e ≤ 1 / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let r_end : ℝ := 1 + 7 * e / 4; let qdist : ℝ := ell * e
  let R_1 : ℝ := e / 4; let r_low : ℝ := r_end - R_1; let α_ex : ℝ := s31cMerTubeSeamAlpha - qdist
  let R_3 : ℝ := min (τ_m / 256) (μ / 32)
  have hR10 : 0 < R_1 := by dsimp only [R_1]; positivity
  have hR30 : 0 < R_3 := lt_min (by positivity) (by positivity)
  have hq0 : 0 < qdist := mul_pos hell0 he0
  have hqdist_le : qdist ≤ EP.δ_near / 2 := by dsimp only [qdist]; nlinarith [hell_le, he_cap, hecap_δn, he0]
  obtain ⟨δ_max, hδmax0, hSB_mk⟩ := hSB_ex e r_end qdist he0 he_cap
    (by dsimp only [r_end]; linarith) (by dsimp only [r_end]; linarith)
    (by dsimp only [qdist]; nlinarith) (by dsimp only [qdist]; nlinarith)
  let δ_tor : ℝ := min δ_max (min (min (min (ε_off / 4) (1 / 16))
    (min (qdist / 6) (min (e / (128 * EP.M_Tu)) (δ_cut / 4))))
    (min (min (R_1 / 4) (R_3 / 4)) (min (EP.σ_ex / 16) (τ_m / 256))))
  have hδtor0 : 0 < δ_tor :=
    lt_min hδmax0 (lt_min (lt_min (lt_min (by positivity) (by norm_num))
      (lt_min (by positivity) (lt_min (div_pos he0 (by positivity)) (by positivity))))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by linarith [EP.hσex0]) (by positivity))))
  have hδ_max : δ_tor ≤ δ_max := min_le_left _ _
  have hδ_ns : δ_tor ≤ min (min (ε_off / 4) (1 / 16)) (min (qdist / 6) (min (e / (128 * EP.M_Tu)) (δ_cut / 4))) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ_R1 : δ_tor ≤ R_1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hδ_R3 : δ_tor ≤ R_3 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hδ_σ : δ_tor ≤ EP.σ_ex / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_τm : δ_tor ≤ τ_m / 256 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨SB⟩ := hSB_mk δ_tor hδtor0 hδ_max
  have hSeamP := sub25ChildAGlue_seamAlpha_props
  have hαex_gt : (3 / 2 : ℝ) < α_ex - R_1 := by
    dsimp only [α_ex, qdist, R_1]; nlinarith [hSeamP.2.1, hell_le, he_64, he0]
  have hαex_lt : α_ex + δ_tor < Real.pi := by
    have hq_d : δ_tor ≤ qdist / 6 := hδ_ns.trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [α_ex]; linarith [hSeamP.2.2]
  -- Pointwise clearance helper on `[1/4, α_ex + δ_tor] × [-2δ_tor, 2δ_tor] × [1 + e, r_end]`:
  have hPtClear := fun {α ψ : ℝ} {v : Euc 2}
      (h1 : 1 / 4 ≤ α) (h2 : α ≤ α_ex + δ_tor) (h3 : |ψ| ≤ 2 * δ_tor)
      (h4 : 1 + e ≤ ‖v‖) (h5 : ‖v‖ ≤ r_end) =>
    sub25ChildAGlue_nearSeam_torusPt_clear J x j EP hef0 hεoff0 hεoff_le hef_le hFootV hFootRm hFootDisj
      hOffDisj he0 he_foot (by dsimp only [r_end]; linarith) hqdist_le he_cone he_gap he_z2_le
      hδtor0 hδ_ns SB h1 h2 h3 h4 h5
  -- Helper: `|σ_a * δ_tor * w| ≤ δ_tor` for `|w| ≤ 1`:
  have hσ_abs (w : ℝ) (hw : |w| ≤ 1) : |σ_a * δ_tor * w| ≤ δ_tor := by
    rw [abs_mul, abs_mul, abs_of_pos hδtor0]
    have h1 : |σ_a| = 1 := by rcases hσa with h | h <;> rw [h] <;> norm_num
    rw [h1, one_mul]; exact mul_le_of_le_one_right hδtor0.le hw
  -- 1. Build `T1` (`θ : 0 → -π/2`, center `(α_ex - R_1, r_end)`, `R_1`, `σ_r = -σ_a`):
  obtain ⟨U₁, Φ₁, hU1_op, hU1_sub, hΦ1_cd, hΦ1_bij, hΦ1_inj, hΦ1_in, hΦ1_out, hΦ1_ev⟩ :=
    sub25ChildAGlue_torusQuarterArc4D s_p 0 (α_ex - R_1) 0 r_end R_1 0 (-(Real.pi / 2)) (-σ_a) δ_tor
      le_rfl zero_le_one hR10 hδtor0 (by linarith) (by linarith [Real.pi_pos])
      (by rw [abs_neg, abs_of_pos (half_pos Real.pi_pos)]) hnegσa (fun s w₁ w₂ hs1 hs2 hw => by
        have hw1 : |w₁| ≤ 1 := by nlinarith [sq_abs w₁, sq_nonneg w₂]
        have hw2 : |w₂| ≤ 1 := by nlinarith [sq_abs w₂, sq_nonneg w₁]
        have hrad_lo : R_1 - δ_tor ≤ R_1 + (-σ_a) * δ_tor * w₂ := by have := abs_le.mp (hσ_abs w₂ hw2); linarith
        have hrad_hi : R_1 + (-σ_a) * δ_tor * w₂ ≤ R_1 + δ_tor := by have := abs_le.mp (hσ_abs w₂ hw2); linarith
        have hθ_lo : -(Real.pi / 2) ≤ 0 + 2 * (-(Real.pi / 2)) * (s - 1) := by linarith
        have hθ_hi : 0 + 2 * (-(Real.pi / 2)) * (s - 1) ≤ 0 := by linarith
        have hcos0 : 0 ≤ Real.cos (0 + 2 * (-(Real.pi / 2)) * (s - 1)) :=
          Real.cos_nonneg_of_mem_Icc ⟨hθ_lo, by linarith [Real.pi_pos]⟩
        have hsin0 : Real.sin (0 + 2 * (-(Real.pi / 2)) * (s - 1)) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(0 + 2 * (-(Real.pi / 2)) * (s - 1))) (by linarith) (by linarith)
          rw [Real.sin_neg] at this; linarith
        have hcos1 := Real.cos_le_one (0 + 2 * (-(Real.pi / 2)) * (s - 1))
        have hsin1 := Real.neg_one_le_sin (0 + 2 * (-(Real.pi / 2)) * (s - 1))
        have hψ : |0 + δ_tor * w₁| ≤ δ_tor := by rw [zero_add, abs_mul, abs_of_pos hδtor0]; exact mul_le_of_le_one_right hδtor0.le hw1
        refine ⟨by nlinarith, by nlinarith, by linarith [hδ_ns.trans ((min_le_left _ _).trans (min_le_right _ _))],
          by dsimp only [r_end, R_1]; nlinarith, by dsimp only [r_end]; nlinarith⟩)
  have hΦ1_coords (z : Euc4) (hz : z ∈ cdx25B_annulus) : ∃ (α ψ : ℝ) (v : Euc 2),
      α_ex - R_1 ≤ α ∧ α ≤ α_ex + δ_tor ∧ |ψ| ≤ δ_tor ∧ 1 + e ≤ ‖v‖ ∧ ‖v‖ ≤ r_end ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → α_ex - R_1 < α) ∧
      Φ₁ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    let s := ‖(euc4ToEuc2Prod z).1‖; let w := (euc4ToEuc2Prod z).2
    let rad := R_1 + (-σ_a) * δ_tor * w 1; let θ := 0 + 2 * (-(Real.pi / 2)) * (s - 1)
    have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hz.2.2
    have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
    have hrad_lo : R_1 - δ_tor ≤ rad := by dsimp only [rad]; have := abs_le.mp (hσ_abs (w 1) hw1); linarith
    have hrad_hi : rad ≤ R_1 + δ_tor := by dsimp only [rad]; have := abs_le.mp (hσ_abs (w 1) hw1); linarith
    have hθ_lo : -(Real.pi / 2) ≤ θ := by dsimp only [θ]; linarith [hz.2.1]
    have hθ_hi : θ ≤ 0 := by dsimp only [θ]; linarith [hz.1]
    have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨hθ_lo, by linarith [Real.pi_pos]⟩
    have hsin0 : Real.sin θ ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -θ) (by linarith) (by linarith)
      rw [Real.sin_neg] at this; linarith
    have hu_pos : 0 < s := by dsimp only [s]; linarith [hz.1]
    have hu_n : ‖s⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv_n : ‖(r_end + rad * Real.sin θ) • s31cCircleIso false s_p 0 (s⁻¹ • (euc4ToEuc2Prod z).1)‖ =
        r_end + rad * Real.sin θ := by
      rw [norm_smul, s31cCircleIso_norm, hu_n, mul_one, Real.norm_of_nonneg (by dsimp only [r_end, R_1]; nlinarith [Real.neg_one_le_sin θ])]
    refine ⟨α_ex - R_1 + rad * Real.cos θ, 0 + δ_tor * w 0,
      (r_end + rad * Real.sin θ) • s31cCircleIso false s_p 0 (s⁻¹ • (euc4ToEuc2Prod z).1),
      by nlinarith, by nlinarith [Real.cos_le_one θ],
      by rw [zero_add, abs_mul, abs_of_pos hδtor0]; exact mul_le_of_le_one_right hδtor0.le hw0,
      by rw [hv_n]; dsimp only [r_end, R_1]; nlinarith [Real.neg_one_le_sin θ],
      by rw [hv_n]; nlinarith,
      fun hlt => by
        have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by dsimp only [θ, s]; linarith, by linarith [Real.pi_pos]⟩
        nlinarith,
      hΦ1_ev z hz⟩
  obtain ⟨T1, hT1_F⟩ := sub25ChildAGlue_lift_torus_annulus J t hU1_op hU1_sub hΦ1_cd hΦ1_bij hΦ1_inj
    (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ1_coords z hz
        rw [hEq]; exact (hPtClear (by linarith) h2 (by linarith) h4 h5).1)
  -- 2. Build `T2` (`α : α_ex - R_1 → 3/8 + R_1`, `ψ = 0`, `r = r_low`, `σ_r = σ_a`, `lam = 0`):
  obtain ⟨U₂, Φ₂, hU2_op, hU2_sub, hΦ2_cd, hΦ2_bij, hΦ2_inj, hΦ2_in, hΦ2_out, hΦ2_ev⟩ :=
    sub25ChildAGlue_torusHorizSlide4D s_p (α_ex - R_1) (3 / 8 + R_1) 0 0 r_low σ_a δ_tor
      (by dsimp only [R_1]; linarith) hδtor0 hσa (lam := fun _ => 0) contDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩)
      (fun s w₁ w₂ hs1 hs2 hw => by
        have hw1 : |w₁| ≤ 1 := by nlinarith [sq_abs w₁, sq_nonneg w₂]
        have hw2 : |w₂| ≤ 1 := by nlinarith [sq_abs w₂, sq_nonneg w₁]
        have hψ : |0 + 2 * (0 - 0) * (s - 1) + δ_tor * w₁| ≤ δ_tor := by
          simp only [sub_self, mul_zero, zero_mul, zero_add, abs_mul, abs_of_pos hδtor0]; exact mul_le_of_le_one_right hδtor0.le hw1
        have hr : |σ_a * δ_tor * w₂| ≤ δ_tor := hσ_abs w₂ hw2
        refine ⟨by dsimp only [R_1]; nlinarith, by dsimp only [R_1]; nlinarith,
          by linarith [hδ_ns.trans ((min_le_left _ _).trans (min_le_right _ _))],
          by dsimp only [r_low, r_end, R_1]; linarith [(abs_le.mp hr).1],
          by dsimp only [r_low, r_end, R_1]; linarith [(abs_le.mp hr).2]⟩)
  have hΦ2_coords (z : Euc4) (hz : z ∈ cdx25B_annulus) : ∃ (α ψ : ℝ) (v : Euc 2),
      3 / 8 + R_1 ≤ α ∧ α ≤ α_ex - R_1 ∧ |ψ| ≤ δ_tor ∧ 1 + e ≤ ‖v‖ ∧ ‖v‖ ≤ r_end ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → 3 / 8 + R_1 < α) ∧
      Φ₂ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    let s := ‖(euc4ToEuc2Prod z).1‖; let w := (euc4ToEuc2Prod z).2
    have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hz.2.2
    have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
    have hr := abs_le.mp (hσ_abs (w 1) hw1)
    have hu_pos : 0 < s := by dsimp only [s]; linarith [hz.1]
    have hu_n : ‖s⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv_n : ‖(r_low + σ_a * δ_tor * w 1) • s31cCircleIso false s_p 0 (s⁻¹ • (euc4ToEuc2Prod z).1)‖ =
        r_low + σ_a * δ_tor * w 1 := by
      rw [norm_smul, s31cCircleIso_norm, hu_n, mul_one, Real.norm_of_nonneg (by dsimp only [r_low, r_end, R_1]; linarith)]
    refine ⟨α_ex - R_1 + 2 * (3 / 8 + R_1 - (α_ex - R_1)) * (s - 1),
      0 + 2 * (0 - 0) * (s - 1) + δ_tor * w 0,
      (r_low + σ_a * δ_tor * w 1) • s31cCircleIso false s_p 0 (s⁻¹ • (euc4ToEuc2Prod z).1),
      by dsimp only [R_1]; nlinarith [hz.2.1], by dsimp only [R_1]; nlinarith [hz.1],
      by simp only [sub_self, mul_zero, zero_mul, zero_add, abs_mul, abs_of_pos hδtor0]; exact mul_le_of_le_one_right hδtor0.le hw0,
      by rw [hv_n]; dsimp only [r_low, r_end, R_1]; linarith,
      by rw [hv_n]; dsimp only [r_low, r_end, R_1]; linarith,
      fun hlt => by dsimp only [s, R_1] at *; nlinarith,
      hΦ2_ev z hz⟩
  obtain ⟨T2, hT2_F⟩ := sub25ChildAGlue_lift_torus_annulus J t hU2_op hU2_sub hΦ2_cd hΦ2_bij hΦ2_inj
    (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ2_coords z hz
        rw [hEq]; exact (hPtClear (by linarith) (by linarith) (by linarith) h4 h5).1)
  -- 3. Build `T3` (`θ : -π/2 → -π`, center `(3/8 + R_1, r_end)`, `R_1`, `σ_r = -σ_a`):
  obtain ⟨U₃, Φ₃, hU3_op, hU3_sub, hΦ3_cd, hΦ3_bij, hΦ3_inj, hΦ3_in, hΦ3_out, hΦ3_ev⟩ :=
    sub25ChildAGlue_torusQuarterArc4D s_p 0 (3 / 8 + R_1) 0 r_end R_1 (-(Real.pi / 2)) (-(Real.pi / 2)) (-σ_a) δ_tor
      le_rfl zero_le_one hR10 hδtor0 (by linarith) (by linarith [Real.pi_pos])
      (by rw [abs_neg, abs_of_pos (half_pos Real.pi_pos)]) hnegσa (fun s w₁ w₂ hs1 hs2 hw => by
        have hw1 : |w₁| ≤ 1 := by nlinarith [sq_abs w₁, sq_nonneg w₂]
        have hw2 : |w₂| ≤ 1 := by nlinarith [sq_abs w₂, sq_nonneg w₁]
        have hrad_lo : R_1 - δ_tor ≤ R_1 + (-σ_a) * δ_tor * w₂ := by have := abs_le.mp (hσ_abs w₂ hw2); linarith
        have hrad_hi : R_1 + (-σ_a) * δ_tor * w₂ ≤ R_1 + δ_tor := by have := abs_le.mp (hσ_abs w₂ hw2); linarith
        have hθ_lo : -Real.pi ≤ -(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1) := by linarith
        have hθ_hi : -(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1) ≤ -(Real.pi / 2) := by linarith
        have hcos0 : Real.cos (-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)) ≤ 0 := by
          have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -(-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)))
            (by linarith) (by linarith); rwa [Real.cos_neg] at this
        have hsin0 : Real.sin (-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)) ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -(-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)))
            (by linarith [Real.pi_pos]) (by linarith); rw [Real.sin_neg] at this; linarith
        have hψ : |0 + δ_tor * w₁| ≤ δ_tor := by rw [zero_add, abs_mul, abs_of_pos hδtor0]; exact mul_le_of_le_one_right hδtor0.le hw1
        refine ⟨by dsimp only [R_1]; nlinarith [Real.neg_one_le_cos (-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1))],
          by dsimp only [R_1]; nlinarith [Real.pi_gt_three],
          by linarith [hδ_ns.trans ((min_le_left _ _).trans (min_le_right _ _))],
          by dsimp only [r_end, R_1]; nlinarith [Real.neg_one_le_sin (-(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1))],
          by dsimp only [r_end]; nlinarith⟩)
  have hΦ3_coords (z : Euc4) (hz : z ∈ cdx25B_annulus) : ∃ (α ψ : ℝ) (v : Euc 2),
      1 / 4 ≤ α ∧ α ≤ 3 / 8 + R_1 ∧ |ψ| ≤ δ_tor ∧ 1 + e ≤ ‖v‖ ∧ ‖v‖ ≤ r_end ∧
      (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → ‖v‖ < r_end) ∧
      Φ₃ z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
    let s := ‖(euc4ToEuc2Prod z).1‖; let w := (euc4ToEuc2Prod z).2
    let rad := R_1 + (-σ_a) * δ_tor * w 1; let θ := -(Real.pi / 2) + 2 * (-(Real.pi / 2)) * (s - 1)
    have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hz.2.2
    have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hz.2.2
    have hrad_lo : R_1 - δ_tor ≤ rad := by dsimp only [rad]; have := abs_le.mp (hσ_abs (w 1) hw1); linarith
    have hrad_hi : rad ≤ R_1 + δ_tor := by dsimp only [rad]; have := abs_le.mp (hσ_abs (w 1) hw1); linarith
    have hθ_lo : -Real.pi ≤ θ := by dsimp only [θ]; linarith [hz.2.1]
    have hθ_hi : θ ≤ -(Real.pi / 2) := by dsimp only [θ]; linarith [hz.1]
    have hcos0 : Real.cos θ ≤ 0 := by
      have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -θ) (by linarith) (by linarith); rwa [Real.cos_neg] at this
    have hsin0 : Real.sin θ ≤ 0 := by
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -θ) (by linarith [Real.pi_pos]) (by linarith)
      rw [Real.sin_neg] at this; linarith
    have hu_pos : 0 < s := by dsimp only [s]; linarith [hz.1]
    have hu_n : ‖s⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hv_n : ‖(r_end + rad * Real.sin θ) • s31cCircleIso false s_p 0 (s⁻¹ • (euc4ToEuc2Prod z).1)‖ =
        r_end + rad * Real.sin θ := by
      rw [norm_smul, s31cCircleIso_norm, hu_n, mul_one, Real.norm_of_nonneg (by dsimp only [r_end, R_1]; nlinarith [Real.neg_one_le_sin θ])]
    refine ⟨3 / 8 + R_1 + rad * Real.cos θ, 0 + δ_tor * w 0,
      (r_end + rad * Real.sin θ) • s31cCircleIso false s_p 0 (s⁻¹ • (euc4ToEuc2Prod z).1),
      by dsimp only [R_1]; nlinarith [Real.neg_one_le_cos θ], by nlinarith,
      by rw [zero_add, abs_mul, abs_of_pos hδtor0]; exact mul_le_of_le_one_right hδtor0.le hw0,
      by rw [hv_n]; dsimp only [r_end, R_1]; nlinarith [Real.neg_one_le_sin θ],
      by rw [hv_n]; nlinarith,
      fun hlt => by
        rw [hv_n]
        have hsin_neg : Real.sin θ < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (x := -θ) (by dsimp only [θ, s]; linarith [Real.pi_pos]) (by dsimp only [θ, s]; linarith)
          rw [Real.sin_neg] at this; linarith
        nlinarith,
      hΦ3_ev z hz⟩
  obtain ⟨T3, hT3_F⟩ := sub25ChildAGlue_lift_torus_annulus J t hU3_op hU3_sub hΦ3_cd hΦ3_bij hΦ3_inj
    (by rintro _ ⟨z, hz, rfl⟩; obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ3_coords z hz
        rw [hEq]; exact (hPtClear h1 (by linarith) (by linarith) h4 h5).1)
  -- 4. Join `T1 + T2 → L₁₂` in `B₁₂`, then `L₁₂ + T3 → L₁₃` in `B₂₃`:
  let B₁₂ := cdx25B2_torusOpenBox (α_ex - 3 * R_1 / 2) (α_ex - R_1 / 2) (-(2 * δ_tor)) (2 * δ_tor) (1 + e) r_end
  have hB12_V : B₁₂ ⊆ J.D.V.V_inj t := fun z hz => by
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
    exact (hPtClear (by linarith) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩) h5.le h6.le).1
  have hSeam12 (q : attachingRegion) : T1.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = T2.F (handleToEuc4 q.1) := by
    rw [hT1_F, hT2_F]; simp only [Function.comp_apply]; rw [hΦ1_out q, hΦ2_in q]
    congr 1; congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]
    · congr 1; simp [r_low, Real.sin_neg]; ring
  have hSep12 : Disjoint (T1.F '' cdx25B_openAnnulus) (T2.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz1, rfl⟩ ⟨z₂, hz2, hEq⟩
    obtain ⟨α₁, ψ₁, v₁, _, ha1h, hp1, hv1l, hv1h, hgt, hE1⟩ := hΦ1_coords z₁ ⟨hz1.1, hz1.2.1.le, hz1.2.2⟩
    obtain ⟨α₂, ψ₂, v₂, _, ha2h, hp2, hv2l, hv2h, _, hE2⟩ := hΦ2_coords z₂ hz2
    rw [hT1_F, hT2_F] at hEq; simp only [Function.comp_apply] at hEq
    have hz1V := (hPtClear (by linarith) ha1h (by linarith) hv1l hv1h).1
    have hz2V := (hPtClear (by linarith) (by linarith) (by linarith) hv2l hv2h).1
    have hEq' := J.D.V.hVinj_inj t (hE2 ▸ hz2V) (hE1 ▸ hz1V) hEq
    rw [hE1, hE2] at hEq'
    have hc := cdx25B2_merChart_eq_coords (by linarith) (by linarith) (by linarith [hδ_ns.trans ((min_le_left _ _).trans (min_le_right _ _))])
      (by dsimp only [r_end] at *; linarith) (by linarith) (by linarith) (by linarith [hδ_ns.trans ((min_le_left _ _).trans (min_le_right _ _))])
      (by dsimp only [r_end] at *; linarith) hEq'
    linarith [hgt hz1.2.1, hc.1]
  have hRm12 (q : attachingRegion) : T2.F (handleToEuc4 q.1) ∈ (S1.t t.1).torusMap t.2.1 '' B₁₂ := by
    rw [hT2_F]; simp only [Function.comp_apply]; rw [hΦ2_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hr := abs_le.mp (hσ_abs (q.1.2.1 1) hw1)
    have hψ : |0 + δ_tor * q.1.2.1 0| ≤ δ_tor := by rw [zero_add, abs_mul, abs_of_pos hδtor0]; exact mul_le_of_le_one_right hδtor0.le hw0
    have hvn : ‖(r_low + σ_a * δ_tor * q.1.2.1 1) • s31cCircleIso false s_p 0 q.1.1.1‖ = r_low + σ_a * δ_tor * q.1.2.1 1 := by
      rw [norm_smul, s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one,
        Real.norm_of_nonneg (by dsimp only [r_low, r_end, R_1]; linarith)]
    refine ⟨_, cdx25B2_mem_torusOpenBox (by linarith) (by linarith)
      (by linarith [hδ_ns.trans ((min_le_left _ _).trans (min_le_right _ _))]) (by rw [hvn]; dsimp only [r_low, r_end, R_1]; linarith)
      (by linarith) (by linarith) (by linarith [(abs_le.mp hψ).1]) (by linarith [(abs_le.mp hψ).2])
      (by rw [hvn]; dsimp only [r_low, r_end, R_1]; linarith) (by rw [hvn]; dsimp only [r_low, r_end, R_1]; linarith), rfl⟩
  obtain ⟨L₁₂, hL12_in, hL12_out, hL12_cl, hL12_op⟩ :=
    cdx25B2_join_annuli T1 T2 (sub25ChildAGlue_openTorusBox_isOpen J t hB12_V) hSeam12 hSep12 hRm12
  let B₂₃ := cdx25B2_torusOpenBox (3 / 8 + R_1 / 2) (3 / 8 + 3 * R_1 / 2) (-(2 * δ_tor)) (2 * δ_tor) (1 + e) r_end
  have hB23_V : B₂₃ ⊆ J.D.V.V_inj t := fun z hz => by
    obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
    exact (hPtClear (by linarith) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩) h5.le h6.le).1
  have hSeam23 (q : attachingRegion) : L₁₂.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = T3.F (handleToEuc4 q.1) := by
    rw [hL12_out q, hT2_F, hT3_F]; simp only [Function.comp_apply]; rw [hΦ2_out q, hΦ3_in q]
    congr 1; congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
    · ext i; fin_cases i <;> simp [Real.cos_neg, Real.sin_neg]
    · congr 1; simp [r_low, Real.sin_neg]; ring
  have hL12_op_gt : ∀ y ∈ L₁₂.F '' cdx25B_openAnnulus, ∃ (α ψ : ℝ) (v : Euc 2),
      3 / 8 + R_1 < α ∧ α ≤ α_ex + δ_tor ∧ |ψ| ≤ 2 * δ_tor ∧ 1 + e ≤ ‖v‖ ∧ ‖v‖ ≤ r_end ∧
      y = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := by
    intro y hy
    rcases hL12_op hy with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ1_coords z hz
      exact ⟨α, ψ, v, by dsimp only [R_1]; linarith, h2, by linarith, h4, h5, by rw [hT1_F]; simp [hEq]⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
      exact ⟨α, ψ, v, by dsimp only [R_1]; linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, h5.le, h6.le, rfl⟩
    · obtain ⟨α, ψ, v, _, h2, h3, h4, h5, hgt, hEq⟩ := hΦ2_coords z ⟨hz.1, hz.2.1.le, hz.2.2⟩
      exact ⟨α, ψ, v, hgt hz.2.1, by linarith, by linarith, h4, h5, by rw [hT2_F]; simp [hEq]⟩
  have hSep23 : Disjoint (L₁₂.F '' cdx25B_openAnnulus) (T3.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro y hy1 ⟨z₃, hz3, hEq⟩
    obtain ⟨α₁, ψ₁, v₁, h1, h2, h3, h4, h5, hy1Eq⟩ := hL12_op_gt y hy1
    obtain ⟨α₃, ψ₃, v₃, ha3l, ha3h, hp3, hv3l, hv3h, _, hE3⟩ := hΦ3_coords z₃ hz3
    rw [hT3_F] at hEq; simp only [Function.comp_apply] at hEq
    have hEq' := J.D.V.hVinj_inj t (hE3 ▸ (hPtClear ha3l (by linarith) (by linarith) hv3l hv3h).1)
      (hPtClear (by linarith) h2 h3 h4 h5).1 (hEq.trans hy1Eq)
    rw [hE3] at hEq'
    have hc := cdx25B2_merChart_eq_coords (by linarith) (by linarith) (by linarith [hδ_ns.trans ((min_le_left _ _).trans (min_le_right _ _))])
      (by dsimp only [r_end] at *; linarith) (by linarith) (by linarith) (by linarith [hδ_ns.trans ((min_le_left _ _).trans (min_le_right _ _))])
      (by dsimp only [r_end] at *; linarith) hEq'
    linarith [hc.1]
  have hRm23 (q : attachingRegion) : T3.F (handleToEuc4 q.1) ∈ (S1.t t.1).torusMap t.2.1 '' B₂₃ := by
    rw [hT3_F]; simp only [Function.comp_apply]; rw [hΦ3_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hr := abs_le.mp (hσ_abs (q.1.2.1 1) hw1)
    have hψ : |0 + δ_tor * q.1.2.1 0| ≤ δ_tor := by rw [zero_add, abs_mul, abs_of_pos hδtor0]; exact mul_le_of_le_one_right hδtor0.le hw0
    have hvn : ‖(r_end + (R_1 + -σ_a * δ_tor * q.1.2.1 1) * Real.sin (-(Real.pi / 2))) • s31cCircleIso false s_p 0 q.1.1.1‖ =
        r_low + σ_a * δ_tor * q.1.2.1 1 := by
      rw [Real.sin_neg, Real.sin_pi_div_two, norm_smul, s31cCircleIso_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one,
        show r_end + (R_1 + -σ_a * δ_tor * q.1.2.1 1) * (-1) = r_low + σ_a * δ_tor * q.1.2.1 1 by dsimp only [r_low]; ring,
        Real.norm_of_nonneg (by dsimp only [r_low, r_end, R_1]; linarith)]
    refine ⟨_, cdx25B2_mem_torusOpenBox (by simp [Real.cos_neg]; linarith) (by simp [Real.cos_neg]; linarith [Real.pi_gt_three])
      (by linarith [hδ_ns.trans ((min_le_left _ _).trans (min_le_right _ _))]) (by rw [hvn]; dsimp only [r_low, r_end, R_1]; linarith)
      (by simp [Real.cos_neg]; linarith) (by simp [Real.cos_neg]; linarith)
      (by linarith [(abs_le.mp hψ).1]) (by linarith [(abs_le.mp hψ).2])
      (by rw [hvn]; dsimp only [r_low, r_end, R_1]; linarith) (by rw [hvn]; dsimp only [r_low, r_end, R_1]; linarith), rfl⟩
  obtain ⟨L₁₃, hL13_in', hL13_out', hL13_cl, hL13_op⟩ :=
    cdx25B2_join_annuli L₁₂ T3 (sub25ChildAGlue_openTorusBox_isOpen J t hB23_V) hSeam23 hSep23 hRm23
  -- 5. Extract unified coordinate characterization of `L₁₃ '' annulus` & `L₁₃ '' openAnnulus`:
  have hL13_cl_pt (y : M) (hy : y ∈ L₁₃.F '' cdx25B_annulus) : ∃ (α ψ : ℝ) (v : Euc 2),
      1 / 4 ≤ α ∧ α ≤ α_ex + δ_tor ∧ |ψ| ≤ 2 * δ_tor ∧ 1 + e ≤ ‖v‖ ∧ ‖v‖ ≤ r_end ∧
      y = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := by
    rcases hL13_cl hy with (hy12 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · rcases hL12_cl hy12 with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ1_coords z hz
        exact ⟨α, ψ, v, by linarith, h2, by linarith, h4, h5, by rw [hT1_F]; simp [hEq]⟩
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
        exact ⟨α, ψ, v, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, h5.le, h6.le, rfl⟩
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ2_coords z hz
        exact ⟨α, ψ, v, by linarith, by linarith, by linarith, h4, h5, by rw [hT2_F]; simp [hEq]⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
      exact ⟨α, ψ, v, by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, h5.le, h6.le, rfl⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ3_coords z hz
      exact ⟨α, ψ, v, h1, by linarith, by linarith, h4, h5, by rw [hT3_F]; simp [hEq]⟩
  have hL13_op_pt (y : M) (hy : y ∈ L₁₃.F '' cdx25B_openAnnulus) : ∃ (α ψ : ℝ) (v : Euc 2),
      1 / 4 ≤ α ∧ α < Real.pi ∧ |ψ| < 1 / 2 ∧ 1 < ‖v‖ ∧ ‖v‖ ≤ r_end ∧ (3 / 8 + e / 8 < α ∨ ‖v‖ < r_end) ∧
      s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈ J.D.V.V_inj t ∧
      y = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))) := by
    have hψ_half : 2 * δ_tor < 1 / 2 := by linarith [hδ_ns.trans ((min_le_left _ _).trans (min_le_right _ _))]
    rcases hL13_op hy with (hy12 | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · rcases hL12_cl hy12 with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ1_coords z hz
        exact ⟨α, ψ, v, by linarith, by linarith, by linarith, by linarith, h5, Or.inl (by dsimp only [R_1]; linarith),
          (hPtClear (by linarith) h2 (by linarith) h4 h5).1, by rw [hT1_F]; simp [hEq]⟩
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
        exact ⟨α, ψ, v, by linarith, by linarith, by linarith [abs_lt.mpr ⟨h3, h4⟩], by linarith, h6.le,
          Or.inl (by dsimp only [R_1]; linarith), (hPtClear (by linarith) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩) h5.le h6.le).1, rfl⟩
      · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, _, hEq⟩ := hΦ2_coords z hz
        exact ⟨α, ψ, v, by linarith, by linarith, by linarith, by linarith, h5, Or.inl (by dsimp only [R_1]; linarith),
          (hPtClear (by linarith) (by linarith) (by linarith) h4 h5).1, by rw [hT2_F]; simp [hEq]⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, h6, rfl⟩ := cdx25B2_torusOpenBox_elim hz
      exact ⟨α, ψ, v, by linarith, by linarith, by linarith [abs_lt.mpr ⟨h3, h4⟩], by linarith, h6.le,
        Or.inl (by dsimp only [R_1] at h1; linarith),
        (hPtClear (by linarith) (by linarith) (abs_le.mpr ⟨by linarith, by linarith⟩) h5.le h6.le).1, rfl⟩
    · obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, hlt, hEq⟩ := hΦ3_coords z ⟨hz.1, hz.2.1.le, hz.2.2⟩
      exact ⟨α, ψ, v, h1, by linarith, by linarith, by linarith, h5, Or.inr (hlt hz.2.1),
        (hPtClear h1 (by linarith) (by linarith) h4 h5).1, by rw [hT3_F]; simp [hEq]⟩
  exact ⟨{
    e := e, r_end := r_end, qdist := qdist, δ_tor := δ_tor
    he0 := he0, he_mu := he_mu, he_64 := he_64, hrend_eq := rfl
    hδtor0 := hδtor0, hδtor_R1 := by dsimp only [R_1] at hδ_R1; linarith
    hδtor_R3 := hδ_R3, hδtor_σ := hδ_σ, hδtor_τm := hδ_τm, SB := SB, L₁₃ := L₁₃
    hL13_in := fun q => by
      rw [SB.hSeam_out q, hL13_in' q, hL12_in q, hT1_F]; simp only [Function.comp_apply]; rw [hΦ1_in q]
      congr 1; congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
      · ext i; fin_cases i
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s31cSeamP0, s31cSeamL_apply, σ_a, α_ex,
            Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_zero, mul_one]
          cases (J.D.GN.glued p).sgnV1 <;> simp <;> ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s31cSeamP0, s31cSeamL_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      · rw [s31cCircleIso_zero]; simp [Real.sin_zero]
    hL13_out := fun q => by
      rw [hL13_out' q, hT3_F]; simp only [Function.comp_apply]; rw [hΦ3_out q]
      congr 1; congr 1; apply congrArg euc2ProdToEuc4; apply Prod.ext
      · ext i; fin_cases i
        · simp only [Matrix.cons_val_zero, show -(Real.pi / 2) + -(Real.pi / 2) = -Real.pi by ring,
            Real.cos_neg, Real.cos_pi]; ring
        · simp only [Matrix.cons_val_one]; ring
      · congr 1; simp only [show -(Real.pi / 2) + -(Real.pi / 2) = -Real.pi by ring, Real.sin_neg, Real.sin_pi]; ring
    hL13_room := fun y hy => by obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := hL13_cl_pt y hy; exact (hPtClear h1 h2 h3 h4 h5).2.1
    hL13_car := Set.disjoint_left.mpr fun y hy => by obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := hL13_cl_pt y hy; exact (hPtClear h1 h2 h3 h4 h5).2.2.1
    hL13_exact := Set.disjoint_left.mpr fun y hy => by obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := hL13_cl_pt y hy; exact (hPtClear h1 h2 h3 h4 h5).2.2.2.1
    hL13_sph := Set.disjoint_left.mpr fun y hy => by obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := hL13_cl_pt y hy; exact (hPtClear h1 h2 h3 h4 h5).2.2.2.2.1
    hL13_Aflip := Set.disjoint_left.mpr fun y hy => by obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := hL13_cl_pt y hy; exact (hPtClear h1 h2 h3 h4 h5).2.2.2.2.2.1
    hL13_exit := Set.disjoint_left.mpr fun y hy => by obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := hL13_cl_pt y hy; exact (hPtClear h1 h2 h3 h4 h5).2.2.2.2.2.2.1
    hL13_Eseam_op := (Set.disjoint_left.mpr fun y hy => by obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := hL13_cl_pt y hy; exact (hPtClear h1 h2 h3 h4 h5).2.2.2.2.2.2.2).symm
    hL13_coords := fun y hy => by
      obtain ⟨α, ψ, v, h1, h2, h3, h4, h5, rfl⟩ := hL13_cl_pt y hy
      exact ⟨α, ψ, v, h1, by linarith, by linarith [hδ_ns.trans ((min_le_left _ _).trans (min_le_right _ _))],
        by linarith, h5, (hPtClear h1 h2 h3 h4 h5).1, rfl⟩
    hL13_open_coords := hL13_op_pt }⟩

end Leg123

#print axioms Poincare4DModern.Core.sub25ChildAGlue_openTorusBox_isOpen
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_leg123

end Poincare4DModern.Core
