import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_05B2_JointEndpoints4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_35_StrictBaseExternalClear4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 06B1: Seam Cone-Slice & Box Clearances
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_06B1_SeamConeAndClear4D`)

Defines the open convex cone-slice `sub25SeamConeSlice` and proves the modular clearance lemmas
for any subset of `F_base '' W_all` inside `childBAnnProdBox a_s d_box (1 + d_box)`:
1. Retained-base clearance (`sub25ChildAGlue_coneSlice_clear_ret`).
2. Own-torus clearance (`sub25ChildAGlue_coneSlice_clear_ownTor`).
3. Direct-child carrier clearance (`sub25ChildAGlue_seamBox_clear_carrier`).
4. Exact-core + Whitney obstacle clearance (`sub25ChildAGlue_seamBox_clear_exact`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical RealInnerProductSpace

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Open Convex Cone-Slice -/

/-- Open convex cone-slice `H_out ⊆ Metric.ball a d_box` with `(1/4)‖u - a‖ - ⟨u - a, z⟩ < η`. -/
def sub25SeamConeSlice (a : Euc 2) (z : BoundaryS1) (d_box η : ℝ) : Set (Euc 2) :=
  Metric.ball a d_box ∩ {u : Euc 2 | (1 / 4 : ℝ) * ‖u - a‖ - inner ℝ (u - a) z.1 < η}

theorem sub25SeamConeSlice_isOpen (a : Euc 2) (z : BoundaryS1) (d_box η : ℝ) :
    IsOpen (sub25SeamConeSlice a z d_box η) :=
  Metric.isOpen_ball.inter
    (isOpen_lt
      ((continuous_const.mul (continuous_id.sub continuous_const).norm).sub
        ((continuous_id.sub continuous_const).inner continuous_const))
      continuous_const)

theorem sub25SeamConeSlice_convex (a : Euc 2) (z : BoundaryS1) (d_box η : ℝ) :
    Convex ℝ (sub25SeamConeSlice a z d_box η) := by
  refine (convex_ball a d_box).inter ?_
  intro u₁ hu₁ u₂ hu₂ t₁ t₂ ht₁ ht₂ hsum
  change (1 / 4 : ℝ) * ‖(t₁ • u₁ + t₂ • u₂) - a‖ - inner ℝ ((t₁ • u₁ + t₂ • u₂) - a) z.1 < η
  have hdec : (t₁ • u₁ + t₂ • u₂) - a = t₁ • (u₁ - a) + t₂ • (u₂ - a) := by
    calc (t₁ • u₁ + t₂ • u₂) - a = (t₁ • u₁ + t₂ • u₂) - (t₁ + t₂) • a := by rw [hsum, one_smul]
      _ = t₁ • (u₁ - a) + t₂ • (u₂ - a) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hnorm : ‖(t₁ • u₁ + t₂ • u₂) - a‖ ≤ t₁ * ‖u₁ - a‖ + t₂ * ‖u₂ - a‖ := by
    rw [hdec]
    calc ‖t₁ • (u₁ - a) + t₂ • (u₂ - a)‖ ≤ ‖t₁ • (u₁ - a)‖ + ‖t₂ • (u₂ - a)‖ := norm_add_le _ _
      _ = t₁ * ‖u₁ - a‖ + t₂ * ‖u₂ - a‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁, Real.norm_of_nonneg ht₂]
  have hin : inner ℝ ((t₁ • u₁ + t₂ • u₂) - a) z.1 =
      t₁ * inner ℝ (u₁ - a) z.1 + t₂ * inner ℝ (u₂ - a) z.1 := by
    rw [hdec, inner_add_left, inner_smul_left, inner_smul_left]; simp
  have hcomb : t₁ * ((1 / 4 : ℝ) * ‖u₁ - a‖ - inner ℝ (u₁ - a) z.1) +
      t₂ * ((1 / 4 : ℝ) * ‖u₂ - a‖ - inner ℝ (u₂ - a) z.1) < η := by
    have hpos : 0 < t₁ ∨ 0 < t₂ := by by_contra h; push Not at h; linarith
    rcases hpos with h1 | h2
    · have ha := mul_lt_mul_of_pos_left hu₁ h1
      have hb := mul_le_mul_of_nonneg_left (le_of_lt hu₂) ht₂
      linarith [show t₁ * η + t₂ * η = η by linear_combination η * hsum]
    · have ha := mul_le_mul_of_nonneg_left (le_of_lt hu₁) ht₁
      have hb := mul_lt_mul_of_pos_left hu₂ h2
      linarith [show t₁ * η + t₂ * η = η by linear_combination η * hsum]
  rw [hin]; linarith

theorem sub25SeamConeSlice_mem_of_norm {a : Euc 2} {z : BoundaryS1} {d_box η : ℝ}
    (hη_box : η < d_box) {u : Euc 2} (hu : ‖u - a‖ < η / 2) :
    u ∈ sub25SeamConeSlice a z d_box η := by
  have hη0 : 0 < η := by linarith [norm_nonneg (u - a)]
  have hin : |inner ℝ (u - a) z.1| ≤ ‖u - a‖ := by
    calc |inner ℝ (u - a) z.1| ≤ ‖u - a‖ * ‖z.1‖ := abs_real_inner_le_norm _ _
      _ = ‖u - a‖ := by rw [norm_eq_one_of_boundaryS1 z, mul_one]
  refine ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith), ?_⟩
  linarith [(abs_le.mp hin).1]

theorem sub25SeamConeSlice_inner_gt {a : Euc 2} {z : BoundaryS1} {d_box η : ℝ}
    {u : Euc 2} (hu : u ∈ sub25SeamConeSlice a z d_box η) :
    -η < inner ℝ (u - a) z.1 := by
  have h : (1 / 4 : ℝ) * ‖u - a‖ - inner ℝ (u - a) z.1 < η := hu.2
  linarith [norm_nonneg (u - a)]

theorem sub25SeamConeSlice_exitBall_sub {a a_exit : Euc 2} {z : BoundaryS1}
    {d_box η src δ_out : ℝ} (hη0 : 0 < η) (hsrc0 : 0 < src) (hsrc_box : src < d_box / 2)
    (hExit : Metric.closedBall a_exit δ_out ⊆ Metric.ball (a + src • z.1) (src / 4)) :
    Metric.closedBall a_exit δ_out ⊆ sub25SeamConeSlice a z d_box η := by
  intro u hu
  have hmem : dist u (a + src • z.1) < src / 4 := Metric.mem_ball.mp (hExit hu)
  let w := u - (a + src • z.1)
  have hw : ‖w‖ < src / 4 := by simpa [w, dist_eq_norm] using hmem
  have hdec : u - a = src • z.1 + w := by dsimp only [w]; abel
  have hnorm : ‖u - a‖ < (5 / 4 : ℝ) * src := by
    rw [hdec]
    calc ‖src • z.1 + w‖ ≤ ‖src • z.1‖ + ‖w‖ := norm_add_le _ _
      _ = src + ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg hsrc0.le, norm_eq_one_of_boundaryS1 z, mul_one]
      _ < (5 / 4 : ℝ) * src := by linarith
  have hin : (3 / 4 : ℝ) * src < inner ℝ (u - a) z.1 := by
    have hw_in : |inner ℝ w z.1| ≤ ‖w‖ := by
      calc |inner ℝ w z.1| ≤ ‖w‖ * ‖z.1‖ := abs_real_inner_le_norm _ _
        _ = ‖w‖ := by rw [norm_eq_one_of_boundaryS1 z, mul_one]
    rw [hdec, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_one_of_boundaryS1 z]
    simp only [one_pow, mul_one, conj_trivial]
    linarith [(abs_le.mp hw_in).1, hw]
  refine ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith), ?_⟩
  change (1 / 4 : ℝ) * ‖u - a‖ - inner ℝ (u - a) z.1 < η
  linarith

/-! ## Section 2: Seam-Box & Cone-Slice Clearances -/

section Clearances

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

/-- Any subset of `childBAnnProdBox` with `1 < ‖v‖` avoids `S1.B.swarmRetainedBase S1.ρ t.1`. -/
theorem sub25ChildAGlue_coneSlice_clear_ret
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j)
    {W : Set Euc4}
    (hW_box : W ⊆ childBAnnProdBox (sub25EP_a J x j) EP.d_box (1 + EP.d_box))
    (hW_gt1 : ∀ z ∈ W, 1 < ‖(euc4ToEuc2Prod z).2‖) :
    Disjoint ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) '' W)
      (S1.B.swarmRetainedBase S1.ρ (sub25EP_t J x j).1) := by
  rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨q, ⟨hp, hret, rfl⟩, hEq⟩
  have hq_nat : handleToEuc4 hp ∈ EP.U_nat := by
    have h1 : handleToEuc4 hp ∈ cdx25B_nativeRetProduct (S1 := S1) (sub25EP_t J x j).1 1 :=
      ⟨(hp.1.1, hp.2.1), ⟨⟨mem_closedBall_zero_iff.mp hp.1.2, hret⟩, hp.2.2⟩, rfl⟩
    exact ((Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [EP.Sph.hε_pos])))).trans EP.hU_ret) h1
  have hzq := EP.hU_inj (EP.hBox_U (hW_box hz)) hq_nat hEq.symm
  have hv1 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
    rw [hzq]; simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp hp.2.2
  linarith [hW_gt1 z hz]

/-- Any subset of `childBAnnProdBox` with `u ∈ sub25SeamConeSlice` and `1 + e < ‖v‖` (where
`η_cut ≤ (c_Au / (16 * M_Tu)) * e`) avoids the own Stage-1 `modelPuncturedTorus4D`. -/
theorem sub25ChildAGlue_coneSlice_clear_ownTor
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j)
    {e η_cut : ℝ} (he0 : 0 < e) (hη0 : 0 < η_cut)
    (hη_Au : η_cut ≤ (EP.c_Au / (16 * EP.M_Tu)) * e)
    {W : Set Euc4}
    (hW_box : W ⊆ childBAnnProdBox (sub25EP_a J x j) EP.d_box (1 + EP.d_box))
    (hW_cone : ∀ z ∈ W, (euc4ToEuc2Prod z).1 ∈ sub25SeamConeSlice (sub25EP_a J x j) (sub25EP_z J x j) EP.d_box η_cut)
    (hW_rad : ∀ z ∈ W, 1 + e < ‖(euc4ToEuc2Prod z).2‖) :
    Disjoint ((S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) '' W)
      ((S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1 '' modelPuncturedTorus4D) := by
  let a_s := sub25EP_a J x j
  let z_s := sub25EP_z J x j
  have hMTu0 : 0 < EP.M_Tu := by linarith [EP.hMTu1]
  rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hwMod, hEq⟩
  by_cases hNear : w ∈ s31cMerTubeChart4D false ''
      {q : Euc4 | ‖euc4FstCLM q - s31cSeamP0‖ < EP.δ_near ∧ ‖euc4SndCLM q‖ < 1 + EP.ε_near}
  · rcases hNear with ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hv_lt2 : ‖euc4SndCLM q‖ < 2 := by linarith [hq2, EP.hεnear_le_u, EP.hεu_le]
    have hv_c (i : Fin 2) : |(euc4SndCLM q) i| < 2 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i).trans_lt hv_lt2
    have hq_v1 : ‖euc4SndCLM q‖ ≤ 1 := by
      rcases hwMod with ⟨⟨⟨θ₀, φ₀⟩, w₀⟩, _, hw_eq⟩
      have hI1 := torusThickInv_leftInverse (norm_eq_one_of_boundaryS1 θ₀) (norm_eq_one_of_boundaryS1 φ₀)
        (mem_closedBall_zero_iff.mp w₀.2)
      have hI2 := torusThickInv_leftInverse_open
        (θ := rotAngle2D (q 0) torusAntiE0) (φ := rotAngle2D (q 1) torusBaseE0)
        (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hv_c 0) (hv_c 1)
      have hch : s31cMerTubeChart4D false q =
          torusThickMap (rotAngle2D (q 0) torusAntiE0) (rotAngle2D (q 1) torusBaseE0) (euc4SndCLM q) := by
        have hqeq : q = euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, q 1], euc4SndCLM q) := by ext i; fin_cases i <;> rfl
        conv_lhs => rw [hqeq]; rw [s31cMerTubeChart4D_apply]; rfl
      have hv_eq : w₀.1 = euc4SndCLM q := by rw [← hI1.2.2.1, ← hI2.2.2.1, hw_eq, hch]
      rw [← hv_eq]; exact mem_closedBall_zero_iff.mp w₀.2
    have hq_Wtr : q ∈ EP.Wtr := EP.hBox_u_Wtr ⟨hq1.le.trans EP.hδnear_le_u, hq2.le.trans (by linarith [EP.hεnear_le_u])⟩
    have hTcompat := EP.hTtr_compat q hq_Wtr
    have hz_eq : z = EP.Ttr q := EP.hU_inj (EP.hBox_U (hW_box hz)) hTcompat.1 (hEq.symm.trans hTcompat.2.symm)
    have hq_euc : q = euc2ProdToEuc4 (euc4FstCLM q, euc4SndCLM q) := (euc2ProdToEuc4_euc4ToEuc2Prod q).symm
    have hCone := sub25ChildAGlue_seam_modelTorus_cone_bound EP.hδu0 EP.hδu_le EP.hεu0 EP.hcAu0 EP.hMTu1
      EP.hWtr_open EP.hBox_u_Wtr EP.hTtr_cd EP.hTtr_seam EP.hBd_u EP.hLip_u EP.hAT_low_u
      (fun v hv => (EP.hTtr_jac v hv).1) (fun v hv => (EP.hTtr_jac v hv).2.2.1)
      (fun v hv => (EP.hTtr_jac v hv).2.2.2) (hq1.le.trans EP.hδnear_le_u) (hq1.le.trans EP.hδnear_le_cA) hq_v1
      (by rwa [← hq_euc])
    rw [← hq_euc, ← hz_eq] at hCone
    have hz_cone := hW_cone z hz
    have hz_rad := hW_rad z hz
    by_cases hSmallU : ‖(euc4ToEuc2Prod z).1 - a_s‖ ≤ 8 * η_cut
    · have hq_e : EP.M_Tu * ‖euc4FstCLM q - s31cSeamP0‖ ≤ e := by
        have h2 : 8 * η_cut ≤ (EP.c_Au / (2 * EP.M_Tu)) * e := by
          have hdiv : EP.c_Au / (16 * EP.M_Tu) * 8 = EP.c_Au / (2 * EP.M_Tu) := by field_simp; ring
          nlinarith [hη_Au, hdiv]
        have h1 : (EP.c_Au / 2) * ‖euc4FstCLM q - s31cSeamP0‖ ≤ (EP.c_Au / (2 * EP.M_Tu)) * e :=
          hCone.1.trans (hSmallU.trans h2)
        have h4 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * EP.M_Tu)).mp
          (show (EP.c_Au / 2) * ‖euc4FstCLM q - s31cSeamP0‖ ≤ EP.c_Au * e / (2 * EP.M_Tu) by
            simpa [div_mul_eq_mul_div] using h1)
        nlinarith [EP.hcAu0]
      linarith [hCone.2.1]
    · push Not at hSmallU
      let C_cone := 20 * EP.M_Tu / EP.c_Au ^ 2
      have hC0 : 0 < C_cone := by positivity
      have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1 - a_s‖ := lt_trans (by positivity) hSmallU
      have hu_box : ‖(euc4ToEuc2Prod z).1 - a_s‖ < EP.d_box := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz_cone.1
      have hq_sq : 5 * EP.M_Tu * ‖euc4FstCLM q - s31cSeamP0‖ ^ 2 ≤ C_cone * ‖(euc4ToEuc2Prod z).1 - a_s‖ ^ 2 := by
        have h1 : (EP.c_Au / 2) ^ 2 * ‖euc4FstCLM q - s31cSeamP0‖ ^ 2 ≤ ‖(euc4ToEuc2Prod z).1 - a_s‖ ^ 2 := by
          nlinarith [hCone.1, norm_nonneg (euc4FstCLM q - s31cSeamP0), EP.hcAu0]
        have h2 : ‖euc4FstCLM q - s31cSeamP0‖ ^ 2 ≤ (4 / EP.c_Au ^ 2) * ‖(euc4ToEuc2Prod z).1 - a_s‖ ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos EP.hcAu0)]; linarith
        have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 5 * EP.M_Tu)
        convert h3 using 1; dsimp only [C_cone]; ring
      have hCu : C_cone * ‖(euc4ToEuc2Prod z).1 - a_s‖ < 1 / 16 := by
        have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * C_cone)).mp (hu_box.trans EP.hdbox_cone)
        linarith
      have hIn_lo : (1 / 8 : ℝ) * ‖(euc4ToEuc2Prod z).1 - a_s‖ < inner ℝ ((euc4ToEuc2Prod z).1 - a_s) z_s.1 := by
        have := hz_cone.2; dsimp only [sub25SeamConeSlice] at this; linarith
      nlinarith [hCone.2.2, hq_sq, hCu, hIn_lo, hu_pos]
  · exact Set.disjoint_left.mp EP.hBox_ownAway ⟨z, hW_box hz, rfl⟩ ⟨w, ⟨hwMod, hNear⟩, hEq.symm⟩

/-- Carrier clearance `cdxUltra25_directChildCarrierObs J.D.B x` for any set `S` contained in the
seam box that also avoids own retained base and own Stage-1 `modelPuncturedTorus4D`. -/
theorem sub25ChildAGlue_seamBox_clear_carrier
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j)
    {S : Set M}
    (hS_box : S ⊆ (S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) ''
      childBAnnProdBox (sub25EP_a J x j) EP.d_box (1 + EP.d_box))
    (hS_ret : Disjoint S (S1.B.swarmRetainedBase S1.ρ (sub25EP_t J x j).1))
    (hS_ownTor : Disjoint S ((S1.t (sub25EP_t J x j).1).torusMap (sub25EP_t J x j).2.1 '' modelPuncturedTorus4D)) :
    Disjoint S (cdxUltra25_directChildCarrierObs J.D.B x) := by
  let t := sub25EP_t J x j
  have hFixed : Disjoint S (cdx25B2_seamFixedObs J.D.B t.1 EP.Sph) := EP.hBox_fixed.mono_left hS_box
  have hFixedA : Disjoint S
      (((cdx25B_carrierFixedObs (sep := sep) (⋃ y, (J.D.B.branch y).bodyEnv) t.1 ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv t.1) ∪
        cdx25B_carrierLocalAndCollar S1 t.1) ∪
        ⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) :=
    hFixed.mono_right subset_union_left
  have hFixedB : Disjoint S
      ((cdx25B_carrierFixedObs (sep := sep) (⋃ y, (J.D.B.branch y).bodyEnv) t.1 ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv t.1) ∪
        cdx25B_carrierLocalAndCollar S1 t.1) :=
    hFixedA.mono_right subset_union_left
  have hCF : Disjoint S (cdx25B_carrierFixedObs (sep := sep) (⋃ y, (J.D.B.branch y).bodyEnv) t.1) :=
    hFixedB.mono_right (subset_union_left.trans subset_union_left)
  have hLoc : Disjoint S (cdx25B_carrierLocalAndCollar S1 t.1) := hFixedB.mono_right subset_union_right
  have hStageF : Disjoint S (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) :=
    hFixedA.mono_right subset_union_right
  have hStage1 : Disjoint S (⋃ l, (S1.T l).stage.toThickened.thickening) := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hl : l = t.1
    · subst l; rw [S1.stage1_thickening_eq]
      refine Disjoint.union_right hS_ret (disjoint_iUnion_right.mpr fun m => ?_)
      by_cases hm : m = t.2.1
      · subst m; exact hS_ownTor
      · exact (EP.hBox_otherTor m hm).mono_left hS_box
    · exact hStageF.mono_right (Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ t.1} =>
        (S1.T m.1).stage.toThickened.thickening) ⟨l, hl⟩)
  have hAllCollars : Disjoint S (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hl : l = t.1
    · subst hl
      exact (Disjoint.union_right (hLoc.mono_right (subset_union_left.trans subset_union_right)) hS_ret).mono_right
        (cdx25B_ownCollar_sub_half_union_retained (S1 := S1) t.1)
    · exact hLoc.mono_right ((Set.subset_iUnion (fun m : {m : Qv.Q.S.κ // m ≠ t.1} =>
        Set.range (Qv.Q.S.outerCollar m.1).collarMap) ⟨l, hl⟩).trans (subset_union_right.trans subset_union_right))
  unfold cdxUltra25_directChildCarrierObs
  refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ hStage1) ?_) ?_) ?_
  · exact hCF.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))
  · exact hLoc.mono_right subset_union_left
  · exact hAllCollars.mono_right ((Set.image_subset_range _ _).trans (Set.subset_iUnion _ x.1))
  · exact hAllCollars.mono_right (Set.iUnion_subset fun l => Set.subset_iUnion _ l.1)

/-- Whitney + exact-dual-core clearance for any set `S` contained in the seam box. -/
theorem sub25ChildAGlue_seamBox_clear_exact
    (J : Sub25ChildAGlueJointBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (EP : Sub25ChildAGlueJointEndpointData J x j)
    {S : Set M}
    (hS_box : S ⊆ (S1.B.base (sub25EP_t J x j).1).F (S1.ρ (sub25EP_t J x j).1) ''
      childBAnnProdBox (sub25EP_a J x j) EP.d_box (1 + EP.d_box)) :
    Disjoint S
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  let t := sub25EP_t J x j
  have hFixedC : Disjoint S
      (cdx25B_carrierFixedObs (sep := sep) (⋃ y, (J.D.B.branch y).bodyEnv) t.1 ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv t.1) :=
    (EP.hBox_fixed.mono_left hS_box).mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))
  have hCF : Disjoint S (cdx25B_carrierFixedObs (sep := sep) (⋃ y, (J.D.B.branch y).bodyEnv) t.1) :=
    hFixedC.mono_right subset_union_left
  refine Disjoint.union_right
    (hCF.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    (disjoint_iUnion_right.mpr fun m => ?_)
  rw [cdx25B2_exactDualCore_eq (sep := sep)]
  refine Disjoint.union_right ?_
    (hCF.mono_right ((subset_union_right.trans (Set.subset_iUnion (fun l : Qv.Q.S.κ =>
      Set.range (sep.M_A1 l).disc.core ∪ Set.range (sep.M_B1 l).disc.core) m)).trans
      (subset_union_right.trans subset_union_left)))
  by_cases hm : m = t.1
  · subst hm; exact hFixedC.mono_right subset_union_right
  · exact hCF.mono_right ((Set.subset_iUnion (fun l : {l : Qv.Q.S.κ // l ≠ t.1} =>
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l.1) ⟨m, hm⟩).trans subset_union_right)

end Clearances

#print axioms Poincare4DModern.Core.sub25SeamConeSlice_convex
#print axioms Poincare4DModern.Core.sub25ChildAGlue_coneSlice_clear_ownTor
#print axioms Poincare4DModern.Core.sub25ChildAGlue_seamBox_clear_carrier
#print axioms Poincare4DModern.Core.sub25ChildAGlue_seamBox_clear_exact

end Poincare4DModern.Core
