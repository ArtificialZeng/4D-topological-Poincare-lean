/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02C2_MonotoneStage1Handoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_77_CompactGuardPass01Family4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_79_PostPass01ContactMargins4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_80_ExactNeckProjection4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_83_ActualGuardMeridianCaps4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06D1_NarrowDiscAndShrink4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C2_NarrowShellPass2A_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_02D_Pass2BFamilySep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_01A_Slot1Audit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A2_Stage0ParCapFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_03B2_Round1StepBFamily4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D

/-!
# Frontier #3 `Sub2.4` Final Seal — Module 01: Unconditional Slot-1 Closure (`k = 0`) into Untouched Frozen `hP1A_v3`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_01_UncondSlot1Closure4D`)

Unconditionally closes Frontier #3 Slot 1 (`Sub2.4`, `k = 0`) by assembling exclusively compiled
engines across the protective monotone-entry narrow-shell, compact-guard Pass 0/1, narrow-shell
Pass 2A, and convex-prefix Pass 2B tracks with ZERO edits to frozen `Inv2 = V0CanonicalInv2V3`,
`V0Sub2_5_Stage2GropeResolution_V3`, `Sub3..6`, Pillar 1B, `Frontier_Swarm_V*`, or `hP1A_v3`:

1. **`sub24Seal_exists_monotone_S1_withBounds`**: wraps `Sub24Prot_02C1.SwarmV5.sub24Prot_exists_stage1_monotone_raw`
   into `V0Stage1ClearV3_ClosedLoc` + `Sub24ProtStage1HalfwayNeck` with arbitrary `(a_req, ρ_req, δ_cap, Z_for)`.
2. **`sub24Seal_exists_monotone_S1_and_sep`**: given `(η_fill, Qv, hLift, hEx : Sub24ProtStage3Extra)`
   and arbitrary `(oc, probe, ε, hε, hεA)`, constructs ONE monotone two-shell Stage-1 handoff `S1`
   satisfying `V0Stage1ClearV3_ClosedLoc`, `Sub24ProtStage1HalfwayNeck`, AND **LITERAL**
   `Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)` (full all-parameter `hCoreDisjPar`)
   via:
   - Pre-Stage-1 spheres (`Sub24Prot_01B`) + compact guard boxes & Pass-1 classifier rooms (`Cdx24P2_71/73`),
   - Convex quarter-guard thickening `S_w` (`Cdx24P2_75`) + smooth embedded slab-disc `D_nar ⊆ U_k` (`Sub24_06D1`),
   - Exact-neck thinning (`Cdx24P2_80`) + monotone two-shell Stage-1 handoff (`Sub24Prot_02C1`),
   - Stage-0 + Step-B raw family (`Sub24_03A2`, `S24C_03B2`),
   - Pass 0 + Pass 1 (`Cdx24P2_77`, `< 3/10 * R`) → Pass 2A (`Sub24_06C2`, `< 7/20 * R`) →
     Pass 2B (`Sub24Trim_02D`, `< 2/5 * R` → literal `Extra05Round1SeparatedCapsV2`).
3. **`sub24Seal_existential_closure_uncond : Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred`**,
   **`sub24Seal_hP1A_v3_of_sub25V3`**, **`sub24Seal_hP1A_v3_of_v15_two_slots`**, and
   **`sub24Seal_hP1A_v3_of_v15_three_slots`**: eliminate Slot 1 (`Sub2.4`) completely (`k = 0`)
   from untouched frozen `Poincare4DModern.Core.hP1A_v3`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical unitInterval

/-! ## Section 1: Pure Geometric Helpers & Monotone Stage-1 Wrapper with `a_req` -/

section SealHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Elementary explicit inclusion: the narrow rotated slab around `R_0 = 5/16`, `h = 5/128`
with tolerance `δ_nar ≤ min (1/32) (d/8)` lies inside `Metric.thickening d cdx24P2ConvexQuarterGuard`. -/
private lemma sub24Seal_disc_subset_openImg (D : EmbeddedDisc2D) : D.disc ⊆ D.openImg := by
  rw [← D.maps_to]
  exact Set.image_mono (Metric.closedBall_subset_ball (by norm_num))

private lemma sub24Seal_disc_isCompact (D : EmbeddedDisc2D) : IsCompact D.disc :=
  (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
    (D.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))

private lemma sub24Seal_slab_subset_thickening {d δ_nar : ℝ}
    (hd : 0 < d) (hδ0 : 0 < δ_nar) (hδ_d : δ_nar ≤ d / 8)
    {w : Euc 2}
    (hs : ((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2 < (5 / 16 + δ_nar / 2) ^ 2)
    (hy_lo : -δ_nar < (w 0 - w 1) / 2) (hy_hi : (w 0 - w 1) / 2 < 5 / 128 + δ_nar) :
    w ∈ Metric.thickening d cdx24P2ConvexQuarterGuard := by
  set s : ℝ := (w 0 + w 1) / 2 with hs_def
  set y : ℝ := (w 0 - w 1) / 2 with hy_def
  let y₁ : ℝ := max 0 (min (5 / 128 : ℝ) y)
  have hy₁_0 : 0 ≤ y₁ := le_max_left _ _
  have hy₁_hi : y₁ ≤ 5 / 128 := max_le (by norm_num) (min_le_left _ _)
  have hy₁_sq : y₁ ^ 2 ≤ y ^ 2 := by
    by_cases h0 : y ≤ 0
    · have : y₁ = 0 := by
        dsimp only [y₁]
        rw [min_eq_right (by linarith), max_eq_left h0]
      rw [this]; nlinarith
    · by_cases h1 : y ≤ 5 / 128
      · have : y₁ = y := by
          dsimp only [y₁]
          rw [min_eq_right h1, max_eq_right (le_of_not_ge h0)]
        rw [this]
      · have : y₁ = 5 / 128 := by
          dsimp only [y₁]
          rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num)]
        rw [this]; nlinarith
  have hy_diff : |y - y₁| ≤ δ_nar := by
    rw [abs_le]
    by_cases h0 : y ≤ 0
    · have : y₁ = 0 := by
        dsimp only [y₁]
        rw [min_eq_right (by linarith), max_eq_left h0]
      rw [this]; constructor <;> linarith
    · by_cases h1 : y ≤ 5 / 128
      · have : y₁ = y := by
          dsimp only [y₁]
          rw [min_eq_right h1, max_eq_right (le_of_not_ge h0)]
        rw [this]; constructor <;> linarith
      · have : y₁ = 5 / 128 := by
          dsimp only [y₁]
          rw [min_eq_left (le_of_not_ge h1), max_eq_right (by norm_num)]
        rw [this]; constructor <;> linarith
  let A : ℝ := 5 / 16 + δ_nar / 2
  have hA_pos : 0 < A := by dsimp only [A]; linarith
  let lam : ℝ := (5 / 16 : ℝ) / A
  have hlam0 : 0 < lam := div_pos (by norm_num) hA_pos
  have hlam1 : lam ≤ 1 := (div_le_one hA_pos).mpr (by dsimp only [A]; linarith)
  have h1mlam : 1 - lam = (δ_nar / 2) / A := by
    dsimp only [lam, A]; field_simp [hA_pos.ne']; ring
  let s' : ℝ := lam * s
  let y' : ℝ := lam * y₁
  let w' : Euc 2 := WithLp.toLp 2 ![s' + y', s' - y']
  have hw'_mem : w' ∈ cdx24P2ConvexQuarterGuard := by
    refine ⟨?_, ?_, ?_⟩
    · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [w', Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hsq : (s' + y') ^ 2 + (s' - y') ^ 2 = 2 * lam ^ 2 * (s ^ 2 + y₁ ^ 2) := by
        dsimp only [s', y']; ring
      rw [hsq]
      have hlamA : lam ^ 2 * A ^ 2 = (5 / 16 : ℝ) ^ 2 := by
        dsimp only [lam]; field_simp [hA_pos.ne']
      have hsyA : s ^ 2 + y₁ ^ 2 ≤ A ^ 2 := by
        change s ^ 2 + y₁ ^ 2 ≤ (5 / 16 + δ_nar / 2) ^ 2
        linarith
      nlinarith [sq_nonneg lam]
    · simp only [w', Matrix.cons_val_zero, Matrix.cons_val_one]
      have : s' + y' - (s' - y') = 2 * (lam * y₁) := by dsimp only [y']; ring
      rw [this]; nlinarith
    · simp only [w', Matrix.cons_val_zero, Matrix.cons_val_one]
      have : s' + y' - (s' - y') = 2 * (lam * y₁) := by dsimp only [y']; ring
      rw [this]; nlinarith
  refine Metric.mem_thickening_iff.mpr ⟨w', hw'_mem, ?_⟩
  rw [dist_eq_norm]
  have hdiff_sq : ‖w - w'‖ ^ 2 = 2 * ((s - s') ^ 2 + (y - y') ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, w', Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [hs_def, hy_def]; ring
  have hs_sq : s ^ 2 ≤ A ^ 2 := by
    change s ^ 2 ≤ (5 / 16 + δ_nar / 2) ^ 2
    nlinarith [sq_nonneg y]
  have hss'_sq : (s - s') ^ 2 ≤ (δ_nar / 2) ^ 2 := by
    have h1 : s - s' = (1 - lam) * s := by dsimp only [s']; ring
    rw [h1, mul_pow, h1mlam, div_pow]
    have hmul := mul_le_mul_of_nonneg_left hs_sq (div_nonneg (sq_nonneg (δ_nar / 2)) (sq_nonneg A))
    have hcancel : (δ_nar / 2) ^ 2 / A ^ 2 * A ^ 2 = (δ_nar / 2) ^ 2 :=
      div_mul_cancel₀ _ (pow_ne_zero 2 hA_pos.ne')
    linarith
  have hyy'_abs : |y - y'| ≤ 3 * δ_nar / 2 := by
    have h1 : y - y' = (y - y₁) + (1 - lam) * y₁ := by dsimp only [y']; ring
    rw [h1]
    have h2 : |(1 - lam) * y₁| ≤ δ_nar / 2 := by
      rw [abs_of_nonneg (mul_nonneg (by linarith) hy₁_0), h1mlam]
      have hyA : y₁ ≤ A := by dsimp only [A]; linarith
      calc (δ_nar / 2) / A * y₁ ≤ (δ_nar / 2) / A * A :=
            mul_le_mul_of_nonneg_left hyA (div_nonneg (by linarith) hA_pos.le)
        _ = δ_nar / 2 := div_mul_cancel₀ _ hA_pos.ne'
    exact (abs_add_le _ _).trans (by linarith)
  have hyy'_sq : (y - y') ^ 2 ≤ (3 * δ_nar / 2) ^ 2 := by
    rw [← sq_abs (y - y')]
    nlinarith [abs_nonneg (y - y')]
  have hlt_sq : ‖w - w'‖ ^ 2 < d ^ 2 := by
    have h1 : ‖w - w'‖ ^ 2 ≤ 5 * δ_nar ^ 2 := by nlinarith
    nlinarith
  nlinarith [norm_nonneg (w - w')]

/-- Exact `V0Stage1ExtClear` radius helper matching `Sub24Prot_02C2`. -/
private lemma sub24Seal_exists_eps_ext_of_extEq
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {l : Qv.Q.S.κ} {sgn : Bool} {α ρ_par : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ_par} {hρ : ρ_par ≤ 1 / 32}
    {dom : Set Euc4} {tmap : Euc4 → M}
    (hExtEq : ∀ z ∈ torusThickOpenDom ∩ (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusOpenDom,
      (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 →
      z ∈ dom ∧ tmap z = (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap z) :
    ∃ ε_ext : ℝ, 0 < ε_ext ∧
      ∀ (θ φ : BoundaryS1) (v : Euc 2),
        ((7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2) →
        ‖v‖ < 1 + ε_ext →
        torusThickMap θ.1 φ.1 v ∈ dom ∧
        tmap (torusThickMap θ.1 φ.1 v) =
          (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap
            (torusThickMap θ.1 φ.1 v) := by
  let T := SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ
  let g : Euc 2 × Euc 2 × Euc 2 → Euc4 := fun p => torusThickMap p.1 p.2.1 p.2.2
  have hg_cont : Continuous g := by
    unfold g torusThickMap
    refine euc2ProdToEuc4CLM.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_snd)))).smul continuous_fst
    · exact (continuous_const.add (continuous_const.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_snd.comp continuous_snd)))).smul (continuous_fst.comp continuous_snd)
  let K_full : Set (Euc 2 × Euc 2 × Euc 2) :=
    Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1
  have hKfull_cpt : IsCompact K_full :=
    (isCompact_sphere (0 : Euc 2) 1).prod
      ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1))
  have hKfull_sub : K_full ⊆ g ⁻¹' T.torusOpenDom := by
    rintro ⟨θ, φ, v⟩ ⟨hθ, hφ, hv⟩
    exact T.htor_dom_full ⟨θ, φ, v, mem_sphere_zero_iff_norm.mp hθ,
      mem_sphere_zero_iff_norm.mp hφ, mem_closedBall_zero_iff.mp hv, rfl⟩
  obtain ⟨r_th, hrth_pos, hrth_sub⟩ :=
    hKfull_cpt.exists_thickening_subset_open (T.htor_open.preimage hg_cont) hKfull_sub
  refine ⟨min (r_th / 2) (1 / 8), lt_min (half_pos hrth_pos) (by norm_num), fun θ φ v hgt hv => ?_⟩
  have hv_lt_2 : ‖v‖ < 2 := by have : min (r_th / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _; linarith
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv_lt_2
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv_lt_2
  obtain ⟨h1, h2, _, hdom_thick⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  have hmem_T : torusThickMap θ.1 φ.1 v ∈ T.torusOpenDom := by
    change (θ.1, φ.1, v) ∈ g ⁻¹' T.torusOpenDom
    apply hrth_sub
    by_cases hv1le : ‖v‖ ≤ 1
    · exact Metric.self_subset_thickening hrth_pos K_full ⟨θ.2, φ.2, mem_closedBall_zero_iff.mpr hv1le⟩
    · push Not at hv1le
      have hv_pos : 0 < ‖v‖ := by linarith
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv₀_norm : ‖v₀‖ = 1 := by
        dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
          inv_mul_cancel₀ hv_pos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨(θ.1, φ.1, v₀),
        ⟨θ.2, φ.2, mem_closedBall_zero_iff.mpr hv₀_norm.le⟩, ?_⟩
      have hdist : dist (θ.1, φ.1, v) (θ.1, φ.1, v₀) = dist v v₀ := by simp [Prod.dist_eq, dist_nonneg]
      rw [hdist, dist_eq_norm, show v - v₀ = (1 - ‖v‖⁻¹) • v by dsimp only [v₀]; rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (by
          have : ‖v‖⁻¹ ≤ 1 := (inv_le_one₀ hv_pos).mpr hv1le.le; linarith),
        sub_mul, one_mul, inv_mul_cancel₀ hv_pos.ne']
      have : min (r_th / 2) (1 / 8) ≤ r_th / 2 := min_le_left _ _
      linarith
  exact hExtEq (torusThickMap θ.1 φ.1 v) ⟨hdom_thick, hmem_T⟩ (by rwa [h1, h2])

/-- **Monotone-Entry V3 Stage-1 Handoff with Arbitrary `(a_req, ρ_cap_extra, δ_cap, Z_for)`**:
Thin wrapper around compiled `Sub24Prot_02C1.SwarmV5.sub24Prot_exists_stage1_monotone_raw`
preserving arbitrary `a_req k ≤ S1.B.a k`, `(S1.ρ k).1 ≤ ρ_cap_extra k`, `(S1.δ k).1 j ≤ δ_cap k j`,
`Sub24ProtStage1HalfwayNeck`, `V0Stage1ClearV3_ClosedLoc`, pre-sphere avoidance, and `Z_for` avoidance. -/
theorem sub24Seal_exists_monotone_S1_withBounds
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (sph₀ : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift outCaps m)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (Z_extra : Set M) (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra)
    (Z_for : Qv.Q.S.κ → Set M)
    (hZfor_cl : ∀ k, IsClosed (Z_for k))
    (hZfor_whit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) (Z_for k))
    (hZfor_col : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (Z_for k))
    (a_req : Qv.Q.S.κ → ℝ) (ha_req : ∀ k, a_req k < 1 / 2)
    (ρ_cap_extra : Qv.Q.S.κ → ℝ) (hρ_cap_extra : ∀ k, 0 < ρ_cap_extra k)
    (δ_cap : ∀ k : Qv.Q.S.κ, Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ)
    (hδ_cap : ∀ k j, 0 < δ_cap k j) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearV3_ClosedLoc ε Z_extra S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      (∀ m l j, Disjoint (Set.range (sph₀ m).sphere.core) ((S1.t l).torusMap j '' modelPuncturedTorus4D)) ∧
      (∀ m l, m ≠ l → Disjoint (Set.range (sph₀ m).sphere.core) (S1.B.swarmRetainedBase S1.ρ l)) ∧
      (∀ m l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
        Disjoint (Set.range (sph₀ m).sphere.core)
          ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))) ∧
      (∀ k, a_req k ≤ S1.B.a k) ∧
      (∀ k, (S1.ρ k).1 ≤ ρ_cap_extra k) ∧
      (∀ k j, (S1.δ k).1 j ≤ δ_cap k j) ∧
      (∀ k, Disjoint
        (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
          (handleToEuc4 '' Set.univ))
        (Z_for k)) := by
  classical
  have : CompactSpace SphereS2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨ownProbe⟩ := s2b_exists_ownBaseProbe Qv hLift
  have hSph_lf : LocallyFinite fun m : Qv.Q.S.κ => Set.range (sph₀ m).sphere.core :=
    sub24Prot_preSphereCore_lf Qv hLift hEx.toFull outCaps sph₀
  let Z_ex : Set M := Z_extra ∪ ownProbe.Z_own_probe
  have hZex_cl : IsClosed Z_ex := hZ_cl.union ownProbe.hZ_closed
  have hZex_whit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_ex := fun k =>
    Disjoint.union_right (hZ_whit k) (ownProbe.hZ_whitney k)
  have hZex_col : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_ex := fun k =>
    Disjoint.union_right (hZ_col k) (ownProbe.hZ_collar k)
  let Z_sphFor (k : Qv.Q.S.κ) : Set M :=
    ⋃ m : Qv.Q.S.κ, ⋃ (_ : m ≠ k), Set.range (sph₀ m).sphere.core
  have hZsphFor_cl : ∀ k, IsClosed (Z_sphFor k) := fun k => by
    have hlf : LocallyFinite fun m : Qv.Q.S.κ =>
        ⋃ (_ : m ≠ k), Set.range (sph₀ m).sphere.core :=
      hSph_lf.subset fun m => Set.iUnion_subset fun _ => Subset.rfl
    refine hlf.isClosed_iUnion fun m => ?_
    by_cases hmk : m = k
    · simp [hmk]
    · simp [hmk, (isCompact_range (sph₀ m).sphere.core.continuous).isClosed]
  have hZsphFor_whit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) (Z_sphFor k) := fun k => by
    rw [Set.disjoint_iUnion_right]; intro m; rw [Set.disjoint_iUnion_right]; intro hmk
    exact ((sph₀ m).clear_foreignWhit k hmk).symm
  have hZsphFor_col : ∀ k, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (Z_sphFor k) := fun k => by
    rw [Set.disjoint_iUnion_right]; intro m; rw [Set.disjoint_iUnion_right]; intro _
    exact ((sph₀ m).clear_outerCollar k).symm
  let Z_comb (k : Qv.Q.S.κ) : Set M := Z_ex ∪ Z_sphFor k ∪ Z_for k
  have hBT (k : Qv.Q.S.κ) :=
    cdx24P2_exists_band_and_thin_avoids_on_closed Qv k (A := Set.univ) isClosed_univ
      ((hZex_cl.union (hZsphFor_cl k)).union (hZfor_cl k))
      (by simpa only [Set.image_univ] using
        Disjoint.union_right (Disjoint.union_right (hZex_whit k) (hZsphFor_whit k)) (hZfor_whit k))
      (Disjoint.union_right (Disjoint.union_right (hZex_col k) (hZsphFor_col k)) (hZfor_col k))
  choose a_min ρ_min_cap ha_lt hρ_pos hAvoid using hBT
  let a_eff (k : Qv.Q.S.κ) : ℝ := max (a_min k) (a_req k)
  let ρ_eff (k : Qv.Q.S.κ) : ℝ := min (ρ_min_cap k) (ρ_cap_extra k)
  let α_cap (l : Qv.Q.S.κ) : ℝ :=
    min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
        (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) / 16
  obtain ⟨S1, ha_ge, hρ_le, hδ_le, hkind, hBaseCaps, hClosedLoc, hHalfway, hSphTor, hSphLoc⟩ :=
    SwarmV5.sub24Prot_exists_stage1_monotone_raw Qv hLift hEx sph₀ hSph_lf
      α_cap (fun _ => 1 / 32) (fun l => div_pos (lt_min (hε _) (hε _)) (by norm_num)) (fun _ => by norm_num)
      a_eff (fun k => max_lt (ha_lt k) (ha_req k))
      ρ_eff (fun k => lt_min (hρ_pos k) (hρ_cap_extra k))
      δ_cap hδ_cap hZex_cl
      (fun l x _ _ => Set.disjoint_left.mp (hZex_whit l) ⟨x, rfl⟩)
  have hThinDisj : ∀ k, Disjoint
      (((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
        (handleToEuc4 '' Set.univ))
      (Z_comb k) := fun k => by
    have hA := hAvoid k (S1.B.a k) (S1.ρ k).1 ((le_max_left _ _).trans (ha_ge k)) (S1.B.a_room k).2
      (S1.ρ k).2.1 ((hρ_le k).trans (min_le_left _ _)) ((S1.ρ k).2.2.trans (S1.B.base k).ρmax_le)
    refine hA.mono_left ?_
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
    exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
  have hRetSubThin : ∀ k, S1.B.swarmRetainedBase S1.ρ k ⊆
      ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) ''
        (handleToEuc4 '' Set.univ) := fun k => by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  have hClear : P1AStage4Stage1Clear ε Z_extra S1 := by
    refine ⟨?_, ?_, ?_, ?_,
      fun k => (hThinDisj k).mono (hRetSubThin k)
        (Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)),
      hBaseCaps⟩
    · intro x
      have hk := hkind x.1 x.2.1
      cases h : S1.kind x.1 x.2.1 with
      | localFill =>
        have hx := x.2.2; simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, h] at hx
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
        rw [h] at hk
        obtain ⟨hα0, hαle, hα200, _, hρ8, _, _, _, _⟩ := hk
        obtain ⟨hl, _, hαe, hρe⟩ := S1.parTorus_eq_of_kind x.1 x.2.1 h x.2.2
        have h_cap_eq : ∀ {l₁ l₂ : Qv.Q.S.κ} (_ : l₁ = l₂)
            (hg1 : 1 = (Qv.Q.transverseSurface l₁).body.genus)
            (hg2 : 1 = (Qv.Q.transverseSurface l₂).body.genus),
            (⟨l₁, Sum.inl ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
              ⟨l₂, Sum.inl ((0 : Fin 1).cast hg2)⟩ ∧
            (⟨l₁, Sum.inr ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
              ⟨l₂, Sum.inr ((0 : Fin 1).cast hg2)⟩ := by
          rintro l₁ _ rfl hg1 hg2; exact ⟨rfl, rfl⟩
        obtain ⟨hcapA, hcapB⟩ := h_cap_eq hl (Qv.Q.genus_one _).symm (Qv.Q.genus_one l).symm
        dsimp only; rw [hαe, hρe, hcapA, hcapB]
        have hmin : 0 < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
            (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := lt_min (hε _) (hε _)
        have h8 : 8 * α < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
            (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := by
          dsimp only [α_cap] at hαle; linarith
        refine ⟨hα0, hα200, hρ8, ?_, ?_⟩
        · rw [abs_of_pos (by linarith)]; exact h8.trans_le (min_le_left _ _)
        · rw [abs_neg, abs_of_pos (by linarith)]; exact h8.trans_le (min_le_right _ _)
    · intro k l j
      have hk := hkind l j
      cases h : S1.kind l j with
      | localFill =>
        rw [h] at hk
        exact hk.2.mono_right
          (((subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
            subset_union_right).trans subset_union_left)
      | parallelTorus =>
        rw [h] at hk
        exact hk.2.2.2.2.2.2.1.mono_right
          (subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k)
    · intro k j
      have hk := hkind k j
      have hsub_u : Z_exact ∪ Z_caps ⊆ Z_ex ∪ Z_exact ∪ Z_caps :=
        union_subset (subset_union_right.trans subset_union_left) subset_union_right
      cases h : S1.kind k j with
      | localFill =>
        rw [h] at hk; exact ⟨hk.1.mono_right hsub_u, hk.2.mono_right hsub_u⟩
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
        rw [h] at hk
        obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, hFor, _⟩ := hk
        exact ⟨hα0, hα200, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsub_u⟩, hFor⟩
    · intro k j
      have hk := hkind k j
      have hsub_ex : Z_extra ∪ Z_exact ∪ Z_caps ⊆ Z_ex ∪ Z_exact ∪ Z_caps :=
        Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left)
      cases h : S1.kind k j with
      | localFill => rw [h] at hk; exact ⟨hk.1.mono_right hsub_ex, hk.2.mono_right hsub_ex⟩
      | parallelTorus =>
        rw [h] at hk
        obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _, _, _⟩ := hk
        exact ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsub_ex⟩
  have hExt : V0Stage1ExtClear S1 := fun k j => by
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk; exact sub24Seal_exists_eps_ext_of_extEq hk.2.2.2.2.2.2.2.2
  have hSplit : V0Stage1NeckSplit516 Z_extra S1 := fun k j => by
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk
      obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, _, hKn_disj, hKn_split⟩, _, _, _⟩ := hk
      exact ⟨K_n, hKn_cpt,
        hKn_disj.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left)),
        hKn_split⟩
  have hOwn : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe := fun m =>
    (hThinDisj m).mono (hRetSubThin m)
      (Set.subset_union_right.trans (Set.subset_union_left.trans Set.subset_union_left))
  refine ⟨S1, ⟨⟨hClear, hExt, hSplit, ownProbe, hOwn⟩, hClosedLoc⟩, hHalfway,
    fun m l j => (hSphTor l j).mono_left (Set.subset_iUnion (fun m' => Set.range (sph₀ m').sphere.core) m),
    fun m l hml => ((hThinDisj l).mono (hRetSubThin l)
      ((Set.subset_iUnion₂ m hml).trans (Set.subset_union_right.trans Set.subset_union_left))).symm,
    fun m l j hnot => (hSphLoc l j hnot).mono_left
      (Set.subset_iUnion (fun m' => Set.range (sph₀ m').sphere.core) m),
    fun k => (le_max_right _ _).trans (ha_ge k),
    fun k => (hρ_le k).trans (min_le_right _ _),
    hδ_le,
    fun k => (hThinDisj k).mono_right Set.subset_union_right⟩

private lemma sub24Seal_stage1ClearV3_closedLoc_mono_eps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε₁ ε₂ : SwarmV5.SwarmV4CapLabel Qv → ℝ} (hle : ∀ i, ε₁ i ≤ ε₂ i)
    {Z : Set M} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (h : V0Stage1ClearV3_ClosedLoc ε₁ Z S1) :
    V0Stage1ClearV3_ClosedLoc ε₂ Z S1 :=
  ⟨⟨⟨fun x => let hx := h.1.1.1 x
      ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1.trans_le (hle _), hx.2.2.2.2.trans_le (hle _)⟩,
     h.1.1.2⟩, h.1.2⟩, h.2⟩

end SealHelpers

/-! ## Section 2: Unconditional Monotone-Entry Stage-1 + Exact Round-1 Separation Closure (`k = 0`) -/

section UncondSlot1Seal

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Reserve-Aware Unconditional Monotone-Entry Stage-1 + Literal `Extra05Round1SeparatedCapsV2` Closure
(`sub24Seal_exists_monotone_S1_and_sep_avoiding`)**:
Given ANY additional admissible closed Whitney-clear, collar-clear set `Z_user : Set M`
(e.g. `∅` or `cdxUltra25B_angularReserveUnion Qv` for Prop. 16.2 adaptive B–B donor transfers!),
assembles compiled `Sub24Prot_01B` + `Cdx24P2_71/73/75/77/79/80/83` + `Sub24_06D1/06C2` +
`Sub24Prot_02C1` + `Sub24Trim_02D` into ONE protected two-shell Stage-1 handoff `S1` with
`V0Stage1ClearV3_ClosedLoc ε (Z_core ∪ Z_user) S1`, `Sub24ProtStage1HalfwayNeck`, and literal
`Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)`. -/
theorem sub24Seal_exists_monotone_S1_and_sep_avoiding
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
    (Z_user : Set M) (hZuser_cl : IsClosed Z_user)
    (hZuser_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_user)
    (hZuser_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_user) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_user) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  classical
  have hFull := hEx.toFull
  -- Step 1: Pre-Stage-1 contraction spheres, slab-fill threshold `ε'`, and base obstacle `Z`.
  obtain ⟨sph₀⟩ := sub24Prot_exists_preSpheres_all Qv hLift hFull oc
  obtain ⟨ε₀, hε₀, hSlabFill⟩ := sub24_slabClear_nativeFill_r1SlabQuarter Qv hLift hFull
  let ε' : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i => min (ε i) (ε₀ i)
  have hε' : ∀ i, 0 < ε' i ∧ ε' i ≤ 1 / 4 := fun i =>
    ⟨lt_min (hε i).1 (hε₀ i).1, (min_le_left _ _).trans (hε i).2⟩
  have hε'le : ∀ i, ε' i ≤ ε i := fun i => min_le_left _ _
  have hε'le0 : ∀ i, ε' i ≤ ε₀ i := fun i => min_le_right _ _
  have hε'A : ∀ l, ε' ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l =>
    (min_le_left _ _).trans (hεA l)
  let Z : Set M := (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_user
  have hZ_cl : IsClosed Z :=
    ((oc.toF3S2.carrierUnion_closed.union probe.hClosed).union
      (extra05E_crescentUnion_isClosed Qv hLift hFull)).union hZuser_cl
  have hCar_sub : oc.toF3S2.clean.carrierUnion ⊆ Z :=
    (Set.subset_union_left.trans Set.subset_union_left).trans Set.subset_union_left
  have hProbe_sub : probe.Z_probe ⊆ Z :=
    (Set.subset_union_right.trans Set.subset_union_left).trans Set.subset_union_left
  have hCresc_sub : extra05E_crescentUnion Qv ⊆ Z :=
    Set.subset_union_right.trans Set.subset_union_left
  have hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_whitney m k).symm
          (oc.toF3S2.clean.capB_disj_whitney m k).symm).union_right
      (probe.hDisj_whitney k)).union_right
      (extra05E_crescentUnion_disj_whitney Qv hLift k)).union_right (hZuser_whit k)
  have hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z := fun k =>
    (((disjoint_iUnion_right.mpr fun m =>
        Disjoint.union_right (oc.toF3S2.clean.capA_disj_collar m k).symm
          (oc.toF3S2.clean.capB_disj_collar m k).symm).union_right
      (probe.hDisj_collar k)).union_right
      (extra05E_crescentUnion_disj_collar Qv hLift k)).union_right (hZuser_col k)
  -- Step 2: Pre-Stage-1 compact guard boxes (`Cdx24P2_71`) + Pass-1 classifier open rooms (`Cdx24P2_73`).
  obtain ⟨boxSpec, hBoxCtr, hBoxSph, hBoxW, hBoxC⟩ :=
    cdx24P2_exists_selected_compactGuardSpecs hEx oc sph₀
      oc.toF3S2.clean.carrierUnion oc.toF3S2.carrierUnion_closed
      (fun k => (hZ_whit k).mono_right hCar_sub)
  obtain ⟨O_rad, hOrad_open, hOrad_ctr, hOrad_class⟩ :=
    cdx24P2_exists_guardRadialClassifier_rooms hEx
      oc.toF3S2.clean.carrierUnion oc.toF3S2.carrierUnion_closed
      (fun k => (hZ_whit k).mono_right hCar_sub) boxSpec hBoxCtr hBoxW
  have hRoom (k : Qv.Q.S.κ) := cdx24P2_exists_localPuncture_open_room k
    (fun j => O_rad ⟨k, j⟩) (fun j => hOrad_open ⟨k, j⟩) (fun j => hOrad_ctr ⟨k, j⟩)
  choose aL ρL δL haL hρL hδL hAvL using hRoom
  -- Step 3: Quarter-chart convex guards `S_w k`, embedded slab-discs `D_nar k ⊆ U_k`, and thinning bounds.
  choose D_q hDq_small _hDq_zero hDq_cover hDq_map using hEx.body_quarter_chart
  have hContact (k : Qv.Q.S.κ) (x : ClosedD2) :
      (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv ↔
        x.1 ∈ (D_q k).φ '' cdx24P2ConvexQuarterGuard :=
    cdx24P2_narrowShell_core_contact_iff_convexGuard hLift k (D_q k)
      (fun x hx => (hDq_cover k x hx).1) (hDq_map k) x
  have hHit0 (k : Qv.Q.S.κ) : (sph₀ k).x_hit.1 ∉ (D_q k).φ '' cdx24P2ConvexQuarterGuard :=
    fun h => (sph₀ k).x_hit_not_mem_narrowShell ((hContact k (sph₀ k).x_hit).2 h)
  let Sph : Set M := ⋃ m, Set.range (sph₀ m).sphere.core
  have hSph_cl : IsClosed Sph := sub24Prot_preSphereCoreUnion_isClosed Qv hLift hFull oc sph₀
  have hGS : Disjoint (sub24NarrowClosedShellUnion Qv) Sph := by
    rw [Set.disjoint_left]; rintro y hy hs
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hs
    obtain ⟨k, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp ((sph₀ m).clear_parTorusShell k) hm ⟨z, hz.1, rfl⟩
  let E_ext (k : Qv.Q.S.κ) : Set (Euc 2) :=
    Set.range (SwarmV5.swarmS1Choice Qv k).u \ ((D_q k).φ '' cdx24P2ConvexQuarterGuard)
  have hEext_cl (k : Qv.Q.S.κ) : IsClosed (E_ext k) :=
    ((Set.finite_range _).subset Set.sdiff_subset).isClosed
  let A_open (k : Qv.Q.S.κ) : Set (Euc 2) :=
    (discCoreMap4D (Qv.Q.S.whitney k) ⁻¹' ((boxSpec k).V ∩ Sphᶜ)) ∩ (E_ext k)ᶜ
  have hAopen (k : Qv.Q.S.κ) : IsOpen (A_open k) :=
    (((boxSpec k).hV.inter hSph_cl.isOpen_compl).preimage
      (swarmW03_contMDiff_discCoreMap4D (Qv.Q.S.whitney k)).continuous).inter (hEext_cl k).isOpen_compl
  have hG0_sub_A (k : Qv.Q.S.κ) : (D_q k).φ '' cdx24P2ConvexQuarterGuard ⊆ A_open k := by
    rintro _ ⟨u, hu, rfl⟩
    have hu2 : ‖u‖ < 2 := by nlinarith [hu.1, norm_nonneg u]
    have huSmall : (D_q k).φ u ∈ Metric.ball (0 : Euc 2) (7 / 16) :=
      hDq_small k (by rw [← (D_q k).maps_to]; exact ⟨u, mem_ball_zero_iff.mpr hu2, rfl⟩)
    let x : ClosedD2 := ⟨(D_q k).φ u, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num : (7 / 16 : ℝ) ≤ 1) huSmall)⟩
    have hGx : (Qv.Q.S.whitney k).core x ∈ sub24NarrowClosedShellUnion Qv :=
      (hContact k x).2 ⟨u, hu, rfl⟩
    refine ⟨?_, fun hE => hE.2 ⟨u, hu, rfl⟩⟩
    change discCoreMap4D (Qv.Q.S.whitney k) x.1 ∈ (boxSpec k).V ∩ Sphᶜ
    rw [discCoreMap4D_eq_core]
    exact ⟨(boxSpec k).hContact ⟨⟨x, rfl⟩, hGx⟩, fun h => Set.disjoint_left.mp hGS hGx h⟩
  have hPart (k : Qv.Q.S.κ) :=
    cdx24P2_exists_convex_guard_puncture_caps_in_open (D_q k) (hDq_small k)
      (sph₀ k).x_hit.1 (hHit0 k) (A_open k) (hAopen k) (hG0_sub_A k)
      (SwarmV5.swarmS1Choice Qv k).u
  choose d δPar hd _hd32 hSw_cpt hSw_conv hSw_sub hU_open hG_cpt hG0U hUG hGsmall hHitG hGA hδPar using hPart
  let S_w (k : Qv.Q.S.κ) : Set (Euc 2) := Metric.cthickening (d k) cdx24P2ConvexQuarterGuard
  let U_k (k : Qv.Q.S.κ) : Set (Euc 2) := (D_q k).φ '' Metric.thickening (d k) cdx24P2ConvexQuarterGuard
  let G_k (k : Qv.Q.S.κ) : Set (Euc 2) := (D_q k).φ '' S_w k
  -- Embedded smooth narrow slab-disc `D_nar k` inside `U_k k` covering `G₀ k`:
  have hDnar_ex (k : Qv.Q.S.κ) :
      ∃ (D_nar : EmbeddedDisc2D) (r_nar : ℝ) (δ_nar_p : Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ),
        D_nar.openImg ⊆ U_k k ∧
        (D_q k).φ '' cdx24P2ConvexQuarterGuard ⊆ D_nar.φ '' Metric.ball (0 : Euc 2) 1 ∧
        0 < r_nar ∧ Metric.cthickening (2 * r_nar) D_nar.disc ⊆ U_k k ∧
        ∀ j, 0 < δ_nar_p j ∧
          (Metric.closedBall ((SwarmV5.swarmS1Choice Qv k).u j) (δ_nar_p j) ⊆ D_nar.disc ∨
           Disjoint D_nar.disc (Metric.closedBall ((SwarmV5.swarmS1Choice Qv k).u j) (δ_nar_p j))) := by
    let δ_nar : ℝ := min (1 / 32 : ℝ) (d k / 8)
    have hδnar0 : 0 < δ_nar := lt_min (by norm_num) (by positivity [hd k])
    have hδnar32 : δ_nar ≤ 1 / 32 := min_le_left _ _
    have hδnar_d : δ_nar ≤ d k / 8 := min_le_right _ _
    obtain ⟨D_nar, hDn_img, hDn_slab, hDn_cov, hDn_pts⟩ :=
      sub24_exists_narrowSlab_embeddedDisc (D_q k)
        (R_0 := 5 / 16) (R_1 := 5 / 16 + δ_nar) (h := 5 / 128) (δ := δ_nar)
        (by norm_num) (by linarith) (by linarith) (by norm_num) hδnar0 (by linarith)
        (SwarmV5.swarmS1Choice Qv k).u
    have hDn_sub_U : D_nar.openImg ⊆ U_k k := fun u hu => by
      obtain ⟨hs, hylo, hyhi⟩ := hDn_slab u hu
      have hAeq : (5 / 16 + (5 / 16 + δ_nar)) / 2 = 5 / 16 + δ_nar / 2 := by ring
      rw [hAeq] at hs
      have hw_th := sub24Seal_slab_subset_thickening (hd k) hδnar0 hδnar_d hs hylo hyhi
      exact ⟨(D_q k).φ_inv u, hw_th, (D_q k).right_inv u (hDn_img hu)⟩
    have hG0_sub_int : (D_q k).φ '' cdx24P2ConvexQuarterGuard ⊆ D_nar.φ '' Metric.ball (0 : Euc 2) 1 := by
      rintro _ ⟨w, hw, rfl⟩
      have hw_sq : ((w 0 + w 1) / 2) ^ 2 + ((w 0 - w 1) / 2) ^ 2 ≤ (5 / 16 : ℝ) ^ 2 := by
        have h1 : w 0 ^ 2 + w 1 ^ 2 ≤ 25 / 128 := by
          have := hw.1; rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at this
        nlinarith
      exact hDn_cov w hw_sq (by linarith [hw.2.1]) (by linarith [hw.2.2])
    have hDisc_sub_U : D_nar.disc ⊆ U_k k := (sub24Seal_disc_subset_openImg D_nar).trans hDn_sub_U
    obtain ⟨r_th, hrth0, hrth_sub⟩ :=
      (sub24Seal_disc_isCompact D_nar).exists_thickening_subset_open (hU_open k) hDisc_sub_U
    have hCth_sub : Metric.cthickening (2 * (r_th / 4)) D_nar.disc ⊆ U_k k :=
      (Metric.cthickening_subset_thickening' hrth0 (by linarith) _).trans hrth_sub
    have hInt_open : IsOpen (D_nar.φ '' Metric.ball (0 : Euc 2) 1) := by
      have heq : D_nar.φ '' Metric.ball (0 : Euc 2) 1 = D_nar.openImg ∩ D_nar.φ_inv ⁻¹' Metric.ball (0 : Euc 2) 1 := by
        ext u; constructor
        · rintro ⟨v, hv, rfl⟩
          have hv2 : v ∈ Metric.ball (0 : Euc 2) 2 := Metric.ball_subset_ball (by norm_num) hv
          exact ⟨by rw [← D_nar.maps_to]; exact ⟨v, hv2, rfl⟩, by rw [Set.mem_preimage, D_nar.left_inv v hv2]; exact hv⟩
        · rintro ⟨hu, hvu⟩; exact ⟨D_nar.φ_inv u, hvu, D_nar.right_inv u hu⟩
      rw [heq]
      exact D_nar.cd_inv.continuousOn.isOpen_inter_preimage D_nar.isOpen_img Metric.isOpen_ball
    have hδp (j : Fin (SwarmV5.swarmS1Choice Qv k).g) :
        ∃ δp : ℝ, 0 < δp ∧
          (Metric.closedBall ((SwarmV5.swarmS1Choice Qv k).u j) δp ⊆ D_nar.disc ∨
           Disjoint D_nar.disc (Metric.closedBall ((SwarmV5.swarmS1Choice Qv k).u j) δp)) := by
      rcases hDn_pts j with hIn | hOut
      · obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp hInt_open _ hIn
        exact ⟨e / 2, half_pos he, Or.inl ((Metric.closedBall_subset_ball (half_lt_self he)).trans
          (hsub.trans (Set.image_mono Metric.ball_subset_closedBall)))⟩
      · obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp (sub24Seal_disc_isCompact D_nar).isClosed.isOpen_compl _ hOut
        exact ⟨e / 2, half_pos he, Or.inr (Set.disjoint_right.mpr fun y hy hD =>
          hsub (Metric.closedBall_subset_ball (half_lt_self he) hy) hD)⟩
    choose δ_nar_p hδnp using hδp
    exact ⟨D_nar, r_th / 4, δ_nar_p, hDn_sub_U, hG0_sub_int, by linarith, hCth_sub, hδnp⟩
  choose D_nar r_nar δ_nar_p hDnar_sub_U hG0_sub_DnarInt hrnar0 hCth_sub_U hδnp using hDnar_ex
  have hDnarInt_open (k : Qv.Q.S.κ) : IsOpen ((D_nar k).φ '' Metric.ball (0 : Euc 2) 1) := by
    have heq : (D_nar k).φ '' Metric.ball (0 : Euc 2) 1 =
        (D_nar k).openImg ∩ (D_nar k).φ_inv ⁻¹' Metric.ball (0 : Euc 2) 1 := by
      ext u; constructor
      · rintro ⟨v, hv, rfl⟩
        have hv2 : v ∈ Metric.ball (0 : Euc 2) 2 := Metric.ball_subset_ball (by norm_num) hv
        exact ⟨by rw [← (D_nar k).maps_to]; exact ⟨v, hv2, rfl⟩,
          by rw [Set.mem_preimage, (D_nar k).left_inv v hv2]; exact hv⟩
      · rintro ⟨hu, hvu⟩; exact ⟨(D_nar k).φ_inv u, hvu, (D_nar k).right_inv u hu⟩
    rw [heq]
    exact (D_nar k).cd_inv.continuousOn.isOpen_inter_preimage (D_nar k).isOpen_img Metric.isOpen_ball
  -- Thinning outside `D_nar.φ '' ball 0 1` off `narrowShell ∪ exactNeckAndSlab` (`Cdx24P2_80`):
  have hThinOut (k : Qv.Q.S.κ) := cdx24P2_exists_narrow_exact_thinning Qv hLift hFull k
    ((D_nar k).φ '' Metric.ball (0 : Euc 2) 1) (hDnarInt_open k)
    (fun x hx => hG0_sub_DnarInt k ((hContact k x).1 hx))
  choose aP ρP haP hρP hAvOut using hThinOut
  -- Normal cap on `G_k` placing `F (u, v)` (`‖v‖ ≤ 2`) inside `(boxSpec k).V ∩ Sphᶜ` (`Cdx24P2_75`):
  have hVcap (k : Qv.Q.S.κ) := cdx24P2_exists_compact_guard_normalCap
    (Qv.Q.S.whitney k) (G_k k) (hG_cpt k) (hGsmall k)
    ((boxSpec k).V ∩ Sphᶜ) ((boxSpec k).hV.inter hSph_cl.isOpen_compl)
    (by rintro _ ⟨u, hu, rfl⟩; exact (hGA k hu).1)
  choose ρV hρV hVguard using hVcap
  -- Foreign compact-guard box union `Z_for k`:
  let Z_for (k : Qv.Q.S.κ) : Set M :=
    ⋃ m : {m : Qv.Q.S.κ // m ≠ k}, (boxSpec m.1).B_out
  have hZfor_cl (k : Qv.Q.S.κ) : IsClosed (Z_for k) :=
    ((hFull.cornerChart_lf.comp_injective Subtype.val_injective).subset
      fun m => (boxSpec m.1).hOutImg).isClosed_iUnion fun m => (boxSpec m.1).B_out_isClosed
  have hZfor_whit (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.whitney k).core) (Z_for k) :=
    disjoint_iUnion_right.mpr fun m => (hBoxW m.1 k m.2.symm).symm
  have hZfor_col (k : Qv.Q.S.κ) : Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) (Z_for k) :=
    disjoint_iUnion_right.mpr fun m => (hBoxC m.1 k).symm
  -- Step 4: Build monotone two-shell V3 ClosedLoc Stage-1 handoff `S1`!
  let a_req (k : Qv.Q.S.κ) : ℝ := max (max (aL k) (aP k)) (7 / 16)
  let ρ_req (k : Qv.Q.S.κ) : ℝ := min (min (ρL k) (ρP k)) (ρV k)
  let δ_cap (k : Qv.Q.S.κ) (j : Fin (SwarmV5.swarmS1Choice Qv k).g) : ℝ :=
    min (min (δL k j) (δPar k j)) (δ_nar_p k j)
  obtain ⟨S1, hClear', hHalfway, hSphTor, hSphForRet, hSphLoc, ha_ge, hρ_le, hδ_le, hZfor_disj⟩ :=
    sub24Seal_exists_monotone_S1_withBounds η_fill Qv hLift hEx oc sph₀
      ε' (fun i => (hε' i).1)
      Z hZ_cl hZ_whit hZ_col
      Z_for hZfor_cl hZfor_whit hZfor_col
      a_req (fun k => max_lt (max_lt (haL k) (haP k)) (by norm_num))
      ρ_req (fun k => lt_min (lt_min (hρL k) (hρP k)) (hρV k))
      δ_cap (fun k j => lt_min (lt_min (hδL k j).1 (hδPar k j).1) (hδnp k j).1)
  have hρ1 (k : Qv.Q.S.κ) : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
  -- Upgrade pre-Stage-1 spheres `sph₀` to `S24CRound1SphereOne` (definitionally same `.sphere`, `.x_hit`!):
  let sph (m : Qv.Q.S.κ) : S24CRound1SphereOne Qv hLift S1 m ∅ :=
    (sph₀ m).toRound1SphereOne S1 (hSphTor m) (hSphForRet m) (hSphLoc m)
  -- Step 5: Stage-0 clean family `C0` + Step-B raw collars `B` + Pass 0 & Pass 1 (`Cdx24P2_77`)!
  have hClearCar : P1AStage4Stage1Clear ε' oc.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z hCar_sub hClear'.1.1
  let F := extra05E_combinedCapFamily hε' S1
    (fun x => ⟨(hClearCar.1 x).2.2.2.1, (hClearCar.1 x).2.2.2.2⟩)
  let F₀ : SwarmV5.SwarmSelectedParSubcapFamily Qv ε₀ := {
    Idx := F.Idx, label := F.label, sgn := F.sgn, offset := F.offset, width := F.width
    offset_le := F.offset_le, width_pos := F.width_pos, width_le := F.width_le
    offset_lt := fun a => lt_of_lt_of_le (F.offset_lt a) (hε'le0 (F.label a))
    finite_fiber := F.finite_fiber
  }
  obtain ⟨pair, Z_slab, hZsl_cl, hZsl_disj, hZsl_disc⟩ := hSlabFill F₀
  obtain ⟨C0⟩ := sub24_stage0_clean_family_exists Qv hLift hFull oc hε' hε'A S1
    hClearCar pair Z_slab hZsl_cl hZsl_disj hZsl_disc
  obtain ⟨B⟩ := s24c_stageB_collar_and_raw_fill Qv hLift hFull oc S1 hClearCar C0
  have hPass1Class : ∀ k j, ¬ S1.isParTorus k j → Cdx24P2LocalGuardRadialClass S1 boxSpec k j :=
    hOrad_class S1 fun k j _ => by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact hAvL k (S1.B.a k) (S1.ρ k).1 ((le_max_left _ _).trans ((le_max_left _ _).trans (ha_ge k)))
        (S1.B.a_room k).2 (S1.ρ k).2.1 ((hρ_le k).trans ((min_le_left _ _).trans (min_le_left _ _)))
        j p (hp.trans ((hδ_le k j).trans ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨f₁, hf₁_c, hf₁_b, hf₁_d, hf₁_s⟩ :=
    cdx24P2_pass01_rawFamily_preserve_compactGuards Qv hLift hFull oc S1 hClear'.2 boxSpec hPass1Class C0 B
  -- Step 6: Pass 2A (`Sub24_06C2`) using compact local guard envelopes `K_local l ⊆ (boxSpec l).V ∩ Sphᶜ`!
  have hGuardInV (l : Qv.Q.S.κ) (u : Euc 2) (hu : u ∈ G_k l) (v : Euc 2) (hv : ‖v‖ ≤ 2) :
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∈ (boxSpec l).V ∩ Sphᶜ :=
    hVguard l (S1.B.a l) (S1.ρ l).1 ((le_max_right _ _).trans (ha_ge l)) (S1.B.a_room l).2
      (S1.ρ l).2.1 ((hρ_le l).trans (min_le_right _ _)) u hu v hv
  let K_local (l : Qv.Q.S.κ) : Set M :=
    (S1.B.base l).F (S1.ρ l) '' (euc2ProdToEuc4 ''
      (Metric.cthickening (2 * r_nar l) (D_nar l).disc ×ˢ Metric.closedBall (0 : Euc 2) (3 / 2)))
  have hKloc_cl (l : Qv.Q.S.κ) : IsClosed (K_local l) := by
    have hEq : K_local l = (fun p : Euc 2 × Euc 2 => (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 p)) ''
        (Metric.cthickening (2 * r_nar l) (D_nar l).disc ×ˢ Metric.closedBall (0 : Euc 2) (3 / 2)) := by
      simp [K_local, Set.image_image]
    rw [hEq]
    exact (((sub24Seal_disc_isCompact (D_nar l)).cthickening.prod
      (isCompact_closedBall (0 : Euc 2) (3 / 2))).image
      (cdx24P2_stage1_base_product_continuous S1 l)).isClosed
  have hKloc_sub_V (l : Qv.Q.S.κ) : K_local l ⊆ (boxSpec l).V ∩ Sphᶜ := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    exact hGuardInV l u (hUG l (hCth_sub_U l hu)) v
      ((mem_closedBall_zero_iff.mp hv).trans (by norm_num))
  have hOutside_all (l : Qv.Q.S.κ) (u : Euc 2) (hu1 : ‖u‖ ≤ 1)
      (hnot : u ∉ (D_nar l).φ '' Metric.ball (0 : Euc 2) 1) (v : ClosedD2) :
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v.1)) ∉
        sub24NarrowClosedShellUnion Qv ∪ ⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, v)
    have hDisj := hAvOut l (S1.B.a l) (S1.ρ l).1
      ((le_max_right _ _).trans ((le_max_left _ _).trans (ha_ge l))) (S1.B.a_room l).2
      (S1.ρ l).2.1 ((hρ_le l).trans ((min_le_left _ _).trans (min_le_right _ _))) (hρ1 l)
    exact Set.disjoint_left.mp hDisj ⟨handleToEuc4 p, ⟨p, hnot, rfl⟩, rfl⟩
  let G_nar (l : Qv.Q.S.κ) : Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l
      (sph l).x_hit.1 (Set.range (sph l).sphere.core) := {
    D_nar := D_nar l
    hNar_sub := (sub24Seal_disc_subset_openImg (D_nar l)).trans ((hDnar_sub_U l).trans
      ((hUG l).trans ((hGsmall l).trans (Metric.ball_subset_ball (by norm_num)))))
    hNar_punc_dichot := fun j => by
      rcases (hδnp l j).2 with hSub | hDisj
      · exact Or.inl ((Metric.closedBall_subset_closedBall
          ((hδ_le l j).trans (min_le_right _ _))).trans hSub)
      · exact Or.inr (hDisj.mono_right (Metric.closedBall_subset_closedBall
          ((hδ_le l j).trans (min_le_right _ _))))
    B_box := K_local l
    hBbox_cl := hKloc_cl l
    r_nar := r_nar l
    ε_box := 1 / 4
    hrnar0 := hrnar0 l
    hεbox0 := by norm_num
    hNar_in_box := fun u hu v hv => by
      have hne : (D_nar l).disc.Nonempty := ⟨(D_nar l).φ 0, 0, mem_closedBall_self zero_le_one, rfl⟩
      obtain ⟨w, hw, hduw⟩ := (sub24Seal_disc_isCompact (D_nar l)).exists_infDist_eq_dist hne u
      have hu_cth : u ∈ Metric.cthickening (2 * r_nar l) (D_nar l).disc := by
        rw [Metric.mem_cthickening_iff]
        exact (Metric.infEDist_le_edist_of_mem hw).trans
          (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hduw ▸ hu))
      exact ⟨euc2ProdToEuc4 (u, v), ⟨(u, v),
        ⟨hu_cth, mem_closedBall_zero_iff.mpr (by linarith)⟩, rfl⟩, rfl⟩
    hBbox_disj_sph := Set.disjoint_left.mpr fun _ hy hs =>
      (hKloc_sub_V l hy).2 (Set.mem_iUnion.mpr ⟨l, hs⟩)
    hOutside_Bnar_clear := fun u hu1 _ hnotD v hmem => by
      have hnotInt : u ∉ (D_nar l).φ '' Metric.ball (0 : Euc 2) 1 := fun h =>
        hnotD (Set.image_mono Metric.ball_subset_closedBall h)
      refine hOutside_all l u hu1 hnotInt v ?_
      rcases hmem with hSh | hNk
      · exact Or.inl (Set.mem_iUnion.mpr ⟨l, hSh⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨l, hNk⟩)
    hx_not_Bnar := fun h => hHitG l (hUG l (hDnar_sub_U l (sub24Seal_disc_subset_openImg (D_nar l) h)))
  }
  have hForBbox_ret (l m : Qv.Q.S.κ) (hml : m ≠ l) :
      Disjoint (G_nar m).B_box (S1.B.swarmRetainedBase S1.ρ l) := by
    rw [Set.disjoint_left]
    intro y hy hRet
    rcases (boxSpec m).hCover (hKloc_sub_V m hy).1 with hCar | hBox
    · have hS1_for := probe.hForce_retBase S1
        (fun k => (hClear'.1.1.2.2.2.2.1 k).mono_right hProbe_sub) l
      exact Set.disjoint_left.mp hS1_for hRet (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, Or.inl hCar⟩)
    · have hRet_thin : y ∈ ((Qv.Q.S.whitney l).extMap ∘ preparedThinMap (S1.ρ l).1 (S1.B.a l)) ''
          (handleToEuc4 '' Set.univ) := by
        rcases hRet with ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (hZfor_disj l) hRet_thin
        (Set.mem_iUnion.mpr ⟨⟨m, hml⟩, (boxSpec m).B_box_sub_B_out hBox⟩)
  have hForBbox_sph (l m : Qv.Q.S.κ) (_ : m ≠ l) :
      Disjoint (G_nar m).B_box (Set.range (sph l).sphere.core) :=
    Set.disjoint_left.mpr fun _ hy hs => (hKloc_sub_V m hy).2 (Set.mem_iUnion.mpr ⟨l, hs⟩)
  have hf₁_d2 (i : B.Idx) : Disjoint (f₁ i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪
        s24cLocalFillUnion S1 ∪ ⋃ m : Qv.Q.S.κ, (G_nar m).B_box) := by
    refine (hf₁_d i).mono_right ?_
    rintro y ((hBase | hLoc) | hK)
    · exact Or.inl (Or.inl (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift
        (sub24_narrowClosedShellUnionC_sub_shell Qv (1 / 256)) hBase))
    · exact Or.inl (Or.inr hLoc)
    · rcases Set.mem_iUnion.mp hK with ⟨m, hm⟩
      rcases (boxSpec m).hCover (hKloc_sub_V m hm).1 with hCar | hBox
      · exact Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hCar⟩))))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨m, hBox⟩)
  obtain ⟨f₂, hf₂_c, hf₂_b, hf₂_d, hf₂_s⟩ :=
    sub24_pass2A_rawFamily_narrowShell Qv hLift hFull oc probe
      hCar_sub hProbe_sub hCresc_sub S1 hClear'.1.1 hClear'.2 (1 / 256) sph G_nar
      hForBbox_ret hForBbox_sph C0 B f₁ hf₁_c hf₁_b hf₁_d2 hf₁_s
  -- Step 7: Pass 2B (`Sub24Trim_02D`) → LITERAL `Nonempty (Extra05Round1SeparatedCapsV2 ...)`!
  let G_base (l : Qv.Q.S.κ) : Sub24TrimConvexBaseGuard Qv hLift S1 l
      (Set.range (sph l).sphere.core) (sph l).x_hit.1
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256))) := {
    D_body := D_q l
    hDsmall := hDq_small l
    S_w := S_w l
    hSw_cpt := hSw_cpt l
    hSw_conv := hSw_conv l
    hSw_sub := hSw_sub l
    hPunc_part := fun j => by
      rcases (hδPar l j).2 with hSub | hDisj
      · exact Or.inl ((Metric.closedBall_subset_closedBall
          ((hδ_le l j).trans ((min_le_left _ _).trans (min_le_right _ _)))).trans (hSub.trans (hUG l)))
      · exact Or.inr (hDisj.mono_left (Metric.closedBall_subset_closedBall
          ((hδ_le l j).trans ((min_le_left _ _).trans (min_le_right _ _)))))
    hPar_disj := fun j hPar => by
      rcases (hδPar l j).2 with hSub | hDisj
      · exfalso
        have hCtr_G : (S1.C l).u j ∈ G_k l := hUG l (hSub (Metric.mem_closedBall_self (hδPar l j).1.le))
        have hNotCar := hHalfway.parTorus_not_mem_carrier l j hPar
        have hNotSh : (Qv.Q.S.whitney l).core ⟨(S1.C l).u j,
            mem_closedBall_zero_iff.mpr (by linarith [(S1.C l).half j, (S1.C l).radiusMax_pos j])⟩ ∉
            sub24NarrowClosedShellUnion Qv := fun hSh =>
          hNotCar (by
            rcases Set.mem_iUnion.mp hSh with ⟨m, z, hz, hEq⟩
            by_cases hml : m = l
            · subst hml; exact s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hEq⟩
            · exact False.elim (Set.disjoint_left.mp
                (Qv.swarm_closed_torus_carrier_foreign_whitney_clear m l hml)
                (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hEq⟩) ⟨_, rfl⟩))
        have hNotG0 : (S1.C l).u j ∉ (D_q l).φ '' cdx24P2ConvexQuarterGuard := fun h =>
          hNotSh ((hContact l _).2 h)
        exact (hGA l hCtr_G).2 ⟨⟨j, rfl⟩, hNotG0⟩
      · exact hDisj.mono_left (Metric.closedBall_subset_closedBall
          ((hδ_le l j).trans ((min_le_left _ _).trans (min_le_right _ _))))
    hBex_miss_sph := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨_, huG⟩, hv⟩, rfl⟩, rfl⟩ hs
      exact (hGuardInV l u huG v ((mem_closedBall_zero_iff.mp hv).trans (by norm_num))).2
        (Set.mem_iUnion.mpr ⟨l, hs⟩)
    hBase_avoid := fun u hu1 hret hnotG v => by
      have hnotInt : u ∉ (D_nar l).φ '' Metric.ball (0 : Euc 2) 1 := fun h =>
        hnotG (hUG l (hDnar_sub_U l (sub24Seal_disc_subset_openImg (D_nar l)
          (Set.image_mono Metric.ball_subset_closedBall h))))
      exact cdx24P2_retainedFibre_clear_narrowStatic oc S1 hClear'.1.1 hCar_sub hCresc_sub l
        hu1 (fun j => (hret j).le) v (hOutside_all l u hu1.le hnotInt v)
    hx_notS := hHitG l
  }
  have hLo_clear : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      ∀ (θ φ : BoundaryS1) (v : ClosedD2), (θ, φ) ∈ torusPunctured2D →
      ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 ≤ (9 / 32 : ℝ) ^ 2 →
      (S1.t l).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ sub24NarrowClosedShellUnionC Qv (1 / 512) := by
    intro l j hPar θ φ v hθφ hle
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    obtain ⟨k1, k2, _, hdom⟩ := torusThickInv_leftInverse_open
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv1).trans_lt (by norm_num))
      (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv1).trans_lt (by norm_num))
    have hθ0 : |θ.1 0 - 1| ≤ ‖θ.1 - torusBaseE0‖ := by
      simpa [torusBaseE0] using Real.norm_eq_abs ((θ.1 - torusBaseE0) 0) ▸ PiLp.norm_apply_le (θ.1 - torusBaseE0) 0
    have hφ0 : |φ.1 0 - 1| ≤ ‖φ.1 - torusBaseE0‖ := by
      simpa [torusBaseE0] using Real.norm_eq_abs ((φ.1 - torusBaseE0) 0) ▸ PiLp.norm_apply_le (φ.1 - torusBaseE0) 0
    have hθn : ‖θ.1 - torusBaseE0‖ ≤ 9 / 32 := by
      nlinarith [hle, sq_nonneg ‖φ.1 - torusBaseE0‖, norm_nonneg (θ.1 - torusBaseE0)]
    have hφn : ‖φ.1 - torusBaseE0‖ ≤ 9 / 32 := by
      nlinarith [hle, sq_nonneg ‖θ.1 - torusBaseE0‖, norm_nonneg (φ.1 - torusBaseE0)]
    have hcd : torusThickMap θ.1 φ.1 v.1 ∈ torusChordOpenDom :=
      ⟨hdom, by rw [k1]; linarith [(abs_le.mp (hθ0.trans hθn)).1],
        by rw [k2]; linarith [(abs_le.mp (hφ0.trans hφn)).1]⟩
    have hsq := torusChordInv_fst_norm_sq hcd; rw [k1, k2] at hsq
    have hq932 : ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1‖ ≤ 9 / 32 := by
      nlinarith [hsq, hle, norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1]
    exact hHalfway.firstHalf_avoid_512 l j hPar _ ⟨((θ, φ), v), ⟨hθφ, trivial⟩, rfl⟩ hcd hq932
  have hHi_in_out : ∀ l (j : Fin (S1.C l).g), S1.isParTorus l j →
      (S1.t l).torusMap j '' sub24TrimHiNeckModel ⊆ sub24NarrowClosedShellUnionC Qv (1 / 256) := by
    rintro l j hPar _ ⟨_, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv⟩, rfl⟩, rfl⟩
    have hz_m : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D :=
      sub24TrimHiNeckModel_subset_modelPuncturedTorus4D ⟨((θ, φ), v), ⟨hQ, hv⟩, rfl⟩
    by_cases h516 : torusThickMap θ.1 φ.1 v ∈ torusChordOpenDom ∧
        ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v))).1‖ < 5 / 16
    · have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      obtain ⟨k1, k2, _, _⟩ := torusThickInv_leftInverse_open
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv1).trans_lt (by norm_num))
        (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv1).trans_lt (by norm_num))
      have hsq := torusChordInv_fst_norm_sq h516.1; rw [k1, k2] at hsq
      have hQ' : (9 / 32 : ℝ) ^ 2 ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hQ
      have hq932 : 9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v))).1‖ := by
        nlinarith [hsq, hQ', norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v))).1]
      exact interior_subset (hHalfway.secondHalf_in_256 l j hPar _ hz_m h516.1 hq932 h516.2)
    · have hSp := hClear'.1.2.2.1 l j
      have hKd := hClear'.1.1.2.2.1 l j
      cases hk : S1.kind l j with
      | localFill => exfalso; simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hPar
      | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
        rw [hk] at hSp hKd
        obtain ⟨_, _, _, hSplit⟩ := hSp
        obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd
        exact sub24_lifted_parTorus_subset_narrowClosedShellUnionC Qv hLift
          (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 256) m sgn hα0 hα200 hρ0 hρ8
          ((hSplit _ hz_m).2 h516)
  have hSep : Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) :=
    sub24Trim_pass2B_rawFamily_to_exact_sep Qv hLift hFull oc S1
      hCar_sub hCresc_sub hClear' sph
      (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 512) (by norm_num : (1 / 512 : ℝ) ≤ 1 / 256)
      hLo_clear hHi_in_out G_base hZsl_cl hZsl_disj C0 B f₂ hf₂_c hf₂_b hf₂_d hf₂_s
  exact ⟨S1, sub24Seal_stage1ClearV3_closedLoc_mono_eps hε'le hClear', hHalfway, hSep⟩

/-- **Unconditional Monotone-Entry Stage-1 + Literal `Extra05Round1SeparatedCapsV2` Closure
(`sub24Seal_exists_monotone_S1_and_sep`)**: specializes `sub24Seal_exists_monotone_S1_and_sep_avoiding`
to `Z_user = ∅`. -/
theorem sub24Seal_exists_monotone_S1_and_sep
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearV3_ClosedLoc ε
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  obtain ⟨S1, hClear, hHalfway, hSep⟩ :=
    sub24Seal_exists_monotone_S1_and_sep_avoiding η_fill Qv hLift hEx oc probe hε hεA
      ∅ isClosed_empty (fun _ => Set.disjoint_empty _) (fun _ => Set.disjoint_empty _)
  exact ⟨S1, v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hClear, hHalfway, hSep⟩

/-- **Angular-Reserve-Cleared Monotone-Entry Stage-1 + Literal `Extra05Round1SeparatedCapsV2` Supply
(`sub24Seal_exists_monotone_angular_supply`)**:
Instantiates `sub24Seal_exists_monotone_S1_and_sep_avoiding` at `Z_user = cdxUltra25B_angularReserveUnion Qv`
(admissible via `CdxUltra25B_77.cdxUltra25B_angularReserveUnion_admissible`), simultaneously supplying
`Sub24ProtStage1HalfwayNeck` (including `outer_collar_eq`), `V0Stage1ClearV3_ClosedLoc` clearing
`Z_core ∪ cdxUltra25B_angularReserveUnion Qv`, and literal `Extra05Round1SeparatedCapsV2` directly
matching `SwRootWireSub24MonotoneAngularSupply` for BKKPR Prop. 16.2 adaptive donor transfers! -/
theorem sub24Seal_exists_monotone_angular_supply
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    ∃ (oc : Sub24OutwardCaps Qv hLift)
      (probe : Sub24ForeignBaseProbe Qv hLift)
      (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ)
      (_hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
      (_hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪
          cdxUltra25B_angularReserveUnion Qv) S1 ∧
      Sub24ProtStage1HalfwayNeck Qv hLift S1 ∧
      Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) := by
  have hFull := hEx.toFull
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Qv hLift hFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Qv hLift hFull
  let ε : SwarmV5.SwarmV4CapLabel Qv → ℝ := fun i =>
    match i.2 with
    | Sum.inl _ => min (1 / 4) (oc.toF3S2.deltaInjA i.1 / 2)
    | Sum.inr _ => 1 / 4
  have hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4 := fun ⟨k, c⟩ => by
    cases c with
    | inl j => exact ⟨lt_min (by norm_num) (half_pos (oc.toF3S2.deltaInjA_pos k)), min_le_left _ _⟩
    | inr j => exact ⟨by norm_num, le_rfl⟩
  have hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ oc.toF3S2.deltaInjA l / 2 := fun l => min_le_right _ _
  obtain ⟨hRcl, hRw, hRc⟩ := cdxUltra25B_angularReserveUnion_admissible Qv hLift hFull
  obtain ⟨S1, hClear, hHalfway, hSep⟩ :=
    sub24Seal_exists_monotone_S1_and_sep_avoiding η_fill Qv hLift hEx oc probe hε hεA
      (cdxUltra25B_angularReserveUnion Qv) hRcl hRw hRc
  exact ⟨oc, probe, ε, hε, hεA, S1, hClear, hHalfway, hSep⟩

/-- **Unconditional Existential `Sub2.4` Closure (`k = 0`)**:
Inhabits `Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred` directly. -/
theorem sub24Seal_existential_closure_uncond :
    Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx oc probe ε hε hεA
  obtain ⟨S1, hClearCL, _, hSep⟩ :=
    sub24Seal_exists_monotone_S1_and_sep η_fill Qv hLift hEx oc probe hε hεA
  exact ⟨S1, hClearCL, hSep⟩

/-- **1-Slot Pillar 1A Reduction (`Sub2.4` = `k = 0`)**:
Eliminates Frontier #3 `Sub2.4` completely from untouched frozen `Poincare4DModern.Core.hP1A_v3`,
leaving ONLY frozen `V0Sub2_5_Stage2GropeResolution_V3`! -/
theorem sub24Seal_hP1A_v3_of_sub25V3
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Trim_hP1A_v3_of_existential_sub24_and_sub25
    sub24Prot_exists_v5_and_extraBodyDisc
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hEx => hEx.toFull)
    sub24Seal_existential_closure_uncond
    h25

/-- **2-Slot V15 Pillar 1A Reduction (`Sub2.4` = `k = 0`)**:
Eliminates Root Slot 1 (`Sub2.4`) completely from `Frontier_Swarm_V15`, reducing untouched frozen
`Poincare4DModern.Core.hP1A_v3` to `(V0D03StageAwareCaseAChoice_ClosedLoc, V0D04JointCaseAR2BV3AndChildB)` ONLY! -/
theorem sub24Seal_hP1A_v3_of_v15_two_slots
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Trim_hP1A_v3_of_existential_sub24_and_v15_sub25
    sub24Prot_exists_v5_and_extraBodyDisc
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hEx => hEx.toFull)
    sub24Seal_existential_closure_uncond
    hCaseA hJoint

/-- **3-Slot V15 Pillar 1A Reduction (`Sub2.4` = `k = 0`)**:
Eliminates Root Slot 1 (`Sub2.4`) completely from `Frontier_Swarm_V15`'s 4-slot chain, reducing
untouched frozen `Poincare4DModern.Core.hP1A_v3` to `(V0D03StageAwareCaseAChoice_ClosedLoc,
V0D04CaseABodyWithR2BChildASpecV3, V0D04SelectedCaseAChildBOnWideBodyV3)` ONLY! -/
theorem sub24Seal_hP1A_v3_of_v15_three_slots
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hBodyR2BV3 : V0D04CaseABodyWithR2BChildASpecV3)
    (hChildB : V0D04SelectedCaseAChildBOnWideBodyV3) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Seal_hP1A_v3_of_v15_two_slots hCaseA
    (v0d04_jointCaseAR2BV3AndChildB_of_bodyR2BV3_and_childB hBodyR2BV3 hChildB)

end UncondSlot1Seal

#print axioms sub24Seal_exists_monotone_S1_withBounds
#print axioms sub24Seal_exists_monotone_S1_and_sep_avoiding
#print axioms sub24Seal_exists_monotone_S1_and_sep
#print axioms sub24Seal_exists_monotone_angular_supply
#print axioms sub24Seal_existential_closure_uncond
#print axioms sub24Seal_hP1A_v3_of_sub25V3
#print axioms sub24Seal_hP1A_v3_of_v15_two_slots
#print axioms sub24Seal_hP1A_v3_of_v15_three_slots

end Poincare4DModern.Core
