import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Seal_09A_BPartnerStaircaseUnderpass4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkB_02_CheckAndClose02Z2Shortcut4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Y6_DisjointAmbientDiffeos4D

/-!
# Sub24Seal_09: All-Crossings B-Partner Two-Patch Push → `SwBBPush_06` `P₁` Base & Flanks

Compact (`≤22 KB`) capstone over `Sub24Seal_09A` + `SwP1LinkB_02` + `SwV3BGlue_05` + `SwBBPush_06` +
`CdxAstraV3B_02Y6`:
- `sub24Seal09_bPartner_branch_twoPatch_to_P1Base_and_flanks`: composes `m` pairwise-disjoint
  `SwV3BGlue_05` two-patch finger pushes inside `Sub24Seal_09A` empty-band docks `B_d i`, thins the
  exterior from pure 2D core clearance via `SwP1LinkB_02.swP1LinkB02_selective_exterior_same_native_collar_gen`,
  and feeds all `2 * m` generalized-affine patches into `SwBBPush_06.swBBPush06_actualParBranch_pure2DCore_to_P1Base`
  — outputting a complete reframed `V3B` pre-puncture `P₁` base cap + ALL `2 * m` untouched
  `v6StepDKbB Qv`-clear exit-flank balls inside `B_d i`!
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- **All-Crossings B-Partner Two-Patch Finger Push → `SwBBPush_06` `P₁` Pre-Puncture Base & Flanks**:
Given ANY `.parallelTorus` branch `x` with `m` B-partner crossings landing on the pre-wall front doors
of pairwise-disjoint empty-band docks `B_d i` (`Sub24Seal_09A` / `SwV3BGlue_05`), composes the `m`
pairwise-disjoint two-patch finger diffeos (`CdxAstraV3B_02Y6`), thins the exterior from pure 2D core
clearance via `SwP1LinkB_02`, and feeds all `2 * m` generalized-affine wall patches into
`SwBBPush_06.swBBPush06_actualParBranch_pure2DCore_to_P1Base` — outputting a complete reframed `V3B`
pre-puncture base cap + ALL `2 * m` untouched `v6StepDKbB`-clear exit-flank balls inside `B_d i`! -/
theorem sub24Seal09_bPartner_branch_twoPatch_to_P1Base_and_flanks
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (C_pre : SmoothCap4D (extra05E_sub25_parBdry x))
    {Z_extra U_env : Set M} (hZ_cl : IsClosed Z_extra) (hU_open : IsOpen U_env)
    (hU_diam : HasControlDiameter r (extra05E_r1BodyRadius η_fill) U_env)
    (hC_P1 : Disjoint (Set.range C_pre.disc.framing) (swBBPush06ParBranchP1Obs sep x ∪ Z_extra))
    (hC_U : Set.range C_pre.disc.framing ⊆ U_env)
    {g m : ℕ} {R_src R_bdy : ℝ} (hRsrc_lt : R_src < R_bdy) (hRb1 : R_bdy < 1)
    (u_p : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hδ0 : ∀ j, 0 < δ j) (hu_in : ∀ j, ‖u_p j‖ + δ j < R_src)
    (hu_disj : Pairwise fun j₁ j₂ : Fin g => δ j₁ + δ j₂ < ‖u_p j₁ - u_p j₂‖)
    (c : Fin m → Euc 2) (ρ : Fin m → ℝ) (hρ0 : ∀ i, 0 < ρ i)
    (hc_in : ∀ i, ‖c i‖ + (5 / 4) * ρ i < R_src)
    (hc_disj : Pairwise fun i₁ i₂ : Fin m => (5 / 4) * ρ i₁ + (5 / 4) * ρ i₂ < ‖c i₁ - c i₂‖)
    (hc_avoid_u : ∀ i j, (5 / 4) * ρ i + δ j < ‖c i - u_p j‖)
    (l_of : Fin m → Qv.Q.S.κ) (θ_of θ₀_of e_dock η_of : Fin m → ℝ)
    (hθ_of : ∀ i, |θ_of i| ≤ 5 / 8) (he0_of : ∀ i, e_dock i ≠ 0) (he_of : ∀ i, |e_dock i| ≤ 1 / 4)
    (hη0 : ∀ i, 0 < η_of i) (hη8 : ∀ i, 2 * η_of i < 1 / 4)
    (hDock_pw : Pairwise fun i₁ i₂ : Fin m =>
      Disjoint (swCaseAAltRealWallChart Qv (l_of i₁) (θ_of i₁) (θ₀_of i₁) (e_dock i₁) '' sub24Seal07Box (2 * η_of i₁))
        (swCaseAAltRealWallChart Qv (l_of i₂) (θ_of i₂) (θ₀_of i₂) (e_dock i₂) '' sub24Seal07Box (2 * η_of i₂)))
    (hDock_obs : ∀ i,
      Disjoint (swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_dock i) '' sub24Seal07Box (2 * η_of i))
        (sub24Seal07AllDockObstacles sep ∪ Z_extra) ∧
      swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_dock i) '' sub24Seal07Box (2 * η_of i) ⊆ U_env)
    (hPre_door : ∀ i (u' : Euc 2), |u' 0 - (c i) 0| < ρ i / 2 → |u' 1 - (c i) 1| < ρ i →
      C_pre.disc.extMap (euc2ProdToEuc4 (u', 0)) =
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) ((1 / 2) * e_dock i)
          (WithLp.toLp 2 ![1 - η_of i, 4 * ((u' 0 - (c i) 0) / ρ i), 0, (u' 1 - (c i) 1) / ρ i]))
    (hPre_core_clear : ∀ (u' : ClosedD2), ‖u'.1‖ ≤ R_bdy → (∀ j : Fin g, δ j ≤ ‖u'.1 - u_p j‖) →
      C_pre.disc.core u' ∉ v6StepDKbB Qv ∧
      ∀ i : Fin m, ¬(|u'.1 0 - (c i) 0| < ρ i / 2 ∧ |u'.1 1 - (c i) 1| < ρ i) →
        C_pre.disc.core u' ∉
          swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_dock i) '' sub24Seal07Box (2 * η_of i))
    (hPre_collar_clear : ∀ (u' : Euc 2), R_bdy ≤ ‖u'‖ → ‖u'‖ < 1 → ∀ v : ClosedD2,
      C_pre.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv ∧
      ∀ i : Fin m, C_pre.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉
        swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_dock i) '' sub24Seal07Box (2 * η_of i)) :
    let B_d : Fin m → Set M := fun i =>
      swCaseAAltRealWallChart Qv (l_of i) (θ_of i) (θ₀_of i) (e_dock i) '' sub24Seal07Box (2 * η_of i)
    ∃ (C' : SmoothCap4D (extra05E_sub25_parBdry x)) (ρ_ext : Euc 2 → ℝ),
      ContDiff ℝ ∞ ρ_ext ∧ (∀ u, 0 < ρ_ext u ∧ ρ_ext u ≤ 1) ∧
      (∀ u, R_bdy ≤ ‖u‖ → ρ_ext u = 1) ∧
      Set.range C'.disc.framing ⊆ U_env ∧
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range C'.disc.framing) ∧
      Disjoint (Set.range C'.disc.framing) Z_extra ∧
      (∀ l : Qv.Q.S.κ, x.1 ≠ l → Disjoint (Set.range C'.disc.framing) (S1.T l).stage.toThickened.thickening) ∧
      Disjoint (Set.range C'.disc.framing) (s2bLocalFillGropeUnion S1) ∧
      Disjoint (Set.range C'.disc.framing) ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∧
      (∀ l : Qv.Q.S.κ, x.1 ≠ l → Disjoint (Set.range C'.disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
      (∀ l : Qv.Q.S.κ, Disjoint (Set.range C'.disc.framing) (SwarmV5.swarmRound2ExactDualCore Qv l (sep.M_B1 l))) ∧
      (∀ l : Qv.Q.S.κ, Disjoint (Set.range C'.disc.framing) ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      (∀ (u' : Euc 2) (v : ClosedD2), R_src ≤ ‖u'‖ → ‖u'‖ < 1 →
        C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∉ v6StepDKbB Qv) ∧
      (∀ (u' : Euc 2), ‖u'‖ < 1 → (∀ j : Fin g, δ j ≤ ‖u' - u_p j‖) →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u', v.1)) ∈ v6StepDKbB Qv ↔
          C'.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ v6StepDKbB Qv) ∧
      (∀ (u₀' u₁' : Euc 2), ‖u₀'‖ < 1 → ‖u₁'‖ < 1 →
        (∀ j : Fin g, δ j < ‖u₀' - u_p j‖) → (∀ j : Fin g, δ j < ‖u₁' - u_p j‖) →
        C'.disc.extMap (euc2ProdToEuc4 (u₀', 0)) ∉ v6StepDKbB Qv →
        C'.disc.extMap (euc2ProdToEuc4 (u₁', 0)) ∉ v6StepDKbB Qv →
        ∃ β : C(unitInterval, Euc 2), β 0 = u₀' ∧ β 1 = u₁' ∧
          ∀ s : unitInterval, ‖β s‖ < 1 ∧ (∀ j : Fin g, δ j < ‖β s - u_p j‖) ∧
            C'.disc.extMap (euc2ProdToEuc4 (β s, 0)) ∉ v6StepDKbB Qv) ∧
      (∀ (i : Fin m) (s_fl : ℝ), (s_fl = 1 ∨ s_fl = -1) →
        ∀ u' ∈ closedBall (c i + ρ i • WithLp.toLp 2 ![s_fl * (15 / 32), 0]) (ρ i / 64),
          ∃ hu' : u' ∈ ClosedD2, C'.disc.core ⟨u', hu'⟩ = C_pre.disc.core ⟨u', hu'⟩ ∧
            C'.disc.core ⟨u', hu'⟩ ∈ B_d i ∧ C'.disc.core ⟨u', hu'⟩ ∉ v6StepDKbB Qv) := by
  classical
  intro B_d
  have hCorner_pw := hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
  let e_half : Fin m → ℝ := fun i => (1 / 2 : ℝ) * e_dock i
  have hcore_ext (u : ClosedD2) : C_pre.disc.core u = C_pre.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
    (C_pre.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  -- Step 1: Compose the `m` pairwise-disjoint `SwV3BGlue_05` finger diffeos
  choose Φ_f hBf_sub hΦf_out _ _ hP_f hM_f _ _ hFclear hFlank using fun i =>
    swV3BGlue05_twoPatch_finger_in_emptyBandDock Qv hLift hCorner_pw (l_of i)
      (hθ_of i) (he0_of i) (he_of i) (mul_pos two_pos (hη0 i)) (hη8 i)
  have hΦf_outB (i : Fin m) (y : M) (hy : y ∉ B_d i) : Φ_f i y = y :=
    hΦf_out i y fun h => hy (hBf_sub i h)
  obtain ⟨Φ_all, hΦall_in, hΦall_out, hΦall_img⟩ :=
    cdxAstraV3B_combine_disjoint_ambient_diffeos Φ_f B_d hDock_pw hΦf_outB
  have hΦall_sub : Φ_all '' Set.range C_pre.disc.framing ⊆ Set.range C_pre.disc.framing ∪ ⋃ i, B_d i := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hU : y ∈ ⋃ i, B_d i
    · rcases Set.mem_iUnion.mp hU with ⟨i, hi⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hΦall_img i ▸ ⟨y, hi, rfl⟩⟩)
    · rw [hΦall_out y hU]; exact Or.inl hy
  have hK_disj : Disjoint (Φ_all '' Set.range C_pre.disc.framing) (stage3WhitneyObstacle P Qv.Q.S.F') := by
    refine (C_pre.disc.disjoint_K.union_left (disjoint_iUnion_left.mpr fun i =>
      (hDock_obs i).1.mono_right (fun _ hw => Or.inl (Or.inl (Or.inl (Or.inr hw)))))).mono_left hΦall_sub
  have hBdry_fix : ∀ q : attachingRegion, Φ_all ((extra05E_sub25_parBdry x).map q) =
      (extra05E_sub25_parBdry x).map q := fun q => hΦall_out _ fun hU => by
    rcases Set.mem_iUnion.mp hU with ⟨i, hi⟩
    have hsub : (extra05E_sub25_parBdry x).map q ∈ (S1.T x.1).stage.toThickened.thickening := by
      rcases x with ⟨k, ⟨j | j, _⟩⟩
      · exact (S1.T k).stage.toThickened.basisA_subset j ⟨q, rfl⟩
      · exact (S1.T k).stage.toThickened.basisB_subset j ⟨q, rfl⟩
    exact Set.disjoint_left.mp (hDock_obs i).1 hi
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨x.1, hsub⟩)))))))
  let C_push : SmoothCap4D (extra05E_sub25_parBdry x) := C_pre.mapDiffeoRel Φ_all hK_disj hBdry_fix
  -- Step 2: Index the `2 * m` patches
  let idxOf (k : Fin (2 * m)) : Fin m := ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  let topOf (k : Fin (2 * m)) : Bool := k.1 % 2 == 0
  let c_2m (k : Fin (2 * m)) : Euc 2 :=
    c (idxOf k) + ρ (idxOf k) • (if topOf k then WithLp.toLp 2 ![0, 1 / 2] else WithLp.toLp 2 ![0, -(1 / 2)])
  let θ_2m (k : Fin (2 * m)) : ℝ :=
    if topOf k then θ_of (idxOf k) + e_half (idxOf k) / 2 else θ_of (idxOf k) - e_half (idxOf k) / 2
  let A_2m (k : Fin (2 * m)) : Fin 2 → Fin 2 → ℝ :=
    swBBPush06Glue04Mat (topOf k) (θ_of (idxOf k)) (θ_2m k) (η_of (idxOf k)) (ρ (idxOf k))
  let rw_2m (k : Fin (2 * m)) : ℝ := (17 / 64) * ρ (idxOf k)
  let Rm_2m (k : Fin (2 * m)) : ℝ := (19 / 64) * ρ (idxOf k)
  let Ro_2m (k : Fin (2 * m)) : ℝ := (5 / 16) * ρ (idxOf k)
  have hehalf_abs (i : Fin m) : |e_half i| ≤ 1 / 4 := by
    dsimp only [e_half]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [he_of i]
  have hFit (k : Fin (2 * m)) := swBBPush06_glue04_twoPatch_genAffine_fit Qv (l_of (idxOf k)) (topOf k)
    (θ₀ := θ₀_of (idxOf k)) (e := e_half (idxOf k)) (c_2m k) (hθ_of (idxOf k))
    (hehalf_abs (idxOf k)) (hη0 (idxOf k)) (by linarith [hη8 (idxOf k)]) (hρ0 (idxOf k))
  have hc2m_shift (k : Fin (2 * m)) : ‖c_2m k - c (idxOf k)‖ = (1 / 2) * ρ (idxOf k) := by
    dsimp only [c_2m]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hρ0 _).le]
    have hn : ‖(if topOf k then (WithLp.toLp 2 ![0, 1 / 2] : Euc 2) else WithLp.toLp 2 ![0, -(1 / 2)])‖ = 1 / 2 := by
      cases topOf k <;> {
        have hsq : ‖(WithLp.toLp 2 ![0, _] : Euc 2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 ![0, _] : Euc 2)] }
    rw [hn]; ring
  have hPre_in_Bd (i : Fin m) (u' : Euc 2) (h0 : |u' 0 - (c i) 0| < ρ i / 2) (h1 : |u' 1 - (c i) 1| < ρ i) :
      C_pre.disc.extMap (euc2ProdToEuc4 (u', 0)) ∈ B_d i := by
    rw [hPre_door i u' h0 h1]
    have h4 : |4 * ((u' 0 - (c i) 0) / ρ i)| ≤ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (hρ0 i),
        mul_div_assoc', div_le_iff₀ (hρ0 i)]; linarith
    have hu1 : |(u' 1 - (c i) 1) / ρ i| ≤ 1 := by
      rw [abs_div, abs_of_pos (hρ0 i), div_le_one (hρ0 i)]; linarith
    refine ⟨WithLp.toLp 2 ![1 - η_of i, 4 * ((u' 0 - (c i) 0) / ρ i), 0, (1 / 2) * ((u' 1 - (c i) 1) / ρ i)],
      ⟨by change |(1 - η_of i) - 1| ≤ 2 * η_of i
          rw [show (1 - η_of i) - 1 = -η_of i by ring, abs_neg, abs_of_pos (hη0 i)]; linarith [hη0 i],
       h4, ?_⟩, ?_⟩
    · change (WithLp.toLp 2 ![0, (1 / 2 : ℝ) * ((u' 1 - (c i) 1) / ρ i)] : Euc 2) ∈ ClosedD2
      have hvec : (WithLp.toLp 2 ![0, (1 / 2 : ℝ) * ((u' 1 - (c i) 1) / ρ i)] : Euc 2) =
          ((1 / 2 : ℝ) * ((u' 1 - (c i) 1) / ρ i)) • WithLp.toLp 2 ![0, 1] := by
        ext j; fin_cases j <;> simp
      have hn1 : ‖(WithLp.toLp 2 ![0, 1] : Euc 2)‖ = 1 := by
        have hsq : ‖(WithLp.toLp 2 ![0, 1] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1] : Euc 2)]
      rw [hvec, mem_closedBall_zero_iff, norm_smul, hn1, mul_one, Real.norm_eq_abs,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · unfold swCaseAAltRealWallChart; congr 1
      simpa only [mul_zero] using (swV3BGlue05_realWallModel_scale_e (θ_of i) (θ₀_of i) (e_dock i) (1 / 2)
        (1 - η_of i) (4 * ((u' 0 - (c i) 0) / ρ i)) 0 ((u' 1 - (c i) 1) / ρ i)).symm
  -- Helper: exact `swBBPush06GenAffineWall` agreement on `‖u' - c_2m k‖ ≤ Ro_2m k`
  have hPush_core_le (k : Fin (2 * m)) (u' : Euc 2) (hu' : ‖u' - c_2m k‖ ≤ Ro_2m k) :
      swBBPush06GenAffineWall Qv (l_of (idxOf k)) (θ_2m k) (θ₀_of (idxOf k)) (e_half (idxOf k)) (A_2m k) (c_2m k)
        (euc2ProdToEuc4 (u', 0)) = C_push.disc.extMap (euc2ProdToEuc4 (u', 0)) := by
    let i := idxOf k
    let u_loc : Euc 2 := (1 / ρ i) • (u' - c i)
    have hloc_ball : u_loc ∈ closedBall (if topOf k then WithLp.toLp 2 ![0, 1 / 2] else WithLp.toLp 2 ![0, -(1 / 2)]) (5 / 16) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : u_loc - (if topOf k then WithLp.toLp 2 ![0, 1 / 2] else WithLp.toLp 2 ![0, -(1 / 2)]) =
          (1 / ρ i) • (u' - c_2m k) := by
        dsimp only [u_loc, c_2m, i]
        rw [smul_sub, smul_sub, smul_add, smul_smul, one_div_mul_cancel (hρ0 _).ne', one_smul]; abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (hρ0 i).le),
        one_div, inv_mul_le_iff₀ (hρ0 i)]
      dsimp only [Ro_2m] at hu'; linarith
    have hrect : |u' 0 - (c i) 0| < ρ i / 2 ∧ |u' 1 - (c i) 1| < ρ i := by
      have hd0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - c_2m k) 0).trans hu'
      have hd1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - c_2m k) 1).trans hu'
      cases htk : topOf k <;> {
        have h0eq : (u' - c_2m k) 0 = u' 0 - (c i) 0 := by simp [c_2m, htk, i]
        have h1eq : (u' - c_2m k) 1 = u' 1 - (c i) 1 - (if topOf k then (1 / 2) * ρ i else -((1 / 2) * ρ i)) := by
          simp [c_2m, htk, i]; ring
        rw [h0eq] at hd0; rw [h1eq, htk] at hd1; simp at hd1
        dsimp only [Ro_2m] at hd0 hd1
        exact ⟨by linarith [hρ0 i], abs_lt.mpr ⟨by linarith [(abs_le.mp hd1).1, hρ0 i],
          by linarith [(abs_le.mp hd1).2, hρ0 i]⟩⟩ }
    change _ = Φ_all (C_pre.disc.extMap (euc2ProdToEuc4 (u', 0)))
    rw [hΦall_in i _ (hPre_in_Bd i u' hrect.1 hrect.2), hPre_door i u' hrect.1 hrect.2, (hFit k).2.2.2.2.2.2.2 u']
    have hu0 : u_loc 0 = (u' 0 - (c i) 0) / ρ i := by simp [u_loc, div_eq_inv_mul]
    have hu1 : u_loc 1 = (u' 1 - (c i) 1) / ρ i := by simp [u_loc, div_eq_inv_mul]
    have hη_eq : 2 * η_of i / 2 = η_of i := by ring
    cases htk : topOf k
    · simp only [htk, Bool.false_eq_true, ↓reduceIte] at hloc_ball ⊢
      have hM := (hM_f i u_loc hloc_ball).2.2.2
      rw [hη_eq, hu0, hu1] at hM; rw [hM]
      have hθe : θ_2m k = θ_of i - e_half i / 2 := by simp [θ_2m, htk, i]
      rw [← hθe]; apply congrArg (swCaseAAltRealWallChart Qv (l_of i) (θ_2m k) (θ₀_of i) (e_half i))
      ext j; fin_cases j
      · have h1 : (c_2m k) 1 = (c i) 1 - (1 / 2) * ρ i := by simp [c_2m, htk, i]; ring
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, h1]; field_simp [(hρ0 i).ne']; ring
      · have h0' : (c_2m k) 0 = (c i) 0 := by simp [c_2m, htk, i]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, h0', hθe]; rfl
      · rfl
      · rfl
    · simp only [htk, ↓reduceIte] at hloc_ball ⊢
      have hP := (hP_f i u_loc hloc_ball).2.2.2
      rw [hη_eq, hu0, hu1] at hP; rw [hP]
      have hθe : θ_2m k = θ_of i + e_half i / 2 := by simp [θ_2m, htk, i]
      rw [← hθe]; apply congrArg (swCaseAAltRealWallChart Qv (l_of i) (θ_2m k) (θ₀_of i) (e_half i))
      ext j; fin_cases j
      · have h1 : (c_2m k) 1 = (c i) 1 + (1 / 2) * ρ i := by simp [c_2m, htk, i]; ring
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, h1]; field_simp [(hρ0 i).ne']; ring
      · have h0' : (c_2m k) 0 = (c i) 0 := by simp [c_2m, htk, i]
        simp only [WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, h0', hθe]; rfl
      · rfl
      · rfl
  -- Step 3: Thin exterior of `C_push` from pure 2D core clearance via `SwP1LinkB_02`!
  let E_ext : Set (Euc 2) :=
    (⋂ j : Fin g, {u' | δ j ≤ ‖u' - u_p j‖}) ∩ (⋂ k : Fin (2 * m), {u' | Rm_2m k ≤ ‖u' - c_2m k‖})
  have hE_cl : IsClosed E_ext :=
    (isClosed_iInter fun j => isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_iInter fun k => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hPatch_clear_outer (k : Fin (2 * m)) (u' : ClosedD2) (hlo : Rm_2m k ≤ ‖u'.1 - c_2m k‖)
      (hhi : ‖u'.1 - c_2m k‖ ≤ Ro_2m k) : C_push.disc.core u' ∉ v6StepDKbB Qv := by
    let i := idxOf k
    have hcore_p : C_push.disc.core u' = C_push.disc.extMap (euc2ProdToEuc4 (u'.1, 0)) :=
      (C_push.disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rw [hcore_p, ← hPush_core_le k u'.1 hhi]
    have hbox : euc2ProdToEuc4 (u'.1, 0) ∈ swBBPush06GenAffineBox (A_2m k) (c_2m k) := by
      have hd0 : |u'.1 0 - (c_2m k) 0| ≤ (5 / 16) * ρ i := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u'.1 - c_2m k) 0).trans hhi
      have hd1 : |u'.1 1 - (c_2m k) 1| ≤ (5 / 16) * ρ i := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u'.1 - c_2m k) 1).trans hhi
      have hcos_y : (3 / 4 : ℝ) < Real.cos (θ_of i) := by
        have hsq : θ_of i ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (θ_of i), hθ_of i]
        linarith [Real.one_sub_sq_div_two_le_cos (x := θ_of i)]
      have hs1 : |(if topOf k then -(8 * η_of i / 3) else 8 * η_of i / 3) / ρ i * (u'.1 1 - (c_2m k) 1)| ≤ (5 / 6) * η_of i := by
        have hsn : |(if topOf k then -(8 * η_of i / 3) else 8 * η_of i / 3)| = 8 * η_of i / 3 := by
          cases topOf k <;> simp [abs_neg, abs_of_pos (by linarith [hη0 i] : 0 < 8 * η_of i / 3)]
        rw [abs_mul, abs_div, hsn, abs_of_pos (hρ0 i), div_mul_eq_mul_div, div_le_iff₀ (hρ0 i)]
        nlinarith [hη0 i, hρ0 i]
      refine ⟨by change 0 < 1 + (0 * (u'.1 0 - (c_2m k) 0) + (if topOf k then -(8 * η_of i / 3) else 8 * η_of i / 3) / ρ i * (u'.1 1 - (c_2m k) 1))
                 rw [zero_mul, zero_add]; linarith [(abs_le.mp hs1).1, hη8 i],
        by change 1 + (0 * (u'.1 0 - (c_2m k) 0) + (if topOf k then -(8 * η_of i / 3) else 8 * η_of i / 3) / ρ i * (u'.1 1 - (c_2m k) 1)) < 3 / 2
           rw [zero_mul, zero_add]; linarith [(abs_le.mp hs1).2, hη8 i],
        by change |((4 * (Real.cos (θ_2m k) / Real.cos (θ_of i))) / ρ i) * (u'.1 0 - (c_2m k) 0) + 0 * (u'.1 1 - (c_2m k) 1)| < 2
           rw [zero_mul, add_zero, abs_mul, abs_div, abs_of_pos (hρ0 i), abs_mul,
             abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_div, abs_of_pos (by linarith)]
           have hdiv : |Real.cos (θ_2m k)| / Real.cos (θ_of i) < 4 / 3 := by
             rw [div_lt_iff₀ (by linarith)]; linarith [Real.abs_cos_le_one (θ_2m k)]
           rw [div_mul_eq_mul_div, div_lt_iff₀ (hρ0 i)]; nlinarith [hρ0 i, abs_nonneg (u'.1 0 - (c_2m k) 0)],
        by simp, by simp⟩
    have hreg := swBBPush06_genAffineWall_regular_embedding Qv hLift hCorner_pw (l_of i)
      (hFit k).1 (mul_ne_zero (by norm_num) (he0_of i)) (hehalf_abs i) (hFit k).2.1 (c_2m k)
    intro hmem
    have hcs := (hreg.2.2.2.2 u'.1 ⟨0, mem_closedBall_self zero_le_one⟩ hbox).mp hmem
    have hlt_r := ((swBBPush06_genAffineWall_contactSet_convex_and_radius (A_2m k) (c_2m k) (θ_2m k)
      (hFit k).2.1).2 u'.1 hcs).trans_lt (hFit k).2.2.2.2.2.1
    dsimp only [Rm_2m, rw_2m] at hlo hlt_r; linarith [hρ0 i]
  have hCore_E : ∀ u' : ClosedD2, u'.1 ∈ E_ext → ‖u'.1‖ ≤ R_bdy → C_push.disc.core u' ∉ v6StepDKbB Qv := by
    intro u' huE huRb
    have hju : ∀ j : Fin g, δ j ≤ ‖u'.1 - u_p j‖ := fun j => Set.mem_iInter.mp huE.1 j
    have hku : ∀ k : Fin (2 * m), Rm_2m k ≤ ‖u'.1 - c_2m k‖ := fun k => Set.mem_iInter.mp huE.2 k
    by_cases hR : ∃ i : Fin m, |u'.1 0 - (c i) 0| < ρ i / 2 ∧ |u'.1 1 - (c i) 1| < ρ i
    · rcases hR with ⟨i, h0, h1⟩
      let u_loc : Euc 2 := (1 / ρ i) • (u'.1 - c i)
      by_cases hP : u_loc ∈ closedBall (WithLp.toLp 2 ![0, 1 / 2]) (5 / 16)
      · let k : Fin (2 * m) := ⟨2 * i.1, by omega⟩
        have hk_idx : idxOf k = i := Fin.ext (by dsimp [idxOf, k]; omega)
        have hk_top : topOf k = true := by dsimp [topOf, k]; simp
        have hhi : ‖u'.1 - c_2m k‖ ≤ Ro_2m k := by
          have hdiff : u'.1 - c_2m k = ρ i • (u_loc - WithLp.toLp 2 ![0, 1 / 2]) := by
            dsimp only [u_loc, c_2m]; rw [hk_idx, hk_top, smul_sub, smul_smul, mul_one_div_cancel (hρ0 i).ne', one_smul]
            simp [sub_add_eq_sub_sub]
          rw [hdiff, norm_smul, Real.norm_of_nonneg (hρ0 i).le]
          have h1' : ‖u_loc - WithLp.toLp 2 ![0, 1 / 2]‖ ≤ 5 / 16 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hP
          dsimp only [Ro_2m]; rw [hk_idx]; nlinarith [hρ0 i]
        exact hPatch_clear_outer k u' (hku k) hhi
      · by_cases hM : u_loc ∈ closedBall (WithLp.toLp 2 ![0, -(1 / 2)]) (5 / 16)
        · let k : Fin (2 * m) := ⟨2 * i.1 + 1, by omega⟩
          have hk_idx : idxOf k = i := Fin.ext (by dsimp [idxOf, k]; omega)
          have hk_top : topOf k = false := by dsimp [topOf, k]; simp
          have hhi : ‖u'.1 - c_2m k‖ ≤ Ro_2m k := by
            have hdiff : u'.1 - c_2m k = ρ i • (u_loc - WithLp.toLp 2 ![0, -(1 / 2)]) := by
              dsimp only [u_loc, c_2m]; rw [hk_idx, hk_top, smul_sub, smul_smul, mul_one_div_cancel (hρ0 i).ne', one_smul]
              simp [sub_add_eq_sub_sub]
            rw [hdiff, norm_smul, Real.norm_of_nonneg (hρ0 i).le]
            have h1' : ‖u_loc - WithLp.toLp 2 ![0, -(1 / 2)]‖ ≤ 5 / 16 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hM
            dsimp only [Ro_2m]; rw [hk_idx]; nlinarith [hρ0 i]
          exact hPatch_clear_outer k u' (hku k) hhi
        · change Φ_all (C_pre.disc.core u') ∉ v6StepDKbB Qv
          rw [hcore_ext u', hΦall_in i _ (hPre_in_Bd i u'.1 h0 h1), hPre_door i u'.1 h0 h1]
          have hu0 : u_loc 0 = (u'.1 0 - (c i) 0) / ρ i := by simp [u_loc, div_eq_inv_mul]
          have hu1 : u_loc 1 = (u'.1 1 - (c i) 1) / ρ i := by simp [u_loc, div_eq_inv_mul]
          have h4lt : |4 * u_loc 0| < 2 := by
            rw [hu0, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (hρ0 i),
              mul_div_assoc', div_lt_iff₀ (hρ0 i)]; linarith
          have hu1lt : |u_loc 1| < 1 := by rw [hu1, abs_div, abs_of_pos (hρ0 i), div_lt_one (hρ0 i)]; linarith
          have hcl := hFclear i u_loc h4lt hu1lt hP hM
          rwa [show 2 * η_of i / 2 = η_of i by ring, hu0, hu1] at hcl
    · push Not at hR
      change Φ_all (C_pre.disc.core u') ∉ v6StepDKbB Qv
      have hnotB : C_pre.disc.core u' ∉ ⋃ i, B_d i := by
        rintro hU; rcases Set.mem_iUnion.mp hU with ⟨i, hi⟩
        exact (hPre_core_clear u' huRb hju).2 i (fun h => not_lt.mpr (hR i h.1) h.2) hi
      rw [hΦall_out _ hnotB]; exact (hPre_core_clear u' huRb hju).1
  obtain ⟨C_thin, _, _, _, _, _, hThin_core, _, hThin_sub, hThin_out⟩ :=
    swP1LinkB02_selective_exterior_same_native_collar_gen C_push (bdyV2_v6StepDKbB_isClosed Qv)
      hE_cl isClosed_empty hRb1 hCore_E (fun _ hp => False.elim hp) fun q hlo hlt => by
        rw [← C_push.disc.extMap_eq q]
        change Φ_all (C_pre.disc.extMap (euc2ProdToEuc4 (q.1.1, q.2.1))) ∉ v6StepDKbB Qv
        have hnotB : C_pre.disc.extMap (euc2ProdToEuc4 (q.1.1, q.2.1)) ∉ ⋃ i, B_d i := by
          rintro hU; rcases Set.mem_iUnion.mp hU with ⟨i, hi⟩
          exact (hPre_collar_clear q.1.1 hlo hlt q.2).2 i hi
        rw [hΦall_out _ hnotB]; exact (hPre_collar_clear q.1.1 hlo hlt q.2).1
  -- Step 4: Feed `C_thin` into `SwBBPush_06.swBBPush06_actualParBranch_pure2DCore_to_P1Base`!
  have hPush_P1 : Disjoint (Set.range C_push.disc.framing) (swBBPush06ParBranchP1Obs sep x ∪ Z_extra) := by
    refine (hC_P1.union_left (disjoint_iUnion_left.mpr fun i =>
      (hDock_obs i).1.mono_right (Set.union_subset_union_left _ (sub24Seal09_P1Obs_subset_allDockObstacles sep x)))).mono_left ?_
    rintro _ ⟨q, rfl⟩; exact hΦall_sub ⟨C_pre.disc.framing q, ⟨q, rfl⟩, rfl⟩
  have hPush_U : Set.range C_push.disc.framing ⊆ U_env := by
    rintro _ ⟨q, rfl⟩; rcases hΦall_sub ⟨C_pre.disc.framing q, ⟨q, rfl⟩, rfl⟩ with h1 | h2
    · exact hC_U h1
    · rcases Set.mem_iUnion.mp h2 with ⟨i, hi⟩; exact (hDock_obs i).2 hi
  have hc2m_in (k : Fin (2 * m)) : ‖c_2m k‖ + Ro_2m k < R_src := by
    have := norm_le_norm_sub_add (c_2m k) (c (idxOf k)); rw [hc2m_shift k] at this
    dsimp only [Ro_2m]; linarith [hc_in (idxOf k), hρ0 (idxOf k)]
  have hc2m_disj : Pairwise fun k₁ k₂ : Fin (2 * m) => Ro_2m k₁ + Ro_2m k₂ < ‖c_2m k₁ - c_2m k₂‖ := by
    intro k₁ k₂ hne
    by_cases hi : idxOf k₁ = idxOf k₂
    · have ht_ne : topOf k₁ ≠ topOf k₂ := fun ht => hne (Fin.ext (by
        have h1 : k₁.1 / 2 = k₂.1 / 2 := congrArg Fin.val hi
        have h2 : (k₁.1 % 2 == 0) = (k₂.1 % 2 == 0) := ht
        cases Nat.mod_two_eq_zero_or_one k₁.1 <;> cases Nat.mod_two_eq_zero_or_one k₂.1 <;> simp_all <;> omega))
      have hn : ‖c_2m k₁ - c_2m k₂‖ = ρ (idxOf k₁) := by
        dsimp only [c_2m]; rw [hi]
        cases h1 : topOf k₁ <;> cases h2 : topOf k₂
        · exact False.elim (ht_ne (h1.trans h2.symm))
        · have hv : (c (idxOf k₂) + ρ (idxOf k₂) • WithLp.toLp 2 ![0, -(1 / 2)]) -
              (c (idxOf k₂) + ρ (idxOf k₂) • WithLp.toLp 2 ![0, 1 / 2]) =
              ρ (idxOf k₂) • WithLp.toLp 2 ![0, -1] := by ext j; fin_cases j <;> simp <;> ring
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [hv, norm_smul, Real.norm_of_nonneg (hρ0 _).le]
          have hsq : ‖(WithLp.toLp 2 ![0, -1] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
          nlinarith [norm_nonneg (WithLp.toLp 2 ![0, -1] : Euc 2)]
        · have hv : (c (idxOf k₂) + ρ (idxOf k₂) • WithLp.toLp 2 ![0, 1 / 2]) -
              (c (idxOf k₂) + ρ (idxOf k₂) • WithLp.toLp 2 ![0, -(1 / 2)]) =
              ρ (idxOf k₂) • WithLp.toLp 2 ![0, 1] := by ext j; fin_cases j <;> simp <;> ring
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [hv, norm_smul, Real.norm_of_nonneg (hρ0 _).le]
          have hsq : ‖(WithLp.toLp 2 ![0, 1] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
          nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1] : Euc 2)]
        · exact False.elim (ht_ne (h1.trans h2.symm))
      rw [hn]; dsimp only [Ro_2m]; rw [hi]; linarith [hρ0 (idxOf k₂)]
    · have htri : ‖c (idxOf k₁) - c (idxOf k₂)‖ ≤ ‖c_2m k₁ - c_2m k₂‖ + ‖c_2m k₁ - c (idxOf k₁)‖ + ‖c_2m k₂ - c (idxOf k₂)‖ := by
        calc ‖c (idxOf k₁) - c (idxOf k₂)‖ = ‖(c_2m k₁ - c_2m k₂) - (c_2m k₁ - c (idxOf k₁)) + (c_2m k₂ - c (idxOf k₂))‖ := by congr 1; abel
          _ ≤ ‖(c_2m k₁ - c_2m k₂) - (c_2m k₁ - c (idxOf k₁))‖ + ‖c_2m k₂ - c (idxOf k₂)‖ := norm_add_le _ _
          _ ≤ ‖c_2m k₁ - c_2m k₂‖ + ‖c_2m k₁ - c (idxOf k₁)‖ + ‖c_2m k₂ - c (idxOf k₂)‖ := by linarith [norm_sub_le (c_2m k₁ - c_2m k₂) (c_2m k₁ - c (idxOf k₁))]
      rw [hc2m_shift k₁, hc2m_shift k₂] at htri
      dsimp only [Ro_2m]; linarith [hc_disj hi, hρ0 (idxOf k₁), hρ0 (idxOf k₂)]
  have hc2m_u (k : Fin (2 * m)) (j : Fin g) : Ro_2m k + δ j < ‖c_2m k - u_p j‖ := by
    have htri : ‖c (idxOf k) - u_p j‖ ≤ ‖c_2m k - u_p j‖ + ‖c_2m k - c (idxOf k)‖ := by
      calc ‖c (idxOf k) - u_p j‖ = ‖(c_2m k - u_p j) - (c_2m k - c (idxOf k))‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    rw [hc2m_shift k] at htri; dsimp only [Ro_2m]; linarith [hc_avoid_u (idxOf k) j, hρ0 (idxOf k)]
  have hDock_cl (k : Fin (2 * m)) (u' : Euc 2) (hu' : u' ∈ closedBall (c_2m k) (rw_2m k)) (n : ClosedD2) :
      swBBPush06GenAffineWall Qv (l_of (idxOf k)) (θ_2m k) (θ₀_of (idxOf k)) (e_half (idxOf k)) (A_2m k) (c_2m k)
        (euc2ProdToEuc4 (u', n.1)) ∉ (swBBPush06ParBranchP1Obs sep x ∪ Z_extra) ∧
      swBBPush06GenAffineWall Qv (l_of (idxOf k)) (θ_2m k) (θ₀_of (idxOf k)) (e_half (idxOf k)) (A_2m k) (c_2m k)
        (euc2ProdToEuc4 (u', n.1)) ∈ U_env := by
    let i := idxOf k
    have hmem : swBBPush06GenAffineWall Qv (l_of i) (θ_2m k) (θ₀_of i) (e_half i) (A_2m k) (c_2m k)
        (euc2ProdToEuc4 (u', n.1)) ∈ B_d i := by
      have hdu : ‖u' - c_2m k‖ ≤ (17 / 64) * ρ i := by simpa [Metric.mem_closedBall, dist_eq_norm, rw_2m] using hu'
      have hd0 : |u' 0 - (c_2m k) 0| ≤ (17 / 64) * ρ i := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - c_2m k) 0).trans hdu
      have hd1 : |u' 1 - (c_2m k) 1| ≤ (17 / 64) * ρ i := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - c_2m k) 1).trans hdu
      set s_val : ℝ := if topOf k then -(8 * η_of i / 3) else 8 * η_of i / 3
      set r_u' : ℝ := 1 + (s_val / ρ i) * (u' 1 - (c_2m k) 1)
      set w_b : ℝ := (4 / ρ i) * (u' 0 - (c_2m k) 0)
      set c_n : ℝ := if topOf k then 1 / 2 else -(1 / 2)
      have hθs : θ_2m k = θ_of i + e_half i * c_n := by dsimp [θ_2m, c_n]; cases topOf k <;> ring
      have hru_bd : |r_u' - 1| ≤ 2 * η_of i := by
        have hs : |s_val| = 8 * η_of i / 3 := by dsimp [s_val]; cases topOf k <;> simp [abs_neg, abs_of_pos (by linarith [hη0 i] : 0 < 8 * η_of i / 3)]
        rw [show r_u' - 1 = (s_val / ρ i) * (u' 1 - (c_2m k) 1) by ring, abs_mul, abs_div, hs, abs_of_pos (hρ0 i),
          div_mul_eq_mul_div, div_le_iff₀ (hρ0 i)]; nlinarith [hη0 i, hρ0 i]
      have hwb_bd : |w_b| ≤ 2 := by
        dsimp only [w_b]; rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (hρ0 i),
          div_mul_eq_mul_div, div_le_iff₀ (hρ0 i)]; linarith [hρ0 i]
      refine ⟨WithLp.toLp 2 ![r_u', w_b, (1 / 2) * n.1 0, (1 / 2) * (c_n + n.1 1)], ⟨hru_bd, hwb_bd, ?_⟩, ?_⟩
      · change (WithLp.toLp 2 ![(1 / 2) * n.1 0, (1 / 2) * (c_n + n.1 1)] : Euc 2) ∈ ClosedD2
        rw [mem_closedBall_zero_iff]
        have hn_sq : n.1 0 ^ 2 + n.1 1 ^ 2 ≤ 1 := by
          have := mem_closedBall_zero_iff.mp n.2
          rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
          simpa [Real.norm_eq_abs] using this
        have hcn : c_n ^ 2 = 1 / 4 := by dsimp [c_n]; cases topOf k <;> norm_num
        have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ) * n.1 0, (1 / 2 : ℝ) * (c_n + n.1 1)] : Euc 2)‖ ^ 2 =
            (1 / 4) * (n.1 0 ^ 2 + (c_n + n.1 1) ^ 2) := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]; ring
        have hn1 : |n.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 1).trans (mem_closedBall_zero_iff.mp n.2)
        have hcn1 : |c_n * n.1 1| ≤ 1 / 2 := by
          rw [abs_mul]; have : |c_n| = 1 / 2 := by dsimp [c_n]; cases topOf k <;> norm_num
          rw [this]; linarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ) * n.1 0, (1 / 2 : ℝ) * (c_n + n.1 1)] : Euc 2),
          (abs_le.mp hcn1).2]
      · unfold swBBPush06GenAffineWall swCaseAAltRealWallChart; congr 1
        rw [← swV3BGlue05_realWallModel_scale_e (θ_of i) (θ₀_of i) (e_dock i) (1 / 2) r_u' w_b (n.1 0) (c_n + n.1 1)]
        have hsh := swV3BGlue04_realWallModel_shift_n1 (θ := θ_of i) (θ₀ := θ₀_of i) (e := e_half i)
          (c_n := c_n) (r_u := r_u') (w := w_b) (n₀ := n.1 0) (n₁ := n.1 1)
          (by linarith [hθ_of i]) (by rw [← hθs]; exact (hFit k).1)
        rw [hsh, ← hθs]; congr 1; ext j; fin_cases j
        · change r_u' = 1 + (A_2m k 0 0 * (u' 0 - (c_2m k) 0) + A_2m k 0 1 * (u' 1 - (c_2m k) 1))
          dsimp only [r_u', A_2m, swBBPush06Glue04Mat, s_val, i]; ring
        · change w_b * (Real.cos (θ_2m k) / Real.cos (θ_of i)) =
            A_2m k 1 0 * (u' 0 - (c_2m k) 0) + A_2m k 1 1 * (u' 1 - (c_2m k) 1)
          dsimp only [w_b, A_2m, swBBPush06Glue04Mat, i]; ring
        · rfl
        · rfl
    exact ⟨fun h => Set.disjoint_left.mp (hDock_obs i).1 hmem
      (h.elim (fun hP => Or.inl (sub24Seal09_P1Obs_subset_allDockObstacles sep x hP)) Or.inr), (hDock_obs i).2 hmem⟩
  obtain ⟨C', ρ_ext, hρcd, hρbd, hρbdy, hcore', _, hU', hDiam', hZ', hS1', hLoc', hColOwn', hColFor', hMB', hCr',
      hOut', hFib', hPath'⟩ :=
    swBBPush06_actualParBranch_pure2DCore_to_P1Base hFull sep x C_thin hZ_cl hU_open hU_diam
      (hPush_P1.mono_left hThin_sub) (hThin_sub.trans hPush_U) hRsrc_lt hRb1 u_p δ hδ0 hu_in hu_disj
      c_2m rw_2m Rm_2m Ro_2m Ro_2m (fun k => (hFit k).2.2.1) (fun k => (hFit k).2.2.2.1)
      (fun k => (hFit k).2.2.2.2.1) (fun _ => le_rfl) hc2m_in hc2m_disj hc2m_u
      (fun k => l_of (idxOf k)) θ_2m (fun k => θ₀_of (idxOf k)) (fun k => e_half (idxOf k)) A_2m
      (fun k => (hFit k).1) (fun k => mul_ne_zero (by norm_num) (he0_of (idxOf k)))
      (fun k => hehalf_abs (idxOf k))
      (fun k => (hFit k).2.1) (fun k => (hFit k).2.2.2.2.2.2.1) (fun k => (hFit k).2.2.2.2.2.1)
      (fun k u' hu' => by
        rw [hPush_core_le k u' hu'.le]
        have hu1 : ‖u'‖ < 1 := by
          have := norm_le_norm_sub_add u' (c_2m k); linarith [hc2m_in k, hRsrc_lt, hRb1]
        let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu1.le⟩
        change C_push.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩)) =
          C_thin.disc.extMap (handleToEuc4 (uD, ⟨0, mem_closedBall_self zero_le_one⟩))
        rw [C_push.disc.extMap_eq, C_thin.disc.extMap_eq]; exact (hThin_core uD).symm)
      hDock_cl (fun u' hu1 hju hku v => hThin_out u' ⟨Set.mem_iInter.mpr hju, Set.mem_iInter.mpr hku⟩ hu1 v)
  refine ⟨C', ρ_ext, hρcd, hρbd, hρbdy, hU', hDiam', hZ', hS1', hLoc', hColOwn', hColFor', hMB', hCr',
    hOut', hFib', hPath', ?_⟩
  intro i s_fl hs_fl u' hu'
  have hdu : ‖u' - (c i + ρ i • WithLp.toLp 2 ![s_fl * (15 / 32), 0])‖ ≤ ρ i / 64 := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hu'
  have hu1 : ‖u'‖ ≤ 1 := by
    have h1 := norm_le_norm_sub_add u' (c i + ρ i • WithLp.toLp 2 ![s_fl * (15 / 32), 0])
    have h2 := norm_add_le (c i) (ρ i • WithLp.toLp 2 ![s_fl * (15 / 32), 0])
    have h3 : ‖(WithLp.toLp 2 ![s_fl * (15 / 32), 0] : Euc 2)‖ = 15 / 32 := by
      have hsq : ‖(WithLp.toLp 2 ![s_fl * (15 / 32), 0] : Euc 2)‖ ^ 2 = (15 / 32 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; rcases hs_fl with rfl | rfl <;> norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![s_fl * (15 / 32), 0] : Euc 2)]
    rw [norm_smul, Real.norm_of_nonneg (hρ0 i).le, h3] at h2
    linarith [hc_in i, hRsrc_lt, hRb1, hρ0 i]
  refine ⟨mem_closedBall_zero_iff.mpr hu1, ?_⟩
  let u_loc : Euc 2 := (1 / ρ i) • (u' - c i)
  have hloc_fl : u_loc ∈ closedBall (WithLp.toLp 2 ![s_fl * (15 / 32), 0]) (1 / 64) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdiff : u_loc - WithLp.toLp 2 ![s_fl * (15 / 32), 0] =
        (1 / ρ i) • (u' - (c i + ρ i • WithLp.toLp 2 ![s_fl * (15 / 32), 0])) := by
      dsimp only [u_loc]; rw [smul_sub, smul_sub, smul_add, smul_smul, one_div_mul_cancel (hρ0 i).ne', one_smul]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr (hρ0 i).le),
      one_div, inv_mul_le_iff₀ (hρ0 i)]; linarith [hdu]
  have hrect : |u' 0 - (c i) 0| < ρ i / 2 ∧ |u' 1 - (c i) 1| < ρ i := by
    have h0' := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - (c i + ρ i • WithLp.toLp 2 ![s_fl * (15 / 32), 0])) 0).trans hdu
    have h1' := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u' - (c i + ρ i • WithLp.toLp 2 ![s_fl * (15 / 32), 0])) 1).trans hdu
    rcases hs_fl with rfl | rfl <;> simp at h0' h1' <;>
      exact ⟨abs_lt.mpr ⟨by linarith [(abs_le.mp h0').1, hρ0 i], by linarith [(abs_le.mp h0').2, hρ0 i]⟩,
        by linarith [hρ0 i]⟩
  have hfl := hFlank i s_fl hs_fl u_loc hloc_fl
  have hu0 : u_loc 0 = (u' 0 - (c i) 0) / ρ i := by simp [u_loc, div_eq_inv_mul]
  have hu1' : u_loc 1 = (u' 1 - (c i) 1) / ρ i := by simp [u_loc, div_eq_inv_mul]
  rw [show 2 * η_of i / 2 = η_of i by ring, hu0, hu1'] at hfl
  let uD : ClosedD2 := ⟨u', mem_closedBall_zero_iff.mpr hu1⟩
  have hcore_eq : C'.disc.core uD = C_pre.disc.core uD := by
    rw [hcore', hThin_core]
    change Φ_all (C_pre.disc.core uD) = C_pre.disc.core uD
    rw [hcore_ext uD, hΦall_in i _ (hPre_in_Bd i u' hrect.1 hrect.2), hPre_door i u' hrect.1 hrect.2]
    exact hfl.1
  refine ⟨hcore_eq, ?_, ?_⟩
  · rw [hcore_eq, hcore_ext uD]; exact hPre_in_Bd i u' hrect.1 hrect.2
  · rw [hcore_eq, hcore_ext uD, hPre_door i u' hrect.1 hrect.2]; exact hfl.2.2

#print axioms sub24Seal09_bPartner_branch_twoPatch_to_P1Base_and_flanks

end Poincare4DModern.Core
