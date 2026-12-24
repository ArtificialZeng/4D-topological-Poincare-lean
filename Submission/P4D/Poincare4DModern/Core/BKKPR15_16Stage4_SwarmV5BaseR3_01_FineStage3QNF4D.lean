import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_01C_FineBundleAux4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm V5 Base R3 — Module 01: Unconditional Fine Stage 3 QNF Bundle (`SwarmV5FineStage3QNF`)

Builds and unconditionally inhabits `SwarmV5FineStage3QNF η_fill P A`, wrapping
`Q : SwarmW09CStage3BundleWithQNF η_fill P A` WITHOUT rebuilding `A` at a finer input radius,
and directly exposing the three missing Whitney-disc BASE fields from the R3 audit:
1. `W_small_doubleFine`: every Whitney disc framing lies within
   `chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3) 3`;
2. `W_self_band_clear`: every self-double point of `(Q.B.S3.S.whitney k).core` stays strictly
   inside the interior `‖x‖ < Q.B.S3.bandStart k ∧ ‖y‖ < Q.B.S3.bandStart k`;
3. `W_outer_clear`: for every `k ≠ l`, the outer band `(Q.B.S3.S.whitney k).core '' {bandStart k ≤ ‖x‖}`
   is disjoint from the ENTIRE foreign framing `Set.range (Q.B.S3.S.whitney l).framing`;
plus `bandStart_eq` (`bandStart k = 7/16`) and `hQNF_own_inj` (zero self-double points of `W₀ k`
inside `cornerChart k '' closedBall 0 4`).

## Main Declarations
- `SwarmV5FineStage3QNF`
- `SwarmV5FineStage3QNF.W_small_fine`
- `swarmV5BaseR3_exists_fineStage3QNF`

All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section FineStage3QNF

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Double-fine Stage 3 QNF bundle atop `P, A` (zero rebuild of `A`!), exposing the three
audited Whitney-disc BASE fields (`W_small_doubleFine`, `W_self_band_clear`, `W_outer_clear`)
plus `bandStart_eq` and `hQNF_own_inj`. -/
structure SwarmV5FineStage3QNF
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  Q : SwarmW09CStage3BundleWithQNF η_fill P A
  bandStart_eq : ∀ k : Q.B.S3.S.κ, Q.B.S3.bandStart k = 7 / 16
  W_small_doubleFine : ∀ k : Q.B.S3.S.κ,
    HasControlDiameter r
      (chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) 3 (by omega))
      (Set.range (Q.B.S3.S.whitney k).framing)
  W_self_band_clear : ∀ (k : Q.B.S3.S.κ) (x y : ClosedD2), x ≠ y →
    (Q.B.S3.S.whitney k).core x = (Q.B.S3.S.whitney k).core y →
    ‖(x : Euc 2)‖ < Q.B.S3.bandStart k ∧ ‖(y : Euc 2)‖ < Q.B.S3.bandStart k
  W_outer_clear : ∀ (k l : Q.B.S3.S.κ), k ≠ l →
    Disjoint ((Q.B.S3.S.whitney k).core '' {x : ClosedD2 | Q.B.S3.bandStart k ≤ ‖(x : Euc 2)‖})
      (Set.range (Q.B.S3.S.whitney l).framing)
  hQNF_own_inj : ∀ (k : Q.B.S3.S.κ) (x y : ClosedD2) (z : Euc4),
    z ∈ Metric.closedBall (0 : Euc4) 4 →
    (Q.B.S3.S.whitney k).core x = (Q.B.S3.pkg.CC.chart k).chart.scaledEmbed z →
    (Q.B.S3.S.whitney k).core y = (Q.B.S3.pkg.CC.chart k).chart.scaledEmbed z →
    x = y

/-- Single-fine Whitney disc diameter follows immediately from `W_small_doubleFine`. -/
lemma SwarmV5FineStage3QNF.W_small_fine
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (FQ : SwarmV5FineStage3QNF η_fill P A) (k : FQ.Q.B.S3.S.κ) :
    HasControlDiameter r
      (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
      (Set.range (FQ.Q.B.S3.S.whitney k).framing) :=
  hasControlDiameter_mono_radius
    (chainControlRadius_le_self (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) (by omega))
    (FQ.W_small_doubleFine k)

set_option maxHeartbeats 1600000 in
/-- **Flagship Theorem #1 (Module 1)**: Unconditional existence of `SwarmV5FineStage3QNF η_fill P A`
WITHOUT rebuilding `A` at a finer input radius! -/
theorem swarmV5BaseR3_exists_fineStage3QNF
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmV5FineStage3QNF η_fill P A) := by
  classical
  obtain ⟨C, hC_doubleFine⟩ := swarmV5BaseR3_exists_fineCleanCrossFamily η_fill P A
  obtain ⟨setup, hsetup_C⟩ := swarmV5BaseR3_exists_collarCornerSetup_of_clean A C
  have hsetup_doubleFine : ∀ k : setup.C.F.D.κ,
      HasControlDiameter r
        (chainControlRadius (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega)) 3 (by omega))
        (setup.C.Ψ k '' Metric.thickening (setup.C.r_W k) parabLens4D) := by
    subst hsetup_C; exact hC_doubleFine
  obtain ⟨Wdata⟩ := swarmV5BaseR3_exists_fineWdData setup
  let C' := setup.C
  let F := C'.F
  let col := setup.col
  let Wd := Wdata.Wd
  have hband_dom_of : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := fun p hp => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_le_one_of_closedD2 p.1]
    · linarith [norm_le_one_of_closedD2 p.2]
  have hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing) :=
    fun k => (C'.small k).mono (Wdata.hWd_rng k)
  have hlf : LocallyFinite (fun k => Set.range (Wd k).framing) := C'.lf.subset Wdata.hWd_rng
  obtain ⟨R⟩ := swarmW04H_thinF_exists_reframedFamily col
  let S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) :=
    swarmW04H_thinF_buildStage3 col R Wd hsmall hlf Wdata.hWd_bij Wdata.hdo Wdata.hdf
  obtain ⟨⟨pushTubes⟩, charts⟩ :=
    swarmW04H_thinF_buildStage3_charts_and_pushTubes col R Wd hsmall hlf Wdata.hWd_bij Wdata.hdo Wdata.hdf
  have hObs_eq : stage3WhitneyObstacle P A.F = stage3WhitneyObstacle P S.F' := by
    unfold stage3WhitneyObstacle; congr 1; ext y; simp only [mem_iUnion]
    change (∃ i, y ∈ Set.range (A.F i).core) ↔ ∃ i, y ∈ Set.range (R.A_final.F i).core
    simp [R.core_eq]
  have hS_core_eq : ∀ (k : S.κ) (x : ClosedD2), (S.whitney k).core x = (Wd k).core x := fun _ _ => rfl
  have hS_fram_eq : ∀ (k : S.κ) (p : StandardHandle), (S.whitney k).framing p = (Wd k).framing p := fun _ _ => rfl
  have hS_col_eq : ∀ (k : S.κ), (S.outerCollar k).collarMap = (setup.itemR k).outerCollar.collarMap := fun _ => rfl
  let CC : SwarmW07CleanCornerChart S (stage4PieceRadius_A3 η_fill) (fun _ => true) := {
    chart := fun k => swarmV5BaseR3CastTransverseChart
      (congrArg (fun f : C(ClosedD2, M) => Set.range f) (R.core_eq (F.D.pair k).firstDisc).symm)
      (congrArg (fun f : C(ClosedD2, M) => Set.range f) (R.core_eq (F.D.pair k).secondDisc).symm)
      (congrFun (congrArg DFunLike.coe (R.core_eq (F.D.pair k).firstDisc).symm) _)
      (setup.itemC k).cornerChart
    clean := fun k z hz hobs => by
      dsimp only [swarmV5BaseR3CastTransverseChart] at hobs; rw [← hObs_eq] at hobs
      exact ((setup.itemC k).corner_obstacle_iff z hz).mp hobs
    planeA := fun k z hz ⟨hz2, hz3⟩ => by
      dsimp only [swarmV5BaseR3CastTransverseChart]
      change (setup.itemC k).cornerChart.chart.scaledEmbed z ∈
        Set.range (R.A_final.F (F.D.pair k).firstDisc).core
      rw [R.core_eq, (setup.itemC k).corner_scaledEmbed_eq z hz]
      let ε_c := (setup.itemC k).ε_c
      have hε0 := (setup.itemC k).hε_c_pos
      have hε64 := (setup.itemC k).hε_c_le
      have hεc := setup.h16ε_le_c k
      have hz' : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
      have hc0 : |z 0| ≤ 4 := (show |z 0| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0).trans hz'
      have hc1 : |z 1| ≤ 4 := (show |z 1| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 1).trans hz'
      set s := Real.sqrt (1 - ε_c * z 0)
      set t := ε_c * z 1
      have hrad : 0 ≤ 1 - ε_c * z 0 := by have := (abs_le.mp hc0).2; nlinarith only [this, hε0, hε64]
      have hpt : close2CornerEmbedUnit true (ε_c • z) = parabSheetF (WithLp.toLp 2 ![s, t]) := by
        ext i; fin_cases i
        · change ε_c * z 3 = 0; rw [hz3, mul_zero]
        · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2)) = s
          rw [hz2, mul_zero, add_zero, one_mul]
        · change ε_c * z 2 - ε_c * z 0 = s ^ 2 - 1
          rw [hz2, mul_zero, zero_sub, Real.sq_sqrt hrad]; ring
        · rfl
      rw [hpt]; refine F.model_F_core k s t ?_ ?_
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (Real.sqrt_lt' (by linarith [F.c_pos k])).mpr ?_
        have := (abs_le.mp hc0).1; nlinarith only [this, hε0, hεc, F.c_pos k]
      · dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc1, hε0, hεc, F.c_pos k]
    planeB := fun k z hz ⟨hz0, hz1⟩ => by
      dsimp only [swarmV5BaseR3CastTransverseChart]
      change (setup.itemC k).cornerChart.chart.scaledEmbed z ∈
        Set.range (R.A_final.F (F.D.pair k).secondDisc).core
      rw [R.core_eq, (setup.itemC k).corner_scaledEmbed_eq z hz]
      let ε_c := (setup.itemC k).ε_c
      have hε0 := (setup.itemC k).hε_c_pos
      have hε64 := (setup.itemC k).hε_c_le
      have hεc := setup.h16ε_le_c k
      have hz' : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
      have hc2 : |z 2| ≤ 4 := (show |z 2| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 2).trans hz'
      have hc3 : |z 3| ≤ 4 := (show |z 3| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 3).trans hz'
      set s := Real.sqrt (1 - ε_c * z 2)
      set t := ε_c * z 3
      have hrad : 0 ≤ 1 - ε_c * z 2 := by have := (abs_le.mp hc2).2; nlinarith only [this, hε0, hε64]
      have hpt : close2CornerEmbedUnit true (ε_c • z) = parabSheetG (WithLp.toLp 2 ![t, s]) := by
        ext i; fin_cases i
        · rfl
        · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2)) = s
          rw [hz0, mul_zero, zero_add, one_mul]
        · change ε_c * z 2 - ε_c * z 0 = 1 - s ^ 2
          rw [hz0, mul_zero, sub_zero, Real.sq_sqrt hrad]; ring
        · change ε_c * z 1 = 0; rw [hz1, mul_zero]
      rw [hpt]; refine F.model_G_core k s t ?_ ?_
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (Real.sqrt_lt' (by linarith [F.c_pos k])).mpr ?_
        have := (abs_le.mp hc2).1; nlinarith only [this, hε0, hεc, F.c_pos k]
      · dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc3, hε0, hεc, F.c_pos k]
    avoids_K_bdy := fun k => by
      dsimp only [swarmV5BaseR3CastTransverseChart]
      exact (F.N_avoid k).mono ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset)
        Set.subset_union_left
    no_other_dp := fun k z hz hzne i j x y hne hx => by
      dsimp only [swarmV5BaseR3CastTransverseChart] at hx ⊢
      change (R.A_final.F i).core x = _ at hx
      change (R.A_final.F j).core y ≠ _
      rw [R.core_eq] at hx ⊢; exact setup.corner_no_other_dp k hz hzne hne hx
    avoids_G := fun k i => by
      dsimp only [swarmV5BaseR3CastTransverseChart]
      change Disjoint _ (Set.range (R.A_final.G i).core); rw [R.G_eq]
      exact (F.N_avoid k).mono ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset)
        ((Set.subset_iUnion (fun j => Set.range (A.G j).core) i).trans Set.subset_union_right)
    pairwise_disjoint := fun k l hkl => by
      dsimp only [Function.onFun, swarmV5BaseR3CastTransverseChart]
      exact (F.N_pw hkl).mono
        ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset)
        ((setup.itemC l).corner_imgBall_sub_N.trans interior_subset)
    locally_finite := F.N_lf.subset fun k => by
      dsimp only [swarmV5BaseR3CastTransverseChart]
      exact (setup.itemC k).corner_imgBall_sub_N.trans interior_subset
  }
  have hCC_chart : ∀ k, (CC.chart k).chart = (setup.itemC k).cornerChart.chart := fun _ => rfl
  have hQNF_tub : ∀ k : S.κ,
      Set.range (S.whitney k).core ∩ (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 =
        (CC.chart k).chart.scaledEmbed ''
          (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1) := by
    intro k; rw [hCC_chart k]; ext y; constructor
    · rintro ⟨⟨x, hx⟩, ⟨z, hztub, rfl⟩⟩
      exact ⟨z, ⟨(Wdata.hOwn_corner_pullback k x z
        (Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)) hx).2,
        hztub⟩, rfl⟩
    · rintro ⟨z, ⟨hzQ, hztub⟩, rfl⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)
      have hw_not_th : close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∉
          Metric.thickening (setup.itemR k).r_e parabLensBdry4D :=
        Set.disjoint_left.mp
          (close2CornerEmbedUnit_tubNhd_disjoint_thickening true (setup.itemC k).hε_c_pos
            (by linarith [(setup.itemC k).hε_c_le]) (setup.hr_e_lt_corner k))
          ⟨(setup.itemC k).ε_c • z, ⟨z, hztub, rfl⟩, rfl⟩
      obtain ⟨x, _, _, hx_eq, _⟩ := Wdata.hQNF_surj_aux k z ⟨hzQ, hz4⟩ hw_not_th
      exact ⟨⟨x, hx_eq⟩, ⟨z, hztub, rfl⟩⟩
  have hcol_range_sub : ∀ (l : S.κ),
      Set.range (S.outerCollar l).collarMap ⊆ (setup.itemR l).collarExt '' close2CollarDomain := by
    rintro l _ ⟨p, rfl⟩
    rw [hS_col_eq l, ← (setup.itemR l).collarExt_eq p]
    exact ⟨handleToEuc4 p.1, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩
  have hcol_sub_N : ∀ (l : S.κ), Set.range (S.outerCollar l).collarMap ⊆ F.N l := fun l =>
    (hcol_range_sub l).trans ((setup.itemR l).collarExt_sub_N.trans interior_subset)
  have hmod_disj_col : ∀ (k l : S.κ) (S_mod : Set Euc4), S_mod ⊆ Metric.closedBall (0 : Euc4) 4 →
      Disjoint ((setup.itemR k).collarExt '' close2CollarDomain)
        ((setup.itemC k).cornerChart.chart.scaledEmbed '' S_mod) →
      Disjoint ((CC.chart k).chart.scaledEmbed '' S_mod) (Set.range (S.outerCollar l).collarMap) := by
    intro k l S_mod hS4 hself
    rw [hCC_chart k]
    by_cases hkl : k = l
    · subst hkl; exact hself.symm.mono_right (hcol_range_sub k)
    · exact (F.N_pw hkl).mono
        (((Set.image_mono hS4).trans ((setup.itemC k).cornerChart.chart.scaledEmbed_subset_imgBall
          (setup.itemC k).cornerChart.scale_four.le)).trans
          ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset))
        (hcol_sub_N l)
  have hTub_disj_col : ∀ k l : S.κ,
      Disjoint ((CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1)
        (Set.range (S.outerCollar l).collarMap) := fun k l =>
    hmod_disj_col k l _ (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)
      (setup.hcollar_disj_tubNhd k)
  let L : ∀ k : S.κ, SwarmLiftedCliffordModel (CC.chart k).chart (swarmW05_K_subset_obstacle S) :=
    fun k => CC.cliffordModel k
  let q : S.κ → M := fun k => (CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))
  have hbody_hit : ∀ k : S.κ,
      (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core = {q k} := by
    intro k
    have hcore_tub : (L k).model.toThickened.coreSurface ⊆
        (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
      (L k).model.toThickened.coreSurface_subset.trans (L k).body_in_tubNhd
    have htub_cl4 : DiffTop.cliffordTubularNhd 1 ⊆ Metric.closedBall (0 : Euc4) 4 :=
      close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall
    rw [← (L k).body_core_inter_whitney]; ext y; constructor
    · rintro ⟨hyC, hyW⟩
      have hmem : y ∈ Set.range (S.whitney k).core ∩
          (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := ⟨hyW, hcore_tub hyC⟩
      rw [hQNF_tub k] at hmem
      obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
      exact ⟨hyC, ⟨z, ⟨hzQ, htub_cl4 hztub⟩, rfl⟩⟩
    · rintro ⟨hyC, ⟨z, ⟨hzQ, hz4⟩, rfl⟩⟩
      obtain ⟨z', hz'tub, hz'eq⟩ := hcore_tub hyC
      have hzz' : z = z' := (CC.chart k).chart.scaledEmbed_injOn (CC.chart k).scale_four.le
        hz4 (htub_cl4 hz'tub) hz'eq.symm
      have hmem : (CC.chart k).chart.scaledEmbed z ∈
          (CC.chart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1) :=
        ⟨z, ⟨hzQ, hzz' ▸ hz'tub⟩, rfl⟩
      rw [← hQNF_tub k] at hmem; exact ⟨hyC, hmem.1⟩
  have hq_mem (k : S.κ) : q k ∈ (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core := by
    rw [hbody_hit k]; exact Set.mem_singleton _
  have hball2_cl4 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hQNF_for2 : ∀ k l : S.κ, k ≠ l →
      Disjoint ((CC.chart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2)
        (Set.range (S.whitney l).core) := fun k l hkl => by
    rw [hCC_chart k]; exact (Wdata.hFor_corner_disj k l hkl).mono_left (Set.image_mono hball2_cl4)
  have hbody_sub_img (k : S.κ) : (L k).model.toThickened.thickening ⊆ (CC.chart k).chart.imgBall :=
    (L k).body_in_ball2.trans ((Set.image_mono hball2_cl4).trans
      ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  have hpunc_sub_img (k : S.κ) : Set.range (L k).punctureCap.disc.framing ⊆ (CC.chart k).chart.imgBall :=
    (L k).puncture_in_ball2.trans ((Set.image_mono hball2_cl4).trans
      ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  have hq_room : ∀ k : S.κ, ∃ x : ClosedD2, (S.whitney k).core x = q k ∧
      0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < 7 / 16 ∧
      ∀ l y, (S.whitney l).core y = q k → (l, y) = (k, x) := fun k => by
    let z₀ : Euc4 := DiffTop.cliffordParam 1 (0, 0)
    have hz₀_Q : z₀ ∈ DiffTop.ModelWhitneyQuarter := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z₀, DiffTop.cliffordParam]
    have hz₀_tub : z₀ ∈ DiffTop.cliffordTubularNhd 1 := by
      simp [z₀, DiffTop.cliffordTubularNhd, DiffTop.cliffordParam]
    have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz₀_tub)
    have hw_not_th : close2CornerEmbedUnit true ((setup.itemC k).ε_c • z₀) ∉
        Metric.thickening (setup.itemR k).r_e parabLensBdry4D :=
      Set.disjoint_left.mp
        (close2CornerEmbedUnit_tubNhd_disjoint_thickening true (setup.itemC k).hε_c_pos
          (by linarith [(setup.itemC k).hε_c_le]) (setup.hr_e_lt_corner k))
        ⟨(setup.itemC k).ε_c • z₀, ⟨z₀, hz₀_tub, rfl⟩, rfl⟩
    obtain ⟨x, hx0, hx7, hx_eq, hx_uniq⟩ := Wdata.hQNF_surj_aux k z₀ ⟨hz₀_Q, hz₀4⟩ hw_not_th
    refine ⟨x, by simpa [q, hCC_chart k, z₀, hS_core_eq, Wd] using hx_eq, hx0, hx7, fun l y hy => ?_⟩
    by_cases hlk : l = k
    · subst hlk
      exact Prod.ext rfl (hx_uniq y (by simpa [q, hCC_chart l, z₀, hS_core_eq, Wd] using hy))
    · exfalso
      exact Set.disjoint_left.mp (Wdata.hFor_corner_disj k l (Ne.symm hlk))
        ⟨z₀, hz₀4, by simpa [q, hCC_chart k, z₀, hS_core_eq, Wd] using hy.symm⟩ ⟨y, rfl⟩
  let pkg : SwarmW07CliffordPackage S (fun _ => true) := {
    CC := CC
    clifford := fun k => swarmW07CliffordData (CC.chart k).chart (CC.chart k).scale_four
    clifford_torus := fun _ => rfl
    clifford_tubNhd := fun _ => rfl
    clifford_capA := fun _ => rfl
    clifford_capB := fun _ => rfl
    lift := L
    lift_eq_canonical := fun _ => rfl
    q := q
    q_eq := fun _ => rfl
    q_core := fun k => (hq_mem k).2
    q_clean := fun k l hkl => Set.disjoint_left.mp
      ((hQNF_for2 k l hkl).mono_left (L k).body_in_ball2)
      ((L k).model.toThickened.coreSurface_subset (hq_mem k).1)
    body_hit := hbody_hit
    body_off_diag := fun k l hkl =>
      (hQNF_for2 k l hkl).mono_left ((L k).model.toThickened.coreSurface_subset.trans (L k).body_in_ball2)
    body_foreign_whitney_clear := fun k l hkl => (hQNF_for2 k l hkl).mono_left (L k).body_in_ball2
    body_own_whitney_model := fun k => by
      rintro y ⟨hyW, hyBP⟩
      have hytub : y ∈ (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
        hyBP.elim (fun h => (L k).body_in_tubNhd h) (fun h => (L k).puncture_in_tubNhd h)
      have hmem : y ∈ Set.range (S.whitney k).core ∩
          (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := ⟨hyW, hytub⟩
      rw [hQNF_tub k] at hmem
      obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
      exact ⟨z, ⟨hzQ, Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)⟩, rfl⟩
    body_transverse := fun k => by
      obtain ⟨x, hx, _, hx7, _⟩ := hq_room k
      let γ : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
      have hγ_cd : ContDiff ℝ ∞ γ := by
        have hEq : γ = fun u : Euc 2 =>
            WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), Real.cos (u 1), Real.sin (u 1)] := by
          funext u; ext i; fin_cases i <;> simp [γ, DiffTop.cliffordParam]
        rw [hEq]
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      have hγ_e0 : fderiv ℝ γ 0 (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
        apply swarmV5BaseR3_fderiv_single (hγ_cd.differentiable (by simp) 0) 0
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => ?_)
        fin_cases i
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_cos 0
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_sin 0
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      have hγ_e1 : fderiv ℝ γ 0 (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] := by
        apply swarmV5BaseR3_fderiv_single (hγ_cd.differentiable (by simp) 0) 1
        refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => ?_)
        fin_cases i
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_cos 0
        · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_sin 0
      refine ⟨x, hx, rfl, swarmW09C_transverse_of_openQNF (S.whitney k) (S.whitney_bij_fderiv k)
        (CC.chart k).chart (CC.chart k).scale_four (DiffTop.isOpen_cliffordTubularNhd 1)
        close2_cliffordTubularNhd_one_subset_ball4
        (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [DiffTop.cliffordParam])
        (by simp [DiffTop.cliffordTubularNhd, DiffTop.cliffordParam])
        (mem_ball_zero_iff.mpr (by linarith)) hx
        (fun y z hz hEq => (Wdata.hOwn_corner_pullback k y z
          (Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz))
          (by simpa [hCC_chart k, hS_core_eq, Wd] using hEq)).2)
        hγ_cd.contDiffAt rfl ?_⟩
      apply le_antisymm
      · rintro _ ⟨v, rfl⟩
        have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
          ext i; fin_cases i <;> simp [EuclideanSpace.single]
        rw [hv, map_add, map_smul, map_smul]
        change (v 0 • fderiv ℝ γ 0 (EuclideanSpace.single 0 1) +
          v 1 • fderiv ℝ γ 0 (EuclideanSpace.single 1 1)) ∈ _
        rw [hγ_e0, hγ_e1]
        exact ⟨by simp, by simp⟩
      · intro w hw
        refine ⟨WithLp.toLp 2 ![w 1, w 3], ?_⟩
        have hv : (WithLp.toLp 2 ![w 1, w 3] : Euc 2) =
            w 1 • EuclideanSpace.single 0 1 + w 3 • EuclideanSpace.single 1 1 := by
          ext i; fin_cases i <;> simp [EuclideanSpace.single]
        change fderiv ℝ γ 0 (WithLp.toLp 2 ![w 1, w 3]) = w
        rw [hv, map_add, map_smul, map_smul, hγ_e0, hγ_e1]
        ext i; fin_cases i <;> simp [hw.1, hw.2]
    body_pw := fun k l hkl => (CC.pairwise_disjoint hkl).mono (hbody_sub_img k) (hbody_sub_img l)
    puncture_avoids_whitney := fun k => by
      rw [Set.disjoint_iUnion_right]; intro l
      by_cases hlk : l = k
      · subst hlk; rw [Set.disjoint_left]; intro y hyP hyW
        have hmem : y ∈ Set.range (S.whitney l).core ∩
            (CC.chart l).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
          ⟨hyW, (L l).puncture_in_tubNhd hyP⟩
        rw [hQNF_tub l] at hmem
        obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
        exact Set.disjoint_left.mp (L l).puncture_disjoint_whitney hyP
          ⟨z, ⟨hzQ, Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)⟩, rfl⟩
      · exact (hQNF_for2 k l (Ne.symm hlk)).mono_left (L k).puncture_in_ball2
    puncture_foreign_clear := fun k l hkl =>
      (CC.pairwise_disjoint hkl).mono (hpunc_sub_img k)
        (Set.union_subset (hbody_sub_img l) (hpunc_sub_img l))
    body_collar_clear := fun k l => (hTub_disj_col k l).mono_left (L k).body_in_tubNhd
    puncture_collar_clear := fun k l => (hTub_disj_col k l).mono_left (L k).puncture_in_tubNhd
    meridianA_unique_hit := fun k => swarmW07_meridianA_unique_sheet_hit CC k
    meridianB_unique_hit := fun k => swarmW07_meridianB_unique_sheet_hit CC k
  }
  let S3 : SwarmW09Stage3Package η_fill P := {
    S := S
    pushTubes := pushTubes
    charts := charts
    excision := swarmV5BaseR3CastExcision hObs_eq setup.excision
    collarDomain := fun _ => close2CollarDomain
    collarExt := fun k => (setup.itemR k).collarExt
    collarDomain_open := fun _ => isOpen_close2CollarDomain
    collarDomain_contains := fun _ p => outerCollarAnnulus_mem_close2CollarDomain p
    collarExt_smooth := fun k => (setup.itemR k).collarExt_smooth
    collarExt_regular := fun k z hz => (setup.itemR k).collarExt_regular z hz
    collarExt_eq := fun k p => (setup.itemR k).collarExt_eq p
    inner_match := fun k p hp => by
      rw [hS_fram_eq, Wdata.hWd_band k (preparedInnerHandle p hp) (by
        change (7 / 16 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hp' : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2; linarith)]
      rw [hS_col_eq, ← (setup.itemR k).collarExt_eq p]
      congr 1; apply euc4_ext <;> simp [preparedInnerHandle, handleToEuc4, euc2ProdToEuc4, smul_smul]
    central_core_clear := fun k x hx hmem => by
      obtain ⟨p, hp, hEq⟩ := hmem
      rw [hS_col_eq, ← (setup.itemR k).collarExt_eq p] at hEq
      have hsm := (Wdata.hCore_eq_collar k x _ (outerCollarAnnulus_mem_close2CollarDomain p) hEq.symm).2
      rw [euc4ToEuc2Prod_handleToEuc4] at hsm
      have hn := congrArg norm hsm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hn
      have hp' : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := hp; linarith
    foreign_core_clear := fun k l hkl => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
      rw [hS_col_eq l, ← (setup.itemR l).collarExt_eq p, (setup.itemR l).collarExt_def,
          hS_core_eq, Wdata.hWd_core k x] at hp
      exact Set.disjoint_left.mp (setup.hFor_disj l k hkl)
        ⟨_, setup.htw_safe_for l (Metric.thickening_mono (setup.hr_e_le_tw l) parabLensBdry4D
          (close2CollarEmbed_mem_thickening (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le
            (outerCollarAnnulus_mem_close2CollarDomain p))), rfl⟩
        ⟨_, parabLensInt2D_subset_parabLens2D
          (swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
            (norm_le_one_of_closedD2 x)), hp.symm⟩
    bandStart := fun _ => 7 / 16
    bandStart_pos := fun _ => by norm_num
    bandStart_lt_half := fun _ => by norm_num
    band_regular_injective := fun k p q hp hq hne0 hEq => by
      rw [hS_fram_eq, hS_fram_eq] at hEq
      rcases hp with hp0 | hpb <;> rcases hq with hq0 | hqb
      · exfalso; exact hne0.elim (fun h => h hp0) (fun h => h hq0)
      · rw [Wdata.hWd_band k q hqb] at hEq
        have hp_core : (Wd k).framing p = (Wd k).core p.1 :=
          congrArg (Wd k).framing (Prod.ext rfl (Subtype.ext hp0))
        rw [hp_core] at hEq
        obtain ⟨hv0, hsm⟩ := Wdata.hCore_eq_collar k p.1 _ (hband_dom_of q hqb) hEq
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0 hsm
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm))
          (Subtype.ext (hp0.trans hv0.symm))
      · rw [Wdata.hWd_band k p hpb] at hEq
        have hq_core : (Wd k).framing q = (Wd k).core q.1 :=
          congrArg (Wd k).framing (Prod.ext rfl (Subtype.ext hq0))
        rw [hq_core] at hEq
        obtain ⟨hv0, hsm⟩ := Wdata.hCore_eq_collar k q.1 _ (hband_dom_of p hpb) hEq.symm
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0 hsm
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm).symm)
          (Subtype.ext (hv0.trans hq0.symm))
      · rw [Wdata.hWd_band k p hpb, Wdata.hWd_band k q hqb] at hEq
        have hinj := (setup.itemR k).collarExt_injOn (hband_dom_of p hpb) (hband_dom_of q hqb) hEq
        have h1 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hinj
        have h2 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hinj
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) h1))
          (Subtype.ext h2)
    band_own_clear := fun k p hpb hp1 ⟨q, hq, hEq⟩ => by
      rw [hS_fram_eq, Wdata.hWd_band k p hpb, hS_col_eq, ← (setup.itemR k).collarExt_eq q] at hEq
      have hinj := (setup.itemR k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain q)
        (hband_dom_of p hpb) hEq
      have h1 := congrArg (fun z : Euc4 => norm (euc4ToEuc2Prod z).1) hinj
      rw [euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      have hq' : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := hq; linarith
    band_foreign_clear := fun k l hkl p hpb hmem => by
      rw [hS_fram_eq, Wdata.hWd_band k p hpb] at hmem
      exact Set.disjoint_left.mp (F.N_pw hkl)
        (interior_subset ((setup.itemR k).collarExt_sub_N ⟨_, hband_dom_of p hpb, rfl⟩))
        (hcol_sub_N l hmem)
    whitney_transverse := fun k l x y hne => by
      by_cases hEq_core : (S.whitney k).core x = (S.whitney l).core y
      · have hEq_Ψ : C'.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1)) =
            C'.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e y.1)) := by
          rwa [hS_core_eq, hS_core_eq, Wdata.hWd_core k x, Wdata.hWd_core l y] at hEq_core
        have hne_p : (k, swarmW04GCoreParam (setup.itemR k).r_e x.1) ≠
            (l, swarmW04GCoreParam (setup.itemR l).r_e y.1) := fun h => hne (by
          obtain ⟨rfl, hp⟩ := Prod.mk.inj h
          exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
            (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hp)))
        have hx_int := swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos
          (setup.itemR k).hr_e_le (norm_le_one_of_closedD2 x)
        have hy_int := swarmW04G_coreParam_mem_intLens (setup.itemR l).hr_e_pos
          (setup.itemR l).hr_e_le (norm_le_one_of_closedD2 y)
        have hsign1 := swarmW04H2_tr_transport P.orient (C'.hrW_pos k)
          (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le (C'.contMDiffOn_Ψ k)
          (norm_le_one_of_closedD2 x) hEq_Ψ (C'.cross_transverse k l _ hx_int _ hy_int hne_p)
        have htr1 : IsManifoldTransverseAt 4
            (fun p => C'.Ψ l (swarmW04LensLift p))
            (fun v => C'.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (swarmW04GCoreParam (setup.itemR l).r_e y.1) x.1 := by
          refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
            (α := fun p => C'.Ψ l (swarmW04LensLift p))
            (β := fun v => C'.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            hEq_Ψ.symm).mp ?_
          rw [manifoldTransverseSign4D_swap P.orient
            (α := fun v => C'.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (β := fun p => C'.Ψ l (swarmW04LensLift p)) hEq_Ψ]
          exact hsign1
        have hsign2 := swarmW04H2_tr_transport P.orient (C'.hrW_pos l)
          (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le (C'.contMDiffOn_Ψ l)
          (norm_le_one_of_closedD2 y) hEq_Ψ.symm htr1
        have hsign3 : manifoldTransverseSign4D P.orient
            (fun v => C'.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (fun v => C'.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v)))
            x.1 y.1 ≠ 0 := by
          rw [← manifoldTransverseSign4D_swap P.orient
            (α := fun v => C'.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (β := fun v => C'.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v))) hEq_Ψ]
          exact hsign2
        have hopen_of : ∀ (a b : S.κ) (u v : ClosedD2), a ≠ b →
            (Wd a).core u = (Wd b).core v → (u : Euc 2) ∈ OpenD2 := by
          intro a b u v hab huv; by_contra hnot
          have huge : (7 / 16 : ℝ) ≤ ‖(u : Euc 2)‖ := by
            have : 1 ≤ ‖(u : Euc 2)‖ := by
              by_contra hlt; push Not at hlt; exact hnot (mem_ball_zero_iff.mpr hlt)
            linarith
          exact Set.disjoint_left.mp (Wdata.houter_clear a b hab) ⟨u, huge, rfl⟩
            ((Wd b).range_core_subset ⟨v, huv.symm⟩)
        have hxy_open : (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := by
          by_cases hkl : k = l
          · subst hkl; exact Wdata.hdo k x y (fun h => hne (Prod.ext rfl h)) hEq_core
          · exact ⟨hopen_of k l x y hkl hEq_core, hopen_of l k y x (Ne.symm hkl) hEq_core.symm⟩
        have hgk : discCoreMap4D (S.whitney k) =ᶠ[𝓝 x.1]
            (fun v => C'.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v))) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hxy_open.1] with v hv
          rw [discCoreMap4D_eq_core (S.whitney k) ⟨v, Metric.ball_subset_closedBall hv⟩,
              hS_core_eq, Wdata.hWd_core k]
        have hgl : discCoreMap4D (S.whitney l) =ᶠ[𝓝 y.1]
            (fun v => C'.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v))) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hxy_open.2] with v hv
          rw [discCoreMap4D_eq_core (S.whitney l) ⟨v, Metric.ball_subset_closedBall hv⟩,
              hS_core_eq, Wdata.hWd_core l]
        have htr3 := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (α := fun v => C'.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
          (β := fun v => C'.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v)))
          hEq_Ψ).mp hsign3
        intro hhit
        have hf1 : chartAt Euc4 (discCoreMap4D (S.whitney k) x.1) ∘ discCoreMap4D (S.whitney k) =ᶠ[𝓝 x.1]
            chartAt Euc4 (C'.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1))) ∘
              (fun v => C'.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v))) := by
          rw [hgk.eq_of_nhds]; exact hgk.fun_comp _
        have hf2 : chartAt Euc4 (discCoreMap4D (S.whitney k) x.1) ∘ discCoreMap4D (S.whitney l) =ᶠ[𝓝 y.1]
            chartAt Euc4 (C'.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1))) ∘
              (fun v => C'.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v))) := by
          rw [hgk.eq_of_nhds]; exact hgl.fun_comp _
        simpa [IsManifoldTransverseAt, hf1.fderiv_eq, hf2.fderiv_eq] using htr3 hEq_Ψ
      · intro hhit; exfalso
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at hhit; exact hEq_core hhit
    whitney_no_triple := fun k l m x y z hkl hkm hlm hxy => by
      have hinj_pair : ∀ {a b : S.κ} {u v : ClosedD2}, (a, u) ≠ (b, v) →
          (a, swarmW04GCoreParam (setup.itemR a).r_e u.1) ≠
            (b, swarmW04GCoreParam (setup.itemR b).r_e v.1) := fun hne h => hne (by
        obtain ⟨hab, hp⟩ := Prod.mk.inj h; rcases hab with rfl
        exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
          (setup.itemR _).hr_e_pos (setup.itemR _).hr_e_le hp)))
      rw [hS_core_eq, hS_core_eq, Wdata.hWd_core k x, Wdata.hWd_core l y] at hxy
      rw [hS_core_eq, hS_core_eq, Wdata.hWd_core k x, Wdata.hWd_core m z]
      exact C'.cross_no_triple k l m
        _ (swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le (norm_le_one_of_closedD2 x))
        _ (swarmW04G_coreParam_mem_intLens (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le (norm_le_one_of_closedD2 y))
        _ (swarmW04G_coreParam_mem_intLens (setup.itemR m).hr_e_pos (setup.itemR m).hr_e_le (norm_le_one_of_closedD2 z))
        (hinj_pair hkl) (hinj_pair hkm) (hinj_pair hlm) hxy
    cornerSide := fun _ => true
    pkg := pkg
    private_hit_room := hq_room
  }
  have hZcore_disj : Disjoint setup.Gfill.Z_core S3.pkg.bodyObstacle_v4 := by
    rw [Set.disjoint_left]; intro y hyZ hyObs
    rcases hyObs with (hStage | hCol) | hBody
    · rw [← hObs_eq] at hStage
      exact Set.disjoint_left.mp setup.Gfill.Z_core_avoid_O_big hyZ
        (by rw [setup.Gfill.O_big_def]; exact Or.inl hStage)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp setup.Gfill.Z_core_avoid_O_big hyZ (setup.hcol_sub_big k hk)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hBody
      have hk4 : y ∈ (setup.itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        rw [← hCC_chart k]
        exact Set.image_mono hball2_cl4
          (hk.elim (fun h => (L k).body_in_ball2 h) (fun h => (L k).puncture_in_ball2 h))
      exact Set.disjoint_left.mp (setup.hcorner_avoid_Zcore k) hk4 hyZ
  have hZfine_disj : Disjoint setup.Z_fine S3.pkg.bodyObstacle_v4 := by
    rw [Set.disjoint_left]; intro y hyZ hyObs
    rcases hyObs with (hStage | hCol) | hBody
    · rw [← hObs_eq] at hStage
      exact Set.disjoint_left.mp setup.Z_fine_avoid_O_big hyZ
        (by rw [setup.Gfill.O_big_def]; exact Or.inl hStage)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp setup.Z_fine_avoid_O_big hyZ (setup.hcol_sub_big k hk)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hBody
      have hk4 : y ∈ (setup.itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        rw [← hCC_chart k]
        exact Set.image_mono hball2_cl4
          (hk.elim (fun h => (L k).body_in_ball2 h) (fun h => (L k).puncture_in_ball2 h))
      exact Set.disjoint_left.mp (setup.hcorner_avoid_Zfine k) hk4 hyZ
  have hmerA_rng : ∀ k : S3.S.κ,
      Set.range (S3.pkg.lift k).meridianA.framing =
        (CC.chart k).chart.scaledEmbed '' Set.range swarmModelMeridianA.framing := fun k => by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  have hmerB_rng : ∀ k : S3.S.κ,
      Set.range (S3.pkg.lift k).meridianB.framing =
        (CC.chart k).chart.scaledEmbed '' Set.range swarmModelMeridianB.framing := fun k => by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, (pkg.rawMeridianB_framing_eq_model k p).symm⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, pkg.rawMeridianB_framing_eq_model k p⟩
  let B : SwarmW12PreparedStage3Bundle η_fill P A := {
    setup := setup
    S3 := S3
    eκ := Equiv.refl _
    hcoreF := R.core_eq
    hcoreMapF := R.coreMap_eq
    hG_eq := R.G_eq
    hpair_fst := fun _ => rfl
    hpair_snd := fun _ => rfl
    houterCollar_eq := fun _ => rfl
    hchart_eq := hCC_chart
    hZcore_disj_bodyObs := hZcore_disj
    hZfine_disj_bodyObs := hZfine_disj
    hmerA_raw_disj_collar := fun k l => by
      rw [hmerA_rng k]
      exact hmod_disj_col k l _ (swarmModelMeridianA_framing_subset_ball2.trans hball2_cl4)
        (setup.hcollar_disj_merA k)
    hmerB_raw_disj_collar := fun k l => by
      rw [hmerB_rng k]
      exact hmod_disj_col k l _ (swarmModelMeridianB_framing_subset_ball2.trans hball2_cl4)
        (setup.hcollar_disj_merB k)
    hmerA_raw_disj_whitney := fun k l => by
      rw [hmerA_rng k, hCC_chart k]
      by_cases hkl : k = l
      · subst hkl; rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨x, hx⟩
        have hQ := (Wdata.hOwn_corner_pullback k x _
          (hball2_cl4 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩)) hx).2
        linarith [(swarmModelMeridianA_framing_pos p).2, hQ.2.2.2]
      · exact (Wdata.hFor_corner_disj k l hkl).mono_left
          (Set.image_mono (swarmModelMeridianA_framing_subset_ball2.trans hball2_cl4))
    hmerB_raw_disj_whitney := fun k l => by
      rw [hmerB_rng k, hCC_chart k]
      by_cases hkl : k = l
      · subst hkl; rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨x, hx⟩
        have hQ := (Wdata.hOwn_corner_pullback k x _
          (hball2_cl4 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)) hx).2
        linarith [(swarmModelMeridianB_framing_pos p).2, hQ.2.1]
      · exact (Wdata.hFor_corner_disj k l hkl).mono_left
          (Set.image_mono (swarmModelMeridianB_framing_subset_ball2.trans hball2_cl4))
    hF_small := R.A_final.F_small
    hF_lf := R.A_final.FG_lf.subset fun _ => Set.subset_union_left
    hF_bij := R.A_final.F_bij
    hG_bij := R.A_final.G_bij
  }
  let Q : SwarmW09CStage3BundleWithQNF η_fill P A := {
    B := B
    hQNF_own_sub := fun k x z hz4 hx =>
      (Wdata.hOwn_corner_pullback k x z hz4 (by simpa [B, S3, pkg, hCC_chart k, hS_core_eq, Wd] using hx)).2
    hQNF_own_surj := fun k z hz hnot => by
      obtain ⟨x, hx0, hx7, hxeq, hxuniq⟩ := Wdata.hQNF_surj_aux k z hz hnot
      exact ⟨x, hx0, hx7, by simpa [B, S3, pkg, hCC_chart k, hS_core_eq, Wd] using hxeq, fun y hy =>
        hxuniq y (by simpa [B, S3, pkg, hCC_chart k, hS_core_eq, Wd] using hy)⟩
    hQNF_foreign := fun k l hkl => by
      have hfor := Wdata.hFor_corner_disj k l hkl
      have hrng : Set.range (S.whitney l).core = Set.range (Wdata.Wd l).core := by
        ext y; simp [hS_core_eq, Wd]
      simpa [B, S3, pkg, hCC_chart k, hrng] using hfor
    hWd_band := fun k p hp => Wdata.hWd_band k p hp
    hCol_disj_of_not_thick := fun k S_mod hS4 hnot =>
      Wdata.hCol_disj_not_th k S_mod hS4 hnot
    hCol_all_disj_of_not_thick := fun k l S_mod hS4 hnot =>
      hmod_disj_col k l S_mod hS4 (Wdata.hCol_disj_not_th k S_mod hS4 hnot)
    hBand_all_disj_of_not_thick := fun k l S_mod hS4 hnot => by
      rw [Set.disjoint_left]
      rintro _ hyS ⟨p, hp, rfl⟩
      rw [hS_fram_eq l p] at hyS
      have hband_mem : (Wd l).framing p ∈ (setup.itemR l).collarExt '' close2CollarDomain := by
        rw [Wdata.hWd_band l p hp]; exact ⟨_, hband_dom_of p hp, rfl⟩
      by_cases hkl : k = l
      · subst hkl
        exact Set.disjoint_left.mp (Wdata.hCol_disj_not_th k S_mod hS4 hnot) hband_mem hyS
      · have hyNk : (Wd l).framing p ∈ F.N k :=
          ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset)
            ((setup.itemC k).cornerChart.chart.scaledEmbed_subset_imgBall
              (setup.itemC k).cornerChart.scale_four.le (Set.image_mono hS4 hyS))
        have hyNl : (Wd l).framing p ∈ F.N l :=
          ((setup.itemR l).collarExt_sub_N.trans interior_subset) hband_mem
        exact Set.disjoint_left.mp (F.N_pw hkl) hyNk hyNl
  }
  exact ⟨{
    Q := Q
    bandStart_eq := fun _ => rfl
    W_small_doubleFine := fun k => (hsetup_doubleFine k).mono (Wdata.hWd_rng k)
    W_self_band_clear := fun k x y hne hEq => Wdata.hself_band_clear k x y hne hEq
    W_outer_clear := fun k l hkl => Wdata.houter_clear k l hkl
    hQNF_own_inj := fun k x y z hz4 hx hy => by
      have hpbx := (Wdata.hOwn_corner_pullback k x z hz4 (by simpa [Q, B, S3, pkg, hCC_chart k, hS_core_eq, Wd] using hx)).1
      have hpby := (Wdata.hOwn_corner_pullback k y z hz4 (by simpa [Q, B, S3, pkg, hCC_chart k, hS_core_eq, Wd] using hy)).1
      have hcp : swarmW04GCoreParam (setup.itemR k).r_e x.1 =
          swarmW04GCoreParam (setup.itemR k).r_e y.1 := by
        have h := hpbx.trans hpby.symm
        ext i; fin_cases i
        · exact congrArg (fun v : Euc4 => v 1) h
        · exact congrArg (fun v : Euc4 => v 2) h
      exact Subtype.ext (swarmW04G_injective_coreParam (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hcp)
  }⟩

end FineStage3QNF

#print axioms swarmV5BaseR3_exists_fineStage3QNF

end Poincare4DModern.Core
