import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_55_ForwardConeAndSeamLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_56_TorusMeridianModels4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_57_MeridianCorridorReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_04_V15WitnessChainBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_34_DualSphereClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_40_NativeSeamBox4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_45_FarTorusBodyClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_52_SphereClearExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_74_NativeRadialExitPieces4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_79_ExitTurnModelLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_84_FullBaseExitFace4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_88_BudgetedNativeTurnChart4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_90_LinearSeamBudget4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_91_RegularExitCoreEntry4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_64A_RelativeMeridianThinning4D

/-!
# Frontier #3 `Sub2.5`: Same-Body `ChildA + ChildB` Assembly & Unconditional Closure of V15 Slot #3
(`BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_58_SameBodyChildBAndCloseV15Slot3_4D`)

Closes **Slot #3 (`V0D04JointCaseAR2BV3AndChildB`)** of `Frontier_Swarm_V15` unconditionally
(under literal `V0Stage1ClearV3_ClosedLoc` and frozen `Inv2 = V0CanonicalInv2V3`) by assembling the
8-piece smooth regular annulus chain `(A_flip, C_2A, C_2BC, Turn1, GlideMid, Turn4, Ascent, E)`
from `Cdx25P1_54..57` on the single jointly-reserved selected wide Case-A body `J.D` built in
`Cdx25P1_57_MeridianCorridorReserve4D`, and feeding `Cdx25B_91.cdx25B_wide_coreEntry_of_regular_exit`:

1. `cdx25p1_pointwise_wideCoreEntry_of_jointBody`: constructs `CdxUltra25WideCoreEntryCap J.D.B x ((J.D.B.branch x).bB j)`
   for every `(x, j)` on the SINGLE fixed jointly-reserved `J.D` (chosen globally outside `∀ x j`).
2. `cdx25p1_v0d04_jointCaseAR2BV3AndChildB_uncond : V0D04JointCaseAR2BV3AndChildB`:
   unconditionally closes V15 Slot #3 (zero extra hypotheses, zero `∀ Body` over-quantification).
3. `cdx25p1_positive_genus_sameBody_childA_and_childB`:
   positive-genus same-`D` `ChildA + ChildB` witness taking any legal upstream input + `p : S2BPuncIdx Sel`,
   delivering ONE `D` with `0 < (D.B.branch p.1).g`, `Nonempty (R2BSub25ChildAShellSpecV3 D.Body)`,
   `Nonempty (Extra05ESub25ChildAData D.Body)`, and `∀ x j, CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Section1Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Monotonicity of `S31CSub25PuncturedDualSphereV2` in the excluded closed body obstacle `Z_body`:
weakening `Z_big` to `Z_small ⊆ Z_big` keeps every geometric field (`D_sph`, `b_punc`, `Φ_str`,
`x_hit`, `ε_punc`, etc.) definitionally identical. -/
def cdx25p1_sphereV2_mono
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {Z_small Z_big : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_big k)
    (hSub : Z_small ⊆ Z_big) :
    S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_small k where
  x_hit := Sph.x_hit
  hx_inner := Sph.hx_inner
  hx_ret := Sph.hx_ret
  Φ_str := Sph.Φ_str
  hΦ_snd := Sph.hΦ_snd
  r_str_box := Sph.r_str_box
  hr_str_pos := Sph.hr_str_pos
  hΦ_fix_out := Sph.hΦ_fix_out
  hBox_ret := Sph.hBox_ret
  ρ_punc := Sph.ρ_punc
  ε_punc := Sph.ε_punc
  hρ_pos := Sph.hρ_pos
  hρ_lt_box := Sph.hρ_lt_box
  hε_pos := Sph.hε_pos
  hε_lt := Sph.hε_lt
  hFstr_open_dom := Sph.hFstr_open_dom
  b_punc := Sph.b_punc
  hb_punc_eq := Sph.hb_punc_eq
  D_sph := Sph.D_sph
  hOpen_disj_innerShell := Sph.hOpen_disj_innerShell
  hFin := Sph.hFin
  hFraming_sub := Sph.hFraming_sub
  hFraming_disj_stage1 := Sph.hFraming_disj_stage1
  hFraming_disj_body := Sph.hFraming_disj_body.mono_right hSub
  hFraming_disj_localFill := Sph.hFraming_disj_localFill
  hFraming_disj_collar := Sph.hFraming_disj_collar
  hCore_clear_capBdy := Sph.hCore_clear_capBdy
  hCore_clear_neckSlab := Sph.hCore_clear_neckSlab
  hHit_inner := Sph.hHit_inner
  hHit_transv := Sph.hHit_transv
  hPair := Sph.hPair
  hCollar_inj := Sph.hCollar_inj
  hCore_half_disj := Sph.hCore_half_disj
  hArr_sub_cball := Sph.hArr_sub_cball
  hArr_disj_obs := Sph.hArr_disj_obs.mono_right (by
    rintro p (((((h | h) | h) | h) | h) | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hSub h)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h)
  hNeck_avoid_x_hit := Sph.hNeck_avoid_x_hit

/-- Quantitative bounds on `s31cMerTubeSeamAngle = arccos (31/32)` and `s31cMerTubeSeamAlpha = π - arccos (31/32)`. -/
lemma cdx25p1_seamAngle_bounds :
    (7 / 32 : ℝ) < s31cMerTubeSeamAngle ∧ s31cMerTubeSeamAngle < 1 / 2 ∧
    (5 / 2 : ℝ) < s31cMerTubeSeamAlpha ∧ s31cMerTubeSeamAlpha < Real.pi - 7 / 32 := by
  have hcos_eq : Real.cos s31cMerTubeSeamAngle = 31 / 32 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hang_nn : 0 ≤ s31cMerTubeSeamAngle := Real.arccos_nonneg _
  have hang_le : s31cMerTubeSeamAngle ≤ Real.pi := Real.arccos_le_pi _
  have hcos_lo : (31 / 32 : ℝ) < Real.cos (7 / 32) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (7 / 32 : ℝ))
    linarith
  have hcos_hi : Real.cos (1 / 2 : ℝ) < 31 / 32 := by
    have hs := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 4 by norm_num)
    have hsin_gt : (1 / 5 : ℝ) < Real.sin (1 / 4) := by linarith
    have hcos2 : Real.cos (1 / 2 : ℝ) = 1 - 2 * (Real.sin (1 / 4)) ^ 2 := by
      have := Real.cos_two_mul' (1 / 4 : ℝ)
      have hsq := Real.cos_sq_add_sin_sq (1 / 4 : ℝ)
      rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num] at this
      linarith
    nlinarith [hsin_gt, hcos2]
  have hlo : (7 / 32 : ℝ) < s31cMerTubeSeamAngle := by
    by_contra hle
    have h1 := Real.strictAntiOn_cos.antitoneOn
      (show s31cMerTubeSeamAngle ∈ Set.Icc 0 Real.pi from ⟨hang_nn, hang_le⟩)
      (show (7 / 32 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by norm_num, by linarith [Real.pi_gt_three]⟩)
      (le_of_not_gt hle)
    linarith
  have hhi : s31cMerTubeSeamAngle < 1 / 2 := by
    by_contra hge
    have h1 := Real.strictAntiOn_cos.antitoneOn
      (show (1 / 2 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by norm_num, by linarith [Real.pi_gt_three]⟩)
      (show s31cMerTubeSeamAngle ∈ Set.Icc 0 Real.pi from ⟨hang_nn, hang_le⟩)
      (le_of_not_gt hge)
    linarith
  refine ⟨hlo, hhi, ?_, ?_⟩
  · dsimp only [s31cMerTubeSeamAlpha]; linarith [Real.pi_gt_three]
  · dsimp only [s31cMerTubeSeamAlpha]; linarith

lemma cdx25p1_sin_one_fifth_gt : (1 / 8 : ℝ) < Real.sin (1 / 5) := by
  have h := Real.sin_gt_sub_cube (show (0 : ℝ) < 1 / 5 by norm_num)
  linarith

/-- Exact Euclidean distance along a normal fiber of `torusThickMap`:
`‖torusThickMap θ φ (r • u) - torusThickMap θ φ u‖ = (1/4) * (r - 1)` for unit `θ, φ, u` and `1 ≤ r`. -/
lemma cdx25p1_torusThickMap_radial_dist {θ φ u : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hu : ‖u‖ = 1) {r_val : ℝ} (hr : 1 ≤ r_val) :
    ‖torusThickMap θ φ (r_val • u) - torusThickMap θ φ u‖ = (1 / 4 : ℝ) * (r_val - 1) := by
  have hsub : torusThickMap θ φ (r_val • u) - torusThickMap θ φ u =
      euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r_val - 1) * u 0) • θ),
                      (((1 / 4 : ℝ) * (r_val - 1) * u 1) • φ)) := by
    dsimp only [torusThickMap]
    change euc2ProdToEuc4CLM _ - euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _
    rw [← map_sub]; apply congrArg euc2ProdToEuc4CLM; apply Prod.ext
    · simp only [Prod.fst_sub, ← sub_smul, PiLp.smul_apply, smul_eq_mul]; congr 1; ring
    · simp only [Prod.snd_sub, ← sub_smul, PiLp.smul_apply, smul_eq_mul]; congr 1; ring
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r_val - 1) * u 0) • θ),
      (((1 / 4 : ℝ) * (r_val - 1) * u 1) • φ))‖ ^ 2 = ((1 / 4 : ℝ) * (r_val - 1)) ^ 2 := by
    have hsplit := v0_euc4_norm_sq_split (euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r_val - 1) * u 0) • θ),
      (((1 / 4 : ℝ) * (r_val - 1) * u 1) • φ)))
    have h1 : euc4FstCLM (euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r_val - 1) * u 0) • θ),
        (((1 / 4 : ℝ) * (r_val - 1) * u 1) • φ))) = ((1 / 4 : ℝ) * (r_val - 1) * u 0) • θ :=
      childBAnn_euc4Fst_mk _ _
    have h2 : euc4SndCLM (euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r_val - 1) * u 0) • θ),
        (((1 / 4 : ℝ) * (r_val - 1) * u 1) • φ))) = ((1 / 4 : ℝ) * (r_val - 1) * u 1) • φ :=
      childBAnn_euc4Snd_mk _ _
    rw [h1, h2, norm_smul, norm_smul, hθ, hφ, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hsplit
    have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow, Fin.sum_univ_two] at h
      simp only [Real.norm_eq_abs, sq_abs] at h; linarith
    nlinarith [hsplit, hu_sq]
  nlinarith [norm_nonneg (euc2ProdToEuc4 ((((1 / 4 : ℝ) * (r_val - 1) * u 0) • θ),
    (((1 / 4 : ℝ) * (r_val - 1) * u 1) • φ))), hsq, hr]

/-- Any thickening `Metric.thickening r_th` of the unit meridian foot `cdx25p1_meridianBox4D α_lo α_hi ψ_rad 1 1`
automatically contains `cdx25p1_meridianBox4D α_lo α_hi ψ_rad 1 (1 + 2 * e)` for all `0 < e < r_th`. -/
lemma cdx25p1_meridianBox_thickening_sub {α_lo α_hi ψ_rad r_th e : ℝ} {U : Set Euc4}
    (hSub : Metric.thickening r_th (cdx25p1_meridianBox4D α_lo α_hi ψ_rad 1 1) ⊆ U)
    (he0 : 0 < e) (he_lt : e < r_th) :
    cdx25p1_meridianBox4D α_lo α_hi ψ_rad 1 (1 + 2 * e) ⊆ U := by
  rintro _ ⟨⟨⟨⟨α, ψ⟩, r_val⟩, u⟩, ⟨⟨⟨hα, hψ⟩, hr⟩, hu⟩, rfl⟩
  apply hSub
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  refine Metric.mem_thickening_iff.mpr
    ⟨torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) ((1 : ℝ) • u),
      ⟨(((α, ψ), 1), u), ⟨⟨⟨hα, hψ⟩, ⟨le_rfl, le_rfl⟩⟩, hu⟩, rfl⟩, ?_⟩
  rw [one_smul, dist_eq_norm, cdx25p1_torusThickMap_radial_dist
    (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0]) hu1 hr.1]
  linarith [hr.2]

/-- Every unit meridian foot with `1/5 ≤ α_lo`, `α_hi ≤ s31cMerTubeSeamAlpha`, and `ψ_rad ≤ 1/8`
lies inside `cdxUltra25_lowDescentFoot (1 / 5)`. -/
lemma cdx25p1_meridianBox_foot_sub_lowDescentFoot {α_lo α_hi ψ_rad : ℝ}
    (hlo : 1 / 5 ≤ α_lo) (hhi : α_hi ≤ s31cMerTubeSeamAlpha) (hψr : ψ_rad ≤ 1 / 8) :
    cdx25p1_meridianBox4D α_lo α_hi ψ_rad 1 1 ⊆ cdxUltra25_lowDescentFoot (1 / 5) := by
  have hbds := cdx25p1_seamAngle_bounds
  rintro _ ⟨⟨⟨⟨α, ψ⟩, r_val⟩, u⟩, ⟨⟨⟨hα, hψ⟩, hr⟩, hu⟩, rfl⟩
  have hr1 : r_val = 1 := le_antisymm hr.2 hr.1
  subst hr1; rw [one_smul]
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hθ_n : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ_n : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hInv := torusThickInv_leftInverse hθ_n hφ_n hu1.le
  have hα_Icc : α ∈ Set.Icc (1 / 5 : ℝ) (Real.pi - 1 / 5) :=
    ⟨by linarith [hα.1], by linarith [hα.2, hbds.2.2.2]⟩
  have hsin_ge : Real.sin (1 / 5) ≤ Real.sin α := by
    by_cases hmid : α ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) hmid hα_Icc.1
    · rw [← Real.sin_pi_sub α]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith) (by linarith [hα_Icc.2])
  have hcos_ge : Real.cos s31cMerTubeSeamAlpha ≤ Real.cos α := by
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [hα_Icc.1], by linarith [hα_Icc.2]⟩
      ⟨by linarith [hbds.2.2.1], by linarith [hbds.2.2.2]⟩
      (hα.2.trans hhi)
  have hcos_α0 : Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) := by
    dsimp only [s31cMerTubeSeamAlpha]
    rw [Real.cos_pi_sub, Real.cos_arccos (by norm_num) (by norm_num)]
  have hdist_θ : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq α
    nlinarith [hcs]
  have hmem_mod : torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) u ∈
      modelPuncturedTorus4D := by
    refine ⟨⟨⟨rotAngle2D α torusAntiE0, mem_sphere_zero_iff_norm.mpr hθ_n⟩,
             ⟨rotAngle2D ψ torusBaseE0, mem_sphere_zero_iff_norm.mpr hφ_n⟩⟩,
            ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, ?_, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2
    rw [hdist_θ]
    nlinarith [hcos_ge, hcos_α0, sq_nonneg ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖]
  have hψ_cos : 0 ≤ Real.cos ψ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hψ.1, Real.pi_gt_three], by linarith [hψ.2, Real.pi_gt_three]⟩
  refine ⟨hmem_mod, ?_, ?_⟩
  · rw [hInv.1]; simp [rotAngle2D_torusAntiE0]; linarith
  · rw [hInv.2.1]; simp [rotAngle2D_torusBaseE0]; exact hψ_cos

/-- Any unit meridian foot strictly below `s31cMerTubeSeamAlpha` avoids `S1.B.swarmRetainedBase S1.ρ k`. -/
lemma cdx25p1_meridianBox_foot_far_not_retBase
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {α_lo α_hi ψ_rad : ℝ}
    (hlo : 1 / 5 ≤ α_lo) (hhi : α_hi < s31cMerTubeSeamAlpha) :
    Disjoint ((S1.t k).torusMap j '' cdx25p1_meridianBox4D α_lo α_hi ψ_rad 1 1)
      (S1.B.swarmRetainedBase S1.ρ k) := by
  have hbds := cdx25p1_seamAngle_bounds
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨⟨⟨⟨α, ψ⟩, r_val⟩, u⟩, ⟨⟨⟨hα, _⟩, hr⟩, hu⟩, rfl⟩, rfl⟩ hRet
  have hr1 : r_val = 1 := le_antisymm hr.2 hr.1
  subst hr1; rw [one_smul] at hRet
  have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  have hθ_n : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have hφ_n : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hcos_gt : Real.cos s31cMerTubeSeamAlpha < Real.cos α :=
    Real.strictAntiOn_cos
      ⟨by linarith [hα.1], by linarith [hα.2, hhi, hbds.2.2.2]⟩
      ⟨by linarith [hbds.2.2.1], by linarith [hbds.2.2.2]⟩
      (lt_of_le_of_lt hα.2 hhi)
  have hcos_α0 : Real.cos s31cMerTubeSeamAlpha = -(31 / 32 : ℝ) := by
    dsimp only [s31cMerTubeSeamAlpha]
    rw [Real.cos_pi_sub, Real.cos_arccos (by norm_num) (by norm_num)]
  have hdist_θ : ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 = 2 + 2 * Real.cos α := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, Real.norm_eq_abs, sq_abs]
    have hcs := Real.cos_sq_add_sin_sq α
    nlinarith [hcs]
  have hgt16 : (1 / 16 : ℝ) <
      ‖(⟨rotAngle2D α torusAntiE0, mem_sphere_zero_iff_norm.mpr hθ_n⟩ : BoundaryS1).1 - torusBaseE0‖ ^ 2 +
      ‖(⟨rotAngle2D ψ torusBaseE0, mem_sphere_zero_iff_norm.mpr hφ_n⟩ : BoundaryS1).1 - torusBaseE0‖ ^ 2 := by
    change (1 / 16 : ℝ) < ‖rotAngle2D α torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖ ^ 2
    rw [hdist_θ]
    nlinarith [hcos_gt, hcos_α0, sq_nonneg ‖rotAngle2D ψ torusBaseE0 - torusBaseE0‖]
  exact s32c_stage1_torus_gt_sixteenth_not_mem_base Qv hLift S1 k j hgt16
    ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ hRet

/-- Three overlapping `stage4TwoRoundEta_v4`-small open sets fit inside `cdx25B_directIncomingRadius η_fill`. -/
lemma cdx25p1_controlDiam_three_rooms
    (η_fill : ControlRadius) {A B C : Set M}
    (hA : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) A)
    (hB : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) B)
    (hC : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) C)
    (hAB : (A ∩ B).Nonempty) (hABC : ((A ∪ B) ∩ C).Nonempty) :
    HasControlDiameter r (cdx25B_directIncomingRadius η_fill) ((A ∪ B) ∪ C) := by
  let η_mid : ControlRadius := chainControlRadius (extra05_r1CapRadius η_fill) 5 (by omega)
  have hηmid_eq (t : HalfLine) : η_mid t = (1 / 32 : ℝ) * extra05_r1CapRadius η_fill t := by
    dsimp only [η_mid]
    rw [chainControlRadius_eq_div_of_one_lipschitz _ (extra05E_r1CapRadius_one_lipschitz η_fill)]
    norm_num; ring
  have hAB_mid : HasControlDiameter r η_mid (A ∪ B) :=
    extra05E_hasControlDiameter_union_weighted (chainControlRadius_one_lipschitz _ (by omega))
      (c₁ := 1 / 4) (c₂ := 1 / 4) (by norm_num) (by norm_num)
      (fun t => by rw [hηmid_eq]; linarith [cdx25B_native_cap_weight η_fill t, (extra05_r1CapRadius η_fill).pos t])
      (fun t => by rw [hηmid_eq]; linarith [cdx25B_native_cap_weight η_fill t, (extra05_r1CapRadius η_fill).pos t])
      (by norm_num) hA hB hAB
  exact extra05E_hasControlDiameter_union_weighted (chainControlRadius_one_lipschitz _ (by omega))
    (c₁ := 1 / 2) (c₂ := 1 / 4) (by norm_num) (by norm_num)
    (fun t => by rw [hηmid_eq, cdx25B_directIncomingRadius_eq]; linarith [(extra05_r1CapRadius η_fill).pos t])
    (fun t => by rw [cdx25B_directIncomingRadius_eq]; linarith [cdx25B_native_cap_weight η_fill t, (extra05_r1CapRadius η_fill).pos t])
    (by norm_num) hAB_mid hC hABC

/-- Lifts a Euclidean regular `cdx25B_annulus` model `(U_mod, Φ)` whose annulus image lands in `V_inj`
into a manifold `Cdx25B2RegularAnnulus M` via `F_tor := (S1.t k).torusMap j`. -/
def cdx25p1_lift_torus_annulus
    {F_tor : Euc4 → M} {V_inj U_mod : Set Euc4} {Φ : Euc4 → Euc4}
    (hV_open : IsOpen V_inj)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_tor V_inj)
    (hF_bij : ∀ z ∈ V_inj, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_tor z) ∘ F_tor) z))
    (hF_inj : Set.InjOn F_tor V_inj)
    (hU_open : IsOpen U_mod) (hAnn_sub : cdx25B_annulus ⊆ U_mod)
    (hΦ_cd : ContDiffOn ℝ ∞ Φ U_mod)
    (hΦ_bij : ∀ z ∈ U_mod, Function.Bijective (fderiv ℝ Φ z))
    (hΦ_inj : Set.InjOn Φ cdx25B_annulus)
    (hImg_V : Φ '' cdx25B_annulus ⊆ V_inj) :
    Cdx25B2RegularAnnulus M :=
  let hPre := cdx25B2_precomp_regular hU_open hV_open hF_cd hF_bij hΦ_cd hΦ_bij
  { U := U_mod ∩ Φ ⁻¹' V_inj
    F := F_tor ∘ Φ
    hU := hPre.1
    hSub := fun z hz => ⟨hAnn_sub hz, hImg_V ⟨z, hz, rfl⟩⟩
    hcd := hPre.2.1
    hbij := hPre.2.2
    hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
      hΦ_inj hz₁ hz₂ (hF_inj (hImg_V ⟨z₁, hz₁, rfl⟩) (hImg_V ⟨z₂, hz₂, rfl⟩) hEq) }

/-- One clean inductive step chaining regular annuli `A` and `B` inside an open control room `Room_all`,
avoiding closed obstacle `Z_obs` and closed future-annuli union `Z_future`. -/
lemma cdx25p1_join_annuli_step
    (A B : Cdx25B2RegularAnnulus M) {Room_all Z_obs Z_sph_open Z_next Z_far : Set M}
    (hRoom : IsOpen Room_all) (hZobs : IsClosed Z_obs) (hZnext : IsClosed Z_next) (hZfar : IsClosed Z_far)
    (hSeam : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = B.F (handleToEuc4 q.1))
    (hDisjAB : Disjoint (A.F '' cdx25B_openAnnulus) (B.F '' cdx25B_annulus))
    (hA_room : A.F '' cdx25B_annulus ⊆ Room_all)
    (hB_room : B.F '' cdx25B_annulus ⊆ Room_all)
    (hA_obs : Disjoint (A.F '' cdx25B_annulus) Z_obs)
    (hB_obs : Disjoint (B.F '' cdx25B_annulus) Z_obs)
    (hSph_sub : Z_sph_open ⊆ Z_obs ∨ (Disjoint (A.F '' cdx25B_annulus) Z_sph_open ∧
      Disjoint (B.F '' cdx25B_annulus) Z_sph_open ∧ ∃ Z_sph_cl : Set M, IsClosed Z_sph_cl ∧
        Z_sph_open ⊆ Z_sph_cl ∧ Disjoint (B.F '' cdx25B_annulus) Z_sph_cl))
    (hA_next : Disjoint (A.F '' cdx25B_annulus) Z_next)
    (hB_open_next : Disjoint (B.F '' cdx25B_openAnnulus) Z_next)
    (hA_far : Disjoint (A.F '' cdx25B_annulus) Z_far)
    (hB_far : Disjoint (B.F '' cdx25B_annulus) Z_far) :
    ∃ C : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = A.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        B.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      C.F '' cdx25B_annulus ⊆ Room_all ∧
      Disjoint (C.F '' cdx25B_annulus) Z_obs ∧
      Disjoint (C.F '' cdx25B_annulus) Z_sph_open ∧
      Disjoint (C.F '' cdx25B_openAnnulus) Z_next ∧
      Disjoint (C.F '' cdx25B_annulus) Z_far := by
  let Z_future := Z_next ∪ Z_far
  have hZfut : IsClosed Z_future := hZnext.union hZfar
  have hAnn_in (q : attachingRegion) : handleToEuc4 q.1 ∈ cdx25B_annulus := by
    simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q
  have hOAnn_in (q : attachingRegion) : handleToEuc4 q.1 ∈ cdx25B_openAnnulus := by
    refine ⟨(hAnn_in q).1, ?_, (hAnn_in q).2.2⟩
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1, q.1.2.1))).1‖ < 3 / 2
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, mem_sphere_zero_iff_norm.mp q.2]; norm_num
  rcases hSph_sub with hSub | ⟨hA_sph, hB_sph, Z_sph_cl, hZsph_cl, hSph_cl_sub, hB_sph_cl⟩
  · let V := Room_all ∩ (Z_obs ∪ Z_future)ᶜ
    have hV : IsOpen V := hRoom.inter (hZobs.union hZfut).isOpen_compl
    have hSeamV (q : attachingRegion) : B.F (handleToEuc4 q.1) ∈ V := by
      have hB_mem : B.F (handleToEuc4 q.1) ∈ B.F '' cdx25B_annulus := ⟨_, hAnn_in q, rfl⟩
      have hBo_mem : B.F (handleToEuc4 q.1) ∈ B.F '' cdx25B_openAnnulus := ⟨_, hOAnn_in q, rfl⟩
      refine ⟨hB_room hB_mem, ?_⟩
      rintro (h1 | (h2 | h3))
      · exact Set.disjoint_left.mp hB_obs hB_mem h1
      · exact Set.disjoint_left.mp hB_open_next hBo_mem h2
      · exact Set.disjoint_left.mp hB_far hB_mem h3
    obtain ⟨C, hCin, hCout, hCsub, hCopen⟩ := cdx25B2_join_annuli A B hV hSeam hDisjAB hSeamV
    have hV_obs : Disjoint V Z_obs := Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inl h)
    have hV_next : Disjoint V Z_next := Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inr (Or.inl h))
    have hV_far : Disjoint V Z_far := Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inr (Or.inr h))
    have hC_obs : Disjoint (C.F '' cdx25B_annulus) Z_obs :=
      ((hA_obs.union_left hV_obs).union_left hB_obs).mono_left hCsub
    exact ⟨C, hCin, hCout,
      hCsub.trans (union_subset (union_subset hA_room inter_subset_left) hB_room),
      hC_obs, hC_obs.mono_right hSub,
      ((hA_next.union_left hV_next).union_left hB_open_next).mono_left hCopen,
      ((hA_far.union_left hV_far).union_left hB_far).mono_left hCsub⟩
  · let V := Room_all ∩ (Z_obs ∪ Z_sph_cl ∪ Z_future)ᶜ
    have hV : IsOpen V := hRoom.inter ((hZobs.union hZsph_cl).union hZfut).isOpen_compl
    have hSeamV (q : attachingRegion) : B.F (handleToEuc4 q.1) ∈ V := by
      have hB_mem : B.F (handleToEuc4 q.1) ∈ B.F '' cdx25B_annulus := ⟨_, hAnn_in q, rfl⟩
      have hBo_mem : B.F (handleToEuc4 q.1) ∈ B.F '' cdx25B_openAnnulus := ⟨_, hOAnn_in q, rfl⟩
      refine ⟨hB_room hB_mem, ?_⟩
      rintro ((h1 | h2) | (h3 | h4))
      · exact Set.disjoint_left.mp hB_obs hB_mem h1
      · exact Set.disjoint_left.mp hB_sph_cl hB_mem h2
      · exact Set.disjoint_left.mp hB_open_next hBo_mem h3
      · exact Set.disjoint_left.mp hB_far hB_mem h4
    obtain ⟨C, hCin, hCout, hCsub, hCopen⟩ := cdx25B2_join_annuli A B hV hSeam hDisjAB hSeamV
    have hV_obs : Disjoint V Z_obs := Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inl (Or.inl h))
    have hV_sph : Disjoint V Z_sph_open := Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inl (Or.inr (hSph_cl_sub h)))
    have hV_next : Disjoint V Z_next := Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inr (Or.inl h))
    have hV_far : Disjoint V Z_far := Set.disjoint_left.mpr fun _ hv h => hv.2 (Or.inr (Or.inr h))
    exact ⟨C, hCin, hCout,
      hCsub.trans (union_subset (union_subset hA_room inter_subset_left) hB_room),
      ((hA_obs.union_left hV_obs).union_left hB_obs).mono_left hCsub,
      ((hA_sph.union_left hV_sph).union_left hB_sph).mono_left hCsub,
      ((hA_next.union_left hV_next).union_left hB_open_next).mono_left hCopen,
      ((hA_far.union_left hV_far).union_left hB_far).mono_left hCsub⟩

/-- Chains 7 smooth regular annuli `(A0, A1, A2, A3, A4, A5, A6)` inside open `Room_all`,
avoiding closed `Z_obs`, `Z_sph_open` (with `A1..A6` avoiding closed `Z_sph_cl ⊇ Z_sph_open`),
and terminal annulus `E`. -/
private lemma cdx25p1_join_seven_annuli
    (A0 A1 A2 A3 A4 A5 A6 E : Cdx25B2RegularAnnulus M)
    {Room_all Z_obs Z_sph_cl Z_sph_open : Set M}
    (hRoom : IsOpen Room_all) (hZobs : IsClosed Z_obs) (hZsph_cl : IsClosed Z_sph_cl)
    (hSph_sub : Z_sph_open ⊆ Z_sph_cl)
    (hS01 : ∀ q : attachingRegion, A0.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A1.F (handleToEuc4 q.1))
    (hS12 : ∀ q : attachingRegion, A1.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A2.F (handleToEuc4 q.1))
    (hS23 : ∀ q : attachingRegion, A2.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A3.F (handleToEuc4 q.1))
    (hS34 : ∀ q : attachingRegion, A3.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A4.F (handleToEuc4 q.1))
    (hS45 : ∀ q : attachingRegion, A4.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A5.F (handleToEuc4 q.1))
    (hS56 : ∀ q : attachingRegion, A5.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A6.F (handleToEuc4 q.1))
    (hR0 : A0.F '' cdx25B_annulus ⊆ Room_all) (hR1 : A1.F '' cdx25B_annulus ⊆ Room_all)
    (hR2 : A2.F '' cdx25B_annulus ⊆ Room_all) (hR3 : A3.F '' cdx25B_annulus ⊆ Room_all)
    (hR4 : A4.F '' cdx25B_annulus ⊆ Room_all) (hR5 : A5.F '' cdx25B_annulus ⊆ Room_all)
    (hR6 : A6.F '' cdx25B_annulus ⊆ Room_all)
    (hO0 : Disjoint (A0.F '' cdx25B_annulus) Z_obs) (hO1 : Disjoint (A1.F '' cdx25B_annulus) Z_obs)
    (hO2 : Disjoint (A2.F '' cdx25B_annulus) Z_obs) (hO3 : Disjoint (A3.F '' cdx25B_annulus) Z_obs)
    (hO4 : Disjoint (A4.F '' cdx25B_annulus) Z_obs) (hO5 : Disjoint (A5.F '' cdx25B_annulus) Z_obs)
    (hO6 : Disjoint (A6.F '' cdx25B_annulus) Z_obs)
    (hSp0 : Disjoint (A0.F '' cdx25B_annulus) Z_sph_open)
    (hSp1 : Disjoint (A1.F '' cdx25B_annulus) Z_sph_cl) (hSp2 : Disjoint (A2.F '' cdx25B_annulus) Z_sph_cl)
    (hSp3 : Disjoint (A3.F '' cdx25B_annulus) Z_sph_cl) (hSp4 : Disjoint (A4.F '' cdx25B_annulus) Z_sph_cl)
    (hSp5 : Disjoint (A5.F '' cdx25B_annulus) Z_sph_cl) (hSp6 : Disjoint (A6.F '' cdx25B_annulus) Z_sph_cl)
    (hD01 : Disjoint (A0.F '' cdx25B_openAnnulus) (A1.F '' cdx25B_annulus))
    (hD02 : Disjoint (A0.F '' cdx25B_annulus) (A2.F '' cdx25B_annulus))
    (hD03 : Disjoint (A0.F '' cdx25B_annulus) (A3.F '' cdx25B_annulus))
    (hD04 : Disjoint (A0.F '' cdx25B_annulus) (A4.F '' cdx25B_annulus))
    (hD05 : Disjoint (A0.F '' cdx25B_annulus) (A5.F '' cdx25B_annulus))
    (hD06 : Disjoint (A0.F '' cdx25B_annulus) (A6.F '' cdx25B_annulus))
    (hD0E : Disjoint (A0.F '' cdx25B_annulus) (E.F '' cdx25B_annulus))
    (hD12 : Disjoint (A1.F '' cdx25B_openAnnulus) (A2.F '' cdx25B_annulus))
    (hD13 : Disjoint (A1.F '' cdx25B_annulus) (A3.F '' cdx25B_annulus))
    (hD14 : Disjoint (A1.F '' cdx25B_annulus) (A4.F '' cdx25B_annulus))
    (hD15 : Disjoint (A1.F '' cdx25B_annulus) (A5.F '' cdx25B_annulus))
    (hD16 : Disjoint (A1.F '' cdx25B_annulus) (A6.F '' cdx25B_annulus))
    (hD1E : Disjoint (A1.F '' cdx25B_annulus) (E.F '' cdx25B_annulus))
    (hD23 : Disjoint (A2.F '' cdx25B_openAnnulus) (A3.F '' cdx25B_annulus))
    (hD24 : Disjoint (A2.F '' cdx25B_annulus) (A4.F '' cdx25B_annulus))
    (hD25 : Disjoint (A2.F '' cdx25B_annulus) (A5.F '' cdx25B_annulus))
    (hD26 : Disjoint (A2.F '' cdx25B_annulus) (A6.F '' cdx25B_annulus))
    (hD2E : Disjoint (A2.F '' cdx25B_annulus) (E.F '' cdx25B_annulus))
    (hD34 : Disjoint (A3.F '' cdx25B_openAnnulus) (A4.F '' cdx25B_annulus))
    (hD35 : Disjoint (A3.F '' cdx25B_annulus) (A5.F '' cdx25B_annulus))
    (hD36 : Disjoint (A3.F '' cdx25B_annulus) (A6.F '' cdx25B_annulus))
    (hD3E : Disjoint (A3.F '' cdx25B_annulus) (E.F '' cdx25B_annulus))
    (hD45 : Disjoint (A4.F '' cdx25B_openAnnulus) (A5.F '' cdx25B_annulus))
    (hD46 : Disjoint (A4.F '' cdx25B_annulus) (A6.F '' cdx25B_annulus))
    (hD4E : Disjoint (A4.F '' cdx25B_annulus) (E.F '' cdx25B_annulus))
    (hD56 : Disjoint (A5.F '' cdx25B_openAnnulus) (A6.F '' cdx25B_annulus))
    (hD5E : Disjoint (A5.F '' cdx25B_annulus) (E.F '' cdx25B_annulus))
    (hD6E : Disjoint (A6.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus)) :
    ∃ A_inc : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A_inc.F (handleToEuc4 q.1) = A0.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion, A_inc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        A6.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      A_inc.F '' cdx25B_annulus ⊆ Room_all ∧
      Disjoint (A_inc.F '' cdx25B_annulus) Z_obs ∧
      Disjoint (A_inc.F '' cdx25B_annulus) Z_sph_open ∧
      Disjoint (A_inc.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) := by
  have hCl2 : IsClosed (A2.F '' cdx25B_annulus) := (cdx25B_regular_annulus_compact A2).isClosed
  have hCl3 : IsClosed (A3.F '' cdx25B_annulus) := (cdx25B_regular_annulus_compact A3).isClosed
  have hCl4 : IsClosed (A4.F '' cdx25B_annulus) := (cdx25B_regular_annulus_compact A4).isClosed
  have hCl5 : IsClosed (A5.F '' cdx25B_annulus) := (cdx25B_regular_annulus_compact A5).isClosed
  have hCl6 : IsClosed (A6.F '' cdx25B_annulus) := (cdx25B_regular_annulus_compact A6).isClosed
  have hClE : IsClosed (E.F '' cdx25B_annulus) := (cdx25B_regular_annulus_compact E).isClosed
  obtain ⟨Acc1, h1_in, h1_out, h1_r, h1_o, h1_s, h1_next, h1_far⟩ :=
    cdx25p1_join_annuli_step A0 A1 hRoom hZobs hCl2 (((hCl3.union hCl4).union hCl5).union (hCl6.union hClE))
      hS01 hD01 hR0 hR1 hO0 hO1 (Or.inr ⟨hSp0, hSp1.mono_right hSph_sub, Z_sph_cl, hZsph_cl, hSph_sub, hSp1⟩)
      hD02 hD12
      (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right hD03 hD04) hD05) (Disjoint.union_right hD06 hD0E))
      (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right hD13 hD14) hD15) (Disjoint.union_right hD16 hD1E))
  obtain ⟨Acc2, h2_in, h2_out, h2_r, h2_o, h2_s, h2_next, h2_far⟩ :=
    cdx25p1_join_annuli_step Acc1 A2 hRoom hZobs hCl3 ((hCl4.union hCl5).union (hCl6.union hClE))
      (fun q => (h1_out q).trans (hS12 q)) h1_next h1_r hR2 h1_o hO2
      (Or.inr ⟨h1_s, hSp2.mono_right hSph_sub, Z_sph_cl, hZsph_cl, hSph_sub, hSp2⟩)
      (h1_far.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left))) hD23
      (Disjoint.union_right
        (Disjoint.union_right (h1_far.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)))
          (h1_far.mono_right (subset_union_right.trans subset_union_left)))
        (h1_far.mono_right subset_union_right))
      (Disjoint.union_right (Disjoint.union_right hD24 hD25) (Disjoint.union_right hD26 hD2E))
  obtain ⟨Acc3, h3_in, h3_out, h3_r, h3_o, h3_s, h3_next, h3_far⟩ :=
    cdx25p1_join_annuli_step Acc2 A3 hRoom hZobs hCl4 (hCl5.union (hCl6.union hClE))
      (fun q => (h2_out q).trans (hS23 q)) h2_next h2_r hR3 h2_o hO3
      (Or.inr ⟨h2_s, hSp3.mono_right hSph_sub, Z_sph_cl, hZsph_cl, hSph_sub, hSp3⟩)
      (h2_far.mono_right (subset_union_left.trans subset_union_left)) hD34
      (Disjoint.union_right (h2_far.mono_right (subset_union_right.trans subset_union_left))
        (h2_far.mono_right subset_union_right))
      (Disjoint.union_right hD35 (Disjoint.union_right hD36 hD3E))
  obtain ⟨Acc4, h4_in, h4_out, h4_r, h4_o, h4_s, h4_next, h4_far⟩ :=
    cdx25p1_join_annuli_step Acc3 A4 hRoom hZobs hCl5 (hCl6.union hClE)
      (fun q => (h3_out q).trans (hS34 q)) h3_next h3_r hR4 h3_o hO4
      (Or.inr ⟨h3_s, hSp4.mono_right hSph_sub, Z_sph_cl, hZsph_cl, hSph_sub, hSp4⟩)
      (h3_far.mono_right subset_union_left) hD45
      (h3_far.mono_right subset_union_right) (Disjoint.union_right hD46 hD4E)
  obtain ⟨Acc5, h5_in, h5_out, h5_r, h5_o, h5_s, h5_next, h5_far⟩ :=
    cdx25p1_join_annuli_step Acc4 A5 hRoom hZobs hCl6 hClE
      (fun q => (h4_out q).trans (hS45 q)) h4_next h4_r hR5 h4_o hO5
      (Or.inr ⟨h4_s, hSp5.mono_right hSph_sub, Z_sph_cl, hZsph_cl, hSph_sub, hSp5⟩)
      (h4_far.mono_right subset_union_left) hD56 (h4_far.mono_right subset_union_right) hD5E
  obtain ⟨A_inc, h6_in, h6_out, h6_r, h6_o, h6_s, h6_next, _⟩ :=
    cdx25p1_join_annuli_step Acc5 A6 hRoom hZobs hClE isClosed_empty
      (fun q => (h5_out q).trans (hS56 q)) h5_next h5_r hR6 h5_o hO6
      (Or.inr ⟨h5_s, hSp6.mono_right hSph_sub, Z_sph_cl, hZsph_cl, hSph_sub, hSp6⟩)
      h5_far hD6E (disjoint_empty _) (disjoint_empty _)
  exact ⟨A_inc, fun q => by rw [h6_in, h5_in, h4_in, h3_in, h2_in, h1_in], h6_out, h6_r, h6_o, h6_s, h6_next⟩

end Section1Helpers

section Section2BaseExitAndObstacleHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Any set `S` clearing `⋃ y, (B.branch y).bodyEnv`, `⋃ l, (S1.T l).stage.toThickened.thickening`,
and `cdxUltra25_fixedShellObs sep k j` automatically clears BOTH `cdxUltra25_directChildCarrierObs B x`
(for EVERY `x`, handling own/foreign outer collars via `cdx25B_ownCollar_sub_half_union_retained`)
AND `stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)`. -/
lemma cdx25p1_carrier_and_exact_of_fixedShellObs
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) {S : Set M}
    (hBody : Disjoint S (⋃ y, (B.branch y).bodyEnv))
    (hStage1 : Disjoint S (⋃ l, (S1.T l).stage.toThickened.thickening))
    (hFixed : Disjoint S (cdxUltra25_fixedShellObs sep k j)) :
    Disjoint S (cdxUltra25_directChildCarrierObs B x) ∧
    Disjoint S (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  have hAllCollar : ∀ l : Qv.Q.S.κ, Disjoint S (Set.range (Qv.Q.S.outerCollar l).collarMap) := by
    intro l
    by_cases hlk : l = k
    · subst hlk
      rw [Set.disjoint_left]
      intro z hz hcol
      rcases cdx25B_ownCollar_sub_half_union_retained (S1 := S1) l hcol with hHalf | hRet
      · exact Set.disjoint_left.mp hFixed hz (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hHalf⟩))))))))))
      · exact Set.disjoint_left.mp hFixed hz (Or.inl (Or.inl (Or.inl (Or.inr hRet))))
    · exact hFixed.mono_right fun z hz =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlk⟩, hz⟩))))))
  refine ⟨?_, ?_⟩
  · unfold cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      hBody hStage1) ?_) ?_) ?_
    · exact hFixed.mono_right fun _ h => Or.inl (Or.inl (Or.inr h))
    · exact (hAllCollar x.1).mono_right (Set.image_subset_range _ _)
    · exact disjoint_iUnion_right.mpr fun l => hAllCollar l.1
  · refine Disjoint.union_right ?_ (disjoint_iUnion_right.mpr fun m => ?_)
    · exact hFixed.mono_right fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))
    · exact hFixed.mono_right fun _ h => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr h⟩))

/-- Any set `S` inside a seam-cleared box avoiding `cdx25B2_seamFixedObs B k Sph` and sibling tori
`K_sib`, AND avoiding `S1.B.swarmRetainedBase S1.ρ k` and `(S1.t k).torusMap j '' modelPuncturedTorus4D`,
automatically clears `cdxUltra25_directChildCarrierObs B x`, `stage3WhitneyObstacle ∪ ⋃ m, exactDualCore`,
and `Set.range Sph.D_sph.disc.framing`. -/
lemma cdx25p1_carrier_and_exact_of_seamBox
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k)
    {S : Set M}
    (hSeamObs : Disjoint S (cdx25B2_seamFixedObs B k Sph))
    (hSib : Disjoint S (⋃ i : {i : Fin (S1.C k).g // i ≠ j}, (S1.t k).torusMap i.1 '' modelPuncturedTorus4D))
    (hRet : Disjoint S (S1.B.swarmRetainedBase S1.ρ k))
    (hTor : Disjoint S ((S1.t k).torusMap j '' modelPuncturedTorus4D)) :
    Disjoint S (cdxUltra25_directChildCarrierObs B x) ∧
    Disjoint S (stage3WhitneyObstacle P Qv.Q.S.F' ∪
      ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
    Disjoint S (Set.range Sph.D_sph.disc.framing) := by
  have hStage1 : Disjoint S (⋃ l, (S1.T l).stage.toThickened.thickening) := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hlk : l = k
    · subst hlk
      rw [S1.stage1_thickening_eq]
      refine Disjoint.union_right hRet (disjoint_iUnion_right.mpr fun i => ?_)
      by_cases hij : i = j
      · subst hij; exact hTor
      · exact hSib.mono_right (subset_iUnion (fun i : {i : Fin (S1.C l).g // i ≠ j} =>
          (S1.t l).torusMap i.1 '' modelPuncturedTorus4D) ⟨i, hij⟩)
    · exact hSeamObs.mono_right fun _ h =>
        Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlk⟩, h⟩))
  have hAllCollar : ∀ l : Qv.Q.S.κ, Disjoint S (Set.range (Qv.Q.S.outerCollar l).collarMap) := by
    intro l
    by_cases hlk : l = k
    · subst hlk
      rw [Set.disjoint_left]
      intro z hz hcol
      rcases cdx25B_ownCollar_sub_half_union_retained (S1 := S1) l hcol with hHalf | hR
      · exact Set.disjoint_left.mp hSeamObs hz (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hHalf)))))
      · exact Set.disjoint_left.mp hRet hz hR
    · exact hSeamObs.mono_right fun _ h =>
        Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l, hlk⟩, h⟩)))))
  refine ⟨?_, ?_, hSeamObs.mono_right subset_union_right⟩
  · unfold cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (hSeamObs.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
      hStage1)
      (hSeamObs.mono_right fun _ h => Or.inl (Or.inl (Or.inr (Or.inl h)))))
      ((hAllCollar x.1).mono_right (Set.image_subset_range _ _)))
      (disjoint_iUnion_right.mpr fun l => hAllCollar l.1)
  · refine Disjoint.union_right
      (hSeamObs.mono_right fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
      (disjoint_iUnion_right.mpr fun m => ?_)
    rw [Set.disjoint_left]
    intro z hz hDual
    rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hDual
    rcases hDual with hNS | ⟨w, _, hw⟩
    · by_cases hmk : m = k
      · subst hmk; exact Set.disjoint_left.mp hSeamObs hz (Or.inl (Or.inl (Or.inl (Or.inr hNS))))
      · exact Set.disjoint_left.mp hSeamObs hz
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hmk⟩, hNS⟩))))))
    · exact Set.disjoint_left.mp hSeamObs hz
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr ⟨w, hw⟩⟩)))))))

/-- Join the two native radial exit pieces `C` and `E` on `Z_body_plus = (⋃ y, (B.branch y).bodyEnv) ∪ K_rest`,
preserving strict native normal-radius separation AND full disjointness from closed `K_rest`. -/
lemma cdx25p1_join_radial_exit_pieces_extra
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {k : Qv.Q.S.κ} {K_rest : Set M} (hKrest_cl : IsClosed K_rest)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep ((⋃ y, (B.branch y).bodyEnv) ∪ K_rest) k)
    {Room : Set M} (hRoom : IsOpen Room)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Room)
    (hMeet : (Room ∩ (Qv.Q.cornerChart k).chart.imgBall).Nonempty)
    (C E : Cdx25B2RegularAnnulus M)
    (hCin : ∀ q : attachingRegion, C.F (handleToEuc4 q.1) = Sph.b_punc.map q)
    (hSeam : ∀ q : attachingRegion,
      C.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = E.F (handleToEuc4 q.1))
    (hSep : Disjoint (C.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus))
    (hCW : C.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall)
    (hEW : E.F '' cdx25B_annulus ⊆ Room)
    (hCSphere : Disjoint (C.F '' cdx25B_annulus)
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}))
    (hESphere : Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing))
    (hObs : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ((⋃ y, (B.branch y).bodyEnv) ∪ K_rest) ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))))
    {R_out : ℝ} {U_nat : Set Euc4} (hU_nat : IsOpen U_nat)
    (hU_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k)) U_nat)
    (hU_bij : ∀ p ∈ U_nat, Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((S1.B.base k).F (S1.ρ k) p) ∘ (S1.B.base k).F (S1.ρ k)) p))
    (hC_above : C.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hE_above : E.F '' cdx25B_openAnnulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}))
    (hE_closed : E.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
      (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}))
    (hExt : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (s2bLocalFillGropeUnion S1 ∪ ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)) :
    ∃ A : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph.b_punc.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      A.F '' cdx25B_openAnnulus ⊆ (S1.B.base k).F (S1.ρ k) ''
        (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ (S1.B.base k).F (S1.ρ k) ''
        (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      Disjoint (A.F '' cdx25B_annulus) K_rest := by
  let Z := cdxUltra25_directChildCarrierObs B x
  let Kex := stage3WhitneyObstacle P Qv.Q.S.F' ∪
    ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Sq := Set.range Sph.D_sph.disc.framing
  have hKex : IsClosed Kex := by
    apply Qv.Q.S.isClosed_obstacleW.union
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hSq : IsClosed Sq := (isCompact_range Sph.D_sph.disc.framing.continuous).isClosed
  have hCar : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Z := by
    unfold Z cdxUltra25_directChildCarrierObs
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (hObs.mono_right fun _ h => Or.inl (Or.inl (Or.inr (Or.inl h))))
      (hObs.mono_right (subset_union_right.trans subset_union_left)))
      (hExt.mono_right subset_union_left))
      (hExt.mono_right fun _ h => Or.inr (mem_iUnion.mpr ⟨x.1, Set.image_subset_range _ _ h⟩)))
      (hExt.mono_right fun _ h => by
        obtain ⟨l, hl⟩ := mem_iUnion.mp h
        exact Or.inr (mem_iUnion.mpr ⟨l.1, hl⟩))
  have hEx : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) Kex :=
    Disjoint.union_right
      (hObs.mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (hObs.mono_right subset_union_right)
  have hKR : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) K_rest :=
    hObs.mono_right fun _ h => Or.inl (Or.inl (Or.inr (Or.inr h)))
  let Hi := (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖})
  have hHi : IsOpen Hi :=
    isOpen_image_of_contMDiffOn_bijective_fderiv hU_nat hU_cd hU_bij
      (hU_nat.inter (isOpen_lt continuous_const euc4SndCLM.continuous.norm)) inter_subset_left
  let V_j := (Room ∩ (Z ∪ Kex ∪ Sq ∪ K_rest)ᶜ) ∩ Hi
  have hV_j : IsOpen V_j :=
    (hRoom.inter ((((cdxUltra25_directChildCarrierObs_isClosed B x).union hKex).union hSq).union
      hKrest_cl).isOpen_compl).inter hHi
  have hVclear : Disjoint V_j (Z ∪ Kex ∪ Sq ∪ K_rest) := Set.disjoint_left.mpr fun _ hp => hp.1.2
  have hSeamV (q : attachingRegion) : E.F (handleToEuc4 q.1) ∈ V_j := by
    have he : E.F (handleToEuc4 q.1) ∈ E.F '' cdx25B_annulus :=
      ⟨_, by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1 : ℝ) ≤ 1) (by norm_num) q, rfl⟩
    refine ⟨⟨hEW he, ?_⟩, hC_above ⟨_, cdx25B2_param_mem (by norm_num) le_rfl q, hSeam q⟩⟩
    rintro (((hz | hk) | hs) | hkr)
    · exact Set.disjoint_left.mp hCar (Or.inr he) hz
    · exact Set.disjoint_left.mp hEx (Or.inr he) hk
    · exact Set.disjoint_left.mp hESphere he hs
    · exact Set.disjoint_left.mp hKR (Or.inr he) hkr
  obtain ⟨A, hAin, hAout, hSub, hOpenSub⟩ := cdx25B2_join_annuli C E hV_j hSeam hSep hSeamV
  have hAW : A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart k).chart.imgBall :=
    hSub.trans (union_subset (union_subset hCW ((inter_subset_left.trans inter_subset_left).trans subset_union_left))
      (hEW.trans subset_union_left))
  have split {S : Set M}
      (h₁ : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus)) S)
      (h₂ : Disjoint V_j S) : Disjoint (A.F '' cdx25B_annulus) S :=
    (Disjoint.union_left (Disjoint.union_left (h₁.mono_left subset_union_left) h₂)
      (h₁.mono_left subset_union_right)).mono_left hSub
  have hSphere : Disjoint ((C.F '' cdx25B_annulus) ∪ (E.F '' cdx25B_annulus))
      (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) :=
    hCSphere.union_left (hESphere.mono_right (Set.image_subset_range _ _))
  let Lo := (S1.B.base k).F (S1.ρ k) '' (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖})
  have hHiLo : Hi ⊆ Lo := Set.image_mono fun p hp => ⟨hp.1, le_of_lt hp.2⟩
  refine ⟨A, fun q => (hAin q).trans (hCin q), hAout,
    hOpenSub.trans (union_subset (union_subset hC_above inter_subset_right) hE_above),
    hSub.trans (union_subset (union_subset (hC_above.trans hHiLo) (inter_subset_right.trans hHiLo)) hE_closed),
    hAW,
    split hCar (hVclear.mono_right fun _ h => Or.inl (Or.inl (Or.inl h))),
    split hEx (hVclear.mono_right fun _ h => Or.inl (Or.inl (Or.inr h))),
    split hSphere (hVclear.mono_right fun _ h => Or.inl (Or.inr (Set.image_subset_range _ _ h))),
    split hKR (hVclear.mono_right subset_union_right)⟩

/-- Builds the punctured dual sphere `Sph_body` and budgeted base exit annulus `A'` avoiding an
additional closed reserve `K_rest` (disjoint from all `exactDualCore` and `swarmRetainedBase`),
together with the native chart `U_nat`, control room `Room_0`, common seam sector `(W_tr, T, ...)`,
and shrunk seam box `d_box` also avoiding an extra compact/closed guard `K_box_extra` (disjoint
from `S1.B.swarmRetainedBase S1.ρ t.1` and `(S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D` as needed). -/
lemma cdx25p1_wide_budgeted_base_avoid_extra
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    {K_rest K_exit_max : Set M}
    (hKrest_cl : IsClosed K_rest)
    (hKrest_exact : ∀ m, Disjoint K_rest (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hKrest_ret : ∀ l, Disjoint K_rest (S1.B.swarmRetainedBase S1.ρ l))
    (hKexit_cl : IsClosed K_exit_max)
    (hKexit_ret : Disjoint K_exit_max (S1.B.swarmRetainedBase S1.ρ
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    let z_s : BoundaryS1 := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
    let a : Euc 2 := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
    let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
    let K_sib : Set M := ⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1},
      (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D
    ∃ (Sph_body : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ w, (B.branch w).bodyEnv) t.1)
      (A' : Cdx25B2RegularAnnulus M)
      (U_nat : Set Euc4) (Room_0 : Set M)
      (W_tr : Set Euc4) (T : Euc4 → Euc4)
      (δ_0 ε_0 c_A M_T M_st κ_sec r_half ε_sec d_box : ℝ)
      (α_cut e_far : ℝ)
      (a_exit : Euc 2) (δ_out R_out src : ℝ),
      IsOpen U_nat ∧
      cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U_nat ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base t.1).F (S1.ρ t.1)) U_nat ∧
      (∀ q ∈ U_nat, Function.Bijective (fderiv ℝ
        (chartAt Euc4 ((S1.B.base t.1).F (S1.ρ t.1) q) ∘ (S1.B.base t.1).F (S1.ρ t.1)) q)) ∧
      Set.InjOn ((S1.B.base t.1).F (S1.ρ t.1)) U_nat ∧
      IsOpen Room_0 ∧
      (S1.T t.1).stage.toThickened.thickening ⊆ Room_0 ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Room_0 ∧
      (Room_0 ∩ (Qv.Q.cornerChart t.1).chart.imgBall).Nonempty ∧
      IsOpen W_tr ∧ s31cSeamDisc4D ⊆ W_tr ∧ ContDiffOn ℝ ∞ T W_tr ∧ Set.InjOn T W_tr ∧
      (∀ q ∈ W_tr, T q ∈ U_nat ∧
        (S1.B.base t.1).F (S1.ρ t.1) (T q) = (S1.t t.1).torusMap t.2.1 (s31cMerTubeChart4D false q)) ∧
      (∀ v ∈ ClosedD2, T (euc2ProdToEuc4 (p_0, v)) = euc2ProdToEuc4 (a, v)) ∧
      0 < δ_0 ∧ 0 < ε_0 ∧ ε_0 ≤ 1 / 4 ∧ 0 < c_A ∧ 1 ≤ M_T ∧ 1 ≤ M_st ∧ 0 < κ_sec ∧
      (∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M_st) ∧
      childBAnnProdBox p_0 (2 * δ_0) (1 + 2 * ε_0) ⊆ W_tr ∧
      (∀ q ∈ childBAnnProdBox p_0 δ_0 (1 + ε_0),
        (∀ h : Euc 2, c_A * ‖h‖ ≤ ‖euc4FstCLM ((fderiv ℝ T q) (childBAnnInl4 h))‖) ∧
        Function.Bijective (euc4FstCLM.comp ((fderiv ℝ T q).comp childBAnnInl4)) ∧
        ‖fderiv ℝ T q‖ ≤ M_T ∧ ‖fderiv ℝ (fderiv ℝ T) q‖ ≤ M_T) ∧
      (∀ q_1 ∈ Metric.closedBall p_0 δ_0, ∀ v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0),
        ‖euc4FstCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4)‖ ≤
          M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4SndCLM.comp ((fderiv ℝ T (euc2ProdToEuc4 (q_1, v))).comp childBAnnInr4) -
          ContinuousLinearMap.id ℝ (Euc 2)‖ ≤ M_T * (‖q_1 - p_0‖ + max 0 (‖v‖ - 1)) ∧
        ‖euc4FstCLM (T (euc2ProdToEuc4 (q_1, v))) - a‖ ≤
          2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2) ∧
        ‖euc4SndCLM (T (euc2ProdToEuc4 (q_1, v))) - v‖ ≤
          2 * M_T * (‖q_1 - p_0‖ + (max 0 (‖v‖ - 1)) ^ 2)) ∧
      (∀ v ∈ ClosedD2,
        κ_sec ≤ inner ℝ (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![1, 0])))) z_s.1 ∧
        inner ℝ (euc4FstCLM ((fderiv ℝ T (euc2ProdToEuc4 (p_0, v))) (childBAnnInl4 (WithLp.toLp 2 ![0, 1])))) z_s.1 = 0) ∧
      0 < r_half ∧ 0 < ε_sec ∧ ε_sec ≤ ε_0 ∧
      (∀ u : Euc 2, 0 < ‖u - a‖ → ‖u - a‖ ≤ r_half →
        min (1 / 4 : ℝ) (κ_sec / (16 * M_T)) * ‖u - a‖ ≤ inner ℝ z_s.1 (u - a) →
        ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_sec →
          (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (u, v)) ∉ S1.B.swarmRetainedBase S1.ρ t.1 ∧
          (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (u, v)) ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) ∧
      (5 / 2 : ℝ) < α_cut ∧ α_cut < s31cMerTubeSeamAlpha ∧
      s31cMerTubeSeamAlpha - min (δ_0 / 2) (min (κ_sec / (4 * M_T)) ((3 * (S1.δ t.1).1 t.2.1 * κ_sec) / (128 * M_T ^ 2))) ≤ α_cut ∧
      0 < e_far ∧
      cdx25p1_meridianBox4D (5 / 2) α_cut (1 / 8) 1 (1 + 2 * e_far) ⊆ V.V_inj t ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (5 / 2) α_cut (1 / 8) 1 (1 + 2 * e_far))
        (S1.B.swarmRetainedBase S1.ρ t.1) ∧
      0 < d_box ∧ d_box ≤ r_half ∧ d_box ≤ ε_sec ∧
      childBAnnProdBox a d_box (1 + d_box) ⊆ U_nat ∧
      (S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox a d_box (1 + d_box) ⊆ Room_0 ∧
      Disjoint ((S1.B.base t.1).F (S1.ρ t.1) '' childBAnnProdBox a d_box (1 + d_box))
        (cdx25B2_seamFixedObs B t.1 Sph_body ∪ K_rest ∪
          ((S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (5 / 2) α_cut (1 / 8) 1 (1 + 2 * e_far)) ∪
          K_sib ∪ K_exit_max) ∧
      0 < src ∧ src < d_box / 2 ∧ 0 < δ_out ∧ 1 < R_out ∧ R_out < 1 + d_box / 2 ∧ R_out < 1 + ε_0 / 2 ∧
      (∀ w : Euc 2, ‖w‖ ≤ 1 → a_exit + δ_out • w ∈ Metric.ball (a + src • z_s.1) (src / 4)) ∧
      (∀ q : attachingRegion, A'.F (handleToEuc4 q.1) = Sph_body.b_punc.map q) ∧
      (∀ q : attachingRegion, A'.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        (S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (a_exit + δ_out • q.1.2.1, R_out • q.1.1.1))) ∧
      A'.F '' cdx25B_openAnnulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) '' (U_nat ∩ {q | R_out < ‖(euc4ToEuc2Prod q).2‖}) ∧
      A'.F '' cdx25B_annulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) '' (U_nat ∩ {q | R_out ≤ ‖(euc4ToEuc2Prod q).2‖}) ∧
      A'.F '' cdx25B_annulus ⊆ Room_0 ∪ (Qv.Q.cornerChart t.1).chart.imgBall ∧
      Disjoint (A'.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A'.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A'.F '' cdx25B_annulus)
        (Sph_body.D_sph.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}) ∧
      Disjoint (A'.F '' cdx25B_annulus) K_rest ∧
      Disjoint (Set.range Sph_body.D_sph.disc.framing) K_rest := by
  intro t z_s a p_0 K_sib
  let F_base := (S1.B.base t.1).F (S1.ρ t.1)
  let Z_body := ⋃ w, (B.branch w).bodyEnv
  let Z_body_plus := Z_body ∪ K_rest
  obtain ⟨own, hOwn⟩ := hClear.2.2.2
  have hNS (m l : Qv.Q.S.κ) (hml : m ≠ l) :
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    sub25Seal_retBase_clear_foreignNeckSlab_of_clearV3 probe hClear m l hml
  have hZbp_cl : IsClosed Z_body_plus := B.hBody_union_cl.union hKrest_cl
  have hZbp_exact (m : Qv.Q.S.κ) :
      Disjoint Z_body_plus (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    Disjoint.union_left
      (disjoint_iUnion_left.mpr fun w => ((B.branch w).hBody_clear_MA1_exact m).mono_right subset_union_right)
      (hKrest_exact m)
  have hZbp_ret (l : Qv.Q.S.κ) : Disjoint Z_body_plus (S1.B.swarmRetainedBase S1.ρ l) :=
    Disjoint.union_left (cdx25B_wide_body_clear_retained B l) (hKrest_ret l)
  obtain ⟨Sph_plus⟩ := cdx25B2_dualSpherePieceV2 η_fill Qv hLift hFull outCaps own S1
    hOwn hNS sep Z_body_plus hZbp_cl hZbp_exact hZbp_ret t.1
  obtain ⟨U_nat, hU_nat, hU_sub, hU_cd, hU_bij, hU_inj⟩ := cdx25B_native_chart_of_sphere Sph_plus
  have hRet_sub : cdx25B_nativeRetProduct (S1 := S1) t.1 1 ⊆ U_nat :=
    (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph_plus.hε_pos])))).trans hU_sub
  have hS1_small : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S1.T t.1).stage.toThickened.thickening :=
    fun p₁ hp₁ p₂ hp₂ => (S1.stage1_small_capSep t.1 p₁ hp₁ p₂ hp₂).trans_le
      ((stage4CapSepRadius_le_target_A3 _ _).trans (stage4TargetRadius_lt_etaFill_A3 _ _).le)
  obtain ⟨Room_0, hRoom0, hRoom0_sub, hRoom0_small⟩ := s2b_exists_open_nhd_controlDiam P.continuous_r
    (S1.T t.1).stage.toThickened.isCompact_thickening hS1_small
  obtain ⟨W_tr, T, δ_0, ε_0, c_A, M_T, M_st, κ_sec,
    hWtr_open, hDisc_Wtr, hT_cd, _hT_bij, hT_inj, hT_compat, hT_seam,
    hδ0, hε0, hε0_le, hcA, hMT1, hMst1, hκ0, hMst_bd, hBox_Wtr, hBox_est, hDeriv_est, hJac, hSectorAll⟩ :=
    cdx25p1_common_seam_sector_and_estimates t.1 t.2.1 false hU_nat hRet_sub hU_inj
  let θ_sec : ℝ := min (1 / 4 : ℝ) (κ_sec / (16 * M_T))
  have hθsec0 : 0 < θ_sec := lt_min (by norm_num) (div_pos hκ0 (by linarith))
  have hθsec1 : θ_sec ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨r_half, ε_sec, hrh0, hεsec0, hεsec_le, _hrh_Unat, hSector⟩ := hSectorAll θ_sec hθsec0 hθsec1
  -- Build `α_cut` and compact seam-far guard `K_seam_far`:
  have hMT0 : 0 < M_T := by linarith
  have hbds := cdx25p1_seamAngle_bounds
  let δ_ret_raw : ℝ := min (δ_0 / 2) (min (κ_sec / (4 * M_T)) ((3 * (S1.δ t.1).1 t.2.1 * κ_sec) / (128 * M_T ^ 2)))
  have hδret0 : 0 < δ_ret_raw := lt_min (half_pos hδ0)
    (lt_min (div_pos hκ0 (by linarith)) (div_pos (mul_pos (mul_pos (by norm_num) ((S1.C t.1).size_pos (S1.δ t.1) t.2.1)) hκ0) (by positivity)))
  let δ_cut : ℝ := min δ_ret_raw ((s31cMerTubeSeamAlpha - 5 / 2) / 2)
  have hδcut0 : 0 < δ_cut := lt_min hδret0 (half_pos (by linarith [hbds.2.2.1]))
  let α_cut : ℝ := s31cMerTubeSeamAlpha - δ_cut
  have hαcut_lo : (5 / 2 : ℝ) < α_cut := by
    have : δ_cut ≤ (s31cMerTubeSeamAlpha - 5 / 2) / 2 := min_le_right _ _
    dsimp only [α_cut]; linarith [hbds.2.2.1]
  have hαcut_hi : α_cut < s31cMerTubeSeamAlpha := by dsimp only [α_cut]; linarith
  have hαcut_ret : s31cMerTubeSeamAlpha - δ_ret_raw ≤ α_cut := by
    have : δ_cut ≤ δ_ret_raw := min_le_left _ _
    dsimp only [α_cut]; linarith
  let F_far : Set Euc4 := cdx25p1_meridianBox4D (5 / 2) α_cut (1 / 8) 1 1
  have hFfar_cpt : IsCompact F_far := cdx25p1_meridianBox4D_isCompact _ _ _ _ _
  have hFfar_mod : F_far ⊆ modelPuncturedTorus4D :=
    (cdx25p1_meridianBox_foot_sub_lowDescentFoot (by norm_num) hαcut_hi.le le_rfl).trans inter_subset_left
  have hFfar_open : IsOpen (V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1) ⁻¹' (S1.B.swarmRetainedBase S1.ρ t.1)ᶜ) :=
    (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (V.hVinj_dom t)).isOpen_inter_preimage
      (V.hVinj_open t) (s2b_isCompact_swarmRetainedBase S1 t.1).isClosed.isOpen_compl
  have hFfar_sub : F_far ⊆ V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1) ⁻¹' (S1.B.swarmRetainedBase S1.ρ t.1)ᶜ :=
    fun z hz => ⟨V.hMod_Vinj t (hFfar_mod hz),
      fun hR => Set.disjoint_left.mp (cdx25p1_meridianBox_foot_far_not_retBase S1 t.1 t.2.1 (by norm_num) hαcut_hi)
        ⟨z, hz, rfl⟩ hR⟩
  obtain ⟨r_far, hrfar0, hrfar_sub⟩ := hFfar_cpt.exists_thickening_subset_open hFfar_open hFfar_sub
  let e_far : ℝ := r_far / 2
  have hefar0 : 0 < e_far := half_pos hrfar0
  have hKfar_euc_sub : cdx25p1_meridianBox4D (5 / 2) α_cut (1 / 8) 1 (1 + 2 * e_far) ⊆
      V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1) ⁻¹' (S1.B.swarmRetainedBase S1.ρ t.1)ᶜ :=
    cdx25p1_meridianBox_thickening_sub hrfar_sub hefar0 (by dsimp only [e_far]; linarith)
  let K_seam_far : Set M := (S1.t t.1).torusMap t.2.1 '' cdx25p1_meridianBox4D (5 / 2) α_cut (1 / 8) 1 (1 + 2 * e_far)
  have hKfar_cpt : IsCompact K_seam_far :=
    (cdx25p1_meridianBox4D_isCompact _ _ _ _ _).image_of_continuousOn
      ((((S1.t t.1).htor_cd t.2.1).continuousOn.mono (V.hVinj_dom t)).mono (hKfar_euc_sub.trans inter_subset_left))
  have hKfar_ret : Disjoint K_seam_far (S1.B.swarmRetainedBase S1.ρ t.1) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hR; exact (hKfar_euc_sub hz).2 hR
  -- Sibling tori `K_sib` are closed and disjoint from `F_base '' ({a} × ClosedD2)`:
  have hKsib_cl : IsClosed K_sib := isClosed_iUnion_of_finite fun i =>
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t t.1).htor_cd i.1).continuousOn.mono ((S1.t t.1).htor_dom i.1))).isClosed
  -- Shrink `d_box` via `cdx25B2_native_seam_clear_box` + `cdx25B2_prod_box_subset_open`:
  let Sph_plus_body := cdx25p1_sphereV2_mono Sph_plus subset_union_left
  obtain ⟨d_box0, hdbox0, hBox0_Unat, hBox0_Room, hBox0_Fixed⟩ :=
    cdx25B2_native_seam_clear_box B t.1 Sph_plus_body hFull probe hClear.1 t.2.1 z_s
      hU_nat hRet_sub hU_cd hRoom0 hRoom0_sub
  let K_box_extra : Set M := K_rest ∪ K_seam_far ∪ K_sib ∪ K_exit_max
  have hKbe_cl : IsClosed K_box_extra := ((hKrest_cl.union hKfar_cpt.isClosed).union hKsib_cl).union hKexit_cl
  have hSeamDisc_ret : ∀ v ∈ ClosedD2, F_base (euc2ProdToEuc4 (a, v)) ∈ S1.B.swarmRetainedBase S1.ρ t.1 := by
    intro v hv
    have hz1 := norm_eq_one_of_boundaryS1 z_s
    have hδp := (S1.C t.1).size_pos (S1.δ t.1) t.2.1
    have ha_dist : ‖a - (S1.C t.1).u t.2.1‖ = (S1.δ t.1).1 t.2.1 := by
      dsimp only [a]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδp.le, hz1, mul_one]
    have ha1 : ‖a‖ ≤ 1 := by
      calc ‖a‖ ≤ ‖(S1.C t.1).u t.2.1‖ + ‖(S1.δ t.1).1 t.2.1 • z_s.1‖ := norm_add_le _ _
        _ = ‖(S1.C t.1).u t.2.1‖ + (S1.δ t.1).1 t.2.1 := by
          rw [norm_smul, Real.norm_of_nonneg hδp.le, hz1, mul_one]
        _ ≤ 1 := by linarith [(S1.C t.1).size_half (S1.δ t.1) t.2.1]
    have haRet (l : Fin (S1.C t.1).g) : (S1.δ t.1).1 l ≤ ‖a - (S1.C t.1).u l‖ := by
      by_cases hl : l = t.2.1
      · subst hl; exact ha_dist.ge
      · have hh := norm_add_le ((S1.C t.1).u t.2.1 - a) (a - (S1.C t.1).u l)
        rw [sub_add_sub_cancel, show ‖(S1.C t.1).u t.2.1 - a‖ = (S1.δ t.1).1 t.2.1 by rw [norm_sub_rev, ha_dist]] at hh
        linarith [(S1.C t.1).size_gap (S1.δ t.1) (Ne.symm hl)]
    let p_h : StandardHandle := (⟨a, mem_closedBall_zero_iff.mpr ha1⟩, ⟨v, hv⟩)
    exact ⟨handleToEuc4 p_h, ⟨p_h, haRet, rfl⟩, rfl⟩
  have hSeamDisc_tor : ∀ v ∈ ClosedD2,
      F_base (euc2ProdToEuc4 (a, v)) ∈ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := by
    intro v hv
    have hmem : euc2ProdToEuc4 (p_0, v) ∈ W_tr := hDisc_Wtr ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩
    rw [← hT_seam v hv, (hT_compat _ hmem).2]
    refine ⟨s31cMerTubeChart4D false (euc2ProdToEuc4 (p_0, v)), ?_, rfl⟩
    rw [s31cMerTubeChart4D_apply]
    refine ⟨s31cMerTubeSeamPt false, ⟨v, hv⟩, ?_, ?_⟩
    · simp [s31cMerTubeSeamPt, s31cMerTubeTorusPt, rotAngle2D_zero, s31cMerTubeSeamAlpha_dist_sq]
    · simp [s31cMerTubeSeamPt, s31cMerTubeTorusPt, p_0, rotAngle2D_zero]
  have hV_be : IsOpen (U_nat ∩ F_base ⁻¹' K_box_extraᶜ) :=
    hU_cd.continuousOn.isOpen_inter_preimage hU_nat hKbe_cl.isOpen_compl
  have hDisc_be : euc2ProdToEuc4 '' ({a} ×ˢ ClosedD2) ⊆ U_nat ∩ F_base ⁻¹' K_box_extraᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hu' : u = a := hu; subst hu'
    have hmem : euc2ProdToEuc4 (p_0, v) ∈ W_tr := hDisc_Wtr ⟨(p_0, v), ⟨rfl, hv⟩, rfl⟩
    refine ⟨by rw [← hT_seam v hv]; exact (hT_compat _ hmem).1, ?_⟩
    rintro (((h1 | h2) | h3) | h4)
    · exact Set.disjoint_left.mp (hKrest_ret t.1) h1 (hSeamDisc_ret v hv)
    · exact Set.disjoint_left.mp hKfar_ret h2 (hSeamDisc_ret v hv)
    · obtain ⟨⟨i, hi⟩, hI⟩ := mem_iUnion.mp h3
      exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hi.symm) (hSeamDisc_tor v hv) hI
    · exact Set.disjoint_left.mp hKexit_ret h4 (hSeamDisc_ret v hv)
  obtain ⟨d_box1, hdbox1, hBox1⟩ := cdx25B2_prod_box_subset_open a hV_be hDisc_be
  let d_box : ℝ := min d_box0 (min d_box1 (min r_half ε_sec))
  have hdbox : 0 < d_box := lt_min hdbox0 (lt_min hdbox1 (lt_min hrh0 hεsec0))
  have hdbox_le0 : d_box ≤ d_box0 := min_le_left _ _
  have hdbox_le1 : d_box ≤ d_box1 := (min_le_right _ _).trans (min_le_left _ _)
  have hdbox_rh : d_box ≤ r_half := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdbox_ε : d_box ≤ ε_sec := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hBox_sub0 : childBAnnProdBox a d_box (1 + d_box) ⊆ childBAnnProdBox a d_box0 (1 + d_box0) :=
    Set.image_mono (Set.prod_mono (Metric.closedBall_subset_closedBall hdbox_le0)
      (Metric.closedBall_subset_closedBall (by linarith)))
  have hBox_sub1 : childBAnnProdBox a d_box (1 + d_box) ⊆ childBAnnProdBox a d_box1 (1 + d_box1) :=
    Set.image_mono (Set.prod_mono (Metric.closedBall_subset_closedBall hdbox_le1)
      (Metric.closedBall_subset_closedBall (by linarith)))
  -- Budgeted base annulus on `Z_body_plus` (clears `K_rest`!):
  let bd : ℝ → ℝ := fun _ => min (d_box / 2) (ε_0 / 2)
  have hbd : ∀ v > 0, 0 < bd v := fun _ _ => lt_min (half_pos hdbox) (half_pos hε0)
  have hRet_Room0 : S1.B.swarmRetainedBase S1.ρ t.1 ⊆ Room_0 :=
    (show S1.B.swarmRetainedBase S1.ρ t.1 ⊆ (S1.T t.1).stage.toThickened.thickening from
      by rw [S1.stage1_thickening_eq]; exact subset_union_left).trans hRoom0_sub
  have hSeg : Cdx25BCarrierBudgetedBaseSegment Z_body_plus t.1 Sph_plus t.2.1 z_s (d_box / 2) Room_0 bd :=
    cdx25B_carrier_base_annulus_radius_budget Z_body_plus t.1 Sph_plus hZbp_cl (hZbp_ret t.1).symm
      hFull own hOwn (fun m hm => hNS m t.1 hm) t.2.1 z_s (half_pos hdbox) bd hbd
      (cdx25B_carrierLocalAndCollar_closed S1 t.1)
      (cdx25B_straight_carrier_patch_clear Sph_plus.toS31CSub25PuncturedDualSphere)
      hRoom0 hRet_Room0 hRoom0_small
  obtain ⟨Sph'_plus, _hCore, _hCoreMap, hε_eq, hRange_sub, A_turn, hAturn, hRbound, hHsnd, hHfix, hNative⟩ :=
    cdx25B_carrier_turn_ready_budgeted_native Z_body_plus t.1 Sph_plus t.2.1 z_s (d_box / 2) Room_0 bd hSeg
  have hU_small : cdx25B_nativeRetProduct (S1 := S1) t.1 (1 + Sph'_plus.ε_punc) ⊆ U_nat := by
    rw [hε_eq]
    exact (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph_plus.hε_pos])))).trans hU_sub
  have hsrc0 : 0 < A_turn.t := hAturn.2.1
  have hsrc_box : A_turn.t < d_box / 2 := hAturn.2.2.1
  obtain ⟨a_exit, δ_out0, R_out, C_p, E_p, hδout0, hRout1, hRout_lt, hPos,
    hC_above, hE_above, hE_closed, hCin, hSeam, hEout, hSep, hCW, hEW, hMeet,
    hCSph, hESph, hObs, hExt⟩ :=
    cdx25B_carrier_radial_exit_pieces_of_model cdx25B_exit_turn_model4D A_turn hAturn hHsnd hHfix hNative
      (mul_pos (by norm_num : (0 : ℝ) < 1 / 8) hsrc0)
  obtain ⟨A_base, hAin, hAout, hAopen, hAclosed, hARoom, hACar, hAExact, hASph, hAKrest⟩ :=
    cdx25p1_join_radial_exit_pieces_extra B x hKrest_cl Sph'_plus hRoom0 hRoom0_small hMeet
      C_p E_p hCin hSeam hSep hCW hEW hCSph hESph hObs hU_nat hU_cd hU_bij
      (hC_above.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl)))
      (hE_above.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl)))
      (hE_closed.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl))) hExt
  let b_src : Euc 2 := a + A_turn.t • z_s.1
  have hb_src : b_src = (S1.C t.1).u t.2.1 + ((S1.δ t.1).1 t.2.1 + A_turn.t) • z_s.1 := by
    dsimp only [b_src, a]; rw [add_smul]; abel
  have hPos' : dist a_exit b_src < (A_turn.t / 4) / 2 := by rw [hb_src]; linarith
  obtain ⟨δ_out, A', hδout, _, _, hA'cl, hA'op, hA'in, hA'out, hFace⟩ :=
    cdx25B_full_base_exit_face_in_ball A_base F_base a_exit b_src (T := A_turn.t / 4) hδout0 (by positivity) hPos'
      (fun q => (hAout q).trans (hEout q))
  have hRout_box : R_out < 1 + d_box / 2 := by
    have he0_turn : 0 < A_turn.e_band := hAturn.2.2.2.2.1
    have h1 : bd A_turn.t ≤ d_box / 2 := min_le_left _ _
    linarith
  have hRout_ε : R_out < 1 + ε_0 / 2 := by
    have he0_turn : 0 < A_turn.e_band := hAturn.2.2.2.2.1
    have h1 : bd A_turn.t ≤ ε_0 / 2 := min_le_right _ _
    linarith
  let Sph_body := cdx25p1_sphereV2_mono Sph'_plus subset_union_left
  have hFixedSub : cdx25B2_seamFixedObs B t.1 Sph_body ⊆ cdx25B2_seamFixedObs B t.1 Sph_plus_body :=
    union_subset_union Subset.rfl hRange_sub
  have hBox_disj : Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box))
      (cdx25B2_seamFixedObs B t.1 Sph_body ∪ K_rest ∪ K_seam_far ∪ K_sib ∪ K_exit_max) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    rcases hmem with ((((hF | h1) | h2) | h3) | h4)
    · exact Set.disjoint_left.mp hBox0_Fixed ⟨z, hBox_sub0 hz, rfl⟩ (hFixedSub hF)
    · exact (hBox1 (hBox_sub1 hz)).2 (Or.inl (Or.inl (Or.inl h1)))
    · exact (hBox1 (hBox_sub1 hz)).2 (Or.inl (Or.inl (Or.inr h2)))
    · exact (hBox1 (hBox_sub1 hz)).2 (Or.inl (Or.inr h3))
    · exact (hBox1 (hBox_sub1 hz)).2 (Or.inr h4)
  refine ⟨Sph_body, A', U_nat, Room_0, W_tr, T, δ_0, ε_0, c_A, M_T, M_st, κ_sec,
    r_half, ε_sec, d_box, α_cut, e_far, a_exit, δ_out, R_out, A_turn.t,
    hU_nat, hRet_sub, hU_cd, hU_bij, hU_inj, hRoom0, hRoom0_sub, hRoom0_small, hMeet,
    hWtr_open, hDisc_Wtr, hT_cd, hT_inj, hT_compat, hT_seam,
    hδ0, hε0, hε0_le, hcA, hMT1, hMst1, hκ0, hMst_bd, hBox_Wtr, hBox_est, hDeriv_est, hJac,
    hrh0, hεsec0, hεsec_le, hSector, hαcut_lo, hαcut_hi, hαcut_ret, hefar0,
    hKfar_euc_sub.trans inter_subset_left, hKfar_ret,
    hdbox, hdbox_rh, hdbox_ε, hBox_sub0.trans hBox0_Unat,
    (Set.image_mono hBox_sub0).trans hBox0_Room, hBox_disj,
    hsrc0, hsrc_box, hδout, hRout1, hRout_box, hRout_ε, hFace,
    fun q => (hA'in q).trans (hAin q), hA'out, hA'op.trans hAopen, hA'cl.trans hAclosed,
    hA'cl.trans hARoom, hACar.mono_left hA'cl, hAExact.mono_left hA'cl, hASph.mono_left hA'cl,
    hAKrest.mono_left hA'cl, Sph'_plus.hFraming_disj_body.mono_right subset_union_right⟩

end Section2BaseExitAndObstacleHelpers

section Section3PointwiseCoreEntry

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- Coordinate extraction from `s31cMerTubeChart4D false ((α, ψ), r • u)` for `0 < r < 2` and `‖u‖ = 1`. -/
lemma cdx25p1_merTube_inv_coords {α ψ r_v : ℝ} {u : Euc 2}
    (hu : ‖u‖ = 1) (hr0 : 0 < r_v) (hr2 : r_v < 2) :
    let z := s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], r_v • u))
    torusThickInvTheta z = rotAngle2D α torusAntiE0 ∧
    torusThickInvPhi z = rotAngle2D ψ torusBaseE0 ∧
    torusThickInvV z = r_v • u ∧
    ‖torusThickInvV z‖ = r_v := by
  intro z
  have hvn : ‖r_v • u‖ = r_v := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
  have hvlt (i : Fin 2) : |(r_v • u) i| < 2 := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (r_v • u) i).trans_lt (hvn.symm ▸ hr2)
  have hInv := torusThickInv_leftInverse_open
    (θ := rotAngle2D α torusAntiE0) (φ := rotAngle2D ψ torusBaseE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0]) (hvlt 0) (hvlt 1)
  have hz_eq : z = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) (r_v • u) := by
    dsimp only [z]; rw [s31cMerTubeChart4D_apply]; rfl
  rw [hz_eq]
  exact ⟨hInv.1, hInv.2.1, hInv.2.2.1, by rw [hInv.2.2.1, hvn]⟩

/-- Equality of two `s31cMerTubeChart4D false` points with `α ∈ [0, π]` and `0 < r < 2` forces `α₁ = α₂` and `r₁ = r₂`. -/
lemma cdx25p1_merTube_eq_alpha_r {α₁ ψ₁ r₁ α₂ ψ₂ r₂ : ℝ} {u₁ u₂ : Euc 2}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hr₁0 : 0 < r₁) (hr₁2 : r₁ < 2) (hr₂0 : 0 < r₂) (hr₂2 : r₂ < 2)
    (hα₁ : α₁ ∈ Set.Icc 0 Real.pi) (hα₂ : α₂ ∈ Set.Icc 0 Real.pi)
    (hEq : s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], r₁ • u₁)) =
           s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₂, ψ₂], r₂ • u₂))) :
    α₁ = α₂ ∧ r₁ = r₂ := by
  have h1 := cdx25p1_merTube_inv_coords (α := α₁) (ψ := ψ₁) hu₁ hr₁0 hr₁2
  have h2 := cdx25p1_merTube_inv_coords (α := α₂) (ψ := ψ₂) hu₂ hr₂0 hr₂2
  have hr_eq : r₁ = r₂ := by
    have hv := congrArg (fun z => ‖torusThickInvV z‖) hEq
    rw [h1.2.2.2, h2.2.2.2] at hv; exact hv
  have hth_eq : rotAngle2D α₁ torusAntiE0 = rotAngle2D α₂ torusAntiE0 := by
    have ht := congrArg torusThickInvTheta hEq
    rw [h1.1, h2.1] at ht; exact ht
  have hcos_eq : Real.cos α₁ = Real.cos α₂ := by
    have hc := congrArg (fun v : Euc 2 => -v 0) hth_eq
    simpa [rotAngle2D_torusAntiE0] using hc
  exact ⟨Real.strictAntiOn_cos.injOn hα₁ hα₂ hcos_eq, hr_eq⟩

/-- Compact exterior normal margin around the unit low-angle meridian foot `[5/2, α_0] × [-1/8, 1/8]`
clearing `bodyEnv`, `A'`, `Sph_body`, `v0Stage4Obs_noCapBdy`, foreign Stage-1/collars, sibling tori,
`s2bLocalFillGropeUnion`, and `MA1 ∪ exactDualCore` inside `V.V_inj t`. -/
lemma cdx25p1_exists_lowFoot_margin
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1)
    (Sph_body : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ w, (B.branch w).bodyEnv) t.1)
    (A' : Cdx25B2RegularAnnulus M)
    (hA'Car : Disjoint (A'.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x)) :
    ∃ e_tor : ℝ, 0 < e_tor ∧
      cdx25p1_meridianBox4D (5 / 2) s31cMerTubeSeamAlpha (1 / 8) 1 (1 + 2 * e_tor) ⊆ V.V_inj t ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 ''
          cdx25p1_meridianBox4D (5 / 2) s31cMerTubeSeamAlpha (1 / 8) 1 (1 + 2 * e_tor))
        ((⋃ w, (B.branch w).bodyEnv) ∪ (A'.F '' cdx25B_annulus) ∪
          Set.range Sph_body.D_sph.disc.framing ∪ v0Stage4Obs_noCapBdy Qv ∪
          (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) ∪
          (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
          (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) ∪
          s2bLocalFillGropeUnion S1 ∪
          (⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) := by
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let Z_low : Set M :=
    (⋃ w, (B.branch w).bodyEnv) ∪ (A'.F '' cdx25B_annulus) ∪
      Set.range Sph_body.D_sph.disc.framing ∪ v0Stage4Obs_noCapBdy Qv ∪
      (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, (S1.T l.1).stage.toThickened.thickening) ∪
      (⋃ l : {l : Qv.Q.S.κ // l ≠ t.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
      (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) ∪
      s2bLocalFillGropeUnion S1 ∪
      (⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  have hZlow_cl : IsClosed Z_low := by
    have h4 := ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l : {l : Qv.Q.S.κ // l ≠ t.1} => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
    have h5 := (Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
      fun l : {l : Qv.Q.S.κ // l ≠ t.1} => (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed
    have h6 : IsClosed (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1},
        (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun i =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t t.1).htor_cd i.1).continuousOn.mono ((S1.t t.1).htor_dom i.1))).isClosed
    exact (((((((B.hBody_union_cl.union (cdx25B_regular_annulus_compact A').isClosed).union
      (isCompact_range Sph_body.D_sph.disc.framing.continuous).isClosed).union
      (v0Stage4Obs_noCapBdy_isClosed Qv hLift)).union h4).union h5).union h6).union
      (s2bLocalFillGropeUnion_isClosed S1)).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)
  let F_low : Set Euc4 := cdx25p1_meridianBox4D (5 / 2) s31cMerTubeSeamAlpha (1 / 8) 1 1
  have hFlow_foot : F_low ⊆ cdxUltra25_lowDescentFoot (1 / 5) :=
    cdx25p1_meridianBox_foot_sub_lowDescentFoot (by norm_num) le_rfl le_rfl
  have hFlow_mod : F_low ⊆ modelPuncturedTorus4D := hFlow_foot.trans inter_subset_left
  have hFlow_open : IsOpen (V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1) ⁻¹' Z_lowᶜ) :=
    (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (V.hVinj_dom t)).isOpen_inter_preimage
      (V.hVinj_open t) hZlow_cl.isOpen_compl
  have hFlow_sub : F_low ⊆ V.V_inj t ∩ ((S1.t t.1).torusMap t.2.1) ⁻¹' Z_lowᶜ := by
    intro z hz
    have hzm : z ∈ modelPuncturedTorus4D := hFlow_mod hz
    have hT : (S1.t t.1).torusMap t.2.1 z ∈ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D := ⟨z, hzm, rfl⟩
    have hStage : (S1.t t.1).torusMap t.2.1 z ∈ (S1.T t.1).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, hT⟩)
    refine ⟨V.hMod_Vinj t hzm, ?_⟩
    rintro ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9)
    · exact Set.disjoint_left.mp (cdx25B2_far_torus_foot_clear_body B t.1 t.2.1 cdx25p1_sin_one_fifth_gt)
        ⟨z, hFlow_foot hz, rfl⟩ h1
    · exact Set.disjoint_left.mp hA'Car h2
        (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨t.1, hStage⟩)))))
    · exact Set.disjoint_left.mp (Sph_body.hFraming_disj_stage1 t.1) h3 hStage
    · rcases h4 with (hW | hCol) | hNS
      · exact Set.disjoint_left.mp ((S1.t t.1).htor_K t.2.1) hT hW
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
        by_cases hlk : l = t.1
        · subst hlk; exact Set.disjoint_left.mp (S1.torus_own_collar l t.2.1) hT hl
        · exact Set.disjoint_left.mp (S1.torus_foreign_collar t.1 l (Ne.symm hlk) t.2.1) hT
            (Set.image_subset_range _ _ hl)
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hNS
        exact Set.disjoint_left.mp (hClear.1.2.1 l t.1 t.2.1) hT hl
    · obtain ⟨⟨l, hl⟩, hL⟩ := mem_iUnion.mp h5
      exact Set.disjoint_left.mp (S1.stage1_pw hl.symm) hStage hL
    · obtain ⟨⟨l, hl⟩, hL⟩ := mem_iUnion.mp h6
      exact Set.disjoint_left.mp (S1.torus_foreign_collar t.1 l hl.symm t.2.1) hT hL
    · obtain ⟨⟨i, hi⟩, hI⟩ := mem_iUnion.mp h7
      exact Set.disjoint_left.mp ((S1.t t.1).htor_pw hi.symm) hT hI
    · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 t.2.2) hT h8
    · obtain ⟨m, hm⟩ := mem_iUnion.mp h9
      exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m t.1 t.2.1) hT hm
  obtain ⟨r_tor, hrtor0, hrtor_sub⟩ :=
    (cdx25p1_meridianBox4D_isCompact _ _ _ _ _).exists_thickening_subset_open hFlow_open hFlow_sub
  let e_tor : ℝ := r_tor / 2
  have hetor0 : 0 < e_tor := half_pos hrtor0
  have hSub := cdx25p1_meridianBox_thickening_sub hrtor_sub hetor0 (by dsimp only [e_tor]; linarith)
  refine ⟨e_tor, hetor0, hSub.trans inter_subset_left, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hZ
  exact (hSub hz).2 hZ

/-- Constructs the thinned wide exit annulus `(d, σ, E)` clearing `Sph_body` and `A'`,
landing inside `J.D.V.V_inj t` before `torusMap`, and matching the Turn-4 / Ascent parameters. -/
lemma cdx25p1_wide_exit_thinned_in_Vinj
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    (J : Cdx25p1JointMeridianReservedBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g)
    (Sph_body : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ w, (J.D.B.branch w).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((J.D.B.branch x).puncEquiv j)).1).1)
    (A' : Cdx25B2RegularAnnulus M)
    (hA'Car : Disjoint (A'.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs J.D.B x))
    {δ_4_max : ℝ} (hδ4max0 : 0 < δ_4_max) :
    let p : S2BPuncIdx Sel := ⟨x, (J.D.B.branch x).puncEquiv j⟩
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let μ := J.D.W.old.ε_min_tor t
    let τ_m := sub25ChildAGlue_tauMin Sel y
    let sgn := (J.D.GN.glued p).sgnV1
    let F_wide := cdxUltra25_widePlanTEnd J.D.W.old p sgn
    let K_exit_max := (F_wide ∘ cdxUltra25_meridianExitAnnulusModel (1 / 16)) '' cdx25B_annulus
    ∃ (d σ : ℝ) (E : Cdx25B2RegularAnnulus M),
      0 < d ∧ d ≤ 1 / 16 ∧ 0 < σ ∧ σ ≤ 1 ∧
      (9 / 128 : ℝ) * σ ^ 2 * (1 + d) < d ∧
      (1 + d) * J.D.W.old.ε_t1 p * ((1 / 8 : ℝ) * σ) ≤ min δ_4_max (min (τ_m / 64) (μ / 64)) ∧
      (1 / 8 : ℝ) * σ ≤ min (1 / 32) (τ_m / 64) ∧
      E.F '' cdx25B_annulus ⊆ K_exit_max ∧
      (∀ w ∈ E.F '' cdx25B_annulus, ∃ z' ∈ cdx25B_annulus,
        cdxUltra25_widePinchedA (J.D.W.old.τ_star p) (J.D.W.old.φ_star p) (J.D.W.old.s_star p)
          (J.D.W.old.ε_s p) (J.D.W.old.ε_t0 p) (J.D.W.old.ε_t1 p) sgn
          (cdxUltra25_meridianExitAnnulusModel d z') ∈ J.D.V.V_inj t ∧
        w = (S1.t t.1).torusMap t.2.1
          (cdxUltra25_widePinchedA (J.D.W.old.τ_star p) (J.D.W.old.φ_star p) (J.D.W.old.s_star p)
            (J.D.W.old.ε_s p) (J.D.W.old.ε_t0 p) (J.D.W.old.ε_t1 p) sgn
            (cdxUltra25_meridianExitAnnulusModel d z'))) ∧
      (∀ q : attachingRegion,
        E.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = ((J.D.B.branch x).bB j).map q) ∧
      (∀ q : attachingRegion,
        E.F (handleToEuc4 q.1) =
          F_wide (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 0) torusAntiE0)
            q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 1) torusAntiE0))) ∧
      Disjoint (E.F '' cdx25B_annulus) (A'.F '' cdx25B_annulus) ∧
      Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs J.D.B x) ∧
      Disjoint (E.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (E.F '' cdx25B_annulus) (Set.range Sph_body.D_sph.disc.framing) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus) := by
  intro p y t μ τ_m sgn F_wide K_exit_max
  obtain ⟨d_0, hd0, hd0_le, hOpen0, hExact0, hSph0, hSmall0⟩ :=
    cdx25B_wide_exit_clear_sphere J.D.B x j Sph_body
  have hSeam (q : attachingRegion) : F_wide (torusBasisBMap q) = ((J.D.B.branch x).bB j).map q := by
    rw [(J.D.B.branch x).hbB_eq j q]
    exact ((J.D.GN.glued p).hbasisB_eq (J.D.B.branch x).hρx0
      (((J.D.B.branch x).hρx_le j).trans (J.D.GN.hρcap_le_max p)) q).symm
  have hSeam_in_car : Set.range (F_wide ∘ torusBasisBMap) ⊆ cdxUltra25_directChildCarrierObs J.D.B x := by
    rintro _ ⟨q, rfl⟩
    change F_wide (torusBasisBMap q) ∈ _
    rw [hSeam]
    exact cdx25B_wide_seam_in_body J.D.B x j ⟨q, rfl⟩
  obtain ⟨d_1, hd1, _, hAvoidA'⟩ := cdxUltra25_wide_framed_exit_shrink_closed F_wide
    (J.D.W.regular p sgn).1.continuousOn (A'.F '' cdx25B_annulus)
    (cdx25B_regular_annulus_compact A').isClosed (hA'Car.symm.mono_left hSeam_in_car)
  let PhiW : Euc4 → Euc4 := cdxUltra25_widePinchedA (J.D.W.old.τ_star p) (J.D.W.old.φ_star p)
    (J.D.W.old.s_star p) (J.D.W.old.ε_s p) (J.D.W.old.ε_t0 p) (J.D.W.old.ε_t1 p) sgn
  have hBdy_Vinj : Disjoint (Set.range (PhiW ∘ torusBasisBMap)) (J.D.V.V_inj t)ᶜ := by
    rw [Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ hnot
    exact hnot (J.hWideV p sgn ⟨torusBasisBMap q,
      modelPuncturedTorus4D_subset_swarmFullThickTorus4D (s2bCollarOutPt_mem_model true q), rfl⟩)
  obtain ⟨d_2, hd2, _, hAvoidV⟩ := cdxUltra25_wide_framed_exit_shrink_closed PhiW
    (cdxUltra25_widePinchedA_smooth (J.D.W.old.hp_params p) sgn).continuousOn
    (J.D.V.V_inj t)ᶜ (J.D.V.hVinj_open t).isClosed_compl hBdy_Vinj
  let d : ℝ := min d_0 (min d_1 d_2)
  have hd : 0 < d := lt_min hd0 (lt_min hd1 hd2)
  have hd_le0 : d ≤ d_0 := min_le_left _ _
  have hd_le1 : d ≤ d_1 := (min_le_right _ _).trans (min_le_left _ _)
  have hd_le2 : d ≤ d_2 := (min_le_right _ _).trans (min_le_right _ _)
  have hd_le : d ≤ 1 / 16 := hd_le0.trans hd0_le
  obtain ⟨hMono0, hMonoOpen0⟩ := cdx25B_exit_image_mono hd0 hd0_le hd hd_le0
  obtain ⟨hMonoMax, _⟩ := cdx25B_exit_image_mono (by norm_num) le_rfl hd hd_le
  have hSub0 : (F_wide ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus ⊆
      (F_wide ∘ cdxUltra25_meridianExitAnnulusModel d_0) '' cdx25B_annulus := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, hEq⟩ := hMono0 ⟨z, hz, rfl⟩; exact ⟨w, hw, congrArg F_wide hEq⟩
  have hSubOpen0 : (F_wide ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_openAnnulus ⊆
      (F_wide ∘ cdxUltra25_meridianExitAnnulusModel d_0) '' cdx25B_openAnnulus := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, hEq⟩ := hMonoOpen0 ⟨z, hz, rfl⟩; exact ⟨w, hw, congrArg F_wide hEq⟩
  have hSubMax : (F_wide ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus ⊆ K_exit_max := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨w, hw, hEq⟩ := hMonoMax ⟨z, hz, rfl⟩; exact ⟨w, hw, congrArg F_wide hEq⟩
  have hDisjA' : Disjoint ((F_wide ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus)
      (A'.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hA
    obtain ⟨u, _, hu⟩ := cdx25B_exit_annulus_param hd hd_le z hz
    obtain ⟨v, _, hv⟩ := cdxUltra25_direct_exit_rescale hd1 hd hd_le1 u
    apply hAvoidA' v
    change F_wide (cdxUltra25_meridianExitAnnulusModel d z) ∈ _ at hA
    rwa [← hv, ← hu]
  have hInVinj : ∀ z ∈ cdx25B_annulus, PhiW (cdxUltra25_meridianExitAnnulusModel d z) ∈ J.D.V.V_inj t := by
    intro z hz
    by_contra hnot
    obtain ⟨u, _, hu⟩ := cdx25B_exit_annulus_param hd hd_le z hz
    obtain ⟨v, _, hv⟩ := cdxUltra25_direct_exit_rescale hd2 hd hd_le2 u
    apply hAvoidV v
    change PhiW (cdxUltra25_wideExitRawFramed d_2 v) ∉ J.D.V.V_inj t
    rwa [← hv, ← hu]
  -- Pick `σ ∈ (0, 1]` satisfying all cosine/band/Turn4 constraints:
  have hμ0 : 0 < μ := J.D.W.old.hεmin_pos t
  have hτm0 : 0 < τ_m := (sub25ChildAGlue_tauMin_bounds Sel y).1
  have hεt1_pos : 0 < J.D.W.old.ε_t1 p := (J.D.W.old.hp_params p).hεt1_pos
  let B_4 : ℝ := min δ_4_max (min (τ_m / 64) (μ / 64))
  have hB40 : 0 < B_4 := lt_min hδ4max0 (lt_min (by positivity) (by positivity))
  let σ : ℝ := min 1 (min (d / 2) (min (8 * B_4 / ((1 + d) * J.D.W.old.ε_t1 p)) (8 * min (1 / 32) (τ_m / 64))))
  have hσ0 : 0 < σ := lt_min zero_lt_one (lt_min (half_pos hd)
    (lt_min (div_pos (by positivity) (by positivity)) (mul_pos (by norm_num) (lt_min (by norm_num) (by positivity)))))
  have hσ1 : σ ≤ 1 := min_le_left _ _
  have hσ_d : σ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hσ_B4 : σ ≤ 8 * B_4 / ((1 + d) * J.D.W.old.ε_t1 p) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_ψ : σ ≤ 8 * min (1 / 32) (τ_m / 64) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hσ_cos : (9 / 128 : ℝ) * σ ^ 2 * (1 + d) < d := by
    have hsq : σ ^ 2 ≤ d ^ 2 / 4 := by nlinarith [hσ0, hσ_d]
    have h1d : 1 + d ≤ 17 / 16 := by linarith
    nlinarith [hd, hd_le, hsq, h1d]
  have hσ_δ4 : (1 + d) * J.D.W.old.ε_t1 p * ((1 / 8 : ℝ) * σ) ≤ B_4 := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < (1 + d) * J.D.W.old.ε_t1 p by positivity)).mp hσ_B4
    linarith
  obtain ⟨hU, hSub, hcd, hbij, hinj, hOut, hIn, _, _, _, _⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus J.D.GN J.D.B x j hd hd_le
  let E_raw : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := F_wide ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hU, hSub := hSub, hcd := hcd, hbij := hbij, hinj := hinj.mono hSub }
  obtain ⟨E, hEfull, hEopen, hEouter, hEinner⟩ := cdxUltra25_relative_regularMeridianThin E_raw hσ0 hσ1
  have hEin_eq (q : attachingRegion) :
      E.F (handleToEuc4 q.1) =
        F_wide (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 0) torusAntiE0)
          q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • q.1.2.1) 1) torusAntiE0)) := by
    let q' : attachingRegion := ⟨(q.1.1, ⟨σ • q.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hσ0.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) hσ1).trans (mem_closedBall_zero_iff.mp q.1.2.2))⟩), q.2⟩
    rw [hEinner]
    change (F_wide ∘ cdxUltra25_meridianExitAnnulusModel d) (handleToEuc4 q'.1) = _
    rw [hIn q']
    simp [cdxUltra25_wideExitRawFramed, q']; rfl
  refine ⟨d, σ, E, hd, hd_le, hσ0, hσ1, hσ_cos, hσ_δ4, by linarith,
    hEfull.trans hSubMax, ?_, fun q => (hEouter q).trans (hOut q), hEin_eq,
    hDisjA'.mono_left hEfull, hOpen0.mono_left (hEopen.trans hSubOpen0),
    hExact0.mono_left (hEfull.trans hSub0), hSph0.mono_left (hEfull.trans hSub0),
    hSmall0.mono (hEfull.trans hSub0)⟩
  intro w hw
  obtain ⟨z', hz', rfl⟩ := hEfull hw
  exact ⟨z', hz', hInVinj z' hz', rfl⟩

/-- **Pointwise Core-Entry Cap on the Jointly-Reserved Wide Body (`cdx25p1_pointwise_wideCoreEntry_of_jointBody`)**:
On the SINGLE jointly-reserved selected wide Case-A body `J.D` from `Cdx25P1_57`, constructs the
8-piece smooth regular annulus chain `(A_flip, C_2A, C_2BC, Turn1, GlideMid, Turn4, Ascent, E)`
for every `(x, j)` and feeds `Cdx25B_91.cdx25B_wide_coreEntry_of_regular_exit` to produce
`CdxUltra25WideCoreEntryCap J.D.B x ((J.D.B.branch x).bB j)`. -/
theorem cdx25p1_pointwise_wideCoreEntry_of_jointBody
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    (J : Cdx25p1JointMeridianReservedBodyData Qv hLift S1 sep G Sel hCaseA)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (J.D.B.branch x).g) :
    CdxUltra25WideCoreEntryCap J.D.B x ((J.D.B.branch x).bB j) := by
  let p : S2BPuncIdx Sel := ⟨x, (J.D.B.branch x).puncEquiv j⟩
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let μ : ℝ := J.D.W.old.ε_min_tor t
  let τ_m : ℝ := sub25ChildAGlue_tauMin Sel y
  let τ_star : ℝ := J.D.W.old.τ_star p
  let φ_star : ℝ := J.D.W.old.φ_star p
  let s_star : ℝ := J.D.W.old.s_star p
  let ε_s : ℝ := J.D.W.old.ε_s p
  let ε_t0 : ℝ := J.D.W.old.ε_t0 p
  let ε_t1 : ℝ := J.D.W.old.ε_t1 p
  let sgn : Bool := (J.D.GN.glued p).sgnV1
  let s_α : ℝ := if sgn then 1 else -1
  have hs_α : s_α = 1 ∨ s_α = -1 := by cases sgn <;> simp [s_α]
  have hp : S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1 := J.D.W.old.hp_params p
  have hμ0 : 0 < μ := J.D.W.old.hεmin_pos t
  have hμ_le : μ ≤ ε_s - ε_t0 := J.D.W.old.hεmin_le p
  have hτm_bd : 0 < τ_m ∧ τ_m ≤ 1 / 64 := sub25ChildAGlue_tauMin_bounds Sel y
  have hτm0 : 0 < τ_m := hτm_bd.1
  have hεt1_pos : 0 < ε_t1 := hp.hεt1_pos
  have hτ_pos : 0 < τ_star := J.hSlab.hτ_pos p
  have hτ_tight : |τ_star| ≤ 1 / 32 := J.hSlab.hτ_tight p
  have hφ_tight : |φ_star| ≤ 1 / 64 := J.hSlab.hφ_tight p
  have hτ_lower : (3 / 4 : ℝ) * τ_m < τ_star := J.hSlab.hτ_lower p
  have hbds := cdx25p1_seamAngle_bounds
  let F_base : Euc4 → M := (S1.B.base t.1).F (S1.ρ t.1)
  let F_tor : Euc4 → M := (S1.t t.1).torusMap t.2.1
  let F_wide : Euc4 → M := cdxUltra25_widePlanTEnd J.D.W.old p sgn
  let z_s : BoundaryS1 := ((S1.t t.1).seamParam t.2.1).symm (s31cMerTubeSeamPt false)
  let a : Euc 2 := (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • z_s.1
  let p_0 : Euc 2 := WithLp.toLp 2 ![s31cMerTubeSeamAlpha, 0]
  -- Step 1: Compact pre-reserved meridian corridors `K_rest` and max wide-exit `K_exit_max`:
  let K_rise : Set M := F_tor '' cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4)
  let K_shelf : Set M := F_tor '' cdx25p1_meridianBox4D (τ_m / 2) (1 / 4) (1 / 8) (1 + μ / 8) (1 + μ / 4)
  let K_des : Set M := cdxUltra25_selectedDescentReserve J.D.W p τ_m
  let K_rest : Set M := K_rise ∪ K_shelf ∪ K_des
  have hKrest_cl : IsClosed K_rest := ((J.hKrise_cpt p).isClosed.union (J.hKshelf_cpt p).isClosed).union (J.hKdes_cpt p).isClosed
  have hKrest_fixed : Disjoint K_rest (cdxUltra25_fixedShellObs sep t.1 t.2.1) :=
    ((J.hKrise_fixed p).union_left (J.hKshelf_fixed p)).union_left (J.hKdes_fixed p)
  have hKrest_rd := cdx25p1_disj_retBase_and_dualCore_of_fixedShellObs hKrest_fixed
  let K_exit_max : Set M := (F_wide ∘ cdxUltra25_meridianExitAnnulusModel (1 / 16)) '' cdx25B_annulus
  have hKexit_props := cdxUltra25_actual_wide_meridianExitAnnulus J.D.GN J.D.B x j (by norm_num) le_rfl
  have hKexit_cl : IsClosed K_exit_max :=
    (cdx25B_annulus_compact.image_of_continuousOn (hKexit_props.2.2.1.continuousOn.mono hKexit_props.2.1)).isClosed
  have hKexit_ret : Disjoint K_exit_max (S1.B.swarmRetainedBase S1.ρ t.1) :=
    hKexit_props.2.2.2.2.2.2.2.2.1.mono_right fun _ h =>
      Or.inl (Or.inr (mem_iUnion.mpr ⟨t.1, by rw [S1.stage1_thickening_eq]; exact Or.inl h⟩))
  -- Step 2: Sphere `Sph_body`, budgeted base annulus `A'`, native chart `U_nat`, room `Room_0`, seam sector & box:
  obtain ⟨Sph_body, A', U_nat, Room_0, W_tr, T, δ_0, ε_0, c_A, M_T, M_st, κ_sec,
    r_half, ε_sec, d_box, α_cut, e_far, a_exit, δ_out, R_out, src,
    hU_nat, hRet_sub, hU_cd, hU_bij, hU_inj, hRoom0, hRoom0_sub, hRoom0_small, hRoom0_meet,
    hWtr_open, hDisc_Wtr, hT_cd, hT_inj, hT_compat, hT_seam,
    hδ0, hε0, hε0_le, hcA, hMT1, hMst1, hκ0, hMst_bd, hBox_Wtr, hBox_est, hDeriv_est, hJac,
    hrh0, hεsec0, hεsec_le, hSector, hαcut_lo, hαcut_hi, hαcut_ret, hefar0, hKfar_Vinj, hKfar_ret,
    hdbox, hdbox_rh, hdbox_ε, hBox_Unat, hBox_Room, hBox_disj,
    hsrc0, hsrc_box, hδout, hRout1, hRout_box, hRout_ε, hFace_ball,
    hA'in, hA'out, hA'open, hA'closed, hA'Room, hA'Car, hA'Exact, hA'SphOpen, hA'Krest, hSphKrest⟩ :=
    cdx25p1_wide_budgeted_base_avoid_extra J.D.B hFull probe hClear.1 x j
      hKrest_cl hKrest_rd.2 hKrest_rd.1 hKexit_cl hKexit_ret
  -- Step 3: Turn 4 parameters `(α_2, δ_4_max)` and thinned wide exit `(d, σ, E)`:
  let r_shelf : ℝ := 1 + (3 / 16 : ℝ) * μ
  let r_lo : ℝ := 1 + μ / 4
  let L_pre4 : ℝ := τ_m / 64
  let L_4 : ℝ := min (μ / 128) (τ_m / 64)
  have hLpre4 : 0 < L_pre4 := by positivity
  have hL4 : 0 < L_4 := lt_min (by positivity) (by positivity)
  have hL4_r : L_4 < (r_lo - r_shelf) / 2 := by
    have h1 : L_4 ≤ μ / 128 := min_le_left _ _
    dsimp only [r_lo, r_shelf]; linarith
  have hτ4_hi : τ_star + L_4 + L_pre4 < 1 / 4 := by
    have h1 : L_4 ≤ τ_m / 64 := min_le_right _ _
    have h2 := (abs_le.mp hτ_tight).2
    dsimp only [L_pre4]; linarith [hτm_bd.2]
  obtain ⟨α_2, δ_4_max, hα2_lo, hα2_hi, hδ4max0, hTurn4_fam⟩ :=
    cdx25p1_torusTurn4_model hs_α hLpre4 hL4 hL4_r hτ_pos hτ4_hi
      (by dsimp only [r_shelf]; linarith) (by dsimp only [r_lo]; linarith [hp.hεs_le, hp.hεt0_pos])
      (by linarith [(abs_le.mp hφ_tight).1, (abs_le.mp hφ_tight).2])
  -- Step 4: Low-foot margin `e_tor`, seam-disc `V_inj` margin `r_vinj`, and linear seam budget `(ell, e_cap)`:
  obtain ⟨e_tor, hetor0, hFlow_Vinj, hFlow_disj⟩ :=
    cdx25p1_exists_lowFoot_margin J.D.B hFull probe hClear.1 x t Sph_body A' hA'Car
  have hSeamV_open : IsOpen ((s31cMerTubeChart4D false) ⁻¹' J.D.V.V_inj t) :=
    (J.D.V.hVinj_open t).preimage (s31cMerTubeChart4D_contDiff false).continuous
  have hSeamV_disc : euc2ProdToEuc4 '' ({p_0} ×ˢ ClosedD2) ⊆ (s31cMerTubeChart4D false) ⁻¹' J.D.V.V_inj t := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hu' : u = p_0 := hu; subst hu'
    apply J.D.V.hMod_Vinj t
    rw [s31cMerTubeChart4D_apply]
    refine ⟨s31cMerTubeSeamPt false, ⟨v, hv⟩, ?_, ?_⟩
    · simp [s31cMerTubeSeamPt, s31cMerTubeTorusPt, rotAngle2D_zero, s31cMerTubeSeamAlpha_dist_sq]
    · simp [s31cMerTubeSeamPt, s31cMerTubeTorusPt, p_0, rotAngle2D_zero]
  obtain ⟨r_vinj, hrvinj0, hSeamV_box⟩ := cdx25B2_prod_box_subset_open p_0 hSeamV_open hSeamV_disc
  obtain ⟨ell, e_cap, hell0, hell8, hecap0, hLinBud⟩ :=
    cdx25B_linear_seam_budget hRout1 hδ0 hcA hMT1 hMst1
  -- Choose `e > 0` BEFORE choosing `σ` so that `δ_4 ≤ e / 16` holds automatically!
  have hMT0 : 0 < M_T := by linarith
  let e : ℝ :=
    min e_cap (min (δ_0 / 2) (min e_far (min e_tor (min (μ / 64) (min (r_vinj / 4) (min (1 / 64)
      (min (ell / 32) (min (κ_sec * ell / (100 * M_T)) (min (d_box / (6 * M_T))
        (min (min (src / (32 * M_T)) (κ_sec * ell / (32 * M_T)))
          (min (κ_sec / (8 * M_T)) (min (1 / (64 * M_T)) (min (κ_sec / (512 * M_T ^ 2)) (d_box / 4)))))))))))))))
  have he0 : 0 < e :=
    lt_min hecap0 (lt_min (half_pos hδ0) (lt_min hefar0 (lt_min hetor0 (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by norm_num) (lt_min (by positivity) (lt_min (div_pos (mul_pos hκ0 hell0) (by linarith))
        (lt_min (div_pos hdbox (by linarith))
          (lt_min (lt_min (div_pos hsrc0 (by linarith)) (div_pos (mul_pos hκ0 hell0) (by linarith)))
            (lt_min (div_pos hκ0 (by linarith)) (lt_min (div_pos zero_lt_one (by linarith))
              (lt_min (div_pos hκ0 (by positivity)) (by positivity))))))))))))))
  have he_cap : e ≤ e_cap := min_le_left _ _
  have he_δ0 : e ≤ δ_0 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he_far : e ≤ e_far := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he_tor : e ≤ e_tor := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he_μ : e ≤ μ / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have he_vinj : e ≤ r_vinj / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have he_64 : e ≤ 1 / 64 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have he_ell : e ≤ ell / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
  have he_κ_raw : e ≤ κ_sec * ell / (100 * M_T) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))
  have he_dbox_raw : e ≤ d_box / (6 * M_T) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))))
  have he_cone_min : e ≤ min (src / (32 * M_T)) (κ_sec * ell / (32 * M_T)) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))))
  have he_mte_raw : e ≤ κ_sec / (8 * M_T) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))))))
  have he_ret1 : e ≤ 1 / (64 * M_T) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))))))))
  have he_ret2 : e ≤ κ_sec / (512 * M_T ^ 2) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))))))))
  have he_dbox4 : e ≤ d_box / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))))))))
  -- Step 4b: Thinned wide exit `(d, σ, E)` with `δ_4 ≤ min δ_4_max (e / 16)`:
  obtain ⟨d, σ, E, hd, hd_le, hσ0, hσ1, hσ_cos, hσ_δ4_min, hσ_ψ_min,
    hE_sub_max, hE_Vinj, hE_out, hE_in, hE_disj_A', hE_open_car, hE_exact, hE_sph, hE_small⟩ :=
    cdx25p1_wide_exit_thinned_in_Vinj J x j Sph_body A' hA'Car (δ_4_max := min δ_4_max (e / 16))
      (lt_min hδ4max0 (show (0 : ℝ) < e / 16 by positivity))
  let δ_4 : ℝ := (1 + d) * ε_t1 * ((1 / 8 : ℝ) * σ)
  let δ_ψ : ℝ := (1 / 8 : ℝ) * σ
  have hδ4_pos : 0 < δ_4 := by dsimp only [δ_4]; positivity
  have hδψ_pos : 0 < δ_ψ := by dsimp only [δ_ψ]; positivity
  have hδ4_max : δ_4 ≤ δ_4_max := (hσ_δ4_min.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ4_e16 : δ_4 ≤ e / 16 := (hσ_δ4_min.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ4_τm : δ_4 ≤ τ_m / 64 := hσ_δ4_min.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4_μ : δ_4 ≤ μ / 64 := hσ_δ4_min.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδψ_32 : δ_ψ ≤ 1 / 32 := hσ_ψ_min.trans (min_le_left _ _)
  have hδψ_τm : δ_ψ ≤ τ_m / 64 := hσ_ψ_min.trans (min_le_right _ _)
  -- Verify linear seam budget inequalities on `e`:
  have hBud := hLinBud e (1 + 3 * e / 2) (ell * e) he0 he_cap le_rfl (by linarith)
    (by nlinarith [hell0, he0]) (by nlinarith [hell0, he0])
  have hSmall_B1 : M_T * (ell * e + (7 * e / 2)) ≤ min (1 / 8) (c_A / (32 * M_T)) := by
    have h := hBud.2.2.2.2.2.2.2.1; ring_nf at h ⊢; exact h
  have hSmall_B2 : (2 * M_st / e) * (2 * M_T * (ell * e + (7 * e / 2) ^ 2)) ≤ 1 / 8 := by
    have h := hBud.2.2.2.2.2.2.2.2
    have h1 : 1 + 3 * e / 2 + 2 * e - (1 + 3 * e / 2 + e) = e := by ring
    have h2 : 1 + 3 * e / 2 + 2 * e - 1 = 7 * e / 2 := by ring
    simpa only [h1, h2] using h
  have he_R : 1 + 7 * e / 2 < R_out := by linarith [hBud.2.2.2.1]
  have he_κ : 25 * M_T * e ≤ κ_sec * ell / 4 := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 100 * M_T by linarith)).mp he_κ_raw
    linarith
  have he_dbox : 3 * M_T * (ell * e) ≤ d_box / 2 := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 6 * M_T by linarith)).mp he_dbox_raw
    nlinarith [hell8, hMT1, he0]
  have he_cone : 7 * M_T * e ^ 2 < (1 / 4 : ℝ) * min src (κ_sec * (ell * e)) := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 32 * M_T by linarith)).mp (he_cone_min.trans (min_le_left _ _))
    have h2 := (le_div_iff₀ (show (0 : ℝ) < 32 * M_T by linarith)).mp (he_cone_min.trans (min_le_right _ _))
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    exact lt_min (by nlinarith [h1, he_64, he0, hMT1]) (by nlinarith [h2, he0, hMT1])
  have he_mte : 2 * M_T * e ≤ κ_sec / 4 := by
    have h1 := (le_div_iff₀ (show (0 : ℝ) < 8 * M_T by linarith)).mp he_mte_raw
    linarith
  have he_rad : 2 * M_T * (2 * ell * e + 4 * e ^ 2) < e / 8 := by
    have hmul : (2 * M_st / e) * (2 * M_T * (ell * e + (7 * e / 2) ^ 2)) * e ≤ (1 / 8 : ℝ) * e :=
      mul_le_mul_of_nonneg_right hSmall_B2 he0.le
    have hsimp : (2 * M_st / e) * (2 * M_T * (ell * e + (7 * e / 2) ^ 2)) * e =
        2 * M_st * (2 * M_T * (ell * e + (7 * e / 2) ^ 2)) := by
      field_simp [he0.ne']
    rw [hsimp] at hmul
    nlinarith [hmul, hMst1, hMT1, hell0, he0]
  have he_ret : e ≤ min (1 / (64 * M_T)) (κ_sec / (512 * M_T ^ 2)) := le_min he_ret1 he_ret2
  -- Step 5: Instantiate Turn 1, seam bridge `(A_flip, C_2A, C_2BC)`, `GlideMid`, `Turn4`, `Ascent`:
  let α_ex : ℝ := s31cMerTubeSeamAlpha + ell * e
  let r_end : ℝ := 1 + 3 * e / 2
  obtain ⟨α_1, r_bot, δ_1_max, hα1_lo, hα1_hi, hrbot_lo, hrbot_hi, hδ1max0, hTurn1_fam⟩ :=
    cdx25p1_torusTurn1_model (α_ex := α_ex) (r_end := r_end) (L_pre := e / 8) (L_q := ell * e / 4)
      (L_post := ell * e / 4) hs_α (by positivity) (by positivity) (by positivity)
      (by dsimp only [α_ex]; nlinarith [hbds.2.2.1, hell0, he0])
      (by dsimp only [α_ex]; nlinarith [hbds.2.2.2, hell8, he_64, he0])
      (by dsimp only [r_end]; nlinarith [hell8, he0])
      (by dsimp only [r_end]; linarith [he_64])
  obtain ⟨flipW, δ_bridge, hδbr0, hδbr_le, hBridge_fam⟩ :=
    cdx25p1_lift_seamBridge_pair t.1 t.2.1 hU_nat hU_cd hU_bij hU_inj hRet_sub
      hWtr_open hT_cd hT_inj hT_compat hδ0 hε0 hcA hMT1 hMst1 hκ0 hMst_bd hBox_Wtr hT_seam
      hBox_est hDeriv_est hJac hdbox hdbox_rh hdbox_ε hεsec_le hBox_Unat hSector
      A' hsrc0 hsrc_box hδout hRout1 hRout_box hRout_ε hFace_ball hA'out hA'open hA'closed
      hell0 hell8 he0 hSmall_B1 hSmall_B2 he_R he_δ0 he_ell he_κ he_dbox he_cone he_mte he_rad he_ret
      (cdx25p1_seamLend s_α) (cdx25p1_seamLend_bij hs_α) (cdx25p1_seamLend_norm hs_α)
  let δ_tor : ℝ := min δ_bridge (min δ_1_max (min (e / 16) (1 / 32)))
  have hδtor0 : 0 < δ_tor := lt_min hδbr0 (lt_min hδ1max0 (lt_min (by positivity) (by norm_num)))
  have hδtor_br : δ_tor ≤ δ_bridge := min_le_left _ _
  have hδtor_1 : δ_tor ≤ δ_1_max := (min_le_right _ _).trans (min_le_left _ _)
  have hδtor_e16 : δ_tor ≤ e / 16 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδtor_32 : δ_tor ≤ 1 / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδtor_ell : δ_tor ≤ ell * e / 4 := hδtor_br.trans hδbr_le
  obtain ⟨A_flip, C_2A, C_2BC, hAflip_ann, hAflip_open, hAflip_in, hAflip_C2A, hC2A_C2BC, hC2BC_out,
    hDisj_Af_2A, hDisj_Af_2BC, hDisj_2A_2BC, hC2A_box, hC2BC_box, h2ABC_ret, h2ABC_tor, hZone0, hZone1⟩ :=
    hBridge_fam hδtor0 hδtor_br
  obtain ⟨U_t1, Φ_t1, hUt1_open, hUt1_sub, hΦt1_cd, hΦt1_bij, hΦt1_inj, hΦt1_in, hΦt1_out, hΦt1_bds⟩ :=
    hTurn1_fam hδtor0 hδtor_1
  have hrbot_lo' : 1 + 43 * e / 32 ≤ r_bot := by dsimp only [r_end] at hrbot_lo; nlinarith [hell8, he0]
  have hrbot_hi' : r_bot ≤ 1 + 11 * e / 8 := by dsimp only [r_end] at hrbot_hi; linarith
  have hα1_gt_α0 : s31cMerTubeSeamAlpha < α_1 := by dsimp only [α_ex] at hα1_lo; nlinarith [hell0, he0]
  have hα1_lt_pi : α_1 < Real.pi := by dsimp only [α_ex] at hα1_hi; nlinarith [hbds.2.2.2, hell8, he_64, he0]
  have hα2_gt_half : τ_m / 2 < α_2 := by dsimp only [L_pre4] at hα2_lo; linarith [hτ_lower, hτm_bd.1]
  have hα2_lt_q : α_2 < 1 / 4 := lt_of_le_of_lt hα2_hi hτ4_hi
  have hmax_dr : max δ_tor δ_4 ≤ e / 16 := max_le hδtor_e16 hδ4_e16
  obtain ⟨U_gm, Φ_gm, hUgm_open, hUgm_sub, hΦgm_cd, hΦgm_bij, hΦgm_inj, hΦgm_in, hΦgm_out, hΦgm_bds⟩ :=
    cdx25p1_torusGlideMid_model (α_1 := α_1) (α_2 := α_2) (α_lo_rise := 1 / 4) (α_hi_rise := 5 / 2)
      (φ_star := φ_star) (r_bot := r_bot) (r_shelf := r_shelf)
      (δ_ψ_1 := δ_tor) (δ_ψ_2 := δ_ψ) (δ_r_1 := δ_tor) (δ_r_2 := δ_4) hs_α
      (by linarith [hα2_gt_half, hτm_bd.1]) hα2_lt_q (by norm_num) (by linarith [hbds.2.2.1, hα1_gt_α0]) hα1_lt_pi
      (by have : max δ_tor δ_ψ ≤ 1 / 32 := max_le hδtor_32 hδψ_32; linarith [hφ_tight])
      (by linarith [hrbot_lo', hmax_dr])
      (by dsimp only [r_shelf]; linarith [hrbot_hi', he_μ])
      (by dsimp only [r_shelf]; linarith [hmax_dr, he_μ, hp.hεs_le, hp.hεt0_pos])
      hδtor0 hδψ_pos hδtor0 hδ4_pos
  obtain ⟨U_t4, Φ_t4, hUt4_open, hUt4_sub, hΦt4_cd, hΦt4_bij, hΦt4_inj, hΦt4_in, hΦt4_out, hΦt4_bds⟩ :=
    hTurn4_fam hδ4_pos hδ4_max hδψ_pos (hδψ_32.trans (by norm_num))
  obtain ⟨U_as, Φ_as, hUas_open, hUas_sub, hΦas_cd, hΦas_bij, hΦas_inj, hΦas_in, hΦas_out, hΦas_bds⟩ :=
    cdx25p1_torusAscent_model hp hμ0 hμ_le hd hd_le hσ0 hσ1 hσ_cos (by positivity : (0 : ℝ) < τ_m / 64)
      hδ4_τm hδψ_τm (by linarith [hτ_tight, hτm_bd.2]) (by linarith [hφ_tight, hτm_bd.2]) sgn
  -- Local helper: points in the seam zone (`α_0 ≤ α ≤ α_0 + 5*ell*e/4`, `|ψ| ≤ δ_tor`, `1 < r ≤ 1 + 3*e/2`)
  -- lie in BOTH `J.D.V.V_inj t` AND map under `F_tor` into `F_base '' childBAnnProdBox a d_box (1 + d_box)`!
  have hSeamZone_props : ∀ (α ψ r_v : ℝ) (u : Euc 2), ‖u‖ = 1 →
      s31cMerTubeSeamAlpha ≤ α → α ≤ s31cMerTubeSeamAlpha + ell * e + δ_tor →
      |ψ| ≤ δ_tor → 1 < r_v → r_v ≤ r_end →
      s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], r_v • u)) ∈ J.D.V.V_inj t ∧
      F_tor (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], r_v • u))) ∈
        F_base '' childBAnnProdBox a d_box (1 + d_box) := by
    intro α ψ r_v u hu hαlo hαhi hψle hrlo hrhi
    let q : Euc 2 := WithLp.toLp 2 ![α, ψ]
    let v : Euc 2 := r_v • u
    have hq_norm : ‖q - p_0‖ ≤ 3 * ell * e / 2 := by
      have hsq : ‖q - p_0‖ ^ 2 = (α - s31cMerTubeSeamAlpha) ^ 2 + ψ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [q, p_0, Real.norm_eq_abs, sq_abs]
      have h1 : α - s31cMerTubeSeamAlpha ≤ 5 * ell * e / 4 := by linarith [hδtor_ell]
      have h2 : |ψ| ≤ ell * e / 4 := hψle.trans hδtor_ell
      have hψ2 : ψ ^ 2 ≤ (ell * e / 4) ^ 2 := by
        rw [← sq_abs ψ]; nlinarith [abs_nonneg ψ, h2]
      nlinarith [hsq, norm_nonneg (q - p_0), hαlo, h1, hψ2, hell0, he0]
    have hv_norm : ‖v‖ = r_v := by dsimp only [v]; rw [norm_smul, Real.norm_of_nonneg (by linarith), hu, mul_one]
    have hq_vinj : q ∈ Metric.closedBall p_0 r_vinj := by
      rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [hq_norm, hell8, he_vinj, he0]
    have hv_vinj : v ∈ Metric.closedBall (0 : Euc 2) (1 + r_vinj) := by
      rw [mem_closedBall_zero_iff, hv_norm]; dsimp only [r_end] at hrhi; linarith [he_vinj]
    have hInVinj : s31cMerTubeChart4D false (euc2ProdToEuc4 (q, v)) ∈ J.D.V.V_inj t :=
      hSeamV_box ⟨(q, v), ⟨hq_vinj, hv_vinj⟩, rfl⟩
    have hq_δ0 : q ∈ Metric.closedBall p_0 δ_0 := by
      rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [hq_norm, hell8, he_δ0, he0]
    have hv_ε0 : v ∈ Metric.closedBall (0 : Euc 2) (1 + ε_0) := by
      rw [mem_closedBall_zero_iff, hv_norm]; dsimp only [r_end] at hrhi; linarith [he_R, hRout_ε, hε0]
    have hInWtr : euc2ProdToEuc4 (q, v) ∈ W_tr :=
      hBox_Wtr ⟨(q, v), ⟨Metric.closedBall_subset_closedBall (by linarith) hq_δ0,
        Metric.closedBall_subset_closedBall (by linarith) hv_ε0⟩, rfl⟩
    have hDest := hDeriv_est q hq_δ0 v hv_ε0
    have hmax_v : max (0 : ℝ) (‖v‖ - 1) = r_v - 1 := by rw [hv_norm, max_eq_right (by linarith)]
    have hT_err : 2 * M_T * (‖q - p_0‖ + (max (0 : ℝ) (‖v‖ - 1)) ^ 2) < e / 8 := by
      rw [hmax_v]
      have hrv2 : (r_v - 1) ^ 2 ≤ 4 * e ^ 2 := by dsimp only [r_end] at hrhi; nlinarith [hrlo, hrhi, he0]
      nlinarith [hq_norm, hrv2, he_rad, hMT1, hell0, he0]
    have hTfst : euc4FstCLM (T (euc2ProdToEuc4 (q, v))) ∈ Metric.closedBall a d_box := by
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hDest.2.2.1, hT_err, he_dbox4]
    have hTsnd : euc4SndCLM (T (euc2ProdToEuc4 (q, v))) ∈ Metric.closedBall (0 : Euc 2) (1 + d_box) := by
      rw [mem_closedBall_zero_iff]
      have htri : ‖euc4SndCLM (T (euc2ProdToEuc4 (q, v)))‖ ≤
          ‖euc4SndCLM (T (euc2ProdToEuc4 (q, v))) - v‖ + ‖v‖ := by
        simpa only [sub_add_cancel] using norm_add_le (euc4SndCLM (T (euc2ProdToEuc4 (q, v))) - v) v
      dsimp only [r_end] at hrhi; linarith [htri, hDest.2.2.2, hT_err, hv_norm, he_dbox4]
    refine ⟨hInVinj, ?_⟩
    rw [← (hT_compat _ hInWtr).2]
    exact ⟨T (euc2ProdToEuc4 (q, v)),
      ⟨(euc4FstCLM (T (euc2ProdToEuc4 (q, v))), euc4SndCLM (T (euc2ProdToEuc4 (q, v)))),
        ⟨hTfst, hTsnd⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩, rfl⟩
  -- Verify `Φ_t1, Φ_gm, Φ_t4, Φ_as` land inside `J.D.V.V_inj t` and lift them to `Cdx25B2RegularAnnulus M`:
  have hΦt1_Vinj : Φ_t1 '' cdx25B_annulus ⊆ J.D.V.V_inj t := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, r_v, u, hu, hEq, hα1, hα2, hψ, hr1, hr2, _, _⟩ := hΦt1_bds z hz
    rw [hEq]
    exact (hSeamZone_props α ψ r_v u hu (hα1_gt_α0.le.trans hα1) hα2 hψ (by linarith [hrbot_lo', hδtor_e16]) hr2).1
  have hΦgm_Vinj : Φ_gm '' cdx25B_annulus ⊆ J.D.V.V_inj t := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, r_v, u, hu, hEq, hαlo, hαhi, _, _, hψ_all, hr_lo, hr_hi, hHi_rise, hLo_rise⟩ := hΦgm_bds z hz
    rw [hEq]
    by_cases h1 : s31cMerTubeSeamAlpha ≤ α
    · have hhr := hHi_rise (by linarith [hbds.2.2.1])
      exact (hSeamZone_props α ψ r_v u hu h1 (by dsimp only [α_ex] at hα1_hi; linarith [hαhi, hα1_hi, hδtor0])
        hhr.1 (by linarith [hrbot_lo', hmax_dr]) (by dsimp only [r_end]; linarith [hhr.2, hrbot_hi', hδtor_e16])).1
    · by_cases h2 : (5 / 2 : ℝ) ≤ α
      · have hhr := hHi_rise h2
        apply hFlow_Vinj
        refine ⟨(((α, ψ), r_v), u), ⟨⟨⟨⟨h2, le_of_not_ge h1⟩, abs_le.mp (hhr.1.trans (hδtor_32.trans (by norm_num)))⟩,
          ⟨by linarith [hrbot_lo', hmax_dr], by linarith [hhr.2, hrbot_hi', hδtor_e16, he_tor]⟩⟩,
          mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
        rw [s31cMerTubeChart4D_apply]; rfl
      · by_cases h3 : (1 / 4 : ℝ) ≤ α
        · apply J.hKrise_sub_Vinj p
          refine ⟨(((α, ψ), r_v), u), ⟨⟨⟨⟨h3, le_of_not_ge h2⟩,
            abs_le.mp (hψ_all.trans (by have : max δ_tor δ_ψ ≤ 1 / 32 := max_le hδtor_32 hδψ_32; linarith [hφ_tight]))⟩,
            ⟨by linarith [hrbot_lo', hmax_dr], by dsimp only [r_shelf] at hr_hi; linarith [hr_hi, hmax_dr, he_μ]⟩⟩,
            mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
          rw [s31cMerTubeChart4D_apply]; rfl
        · have hlr := hLo_rise (le_of_not_ge h3)
          apply J.hKshelf_sub_Vinj p
          refine ⟨(((α, ψ), r_v), u), ⟨⟨⟨⟨hα2_gt_half.le.trans hαlo, le_of_not_ge h3⟩,
            abs_le.mp (hψ_all.trans (by have : max δ_tor δ_ψ ≤ 1 / 32 := max_le hδtor_32 hδψ_32; linarith [hφ_tight]))⟩,
            ⟨by dsimp only [r_shelf] at hlr; linarith [hlr.2, hδ4_μ],
             by dsimp only [r_shelf] at hr_hi; linarith [hr_hi, hmax_dr, he_μ]⟩⟩,
            mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
          rw [s31cMerTubeChart4D_apply]; rfl
  have hΦt4_Vinj : Φ_t4 '' cdx25B_annulus ⊆ J.D.V.V_inj t := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, r_v, u, hu, hEq, hαlo, hαhi, hψ, hrlo, hrhi, _, _⟩ := hΦt4_bds z hz
    rw [hEq]
    apply J.hKshelf_sub_Vinj p
    have hψ_abs : |ψ| ≤ 1 / 8 := by
      have := abs_add_le (ψ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith [hψ, hδψ_32, hφ_tight]
    refine ⟨(((α, ψ), r_v), u), ⟨⟨⟨⟨by linarith [hαlo, hδ4_τm, hτ_lower], hαhi.trans hα2_lt_q.le⟩,
      abs_le.mp hψ_abs⟩, ⟨by dsimp only [r_shelf] at hrlo; linarith [hrlo, hδ4_μ], hrhi⟩⟩,
      mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
    rw [s31cMerTubeChart4D_apply]; rfl
  have hΦas_Vinj : Φ_as '' cdx25B_annulus ⊆ J.D.V.V_inj t := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z_pre, hzpre, hEq, _, _, _⟩ := hΦas_bds z hz
    rw [hEq]
    exact J.hKdes_sub_Vinj p ⟨z_pre, hzpre, rfl⟩
  have hFtor_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_tor (J.D.V.V_inj t) :=
    ((S1.t t.1).htor_cd t.2.1).mono (J.D.V.hVinj_dom t)
  have hFtor_bij : ∀ z ∈ J.D.V.V_inj t, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_tor z) ∘ F_tor) z) :=
    fun z hz => (S1.t t.1).htor_bij t.2.1 z (J.D.V.hVinj_dom t hz)
  let Turn1 := cdx25p1_lift_torus_annulus (J.D.V.hVinj_open t) hFtor_cd hFtor_bij (J.D.V.hVinj_inj t)
    hUt1_open hUt1_sub hΦt1_cd hΦt1_bij hΦt1_inj hΦt1_Vinj
  let GlideMid := cdx25p1_lift_torus_annulus (J.D.V.hVinj_open t) hFtor_cd hFtor_bij (J.D.V.hVinj_inj t)
    hUgm_open hUgm_sub hΦgm_cd hΦgm_bij hΦgm_inj hΦgm_Vinj
  let Turn4 := cdx25p1_lift_torus_annulus (J.D.V.hVinj_open t) hFtor_cd hFtor_bij (J.D.V.hVinj_inj t)
    hUt4_open hUt4_sub hΦt4_cd hΦt4_bij hΦt4_inj hΦt4_Vinj
  let Ascent := cdx25p1_lift_torus_annulus (J.D.V.hVinj_open t) hFtor_cd hFtor_bij (J.D.V.hVinj_inj t)
    hUas_open hUas_sub hΦas_cd hΦas_bij hΦas_inj hΦas_Vinj
  -- Step 6: Common control room `Room_all` and shared closed obstacle `Z_obs`:
  let Room_all : Set M := (Room_0 ∪ (Qv.Q.cornerChart t.1).chart.imgBall) ∪ J.D.V.U_tor t
  have hRoom_all_open : IsOpen Room_all :=
    (hRoom0.union (Qv.Q.cornerChart t.1).chart.isOpen_imgBall).union (J.D.V.hUtor_open t)
  have hRoom_all_small : HasControlDiameter r (cdx25B_directIncomingRadius η_fill) Room_all := by
    have hMeet_tor : ((Room_0 ∪ (Qv.Q.cornerChart t.1).chart.imgBall) ∩ J.D.V.U_tor t).Nonempty := by
      let q0 := torusBasisAMap extra05E_baseAttPt
      have hq0_mod : q0 ∈ modelPuncturedTorus4D := extra05E_torusBasisAMap_baseAtt_mem
      refine ⟨F_tor q0, Or.inl (hRoom0_sub ?_), J.D.V.hUtor_sub t ⟨q0, hq0_mod, rfl⟩⟩
      rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, ⟨q0, hq0_mod, rfl⟩⟩)
    exact cdx25p1_controlDiam_three_rooms η_fill hRoom0_small (s31c_sub25_cball_props Qv sep t.1).1
      (J.D.V.hUtor_small t) hRoom0_meet hMeet_tor
  let Z_car : Set M := cdxUltra25_directChildCarrierObs J.D.B x
  let Z_exact : Set M := stage3WhitneyObstacle P Qv.Q.S.F' ∪
    ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Z_obs : Set M := Z_car ∪ Z_exact
  let Z_sph_cl : Set M := Set.range Sph_body.D_sph.disc.framing
  let Z_sph_open : Set M := Sph_body.D_sph.disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2}
  have hZexact_cl : IsClosed Z_exact := by
    apply Qv.Q.S.isClosed_obstacleW.union
    simp_rw [cdx25B2_exactDualCore_eq (sep := sep)]
    rw [Set.iUnion_union_distrib]
    exact (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1.union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hZobs_cl : IsClosed Z_obs := (cdxUltra25_directChildCarrierObs_isClosed J.D.B x).union hZexact_cl
  have hZsph_cl : IsClosed Z_sph_cl := (isCompact_range Sph_body.D_sph.disc.framing.continuous).isClosed
  -- Room containment for all 7 incoming pieces:
  have hAf_room : A_flip.F '' cdx25B_annulus ⊆ Room_all :=
    (hAflip_ann.symm ▸ hA'Room).trans subset_union_left
  have hC2A_room : C_2A.F '' cdx25B_annulus ⊆ Room_all :=
    (hC2A_box.trans hBox_Room).trans (subset_union_left.trans subset_union_left)
  have hC2BC_room : C_2BC.F '' cdx25B_annulus ⊆ Room_all :=
    (hC2BC_box.trans hBox_Room).trans (subset_union_left.trans subset_union_left)
  have hT1_room : Turn1.F '' cdx25B_annulus ⊆ Room_all := by
    rintro _ ⟨z, hz, rfl⟩; exact Or.inr (J.D.V.hVinj_Utor t ⟨Φ_t1 z, hΦt1_Vinj ⟨z, hz, rfl⟩, rfl⟩)
  have hGM_room : GlideMid.F '' cdx25B_annulus ⊆ Room_all := by
    rintro _ ⟨z, hz, rfl⟩; exact Or.inr (J.D.V.hVinj_Utor t ⟨Φ_gm z, hΦgm_Vinj ⟨z, hz, rfl⟩, rfl⟩)
  have hT4_room : Turn4.F '' cdx25B_annulus ⊆ Room_all := by
    rintro _ ⟨z, hz, rfl⟩; exact Or.inr (J.D.V.hVinj_Utor t ⟨Φ_t4 z, hΦt4_Vinj ⟨z, hz, rfl⟩, rfl⟩)
  have hAs_room : Ascent.F '' cdx25B_annulus ⊆ Room_all := by
    rintro _ ⟨z, hz, rfl⟩; exact Or.inr (J.D.V.hVinj_Utor t ⟨Φ_as z, hΦas_Vinj ⟨z, hz, rfl⟩, rfl⟩)
  -- Obstacle & sphere clearances for all 7 incoming pieces:
  have hBox_seamObs : Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box)) (cdx25B2_seamFixedObs J.D.B t.1 Sph_body) :=
    hBox_disj.mono_right (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hBox_Krest : Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box)) K_rest :=
    hBox_disj.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hBox_Kfar : Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box))
      (F_tor '' cdx25p1_meridianBox4D (5 / 2) α_cut (1 / 8) 1 (1 + 2 * e_far)) :=
    hBox_disj.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))
  have hBox_Ksib : Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box))
      (⋃ i : {i : Fin (S1.C t.1).g // i ≠ t.2.1}, (S1.t t.1).torusMap i.1 '' modelPuncturedTorus4D) :=
    hBox_disj.mono_right (subset_union_right.trans subset_union_left)
  have hBox_Kexit : Disjoint (F_base '' childBAnnProdBox a d_box (1 + d_box)) K_exit_max :=
    hBox_disj.mono_right subset_union_right
  have hAf_obs : Disjoint (A_flip.F '' cdx25B_annulus) Z_obs :=
    hAflip_ann.symm ▸ Disjoint.union_right hA'Car hA'Exact
  have hAf_sphOpen : Disjoint (A_flip.F '' cdx25B_annulus) Z_sph_open := hAflip_ann.symm ▸ hA'SphOpen
  have hC2A_all := cdx25p1_carrier_and_exact_of_seamBox J.D.B x t.1 t.2.1 Sph_body
    (hBox_seamObs.mono_left hC2A_box) (hBox_Ksib.mono_left hC2A_box)
    (h2ABC_ret.mono_left subset_union_left) (h2ABC_tor.mono_left subset_union_left)
  have hC2BC_all := cdx25p1_carrier_and_exact_of_seamBox J.D.B x t.1 t.2.1 Sph_body
    (hBox_seamObs.mono_left hC2BC_box) (hBox_Ksib.mono_left hC2BC_box)
    (h2ABC_ret.mono_left subset_union_right) (h2ABC_tor.mono_left subset_union_right)
  have hT1_box : Turn1.F '' cdx25B_annulus ⊆ F_base '' childBAnnProdBox a d_box (1 + d_box) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, r_v, u, hu, hEq, hα1, hα2, hψ, hr1, hr2, _, _⟩ := hΦt1_bds z hz
    change F_tor (Φ_t1 z) ∈ _; rw [hEq]
    exact (hSeamZone_props α ψ r_v u hu (hα1_gt_α0.le.trans hα1) hα2 hψ (by linarith [hrbot_lo', hδtor_e16]) hr2).2
  have hT1_ret : Disjoint (Turn1.F '' cdx25B_annulus) (S1.B.swarmRetainedBase S1.ρ t.1) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hR
    obtain ⟨α, ψ, r_v, u, hu, hEq, hα1, hα2, hψ, hr1, hr2, _, _⟩ := hΦt1_bds z hz
    change F_tor (Φ_t1 z) ∈ _ at hR; rw [hEq] at hR
    have hvn : ‖r_v • u‖ = r_v := by rw [norm_smul, Real.norm_of_nonneg (by linarith [hrbot_lo', hδtor_e16]), hu, mul_one]
    exact (hZone0 α ψ (r_v • u) (hα1_gt_α0.le.trans hα1) hα2 hψ (by rw [hvn]; linarith [hrbot_lo', hδtor_e16])
      (by rw [hvn]; exact hr2)).2.2.2 hR
  have hT1_tor : Disjoint (Turn1.F '' cdx25B_annulus) (F_tor '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hEq⟩
    have h1 := J.D.V.hVinj_inj t (hΦt1_Vinj ⟨z, hz, rfl⟩) (J.D.V.hMod_Vinj t hw) hEq.symm
    obtain ⟨α, ψ, r_v, u, hu, hΦeq, _, _, _, hr1, _, _, _⟩ := hΦt1_bds z hz
    rw [hΦeq] at h1; rw [← h1] at hw
    have hvn : ‖r_v • u‖ = r_v := by rw [norm_smul, Real.norm_of_nonneg (by linarith [hrbot_lo', hδtor_e16]), hu, mul_one]
    exact cdx25p1_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one false α ψ (r_v • u)
      (by rw [hvn]; linarith [hrbot_lo', hδtor_e16]) hw
  have hT1_all := cdx25p1_carrier_and_exact_of_seamBox J.D.B x t.1 t.2.1 Sph_body
    (hBox_seamObs.mono_left hT1_box) (hBox_Ksib.mono_left hT1_box) hT1_ret hT1_tor
  have hT4_sub_Kshelf : Turn4.F '' cdx25B_annulus ⊆ K_shelf := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, r_v, u, hu, hEq, hαlo, hαhi, hψ, hrlo, hrhi, _, _⟩ := hΦt4_bds z hz
    change F_tor (Φ_t4 z) ∈ _; rw [hEq]
    have hψ_abs : |ψ| ≤ 1 / 8 := by
      have := abs_add_le (ψ - φ_star) φ_star; rw [sub_add_cancel] at this; linarith [hψ, hδψ_32, hφ_tight]
    refine ⟨_, ⟨(((α, ψ), r_v), u), ⟨⟨⟨⟨by linarith [hαlo, hδ4_τm, hτ_lower], hαhi.trans hα2_lt_q.le⟩,
      abs_le.mp hψ_abs⟩, ⟨by dsimp only [r_shelf] at hrlo; linarith [hrlo, hδ4_μ], hrhi⟩⟩,
      mem_sphere_zero_iff_norm.mpr hu⟩, rfl⟩, ?_⟩
    rw [s31cMerTubeChart4D_apply]; rfl
  have hT4_obs_pair := cdx25p1_carrier_and_exact_of_fixedShellObs J.D.B x t.1 t.2.1
    ((J.hKshelf_body p).mono_left hT4_sub_Kshelf)
    ((J.hKshelf_stage1 p).mono_left hT4_sub_Kshelf)
    ((J.hKshelf_fixed p).mono_left hT4_sub_Kshelf)
  have hT4_sph : Disjoint (Turn4.F '' cdx25B_annulus) Z_sph_cl :=
    hSphKrest.symm.mono_left (hT4_sub_Kshelf.trans (subset_union_right.trans subset_union_left))
  have hAs_sub_Kdes : Ascent.F '' cdx25B_annulus ⊆ K_des := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨z_pre, hzpre, hEq, _, _, _⟩ := hΦas_bds z hz
    exact ⟨_, ⟨z_pre, hzpre, rfl⟩, congrArg F_tor hEq.symm⟩
  have hAs_body : Disjoint (Ascent.F '' cdx25B_annulus) (⋃ w, (J.D.B.branch w).bodyEnv) := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hB
    obtain ⟨z_pre, hzpre, hEq, hlt, _, _⟩ := hΦas_bds z hz
    change F_tor (Φ_as z) ∈ _ at hB; rw [hEq] at hB
    exact J.hKdes_strict_body p z_pre hzpre hlt hB
  have hAs_obs_pair := cdx25p1_carrier_and_exact_of_fixedShellObs J.D.B x t.1 t.2.1
    hAs_body ((J.hKdes_stage1 p).mono_left hAs_sub_Kdes) ((J.hKdes_fixed p).mono_left hAs_sub_Kdes)
  have hAs_sph : Disjoint (Ascent.F '' cdx25B_annulus) Z_sph_cl :=
    hSphKrest.symm.mono_left (hAs_sub_Kdes.trans subset_union_right)
  -- `GlideMid` clears `Z_obs`, `Z_sph_cl`, `A_flip`, `C_2A`, `C_2BC` across all 4 α-zones!
  have hGM_clear_all : Disjoint (GlideMid.F '' cdx25B_annulus)
      (Z_obs ∪ Z_sph_cl ∪ A_flip.F '' cdx25B_annulus ∪ C_2A.F '' cdx25B_annulus ∪ C_2BC.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hBad
    obtain ⟨α, ψ, r_v, u, hu, hEq, hαlo, hαhi, _, _, hψ_all, hr_lo, hr_hi, hHi_rise, hLo_rise⟩ := hΦgm_bds z hz
    have hVmem : Φ_gm z ∈ J.D.V.V_inj t := hΦgm_Vinj ⟨z, hz, rfl⟩
    have hr_gt1 : 1 < r_v := by linarith [hrbot_lo', hmax_dr]
    have hvn : ‖r_v • u‖ = r_v := by rw [norm_smul, Real.norm_of_nonneg (by linarith), hu, mul_one]
    have hNotTor : F_tor (Φ_gm z) ∉ F_tor '' modelPuncturedTorus4D := by
      rintro ⟨w, hw, hwe⟩
      have h1 := J.D.V.hVinj_inj t hVmem (J.D.V.hMod_Vinj t hw) hwe.symm
      rw [hEq] at h1; rw [← h1] at hw
      exact cdx25p1_merTube_not_mem_modelPuncturedTorus_of_norm_gt_one false α ψ (r_v • u) (by rw [hvn]; exact hr_gt1) hw
    by_cases h1 : s31cMerTubeSeamAlpha ≤ α
    · -- Zone A (`α_0 ≤ α ≤ α_1`):
      have hhr := hHi_rise (by linarith [hbds.2.2.1])
      have hα_hi_ex : α ≤ s31cMerTubeSeamAlpha + ell * e + δ_tor := by dsimp only [α_ex] at hα1_hi; linarith [hαhi, hα1_hi, hδtor0]
      have hr_lt_end : r_v < r_end := by dsimp only [r_end]; linarith [hhr.2, hrbot_hi', hδtor_e16]
      have hZ0 := hZone0 α ψ (r_v • u) h1 hα_hi_ex hhr.1 (by rw [hvn]; linarith [hrbot_lo', hmax_dr]) (by rw [hvn]; exact hr_lt_end.le)
      have hInBox := (hSeamZone_props α ψ r_v u hu h1 hα_hi_ex hhr.1 hr_gt1 hr_lt_end.le).2
      have hPt_all := cdx25p1_carrier_and_exact_of_seamBox J.D.B x t.1 t.2.1 Sph_body (S := {F_tor (Φ_gm z)})
        (Set.disjoint_singleton_left.mpr fun h => Set.disjoint_left.mp hBox_seamObs (hEq.symm ▸ hInBox) h)
        (Set.disjoint_singleton_left.mpr fun h => Set.disjoint_left.mp hBox_Ksib (hEq.symm ▸ hInBox) h)
        (Set.disjoint_singleton_left.mpr (hEq.symm ▸ hZ0.2.2.2))
        (Set.disjoint_singleton_left.mpr hNotTor)
      change F_tor (Φ_gm z) ∈ _ at hBad
      rcases hBad with ((((hO | hS) | hAf) | h2A) | h2BC)
      · rcases hO with hC | hE
        · exact Set.disjoint_left.mp hPt_all.1 rfl hC
        · exact Set.disjoint_left.mp hPt_all.2.1 rfl hE
      · exact Set.disjoint_left.mp hPt_all.2.2 rfl hS
      · rw [hEq] at hAf; exact hZ0.2.2.1 hAf
      · rw [hEq] at h2A; exact hZ0.1 h2A
      · obtain ⟨w, hw, hwe⟩ := h2BC
        by_cases hw_lt : ‖(euc4ToEuc2Prod w).1‖ < 3 / 2
        · rw [hEq] at hwe; exact hZ0.2.1 ⟨w, ⟨hw.1, hw_lt, hw.2.2⟩, hwe⟩
        · have hw32 : ‖(euc4ToEuc2Prod w).1‖ = 3 / 2 := le_antisymm hw.2.1 (le_of_not_gt hw_lt)
          let u_w : Euc 2 := (2 / 3 : ℝ) • (euc4ToEuc2Prod w).1
          have huw1 : ‖u_w‖ = 1 := by
            dsimp only [u_w]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hw32]; norm_num
          let q_w : attachingRegion := ⟨(⟨u_w, mem_closedBall_zero_iff.mpr huw1.le⟩,
            ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw.2.2⟩), mem_sphere_zero_iff_norm.mpr huw1⟩
          have hw_eq : w = euc2ProdToEuc4 ((3 / 2 : ℝ) • q_w.1.1.1, q_w.1.2.1) := by
            rw [← euc2ProdToEuc4_euc4ToEuc2Prod w]; apply congrArg euc2ProdToEuc4; apply Prod.ext
            · change (euc4ToEuc2Prod w).1 = (3 / 2 : ℝ) • ((2 / 3 : ℝ) • (euc4ToEuc2Prod w).1)
              rw [smul_smul]; norm_num
            · rfl
          rw [hw_eq, hC2BC_out q_w] at hwe
          have hEndV : s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![s31cMerTubeSeamAlpha + ell * e, 0] +
              δ_tor • cdx25p1_seamLend s_α q_w.1.2.1, r_end • q_w.1.1.1)) ∈ J.D.V.V_inj t := by
            rw [← hΦt1_in q_w]
            exact hΦt1_Vinj ⟨handleToEuc4 q_w.1, by simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1:ℝ) ≤ 1) (by norm_num) q_w, rfl⟩
          have hEqV := J.D.V.hVinj_inj t hEndV hVmem hwe
          rw [hEq] at hEqV
          have hnorm_l := congrArg (fun x => ‖torusThickInvV x‖) hEqV
          have h1' := (cdx25p1_merTube_inv_coords (α := (WithLp.toLp 2 ![s31cMerTubeSeamAlpha + ell * e, 0] +
              δ_tor • cdx25p1_seamLend s_α q_w.1.2.1) 0)
            (ψ := (WithLp.toLp 2 ![s31cMerTubeSeamAlpha + ell * e, 0] +
              δ_tor • cdx25p1_seamLend s_α q_w.1.2.1) 1) huw1 (by dsimp [r_end]; linarith) (by dsimp [r_end]; linarith [he_64])).2.2.2
          have h2' := (cdx25p1_merTube_inv_coords (α := α) (ψ := ψ) hu (by linarith) (by dsimp [r_end] at hr_lt_end; linarith [he_64])).2.2.2
          have hvec : WithLp.toLp 2 ![((WithLp.toLp 2 ![s31cMerTubeSeamAlpha + ell * e, 0] +
              δ_tor • cdx25p1_seamLend s_α q_w.1.2.1) : Euc 2) 0,
              ((WithLp.toLp 2 ![s31cMerTubeSeamAlpha + ell * e, 0] +
              δ_tor • cdx25p1_seamLend s_α q_w.1.2.1) : Euc 2) 1] =
              WithLp.toLp 2 ![s31cMerTubeSeamAlpha + ell * e, 0] + δ_tor • cdx25p1_seamLend s_α q_w.1.2.1 := by
            ext i; fin_cases i <;> rfl
          rw [hvec] at h1'; rw [h1', h2'] at hnorm_l; linarith
    · by_cases h2 : (5 / 2 : ℝ) ≤ α
      · -- Zones B & C (`5/2 ≤ α < α_0`):
        have hhr := hHi_rise h2
        have hMemLow : Φ_gm z ∈ cdx25p1_meridianBox4D (5 / 2) s31cMerTubeSeamAlpha (1 / 8) 1 (1 + 2 * e_tor) := by
          rw [hEq]
          refine ⟨(((α, ψ), r_v), u), ⟨⟨⟨⟨h2, le_of_not_ge h1⟩, abs_le.mp (hhr.1.trans (hδtor_32.trans (by norm_num)))⟩,
            ⟨hr_gt1.le, by linarith [hhr.2, hrbot_hi', hδtor_e16, he_tor]⟩⟩,
            mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
          rw [s31cMerTubeChart4D_apply]; rfl
        have hNotLow : F_tor (Φ_gm z) ∉ _ := Set.disjoint_left.mp hFlow_disj ⟨Φ_gm z, hMemLow, rfl⟩
        have hNotRetAnd2ABC : F_tor (Φ_gm z) ∉ S1.B.swarmRetainedBase S1.ρ t.1 ∧
            F_tor (Φ_gm z) ∉ C_2A.F '' cdx25B_annulus ∧ F_tor (Φ_gm z) ∉ C_2BC.F '' cdx25B_annulus := by
          by_cases hcut : α_cut ≤ α
          · have hZ1 := hZone1 α ψ (r_v • u) (hαcut_ret.trans hcut) (le_of_not_ge h1) hhr.1
              (by rw [hvn]; linarith [hrbot_lo', hmax_dr]) (by rw [hvn]; linarith [hhr.2, hrbot_hi', hδtor_e16])
            rw [hEq]; exact ⟨hZ1.2.2, hZ1.1, hZ1.2.1⟩
          · have hMemFar : F_tor (Φ_gm z) ∈ F_tor '' cdx25p1_meridianBox4D (5 / 2) α_cut (1 / 8) 1 (1 + 2 * e_far) := by
              refine ⟨Φ_gm z, ?_, rfl⟩
              rw [hEq]
              refine ⟨(((α, ψ), r_v), u), ⟨⟨⟨⟨h2, le_of_not_ge hcut⟩, abs_le.mp (hhr.1.trans (hδtor_32.trans (by norm_num)))⟩,
                ⟨hr_gt1.le, by linarith [hhr.2, hrbot_hi', hδtor_e16, he_far]⟩⟩,
                mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
              rw [s31cMerTubeChart4D_apply]; rfl
            exact ⟨Set.disjoint_left.mp hKfar_ret hMemFar,
              fun h => Set.disjoint_left.mp hBox_Kfar (hC2A_box h) hMemFar,
              fun h => Set.disjoint_left.mp hBox_Kfar (hC2BC_box h) hMemFar⟩
        change F_tor (Φ_gm z) ∈ _ at hBad
        rcases hBad with ((((hO | hS) | hAf) | h2A) | h2BC)
        · rcases hO with hC | hE
          · unfold Z_car cdxUltra25_directChildCarrierObs at hC
            rcases hC with ((((hB | hSt) | hLoc) | hOwnC) | hForC)
            · exact hNotLow (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hB))))))))
            · obtain ⟨l, hl⟩ := mem_iUnion.mp hSt
              by_cases hlt : l = t.1
              · subst hlt; rw [S1.stage1_thickening_eq] at hl
                rcases hl with hR | hTi
                · exact hNotRetAnd2ABC.1 hR
                · obtain ⟨i, hi⟩ := mem_iUnion.mp hTi
                  by_cases hit : i = t.2.1
                  · subst hit; exact hNotTor hi
                  · exact hNotLow (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hit⟩, hi⟩))))
              · exact hNotLow (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hl⟩))))))
            · exact hNotLow (Or.inl (Or.inr hLoc))
            · exact hNotLow (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                (Or.inl (Or.inr (mem_iUnion.mpr ⟨x.1, hOwnC⟩)))))))))
            · obtain ⟨⟨l, _⟩, hl⟩ := mem_iUnion.mp hForC
              by_cases hlt : l = t.1
              · subst hlt
                rcases cdx25B_ownCollar_sub_half_union_retained (S1 := S1) l hl with hH | hR
                · exact hNotLow (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
                    (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hH⟩)))))))))
                · exact hNotRetAnd2ABC.1 hR
              · exact hNotLow (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, hl⟩)))))
          · rcases hE with hW | hD
            · exact hNotLow (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl (Or.inl hW))))))))
            · obtain ⟨m, hm⟩ := mem_iUnion.mp hD
              exact hNotLow (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hm⟩))
        · exact hNotLow (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hS)))))))
        · rw [hAflip_ann] at hAf
          exact hNotLow (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hAf))))))))
        · exact hNotRetAnd2ABC.2.1 h2A
        · exact hNotRetAnd2ABC.2.2 h2BC
      · -- Zone D (`α_2 ≤ α < 5/2`): inside `K_rise ∪ K_shelf ⊆ K_rest`!
        have hInKrest_and_obs : F_tor (Φ_gm z) ∈ K_rest ∧ F_tor (Φ_gm z) ∉ Z_obs := by
          by_cases h3 : (1 / 4 : ℝ) ≤ α
          · have hMemBox : Φ_gm z ∈ cdx25p1_meridianBox4D (1 / 4) (5 / 2) (1 / 8) 1 (1 + μ / 4) := by
              rw [hEq]
              refine ⟨(((α, ψ), r_v), u), ⟨⟨⟨⟨h3, le_of_not_ge h2⟩,
                abs_le.mp (hψ_all.trans (by have : max δ_tor δ_ψ ≤ 1 / 32 := max_le hδtor_32 hδψ_32; linarith [hφ_tight]))⟩,
                ⟨hr_gt1.le, by dsimp only [r_shelf] at hr_hi; linarith [hr_hi, hmax_dr, he_μ]⟩⟩,
                mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
              rw [s31cMerTubeChart4D_apply]; rfl
            have hKr : F_tor (Φ_gm z) ∈ K_rise := ⟨Φ_gm z, hMemBox, rfl⟩
            have hNorm_gt1 : 1 < ‖torusThickInvV (Φ_gm z)‖ := by
              rw [hEq, (cdx25p1_merTube_inv_coords (α := α) (ψ := ψ) hu (by linarith)
                (by dsimp only [r_shelf] at hr_hi; linarith [hr_hi, hmax_dr, he_μ, hp.hεs_le, hp.hεt0_pos])).2.2.2]
              exact hr_gt1
            have hPair := cdx25p1_carrier_and_exact_of_fixedShellObs J.D.B x t.1 t.2.1 (S := {F_tor (Φ_gm z)})
              (Set.disjoint_singleton_left.mpr fun h => Set.disjoint_left.mp (J.hKrise_body p) hKr h)
              (Set.disjoint_singleton_left.mpr (J.hKrise_stage1_gt1 p (Φ_gm z) hMemBox hNorm_gt1))
              (Set.disjoint_singleton_left.mpr fun h => Set.disjoint_left.mp (J.hKrise_fixed p) hKr h)
            exact ⟨Or.inl (Or.inl hKr), fun h => h.elim (Set.disjoint_left.mp hPair.1 rfl) (Set.disjoint_left.mp hPair.2 rfl)⟩
          · have hlr := hLo_rise (le_of_not_ge h3)
            have hKs : F_tor (Φ_gm z) ∈ K_shelf := by
              refine ⟨Φ_gm z, ?_, rfl⟩
              rw [hEq]
              refine ⟨(((α, ψ), r_v), u), ⟨⟨⟨⟨hα2_gt_half.le.trans hαlo, le_of_not_ge h3⟩,
                abs_le.mp (hψ_all.trans (by have : max δ_tor δ_ψ ≤ 1 / 32 := max_le hδtor_32 hδψ_32; linarith [hφ_tight]))⟩,
                ⟨by dsimp only [r_shelf] at hlr; linarith [hlr.2, hδ4_μ],
                 by dsimp only [r_shelf] at hr_hi; linarith [hr_hi, hmax_dr, he_μ]⟩⟩,
                mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
              rw [s31cMerTubeChart4D_apply]; rfl
            have hPair := cdx25p1_carrier_and_exact_of_fixedShellObs J.D.B x t.1 t.2.1 (S := {F_tor (Φ_gm z)})
              (Set.disjoint_singleton_left.mpr fun h => Set.disjoint_left.mp (J.hKshelf_body p) hKs h)
              (Set.disjoint_singleton_left.mpr fun h => Set.disjoint_left.mp (J.hKshelf_stage1 p) hKs h)
              (Set.disjoint_singleton_left.mpr fun h => Set.disjoint_left.mp (J.hKshelf_fixed p) hKs h)
            exact ⟨Or.inl (Or.inr hKs), fun h => h.elim (Set.disjoint_left.mp hPair.1 rfl) (Set.disjoint_left.mp hPair.2 rfl)⟩
        change F_tor (Φ_gm z) ∈ _ at hBad
        rcases hBad with ((((hO | hS) | hAf) | h2A) | h2BC)
        · exact hInKrest_and_obs.2 hO
        · exact Set.disjoint_left.mp hSphKrest hS hInKrest_and_obs.1
        · rw [hAflip_ann] at hAf; exact Set.disjoint_left.mp hA'Krest hAf hInKrest_and_obs.1
        · exact Set.disjoint_left.mp hBox_Krest (hC2A_box h2A) hInKrest_and_obs.1
        · exact Set.disjoint_left.mp hBox_Krest (hC2BC_box h2BC) hInKrest_and_obs.1
  -- Step 7: Pairwise separation between the 8 pieces `(A_flip, C_2A, C_2BC, Turn1, GlideMid, Turn4, Ascent, E)`:
  -- (a) `A_flip` vs `Turn1, GlideMid, Turn4, Ascent, E`:
  have hDisj_Af_T1 : Disjoint (A_flip.F '' cdx25B_annulus) (Turn1.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ hAf ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, r_v, u, hu, hEq, hα1, hα2, hψ, hr1, hr2, _, _⟩ := hΦt1_bds z hz
    have hvn : ‖r_v • u‖ = r_v := by rw [norm_smul, Real.norm_of_nonneg (by linarith [hrbot_lo', hδtor_e16]), hu, mul_one]
    change F_tor (Φ_t1 z) ∈ _ at hAf; rw [hEq] at hAf
    exact (hZone0 α ψ (r_v • u) (hα1_gt_α0.le.trans hα1) hα2 hψ (by rw [hvn]; linarith [hrbot_lo', hδtor_e16]) (by rw [hvn]; exact hr2)).2.2.1 hAf
  have hDisj_Af_GM : Disjoint (A_flip.F '' cdx25B_annulus) (GlideMid.F '' cdx25B_annulus) :=
    (hGM_clear_all.mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left))).symm
  have hDisj_Af_T4 : Disjoint (A_flip.F '' cdx25B_annulus) (Turn4.F '' cdx25B_annulus) :=
    (hAflip_ann.symm ▸ hA'Krest).mono_right (hT4_sub_Kshelf.trans (subset_union_right.trans subset_union_left))
  have hDisj_Af_As : Disjoint (A_flip.F '' cdx25B_annulus) (Ascent.F '' cdx25B_annulus) :=
    (hAflip_ann.symm ▸ hA'Krest).mono_right (hAs_sub_Kdes.trans subset_union_right)
  have hDisj_Af_E : Disjoint (A_flip.F '' cdx25B_annulus) (E.F '' cdx25B_annulus) :=
    (hAflip_ann.symm ▸ hE_disj_A'.symm)
  -- (b) `C_2A` vs `Turn1, GlideMid, Turn4, Ascent, E`:
  have hDisj_2A_T1 : Disjoint (C_2A.F '' cdx25B_annulus) (Turn1.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ h2A ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, r_v, u, hu, hEq, hα1, hα2, hψ, hr1, hr2, _, _⟩ := hΦt1_bds z hz
    have hvn : ‖r_v • u‖ = r_v := by rw [norm_smul, Real.norm_of_nonneg (by linarith [hrbot_lo', hδtor_e16]), hu, mul_one]
    change F_tor (Φ_t1 z) ∈ _ at h2A; rw [hEq] at h2A
    exact (hZone0 α ψ (r_v • u) (hα1_gt_α0.le.trans hα1) hα2 hψ (by rw [hvn]; linarith [hrbot_lo', hδtor_e16]) (by rw [hvn]; exact hr2)).1 h2A
  have hDisj_2A_GM : Disjoint (C_2A.F '' cdx25B_annulus) (GlideMid.F '' cdx25B_annulus) :=
    (hGM_clear_all.mono_right (subset_union_right.trans subset_union_left)).symm
  have hDisj_2A_T4 : Disjoint (C_2A.F '' cdx25B_annulus) (Turn4.F '' cdx25B_annulus) :=
    (hBox_Krest.mono_left hC2A_box).mono_right (hT4_sub_Kshelf.trans (subset_union_right.trans subset_union_left))
  have hDisj_2A_As : Disjoint (C_2A.F '' cdx25B_annulus) (Ascent.F '' cdx25B_annulus) :=
    (hBox_Krest.mono_left hC2A_box).mono_right (hAs_sub_Kdes.trans subset_union_right)
  have hDisj_2A_E : Disjoint (C_2A.F '' cdx25B_annulus) (E.F '' cdx25B_annulus) :=
    (hBox_Kexit.mono_left hC2A_box).mono_right hE_sub_max
  -- (c) `C_2BC` vs `Turn1` (`open`), `GlideMid`, `Turn4`, `Ascent`, `E`:
  have hDisj_2BC_T1 : Disjoint (C_2BC.F '' cdx25B_openAnnulus) (Turn1.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ h2BC ⟨z, hz, rfl⟩
    obtain ⟨α, ψ, r_v, u, hu, hEq, hα1, hα2, hψ, hr1, hr2, _, _⟩ := hΦt1_bds z hz
    have hvn : ‖r_v • u‖ = r_v := by rw [norm_smul, Real.norm_of_nonneg (by linarith [hrbot_lo', hδtor_e16]), hu, mul_one]
    change F_tor (Φ_t1 z) ∈ _ at h2BC; rw [hEq] at h2BC
    exact (hZone0 α ψ (r_v • u) (hα1_gt_α0.le.trans hα1) hα2 hψ (by rw [hvn]; linarith [hrbot_lo', hδtor_e16]) (by rw [hvn]; exact hr2)).2.1 h2BC
  have hDisj_2BC_GM : Disjoint (C_2BC.F '' cdx25B_annulus) (GlideMid.F '' cdx25B_annulus) :=
    (hGM_clear_all.mono_right subset_union_right).symm
  have hDisj_2BC_T4 : Disjoint (C_2BC.F '' cdx25B_annulus) (Turn4.F '' cdx25B_annulus) :=
    (hBox_Krest.mono_left hC2BC_box).mono_right (hT4_sub_Kshelf.trans (subset_union_right.trans subset_union_left))
  have hDisj_2BC_As : Disjoint (C_2BC.F '' cdx25B_annulus) (Ascent.F '' cdx25B_annulus) :=
    (hBox_Krest.mono_left hC2BC_box).mono_right (hAs_sub_Kdes.trans subset_union_right)
  have hDisj_2BC_E : Disjoint (C_2BC.F '' cdx25B_annulus) (E.F '' cdx25B_annulus) :=
    (hBox_Kexit.mono_left hC2BC_box).mono_right hE_sub_max
  -- (d) `Turn1` vs `GlideMid` (`open`), `Turn4`, `Ascent`, `E`:
  have hDisj_T1_GM : Disjoint (Turn1.F '' cdx25B_openAnnulus) (GlideMid.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hV1 := hΦt1_Vinj ⟨z₁, ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩, rfl⟩
    have hV2 := hΦgm_Vinj ⟨z₂, hz₂, rfl⟩
    have hEqV := J.D.V.hVinj_inj t hV1 hV2 hEq.symm
    obtain ⟨α₁, ψ₁, r₁, u₁, hu₁, hE1, hα1lo, hα1hi, _, hr1lo, hr1hi, _, hα1gt⟩ := hΦt1_bds z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    obtain ⟨α₂, ψ₂, r₂, u₂, hu₂, hE2, hα2lo, hα2hi, _, _, _, hr2lo, hr2hi, _, _⟩ := hΦgm_bds z₂ hz₂
    rw [hE1, hE2] at hEqV
    have hαeq := (cdx25p1_merTube_eq_alpha_r hu₁ hu₂ (by linarith [hrbot_lo', hδtor_e16]) (by dsimp [r_end] at hr1hi; linarith [he_64])
      (by linarith [hrbot_lo', hmax_dr]) (by dsimp [r_shelf] at hr2hi; linarith [hr2hi, hmax_dr, he_μ, hp.hεs_le, hp.hεt0_pos])
      ⟨by linarith [hα1_gt_α0, hbds.2.2.1], by dsimp [α_ex] at hα1hi; nlinarith [hα1hi, hδtor_ell, hbds.2.2.2, hell8, he_64, he0]⟩
      ⟨by linarith [hα2_gt_half, hτm_bd.1], hα2hi.trans hα1_lt_pi.le⟩ hEqV).1
    linarith [hα1gt hz₁.2.1]
  have hDisj_T1_T4 : Disjoint (Turn1.F '' cdx25B_annulus) (Turn4.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hEqV := J.D.V.hVinj_inj t (hΦt1_Vinj ⟨z₁, hz₁, rfl⟩) (hΦt4_Vinj ⟨z₂, hz₂, rfl⟩) hEq.symm
    obtain ⟨α₁, ψ₁, r₁, u₁, hu₁, hE1, hα1lo, hα1hi, _, hr1lo, hr1hi, _, _⟩ := hΦt1_bds z₁ hz₁
    obtain ⟨α₂, ψ₂, r₂, u₂, hu₂, hE2, hα2lo, hα2hi, _, hr2lo, hr2hi, _, _⟩ := hΦt4_bds z₂ hz₂
    rw [hE1, hE2] at hEqV
    have hαeq := (cdx25p1_merTube_eq_alpha_r hu₁ hu₂ (by linarith [hrbot_lo', hδtor_e16]) (by dsimp [r_end] at hr1hi; linarith [he_64])
      (by dsimp [r_shelf] at hr2lo; linarith [hr2lo, hδ4_μ]) (by dsimp [r_lo] at hr2hi; linarith [hr2hi, hp.hεs_le, hp.hεt0_pos])
      ⟨by linarith [hα1_gt_α0, hbds.2.2.1], by dsimp [α_ex] at hα1hi; nlinarith [hα1hi, hδtor_ell, hbds.2.2.2, hell8, he_64, he0]⟩
      ⟨by linarith [hα2lo, hδ4_τm, hτ_lower, hτm_bd.1], by linarith [hα2hi, hα2_lt_q, Real.pi_gt_three]⟩ hEqV).1
    linarith [hα1lo, hα1_gt_α0, hbds.2.2.1, hα2hi, hα2_lt_q]
  have hDisj_T1_As : Disjoint (Turn1.F '' cdx25B_annulus) (Ascent.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hEqV := J.D.V.hVinj_inj t (hΦt1_Vinj ⟨z₁, hz₁, rfl⟩) (hΦas_Vinj ⟨z₂, hz₂, rfl⟩) hEq.symm
    obtain ⟨α₁, ψ₁, r₁, u₁, hu₁, hE1, _, _, _, hr1lo, hr1hi, _, _⟩ := hΦt1_bds z₁ hz₁
    obtain ⟨z_pre, hzpre, hE2, _, _, _⟩ := hΦas_bds z₂ hz₂
    rw [hE1, hE2] at hEqV
    have hn := congrArg (fun x => ‖torusThickInvV x‖) hEqV
    rw [(cdx25p1_merTube_inv_coords (α := α₁) (ψ := ψ₁) hu₁ (by linarith [hrbot_lo', hδtor_e16])
      (by dsimp [r_end] at hr1hi; linarith [he_64])).2.2.2, cdxUltra25_radialTaperTwist_radial] at hn
    dsimp only [r_end, r_lo] at hr1hi hzpre; linarith [hr1hi, he_μ, hzpre.2.2.2.1]
  have hDisj_T1_E : Disjoint (Turn1.F '' cdx25B_annulus) (E.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ hE
    obtain ⟨z', hz', hV', hEq⟩ := hE_Vinj _ hE
    have hEqV := J.D.V.hVinj_inj t (hΦt1_Vinj ⟨z₁, hz₁, rfl⟩) hV' hEq
    obtain ⟨α₁, ψ₁, r₁, u₁, hu₁, hE1, _, _, _, hr1lo, hr1hi, _, _⟩ := hΦt1_bds z₁ hz₁
    obtain ⟨y_pre, _, hE2, hy_gt, _, _⟩ := cdx25p1_wideExit_ellipse_bound hp hμ0 hμ_le hd hd_le sgn hz'
    rw [hE1, hE2] at hEqV
    have hn := congrArg (fun x => ‖torusThickInvV x‖) hEqV
    rw [(cdx25p1_merTube_inv_coords (α := α₁) (ψ := ψ₁) hu₁ (by linarith [hrbot_lo', hδtor_e16])
      (by dsimp [r_end] at hr1hi; linarith [he_64])).2.2.2, cdxUltra25_radialTaperTwist_radial] at hn
    dsimp only [r_end] at hr1hi; linarith [hr1hi, he_μ, hy_gt]
  -- (e) `GlideMid` vs `Turn4` (`open`), `Ascent`, `E`:
  have hDisj_GM_T4 : Disjoint (GlideMid.F '' cdx25B_openAnnulus) (Turn4.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hEqV := J.D.V.hVinj_inj t (hΦgm_Vinj ⟨z₁, ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩, rfl⟩) (hΦt4_Vinj ⟨z₂, hz₂, rfl⟩) hEq.symm
    obtain ⟨α₁, ψ₁, r₁, u₁, hu₁, hE1, hα1lo, hα1hi, _, hα1gt, _, hr1lo, hr1hi, _, _⟩ := hΦgm_bds z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    obtain ⟨α₂, ψ₂, r₂, u₂, hu₂, hE2, hα2lo, hα2hi, _, hr2lo, hr2hi, _, _⟩ := hΦt4_bds z₂ hz₂
    rw [hE1, hE2] at hEqV
    have hαeq := (cdx25p1_merTube_eq_alpha_r hu₁ hu₂ (by linarith [hrbot_lo', hmax_dr])
      (by dsimp [r_shelf] at hr1hi; linarith [hr1hi, hmax_dr, he_μ, hp.hεs_le, hp.hεt0_pos])
      (by dsimp [r_shelf] at hr2lo; linarith [hr2lo, hδ4_μ]) (by dsimp [r_lo] at hr2hi; linarith [hr2hi, hp.hεs_le, hp.hεt0_pos])
      ⟨by linarith [hα2_gt_half, hτm_bd.1], hα1hi.trans hα1_lt_pi.le⟩
      ⟨by linarith [hα2lo, hδ4_τm, hτ_lower, hτm_bd.1], by linarith [hα2hi, hα2_lt_q, Real.pi_gt_three]⟩ hEqV).1
    linarith [hα1gt hz₁.2.1, hα2hi]
  have hDisj_GM_As : Disjoint (GlideMid.F '' cdx25B_annulus) (Ascent.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hEqV := J.D.V.hVinj_inj t (hΦgm_Vinj ⟨z₁, hz₁, rfl⟩) (hΦas_Vinj ⟨z₂, hz₂, rfl⟩) hEq.symm
    obtain ⟨α₁, ψ₁, r₁, u₁, hu₁, hE1, _, _, _, _, _, hr1lo, hr1hi, _, _⟩ := hΦgm_bds z₁ hz₁
    obtain ⟨z_pre, hzpre, hE2, _, _, _⟩ := hΦas_bds z₂ hz₂
    rw [hE1, hE2] at hEqV
    have hn := congrArg (fun x => ‖torusThickInvV x‖) hEqV
    rw [(cdx25p1_merTube_inv_coords (α := α₁) (ψ := ψ₁) hu₁ (by linarith [hrbot_lo', hmax_dr])
      (by dsimp [r_shelf] at hr1hi; linarith [hr1hi, hmax_dr, he_μ, hp.hεs_le, hp.hεt0_pos])).2.2.2,
      cdxUltra25_radialTaperTwist_radial] at hn
    dsimp only [r_shelf, r_lo] at hr1hi hzpre; linarith [hr1hi, hmax_dr, he_μ, hzpre.2.2.2.1]
  have hDisj_GM_E : Disjoint (GlideMid.F '' cdx25B_annulus) (E.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ hE
    obtain ⟨z', hz', hV', hEq⟩ := hE_Vinj _ hE
    have hEqV := J.D.V.hVinj_inj t (hΦgm_Vinj ⟨z₁, hz₁, rfl⟩) hV' hEq
    obtain ⟨α₁, ψ₁, r₁, u₁, hu₁, hE1, _, _, _, _, _, hr1lo, hr1hi, _, _⟩ := hΦgm_bds z₁ hz₁
    obtain ⟨y_pre, _, hE2, hy_gt, _, _⟩ := cdx25p1_wideExit_ellipse_bound hp hμ0 hμ_le hd hd_le sgn hz'
    rw [hE1, hE2] at hEqV
    have hn := congrArg (fun x => ‖torusThickInvV x‖) hEqV
    rw [(cdx25p1_merTube_inv_coords (α := α₁) (ψ := ψ₁) hu₁ (by linarith [hrbot_lo', hmax_dr])
      (by dsimp [r_shelf] at hr1hi; linarith [hr1hi, hmax_dr, he_μ, hp.hεs_le, hp.hεt0_pos])).2.2.2,
      cdxUltra25_radialTaperTwist_radial] at hn
    dsimp only [r_shelf] at hr1hi; linarith [hr1hi, hmax_dr, he_μ, hy_gt]
  -- (f) `Turn4` vs `Ascent` (`open`), `E`:
  have hDisj_T4_As : Disjoint (Turn4.F '' cdx25B_openAnnulus) (Ascent.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have hEqV := J.D.V.hVinj_inj t (hΦt4_Vinj ⟨z₁, ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩, rfl⟩) (hΦas_Vinj ⟨z₂, hz₂, rfl⟩) hEq.symm
    obtain ⟨α₁, ψ₁, r₁, u₁, hu₁, hE1, _, _, _, hr1lo, hr1hi, _, hr1lt⟩ := hΦt4_bds z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    obtain ⟨z_pre, hzpre, hE2, _, _, _⟩ := hΦas_bds z₂ hz₂
    rw [hE1, hE2] at hEqV
    have hn := congrArg (fun x => ‖torusThickInvV x‖) hEqV
    rw [(cdx25p1_merTube_inv_coords (α := α₁) (ψ := ψ₁) hu₁ (by dsimp [r_shelf] at hr1lo; linarith [hr1lo, hδ4_μ])
      (by dsimp [r_lo] at hr1hi; linarith [hr1hi, hp.hεs_le, hp.hεt0_pos])).2.2.2,
      cdxUltra25_radialTaperTwist_radial] at hn
    linarith [hr1lt hz₁.2.1, hzpre.2.2.2.1]
  have hDisj_T4_E : Disjoint (Turn4.F '' cdx25B_annulus) (E.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ hE
    obtain ⟨z', hz', hV', hEq⟩ := hE_Vinj _ hE
    have hEqV := J.D.V.hVinj_inj t (hΦt4_Vinj ⟨z₁, hz₁, rfl⟩) hV' hEq
    obtain ⟨α₁, ψ₁, r₁, u₁, hu₁, hE1, _, _, _, hr1lo, hr1hi, _, _⟩ := hΦt4_bds z₁ hz₁
    obtain ⟨y_pre, _, hE2, hy_gt, _, _⟩ := cdx25p1_wideExit_ellipse_bound hp hμ0 hμ_le hd hd_le sgn hz'
    rw [hE1, hE2] at hEqV
    have hn := congrArg (fun x => ‖torusThickInvV x‖) hEqV
    rw [(cdx25p1_merTube_inv_coords (α := α₁) (ψ := ψ₁) hu₁ (by dsimp [r_shelf] at hr1lo; linarith [hr1lo, hδ4_μ])
      (by dsimp [r_lo] at hr1hi; linarith [hr1hi, hp.hεs_le, hp.hεt0_pos])).2.2.2,
      cdxUltra25_radialTaperTwist_radial] at hn
    dsimp only [r_lo] at hr1hi; linarith [hr1hi, hy_gt]
  -- (g) `Ascent` (`open`) vs `E`:
  have hDisj_As_E : Disjoint (Ascent.F '' cdx25B_openAnnulus) (E.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ hE
    obtain ⟨z', hz', hV', hEq⟩ := hE_Vinj _ hE
    have hEqV := J.D.V.hVinj_inj t (hΦas_Vinj ⟨z₁, ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩, rfl⟩) hV' hEq
    obtain ⟨z_pre, _, hE1, _, _, hEll⟩ := hΦas_bds z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
    obtain ⟨α, hαbd, hαth, hgt⟩ := hEll hz₁.2.1
    rw [hE1] at hEqV
    exact cdx25p1_ascent_disjoint_wideExit hp hμ0 hμ_le hd hd_le sgn
      (by linarith [hτ_tight, hτm_bd.2]) hαbd hαth hgt hz' hEqV
  -- Step 8: Chain `A_flip — C_2A — C_2BC — Turn1 — GlideMid — Turn4 — Ascent` into `A_inc`:
  have hGM_obs : Disjoint (GlideMid.F '' cdx25B_annulus) Z_obs :=
    hGM_clear_all.mono_right (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  have hGM_sph : Disjoint (GlideMid.F '' cdx25B_annulus) Z_sph_cl :=
    hGM_clear_all.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
  obtain ⟨A_inc, hAinc_in, hAinc_out, hAinc_room, hAinc_obs, hAinc_sphOpen, hAinc_open_E⟩ :=
    cdx25p1_join_seven_annuli A_flip C_2A C_2BC Turn1 GlideMid Turn4 Ascent E
      hRoom_all_open hZobs_cl hZsph_cl (Set.image_subset_range _ _)
      hAflip_C2A hC2A_C2BC
      (fun q => (hC2BC_out q).trans (congrArg F_tor (hΦt1_in q).symm))
      (fun q => congrArg F_tor ((hΦt1_out q).trans (hΦgm_in q).symm))
      (fun q => congrArg F_tor ((hΦgm_out q).trans (hΦt4_in q).symm))
      (fun q => congrArg F_tor ((hΦt4_out q).trans (hΦas_in q).symm))
      hAf_room hC2A_room hC2BC_room hT1_room hGM_room hT4_room hAs_room
      hAf_obs (Disjoint.union_right hC2A_all.1 hC2A_all.2.1) (Disjoint.union_right hC2BC_all.1 hC2BC_all.2.1)
      (Disjoint.union_right hT1_all.1 hT1_all.2.1) hGM_obs
      (Disjoint.union_right hT4_obs_pair.1 hT4_obs_pair.2) (Disjoint.union_right hAs_obs_pair.1 hAs_obs_pair.2)
      hAf_sphOpen hC2A_all.2.2 hC2BC_all.2.2 hT1_all.2.2 hGM_sph hT4_sph hAs_sph
      hDisj_Af_2A hDisj_Af_2BC hDisj_Af_T1 hDisj_Af_GM hDisj_Af_T4 hDisj_Af_As hDisj_Af_E
      hDisj_2A_2BC hDisj_2A_T1 hDisj_2A_GM hDisj_2A_T4 hDisj_2A_As hDisj_2A_E
      hDisj_2BC_T1 hDisj_2BC_GM hDisj_2BC_T4 hDisj_2BC_As hDisj_2BC_E
      hDisj_T1_GM hDisj_T1_T4 hDisj_T1_As hDisj_T1_E
      hDisj_GM_T4 hDisj_GM_As hDisj_GM_E
      hDisj_T4_As hDisj_T4_E hDisj_As_E
  -- Step 9: Feed `(Sph_body, flipW, A_inc, E)` into `Cdx25B_91.cdx25B_wide_coreEntry_of_regular_exit`!
  refine cdx25B_wide_coreEntry_of_regular_exit J.D.B x j Sph_body flipW A_inc E
    (fun q => ?_) (fun q => ?_) hE_out hAinc_open_E
    (hAinc_obs.mono_right subset_union_left) hE_open_car
    (hAinc_obs.mono_right subset_union_right) hE_exact
    hAinc_sphOpen hE_sph (hRoom_all_small.mono hAinc_room) hE_small
  · rw [hAinc_in, hAflip_in, hA'in]; rfl
  · rw [hAinc_out]
    change F_tor (Φ_as (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = E.F (handleToEuc4 q.1)
    rw [hΦas_out q, hE_in q]; rfl

end Section3PointwiseCoreEntry

section Section4UnconditionalV15Slot3AndPositiveGenus

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- On the original `(G, Sel)` under literal `V0Stage1ClearV3_ClosedLoc` and all-Case-A `Sel`,
builds ONE concrete selected wide Case-A body `D` carrying BOTH `Nonempty (R2BSub25ChildAShellSpecV3 D.Body)`
AND all genuine `ChildB` core-entry caps `∀ x j, CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)`. -/
theorem cdx25p1_exists_sameBody_specV3_and_allChildB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      ∀ x (j : Fin (D.B.branch x).g),
        CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j) := by
  obtain ⟨J⟩ := cdx25p1_exists_jointMeridianReservedBody Qv hLift hFull outCaps probe S1 hClear sep G Sel hCaseA
  exact ⟨J.D, J.hSpecV3, fun x j => cdx25p1_pointwise_wideCoreEntry_of_jointBody hFull probe hClear J x j⟩

/-- **UNCONDITIONAL CLOSURE OF V15 SLOT #3 (`V0D04JointCaseAR2BV3AndChildB`)**:
Discharges the 3rd slot of `Frontier_Swarm_V15` (`V0_03D_04_V15WitnessChainBridge4D` /
`Poincare4DModern/Final/Poincare4DTopological.lean`) unconditionally against literal
`V0Stage1ClearV3_ClosedLoc` and frozen `Inv2 = V0CanonicalInv2V3`! -/
theorem cdx25p1_v0d04_jointCaseAR2BV3AndChildB_uncond : V0D04JointCaseAR2BV3AndChildB := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps probe ε _hε _hεA S1 hClear sep G Sel hCaseA
  obtain ⟨D, hSpecV3, hChildB⟩ :=
    cdx25p1_exists_sameBody_specV3_and_allChildB Qv hLift hFull outCaps probe S1 hClear sep G Sel hCaseA
  exact ⟨G, Sel, D, hSpecV3, hChildB⟩

/-- **Positive-Genus Same-`D` `ChildA + ChildB` Witness (`cdx25p1_positive_genus_sameBody_childA_and_childB`)**:
Takes any legal upstream input plus an explicit puncture `p : S2BPuncIdx Sel` (explicitly separating
`p`-origin accounting from upstream positive-input construction), and produces ONE concrete
selected wide Case-A body `D` carrying:
- `0 < (D.B.branch p.1).g` (genuine positive genus at `p.1`),
- `Nonempty (R2BSub25ChildAShellSpecV3 D.Body)`,
- `Nonempty (Extra05ESub25ChildAData D.Body)` (full literal `ChildA` at `k = 0`), AND
- `∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)` (full `ChildB` on THAT SAME `D`)! -/
theorem cdx25p1_positive_genus_sameBody_childA_and_childB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ q : S2BPuncIdx Sel, (Sel.partner q.1 q.2).1.2.1.isRight = false)
    (p : S2BPuncIdx Sel) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel,
      0 < (D.B.branch p.1).g ∧
      Nonempty (R2BSub25ChildAShellSpecV3 D.Body) ∧
      Nonempty (Extra05ESub25ChildAData D.Body) ∧
      ∀ x (j : Fin (D.B.branch x).g),
        CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j) := by
  obtain ⟨D, ⟨Spec⟩, hChildB⟩ :=
    cdx25p1_exists_sameBody_specV3_and_allChildB Qv hLift hFull outCaps probe S1 hClear sep G Sel hCaseA
  have hPosG : 0 < (D.B.branch p.1).g :=
    Nat.zero_lt_of_lt (((D.B.branch p.1).puncEquiv.symm p.2).2)
  have hChildA : Nonempty (Extra05ESub25ChildAData D.Body) :=
    r2b_09d1b_sub25_childA_of_specV3 Qv hLift hFull outCaps probe hε hεA S1 hClear.1.1 sep G D.Body Spec
  exact ⟨D, hPosG, ⟨Spec⟩, hChildA, hChildB⟩

end Section4UnconditionalV15Slot3AndPositiveGenus

#print axioms cdx25p1_pointwise_wideCoreEntry_of_jointBody
#print axioms cdx25p1_exists_sameBody_specV3_and_allChildB
#print axioms cdx25p1_v0d04_jointCaseAR2BV3AndChildB_uncond
#print axioms cdx25p1_positive_genus_sameBody_childA_and_childB

end Poincare4DModern.Core
