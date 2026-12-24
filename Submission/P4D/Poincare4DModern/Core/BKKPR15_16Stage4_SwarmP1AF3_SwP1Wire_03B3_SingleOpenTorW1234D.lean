/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B2_UpperLinkOpenTor4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_08D_LinkBEndToEndPoleAndFlankJoin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Single-Index `W1/W2/W3` Exit-Rim → Donor-Pole Direct Splice (`SwP1Wire_03B3`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B3_SingleOpenTorW1234D`)

Compact (`≤ 26 KB`) single-index assembly of `SwP1Wire_03B1` + `SwP1Wire_03B2` delivering ALL
THREE `#463` upgrades simultaneously:
- **`W1`**: `Z_ext` only needs to avoid `K_retHalf` and `(S1.t k).torusMap j '' (modelPuncturedTorus4D \ (range torusBasisAMap ∪ range torusBasisBMap))`.
- **`W2`**: General exit angles `(θ_exit, φ_exit)` with `-π + 3/8 ≤ θ_exit ≤ 7/16`, `|φ_exit| < π - 1/4`,
  `1/2 ≤ |θ_exit| ∨ 1/2 ≤ |φ_exit|` (supporting BOTH A-partner `isB = false` and real B-partner `SwV3BGlue_06/07`).
- **`W3`**: Sharp entrance-side radial/angular separation at `s = 1` across the entire torus exterior
  (`R_v - δ_eff ≤ ‖v‖`, `0 ≤ s_dir * (exitCoord - exitAng)` on `1 < ‖v‖ < R_v + 2 * δ_eff`, and
  strict `0 <` for `1 < ‖(euc4ToEuc2Prod z).1‖`) + open seam room `V_ent` clearing `Z_allObs`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SingleOpenTorW123

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- Full injectivity `(θ₁, φ₁, v₁) = (θ₂, φ₂, v₂)` of `torusThickMap` on `S¹ × S¹ × {‖v‖ < 2}`. -/
lemma swP1Wire03B3_torusThick_full_eq {θ₁ φ₁ v₁ θ₂ φ₂ v₂ : Euc 2}
    (hθ₁ : ‖θ₁‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (hθ₂ : ‖θ₂‖ = 1) (hφ₂ : ‖φ₂‖ = 1)
    (hv₁ : ‖v₁‖ < 2) (hv₂ : ‖v₂‖ < 2)
    (heq : torusThickMap θ₁ φ₁ v₁ = torusThickMap θ₂ φ₂ v₂) :
    θ₁ = θ₂ ∧ φ₁ = φ₂ ∧ v₁ = v₂ := by
  have hv : v₁ = v₂ := swP1Wire03_torusThick_snd_eq hθ₁ hφ₁ hθ₂ hφ₂ hv₁ hv₂ heq
  subst hv
  have h0_pos : (0 : ℝ) < 1 + (1 / 4 : ℝ) * v₁ 0 := by
    have : |v₁ 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 0).trans_lt hv₁
    linarith [(abs_lt.mp this).1]
  have h1_pos : (0 : ℝ) < 1 + (1 / 4 : ℝ) * v₁ 1 := by
    have : |v₁ 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 1).trans_lt hv₁
    linarith [(abs_lt.mp this).1]
  have hpair := congrArg euc4ToEuc2Prod heq
  unfold torusThickMap at hpair
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hpair
  exact ⟨smul_right_injective (Euc 2) h0_pos.ne' (congrArg Prod.fst hpair),
    smul_right_injective (Euc 2) h1_pos.ne' (congrArg Prod.snd hpair), rfl⟩

/-- **Single-Index `W1/W2/W3` Exit-Rim → Donor-Pole Regular Annulus
(`swP1Wire03B3_single_exitRim_to_pole_tube`)**:
General `(θ_exit, φ_exit)` (`W2`), open-torus `Z_ext` avoidance (`W1`), sharp entrance-side
radial/angular separation (`W3`), and open seam room `V_ent` clearing `Z_allObs`. -/
theorem swP1Wire03B3_single_exitRim_to_pole_tube
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    (isB sgn flipW : Bool) {θ_exit φ_exit : ℝ}
    (hθ_lo : -Real.pi + 3 / 8 ≤ θ_exit) (hθ_hi : θ_exit ≤ 7 / 16)
    (hφ_lt : |φ_exit| < Real.pi - 1 / 4)
    (hout : (1 / 2 : ℝ) ≤ |θ_exit| ∨ (1 / 2 : ℝ) ≤ |φ_exit|)
    (z_pole : ClosedD2) (hz_half : ‖z_pole.1‖ < 1 / 2)
    (hz_ret : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖z_pole.1 - (S1.C k).u m‖)
    {ρ_cap R_hi_cap : ℝ} (hρcap : 0 < ρ_cap) (hRhicap : 1 < R_hi_cap)
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hZext_retHalf : Disjoint ((S1.B.base k).F (S1.ρ k) '' (euc2ProdToEuc4 ''
      ({u : Euc 2 | ‖u‖ < 1 / 2 ∧ ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖u - (S1.C k).u m‖} ×ˢ ClosedD2))) Z_ext)
    (hZext_torOpen : Disjoint ((S1.t k).torusMap j ''
      (modelPuncturedTorus4D \ (Set.range torusBasisAMap ∪ Set.range torusBasisBMap))) Z_ext) :
    let Φ_B := (S1.B.base k).F (S1.ρ k)
    let s_dir : ℝ := if sgn then 1 else -1
    let exitAng : ℝ := if isB then θ_exit else φ_exit
    let Z_allObs : Set M :=
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪
          Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪ Z_ext
    ∃ (A_full : Cdx25B2RegularAnnulus M) (b_pole : Bool) (R_v δ_eff q_eff ρ_eff R_hi : ℝ)
      (V_ent : Set M),
      1 < R_v - δ_eff ∧ R_v + 2 * δ_eff < 9 / 8 ∧ 0 < δ_eff ∧ 0 < q_eff ∧
      0 < ρ_eff ∧ ρ_eff ≤ ρ_cap ∧ 1 < R_hi ∧ R_hi < min (9 / 8) R_hi_cap ∧
      IsOpen V_ent ∧ A_full.F '' cdx25B_annulus ⊆ V_ent ∧ Disjoint V_ent Z_allObs ∧
      (∀ q : attachingRegion,
        A_full.F (handleToEuc4 q.1) =
          (S1.t k).torusMap j
            (if isB then
              torusThickMap (rotAngle2D θ_exit torusBaseE0)
                (rotAngle2D (q_eff * q.1.2.1 0) (rotAngle2D φ_exit torusBaseE0))
                ((R_v + δ_eff * q.1.2.1 1) • q.1.1.1)
            else
              torusThickMap (rotAngle2D (q_eff * q.1.2.1 0) (rotAngle2D θ_exit torusBaseE0))
                (rotAngle2D φ_exit torusBaseE0)
                ((R_v + δ_eff * q.1.2.1 1) • q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_full.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          Φ_B (euc2ProdToEuc4 (z_pole.1 + ρ_eff • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_hi • q.1.1.1))) ∧
      Disjoint (A_full.F '' cdx25B_annulus) Z_allObs ∧
      (∀ a v : Euc 2, |a 0| < Real.pi → |a 1| < Real.pi →
        (1 / 16 : ℝ) ≤ ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
        1 < ‖v‖ →
        (‖v‖ < R_v - δ_eff →
          (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
            A_full.F '' cdx25B_annulus) ∧
        (‖v‖ < R_v + 2 * δ_eff →
          s_dir * ((if isB then a 0 else a 1) - exitAng) < 0 →
          (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
            A_full.F '' cdx25B_annulus) ∧
        (‖v‖ < R_v + 2 * δ_eff →
          s_dir * ((if isB then a 0 else a 1) - exitAng) ≤ 0 →
          ∀ z ∈ cdx25B_annulus, 1 < ‖(euc4ToEuc2Prod z).1‖ →
            A_full.F z ≠ (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))))) := by
  intro Φ_B s_dir exitAng Z_allObs
  -- 1. Open-torus upper link & retained-base factory (`SwP1Wire_03B2`):
  obtain ⟨a_tgt, r_tor, r_Abase, ε_cross', R_3, R_4, A_base,
    ht0, ht1, ht_out, hrtor0, hrAb0, hεc'0, hεc'8, hR3_gt1, hR3_lt_R4, hR4_lt,
    hrtor_inj, hrAb_sub, hAbase_cl, hAbase_disj_tor, hAbase_clear, hMkUpper⟩ :=
    swP1Wire03B2_upperLink_and_base_openTor (sep := sep) hCar hClear H k j hpar flipW
      z_pole hz_half hz_ret hρcap hRhicap hZext_cl hZext_retHalf hZext_torOpen
  -- 2. General-angle Euclidean bridge & compact `K_ang ⊆ (-(π-1/8), π-1/8)²` (`SwP1Wire_03B1`):
  obtain ⟨K_ang, _, q_max, δ_max, hKang_cpt, _, hqm0, hδm0, _, hKang_good, hBridge_euc⟩ :=
    swP1Wire03B_general_exitRim_to_targetAngle_euc4 isB sgn θ_exit φ_exit a_tgt
      hθ_lo hθ_hi hφ_lt hout ht0 ht1 ht_out
  -- 3. `K_ang × D²` strictly avoids `torusBasisAMap ∪ torusBasisBMap`, hence clears `Z_ext ∪ A_base` (`W1`!):
  have hKang_clear : Disjoint (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ''
      (euc2ProdToEuc4 '' (K_ang ×ˢ Metric.closedBall (0 : Euc 2) 1))) (Z_ext ∪ A_base.F '' cdx25B_annulus) := by
    have hsub_open : ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ''
        (euc2ProdToEuc4 '' (K_ang ×ˢ Metric.closedBall (0 : Euc 2) 1)) ⊆
        (S1.t k).torusMap j '' (modelPuncturedTorus4D \ (Set.range torusBasisAMap ∪ Set.range torusBasisBMap)) := by
      rintro _ ⟨_, ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩, rfl⟩
      have hg := hKang_good a ha
      let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      refine ⟨sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)), ⟨?_, ?_⟩, rfl⟩
      · exact ⟨((θ, φ), ⟨v, hv⟩), ⟨hg.2.2.1.le, trivial⟩,
          by simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ]⟩
      · exact swP1Wire03B_torAngleChart_not_mem_basisAB hg.1 hg.2.1 (mem_closedBall_zero_iff.mp hv)
    exact (hZext_torOpen.mono_left hsub_open).union_right
      (hAbase_disj_tor.mono_left (hsub_open.trans (image_mono sdiff_subset)))
  obtain ⟨V_tor, ε_tor, hVtor_open, _, hVtor_cd, hVtor_bij, hVtor_inj, hεt0, _, hIn_Vtor, hDisj_tor⟩ :=
    swP1Wire02_stage1_parTorus_v6KbB_clear_exteriorRoom (sep := sep) hFull hClear k j hpar
      K_ang hKang_cpt (fun a ha => ⟨(hKang_good a ha).1.trans (by linarith), (hKang_good a ha).2.1.trans (by linarith)⟩)
      (fun a ha => (hKang_good a ha).2.2.1) (fun a ha => (hKang_good a ha).2.2.2)
      (Z_ext ∪ A_base.F '' cdx25B_annulus) (hZext_cl.union hAbase_cl) hKang_clear
  -- 4. Choose radial shell levels + run `hMkUpper` FIRST to obtain `lam₁` directly:
  let ε_sh : ℝ := min (min ε_tor ε_cross') (min (min (r_tor / 2) (r_Abase / 2)) (R_3 - 1))
  have hεsh0 : 0 < ε_sh := lt_min (lt_min hεt0 hεc'0) (lt_min (lt_min (by positivity) (by positivity)) (by linarith))
  have hεsh_tor : ε_sh ≤ ε_tor := (min_le_left _ _).trans (min_le_left _ _)
  have hεsh_ec' : ε_sh ≤ ε_cross' := (min_le_left _ _).trans (min_le_right _ _)
  have hεsh_rtor : ε_sh ≤ r_tor / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεsh_rAb : ε_sh ≤ r_Abase / 2 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hεsh_R3 : ε_sh ≤ R_3 - 1 := (min_le_right _ _).trans (min_le_right _ _)
  let R_v : ℝ := 1 + 3 * ε_sh / 16
  let δ_r : ℝ := min (min (ε_sh / 32) (1 / 16)) δ_max
  have hδr0 : 0 < δ_r := lt_min (lt_min (by positivity) (by norm_num)) hδm0
  have hδr_sh : δ_r ≤ ε_sh / 32 := (min_le_left _ _).trans (min_le_left _ _)
  let R_1a : ℝ := R_v + 2 * δ_r
  let R_1 : ℝ := 1 + 5 * ε_sh / 16
  let R_2 : ℝ := 1 + ε_sh / 2
  have hR1a_lt_R1 : R_1a < R_1 := by dsimp only [R_1a, R_1, R_v]; linarith
  have hR1_lt_R2 : R_1 < R_2 := by dsimp only [R_1, R_2]; linarith
  have hR2_le_ec' : R_2 ≤ 1 + ε_cross' := by dsimp only [R_2]; linarith
  have hR2_lt_R3 : R_2 < R_3 := by dsimp only [R_2]; linarith
  -- Build bijective `L_turn` matching `swP1Wire03B_general_exitRim_to_targetAngle_euc4`'s `s = 3/2` frame:
  let L_turn : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if isB then
          if i = 0 then (-s_dir * (δ_r / 8)) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)
          else q_max • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
        else
          if i = 0 then q_max • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
          else (-s_dir * (δ_r / 8)) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ))
  have hsdir_sq : s_dir ^ 2 = 1 := by dsimp only [s_dir]; cases sgn <;> norm_num
  have hLt_apply : ∀ v : Euc 2, L_turn v =
      if isB then WithLp.toLp 2 ![-s_dir * (δ_r / 8) * v 1, q_max * v 0]
      else WithLp.toLp 2 ![q_max * v 0, -s_dir * (δ_r / 8) * v 1] := fun v => by
    cases isB <;> (ext i; fin_cases i <;> simp [L_turn, mul_assoc])
  have hLt_bij : Function.Bijective L_turn := by
    have h1 : q_max ≠ 0 := hqm0.ne'; have h2 : δ_r / 8 ≠ 0 := by positivity
    have hs : -s_dir ≠ 0 := by dsimp only [s_dir]; cases sgn <;> norm_num
    have hinj : Function.Injective L_turn := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have h0 := congrArg (fun x : Euc 2 => x 0) hv; have h1' := congrArg (fun x : Euc 2 => x 1) hv
      rw [hLt_apply] at h0 h1'; simp only [PiLp.zero_apply] at h0 h1'
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
        ext i; fin_cases i
        · exact (mul_eq_zero.mp h0).resolve_left h1
        · exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero hs h2)
      · simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1'
        ext i; fin_cases i
        · exact (mul_eq_zero.mp h1').resolve_left h1
        · exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hs h2)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨b_pole, lam₁, ρ_eff, A_link, A_base_thin,
    hlam₁0, hlam₁_le1, hρeff0, hρeff_le, hAbt_sub, hAlink_in, hSeam23, hAbt_out,
    hAlink_clear, hDisj23, hAlink_rad⟩ :=
    hMkUpper L_turn hLt_bij (by dsimp only [R_1]; linarith) hR1_lt_R2 hR2_le_ec' hR2_lt_R3
  -- 5. Build `A_euc0` directly with sharp `q_eff := lam₁ * q_max`, `δ_eff := lam₁ * (δ_r / 8)` (ZERO precomp on `B_shell`!):
  let q_eff : ℝ := lam₁ * q_max
  let δ_eff : ℝ := lam₁ * (δ_r / 8)
  have hqeff0 : 0 < q_eff := mul_pos hlam₁0 hqm0
  have hδeff0 : 0 < δ_eff := mul_pos hlam₁0 (by positivity)
  have h2δeff_le : 2 * δ_eff ≤ δ_r / 4 := by dsimp only [δ_eff]; nlinarith
  obtain ⟨A_euc0, hAe0_in, hAe0_out, hAe0_bd⟩ := hBridge_euc
    (R_v := R_v) (δ_r := δ_r) (q₁ := q_eff) (δ_qb := δ_eff) (R_hi := R_1a)
    (by dsimp only [R_v]; linarith)
    (by dsimp only [R_1a]; linarith)
    (by dsimp only [R_1a, R_v]; linarith)
    hδr0 (le_min ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _))
    hqeff0 (mul_le_of_le_one_left hqm0.le hlam₁_le1)
    hδeff0 (mul_le_of_le_one_left (by positivity) hlam₁_le1)
  let L_lam : Euc 2 →L[ℝ] Euc 2 := lam₁ • L_turn
  have hLlam_bij : Function.Bijective L_lam := by
    have hinj : Function.Injective L_lam := fun u v h => by
      have : L_turn u = L_turn v := smul_right_injective (Euc 2) hlam₁0.ne' h
      exact hLt_bij.1 this
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hLlam_eq : ∀ v : Euc 2, L_lam v =
      if isB then WithLp.toLp 2 ![-s_dir * δ_eff * v 1, q_eff * v 0]
      else WithLp.toLp 2 ![q_eff * v 0, -s_dir * δ_eff * v 1] := fun v => by
    change lam₁ • L_turn v = _; rw [hLt_apply]
    cases isB <;> (ext i; fin_cases i <;> simp [q_eff, δ_eff] <;> ring)
  obtain ⟨A_buf, hBuf_in, hBuf_out, hBuf_bd⟩ := swP1Wire03_pureRadial_euc4 a_tgt L_lam hLlam_bij
    (by dsimp only [R_1a, R_v]; linarith) hR1a_lt_R1
  have hBuf_in_K : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_buf.F z)).1 ∈ K_ang := fun z hz => by
    let q₀ : attachingRegion := ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
    have hq_mem : euc2ProdToEuc4 ((3 / 2 : ℝ) • q₀.1.1.1, q₀.1.2.1) ∈ cdx25B_annulus :=
      cdx25B2_param_mem (by norm_num) le_rfl q₀
    have h1 := (hAe0_bd _ hq_mem).1
    rw [hAe0_out q₀, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
    rw [(hBuf_bd z hz).1, hLlam_eq]; exact h1
  have hAe0_buf_disj : Disjoint (A_euc0.F '' cdx25B_openAnnulus) (A_buf.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    by_cases hgt : 1 < ‖(euc4ToEuc2Prod z₂).1‖
    · have h1 := (hAe0_bd z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩).2.2.1
      have h2 := (hBuf_bd z₂ hz₂).2.2.2.2.1 hgt; rw [← hEq] at h1; linarith
    · have heq1 : ‖(euc4ToEuc2Prod z₂).1‖ = 1 := le_antisymm (not_lt.mp hgt) hz₂.1
      obtain ⟨q, rfl⟩ := cdx25B2_at_radius 1 zero_lt_one heq1 hz₂.2.2
      have hq_mem : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
        cdx25B2_param_mem (by norm_num) le_rfl q
      have hEq' : A_euc0.F z₁ = A_euc0.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) := by
        rw [← hEq, show euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1) = handleToEuc4 q.1 by simp [handleToEuc4],
          hBuf_in q, hAe0_out q, hLlam_eq]
      have hz_eq := A_euc0.hinj ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩ hq_mem hEq'
      have hn := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hz_eq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
        mem_sphere_zero_iff_norm.mp q.2, mul_one] at hn
      linarith [hz₁.2.1]
  -- 6. Closed obstacle `Z_allObs`, compact entrance-shell barrier `K_tor_shell`, and tightened `V_eb` (`R_v + δ_r / 4 < ‖v‖`):
  have hZM1_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    rw [Set.iUnion_union_distrib]
    exact (((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed).union
      (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
        fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
  have hZallObs_cl : IsClosed Z_allObs :=
    ((((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun m =>
        (S1.T m).stage.toThickened.isCompact_thickening.isClosed).union
      Qv.Q.S.isClosed_obstacleW).union hZM1_cl).union (bdyV2_v6StepDKbB_isClosed Qv) |>.union hZext_cl
  have hThick_of_rad : ∀ {θ φ : BoundaryS1} {v : Euc 2},
      (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 + ε_sh →
      torusThickMap θ.1 φ.1 v ∈ Metric.thickening (min r_tor r_Abase) modelPuncturedTorus4D := fun {θ φ v} hQ hv => by
    by_cases hv1 : ‖v‖ ≤ 1
    · exact Metric.self_subset_thickening (lt_min hrtor0 hrAb0) modelPuncturedTorus4D
        ⟨((θ, φ), ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hQ, trivial⟩, rfl⟩
    · push Not at hv1
      have hvpos : 0 < ‖v‖ := by linarith
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv₀1 : ‖v₀‖ = 1 := by
        dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ.1 φ.1 v₀,
        ⟨((θ, φ), ⟨v₀, mem_closedBall_zero_iff.mpr hv₀1.le⟩), ⟨hQ, trivial⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hdiff : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀ =
          euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 - v₀ 0)) • θ.1, ((1 / 4 : ℝ) * (v 1 - v₀ 1)) • φ.1) := by
        unfold torusThickMap; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4] <;> ring
      have hsq : ‖torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀‖ ^ 2 = (1 / 16 : ℝ) * ‖v - v₀‖ ^ 2 := by
        rw [hdiff, swP1Wire03_norm_sq_euc2Prod, norm_smul, norm_smul,
          mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp φ.2, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
      have hvd : ‖v - v₀‖ ≤ ε_sh := by
        dsimp only [v₀]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
          sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']; linarith
      have hmin : ε_sh ≤ min r_tor r_Abase / 2 := by
        rcases le_total r_tor r_Abase with hle | hle
        · rw [min_eq_left hle]; exact hεsh_rtor
        · rw [min_eq_right hle]; exact hεsh_rAb
      nlinarith only [hsq, hvd, hmin, lt_min hrtor0 hrAb0, norm_nonneg (v - v₀),
        norm_nonneg (torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀)]
  let P_shell : Set ((BoundaryS1 × BoundaryS1) × Euc 2) :=
    {p | (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 ∧ ‖p.2‖ ≤ R_v + δ_r / 4}
  let f_shell : (BoundaryS1 × BoundaryS1) × Euc 2 → Euc4 := fun p => torusThickMap p.1.1.1 p.1.2.1 p.2
  have hf_shell_cont : Continuous f_shell := by
    unfold f_shell torusThickMap
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
        ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  have hPshell_cpt : IsCompact P_shell := by
    let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    refine ((isCompact_univ : IsCompact (Set.univ : Set (BoundaryS1 × BoundaryS1))).prod
      (isCompact_closedBall (0 : Euc 2) (R_v + δ_r / 4))).of_isClosed_subset ?_
        fun p hp => ⟨trivial, mem_closedBall_zero_iff.mpr hp.2⟩
    refine (isClosed_le continuous_const
      ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub continuous_const).norm.pow 2))).inter
      (isClosed_le continuous_snd.norm continuous_const)
  have hShell_in_thick : f_shell '' P_shell ⊆ Metric.thickening (min r_tor r_Abase) modelPuncturedTorus4D := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv⟩, rfl⟩
    exact hThick_of_rad hQ (hv.trans (by dsimp only [R_v]; linarith))
  let K_tor_shell : Set M := (S1.t k).torusMap j '' (f_shell '' P_shell)
  have hKshell_cl : IsClosed K_tor_shell :=
    ((hPshell_cpt.image hf_shell_cont).image_of_continuousOn
      (((S1.t k).htor_cd j).continuousOn.mono
        (hShell_in_thick.trans ((Metric.thickening_mono (min_le_right _ _) _).trans (hrAb_sub.trans inter_subset_left))))).isClosed
  have hKshell_disj_Abase : Disjoint K_tor_shell (A_base.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩
    exact (hrAb_sub (Metric.thickening_mono (min_le_right _ _) _ (hShell_in_thick hw))).2
  have hKshell_disj_Alink : Disjoint K_tor_shell (A_link.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro y ⟨w₁, ⟨⟨⟨θ₁, φ₁⟩, v₁⟩, ⟨hQ₁, hv₁⟩, rfl⟩, rfl⟩ hyL
    obtain ⟨w₂, hw₂_th, hEq2, θ₂, φ₂, v₂, hθ₂, hφ₂, hv₂_ge, hv₂_lt2, rfl⟩ := hAlink_rad _ hyL
    have hw₁_th : torusThickMap θ₁.1 φ₁.1 v₁ ∈ Metric.thickening r_tor modelPuncturedTorus4D :=
      Metric.thickening_mono (min_le_left _ _) _ (hThick_of_rad hQ₁ (hv₁.trans (by dsimp only [R_v]; linarith)))
    have hweq := hrtor_inj hw₁_th hw₂_th hEq2.symm
    have hv_eq := swP1Wire03_torusThick_snd_eq
      (mem_sphere_zero_iff_norm.mp θ₁.2) (mem_sphere_zero_iff_norm.mp φ₁.2) hθ₂ hφ₂
      (hv₁.trans_lt (by dsimp only [R_v]; linarith)) hv₂_lt2 hweq
    rw [hv_eq] at hv₁; dsimp only [R_1, R_v] at hv₁ hv₂_ge; linarith
  have hTorAngle_cont : Continuous sub24Prot_torAngleChart := by
    have hrot : ∀ i : Fin 2, Continuous (fun w : Euc4 => rotAngle2D ((euc4ToEuc2Prod w).1 i) torusBaseE0) := fun i => by
      have hEq : (fun w : Euc4 => rotAngle2D ((euc4ToEuc2Prod w).1 i) torusBaseE0) =
          fun w => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos ((euc4ToEuc2Prod w).1 i), Real.sin ((euc4ToEuc2Prod w).1 i)] := by
        funext w; ext idx; fin_cases idx <;> simp [rotAngle2D_torusBaseE0]
      rw [hEq]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun idx => by
        fin_cases idx
        · exact Real.continuous_cos.comp ((EuclideanSpace.proj i).continuous.comp euc4FstCLM.continuous)
        · exact Real.continuous_sin.comp ((EuclideanSpace.proj i).continuous.comp euc4FstCLM.continuous))
    unfold sub24Prot_torAngleChart torusThickMap
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp euc4SndCLM.continuous))).smul (hrot 0)).prodMk
        ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp euc4SndCLM.continuous))).smul (hrot 1)))
  let V_eb : Set Euc4 :=
    V_tor ∩ {w : Euc4 | R_v + δ_r / 4 < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_1} ∩
      sub24Prot_torAngleChart ⁻¹' Metric.thickening r_tor modelPuncturedTorus4D ∩
      (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ⁻¹' (Z_allObs ∪ A_base.F '' cdx25B_annulus)ᶜ)
  have hVeb_open : IsOpen V_eb := by
    have h1 : IsOpen (V_tor ∩ (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ⁻¹' (Z_allObs ∪ A_base.F '' cdx25B_annulus)ᶜ)) :=
      hVtor_cd.continuousOn.isOpen_inter_preimage hVtor_open (hZallObs_cl.union hAbase_cl).isOpen_compl
    have h2 : IsOpen ({w : Euc4 | R_v + δ_r / 4 < ‖(euc4ToEuc2Prod w).2‖ ∧ ‖(euc4ToEuc2Prod w).2‖ < R_1} ∩
        sub24Prot_torAngleChart ⁻¹' Metric.thickening r_tor modelPuncturedTorus4D) :=
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const)).inter
        (Metric.isOpen_thickening.preimage hTorAngle_cont)
    convert h1.inter h2 using 1; ext w; simp only [V_eb, mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
  have hK_clear_Zall : ∀ a ∈ K_ang, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_tor →
      ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) (euc2ProdToEuc4 (a, v)) ∉ Z_allObs ∪ A_base.F '' cdx25B_annulus := by
    intro a ha v hv1 hv2 hbad
    have hm : ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) (euc2ProdToEuc4 (a, v)) ∈
        ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ''
          (euc2ProdToEuc4 '' (K_ang ×ˢ {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_tor})) :=
      ⟨euc2ProdToEuc4 (a, v), ⟨(a, v), ⟨ha, hv1, hv2⟩, rfl⟩, rfl⟩
    refine Set.disjoint_left.mp hDisj_tor hm ?_
    rcases hbad with (((((hS1 | hW) | hM1) | hK) | hZ) | hA)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hS1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hW)))
    · rcases mem_iUnion.mp hM1 with ⟨m, hm'⟩
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hm'.imp_right Or.inr⟩)))
    · exact Or.inl (Or.inr hK)
    · exact Or.inr (Or.inl hZ)
    · exact Or.inr (Or.inr hA)
  have hTorAngle_in_thick : ∀ a ∈ K_ang, ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_sh →
      sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) ∈ Metric.thickening r_tor modelPuncturedTorus4D := fun a ha v hv => by
    let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have h := Metric.thickening_mono (min_le_left r_tor r_Abase) _ (hThick_of_rad (θ := θ) (φ := φ) (hKang_good a ha).2.2.1.le hv)
    simpa [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ] using h
  have hRoom_eb : ∀ q : attachingRegion, A_buf.F (handleToEuc4 q.1) ∈ V_eb := fun q => by
    have hm : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hR1_tor : R_1 ≤ 1 + ε_tor := by dsimp only [R_1]; linarith
    have hR1a_1 : 1 < R_1a := by dsimp only [R_1a, R_v]; linarith
    have hnv : ‖(euc4ToEuc2Prod (A_buf.F (handleToEuc4 q.1))).2‖ = R_1a := by
      rw [hBuf_in q, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith),
        mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine ⟨⟨⟨?_, by rw [hnv]; dsimp only [R_1a]; linarith, by rw [hnv]; exact hR1a_lt_R1⟩, ?_⟩, ?_⟩
    · have h1 := hIn_Vtor _ (hBuf_in_K _ hm) (euc4ToEuc2Prod (A_buf.F (handleToEuc4 q.1))).2 (by rw [hnv]; linarith)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · have h1 := hTorAngle_in_thick _ (hBuf_in_K _ hm) (euc4ToEuc2Prod (A_buf.F (handleToEuc4 q.1))).2
        (by rw [hnv]; dsimp only [R_1a, R_v]; linarith)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · have h1 := hK_clear_Zall _ (hBuf_in_K _ hm) (euc4ToEuc2Prod (A_buf.F (handleToEuc4 q.1))).2
        (by rw [hnv]; exact hR1a_1) (by rw [hnv]; linarith)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
  obtain ⟨A_euc, hAe_in, hAe_out, hAe_sub, hAe_subO⟩ := cdx25B2_join_annuli A_euc0 A_buf hVeb_open
    (fun q => by rw [hAe0_out q, hBuf_in q, hLlam_eq]) hAe0_buf_disj hRoom_eb
  have hR1_tor : R_1 ≤ 1 + ε_tor := by dsimp only [R_1]; linarith
  have hR1_sh : R_1 ≤ 1 + ε_sh := by dsimp only [R_1]; linarith
  have hAe_sub_Vtor : A_euc.F '' cdx25B_annulus ⊆ V_tor := by
    rintro w hw; rcases hAe_sub hw with (⟨z₁, hz₁, rfl⟩ | hV) | ⟨z₂, hz₂, rfl⟩
    · have h1 := hIn_Vtor _ (hAe0_bd z₁ hz₁).1 _ ((hAe0_bd z₁ hz₁).2.2.1.trans (hR1a_lt_R1.le.trans hR1_tor))
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · exact hV.1.1.1
    · have h1 := hIn_Vtor _ (hBuf_in_K z₂ hz₂) _ ((hBuf_bd z₂ hz₂).2.2.2.1.trans hR1_tor)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
  have hAe_rad_le : ∀ z ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ ≤ R_1 := fun z hz => by
    rcases hAe_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; exact (hAe0_bd z₁ hz₁).2.2.1.trans hR1a_lt_R1.le
    · exact hV.1.1.2.2.le
    · rw [← hEq]; exact (hBuf_bd z₂ hz₂).2.2.2.1
  have hAe_open_lt : ∀ z ∈ cdx25B_openAnnulus, ‖(euc4ToEuc2Prod (A_euc.F z)).2‖ < R_1 := fun z hz => by
    rcases hAe_subO ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; exact (hAe0_bd z₁ hz₁).2.2.1.trans_lt hR1a_lt_R1
    · exact hV.1.1.2.2
    · rw [← hEq]; exact (hBuf_bd z₂ ⟨hz₂.1, hz₂.2.1.le, hz₂.2.2⟩).2.2.2.2.2 hz₂
  have hAe_sub_thick : ∀ z ∈ cdx25B_annulus, sub24Prot_torAngleChart (A_euc.F z) ∈ Metric.thickening r_tor modelPuncturedTorus4D := fun z hz => by
    rcases hAe_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; have h1 := hTorAngle_in_thick _ (hAe0_bd z₁ hz₁).1 _
        ((hAe0_bd z₁ hz₁).2.2.1.trans (hR1a_lt_R1.le.trans hR1_sh))
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · exact hV.1.2
    · rw [← hEq]; have h1 := hTorAngle_in_thick _ (hBuf_in_K z₂ hz₂) _ ((hBuf_bd z₂ hz₂).2.2.2.1.trans hR1_sh)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
  let B_shell : Cdx25B2RegularAnnulus M :=
    cdx25B2_postcomp_regular A_euc hVtor_open hVtor_cd hVtor_bij hVtor_inj hAe_sub_Vtor
  have hBshell_clear : Disjoint (B_shell.F '' cdx25B_annulus) (Z_allObs ∪ A_base.F '' cdx25B_annulus) := by
    have hRv_lo : 1 < R_v - δ_eff := by dsimp only [R_v]; linarith [h2δeff_le]
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
    change ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) (A_euc.F z) ∉ Z_allObs ∪ A_base.F '' cdx25B_annulus
    rcases hAe_sub ⟨z, hz, rfl⟩ with (⟨z₁, hz₁, hEq⟩ | hV) | ⟨z₂, hz₂, hEq⟩
    · rw [← hEq]; have h1 := hK_clear_Zall _ (hAe0_bd z₁ hz₁).1 _ (hRv_lo.trans_le (hAe0_bd z₁ hz₁).2.1)
        ((hAe0_bd z₁ hz₁).2.2.1.trans (hR1a_lt_R1.le.trans hR1_tor))
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
    · exact hV.2
    · rw [← hEq]; have h1 := hK_clear_Zall _ (hBuf_in_K z₂ hz₂) _ ((by dsimp only [R_1a, R_v]; linarith : 1 < R_1a).trans_le (hBuf_bd z₂ hz₂).2.2.1)
        ((hBuf_bd z₂ hz₂).2.2.2.1.trans hR1_tor)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod] at h1
  -- 7. Join `B_shell + A_link + A_base_thin` with `V₁, V₂` avoiding `K_tor_shell` (`W3`!):
  have hSeam12 : ∀ q : attachingRegion,
      B_shell.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_link.F (handleToEuc4 q.1) := fun q => by
    change (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)))) = _
    rw [hAe_out q, hBuf_out q, hAlink_in q]
    congr 2; change euc2ProdToEuc4 (a_tgt + lam₁ • L_turn q.1.2.1, _) = _
    rw [map_smul]
  have hDisj12 : Disjoint (B_shell.F '' cdx25B_openAnnulus) (A_link.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro y ⟨z₁, hz₁, rfl⟩ hyL
    have hlt1 : ‖(euc4ToEuc2Prod (A_euc.F z₁)).2‖ < R_1 := hAe_open_lt z₁ hz₁
    obtain ⟨w₂, hw₂_th, hEq2, θ₂, φ₂, v₂, hθ₂, hφ₂, hv₂_ge, hv₂_lt2, rfl⟩ := hAlink_rad _ hyL
    have hweq := hrtor_inj (hAe_sub_thick z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩) hw₂_th hEq2.symm
    have hveq := swP1Wire03_torusThick_snd_eq
      (θ₁ := rotAngle2D ((euc4ToEuc2Prod (A_euc.F z₁)).1 0) torusBaseE0)
      (φ₁ := rotAngle2D ((euc4ToEuc2Prod (A_euc.F z₁)).1 1) torusBaseE0)
      (v₁ := (euc4ToEuc2Prod (A_euc.F z₁)).2) (v₂ := v₂)
      (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
      hθ₂ hφ₂ (hlt1.trans (by dsimp only [R_1]; linarith)) hv₂_lt2
      (by simpa [sub24Prot_torAngleChart] using hweq)
    rw [hveq] at hlt1; linarith
  let V₁ : Set M := (Z_allObs ∪ A_base.F '' cdx25B_annulus ∪ K_tor_shell)ᶜ
  let V₂ : Set M := (Z_allObs ∪ K_tor_shell)ᶜ
  have hV₁_open : IsOpen V₁ := ((hZallObs_cl.union hAbase_cl).union hKshell_cl).isOpen_compl
  have hV₂_open : IsOpen V₂ := (hZallObs_cl.union hKshell_cl).isOpen_compl
  have hRoom₁ : ∀ q : attachingRegion, A_link.F (handleToEuc4 q.1) ∈ V₁ := fun q => by
    have hm1 : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hm2 : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
      cdx25B2_param_mem (by norm_num) le_rfl q
    rintro (hZA | hKs)
    · rw [← hSeam12 q] at hZA; exact Set.disjoint_left.mp hBshell_clear ⟨_, hm2, rfl⟩ hZA
    · exact Set.disjoint_left.mp hKshell_disj_Alink hKs ⟨_, hm1, rfl⟩
  have hRoom₂ : ∀ q : attachingRegion, A_base_thin.F (handleToEuc4 q.1) ∈ V₂ := fun q => by
    have hm : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    rintro (hZ | hKs)
    · exact Set.disjoint_left.mp (hAbase_clear.mono_left hAbt_sub) ⟨_, hm, rfl⟩ hZ
    · exact Set.disjoint_left.mp (hKshell_disj_Abase.mono_right hAbt_sub) hKs ⟨_, hm, rfl⟩
  have hDisj13 : Disjoint (B_shell.F '' cdx25B_annulus ∪ V₁) (A_base_thin.F '' cdx25B_annulus) :=
    ((hBshell_clear.mono_right subset_union_right).mono_right hAbt_sub).union_left
      (disjoint_compl_left.mono_right (hAbt_sub.trans (subset_union_right.trans subset_union_left)))
  obtain ⟨A_full, hFull_in, hFull_out, hFull_sub, _, _⟩ :=
    sub24_08D_join_three_regular_annuli B_shell A_link A_base_thin hV₁_open hV₂_open
      hSeam12 hSeam23 hDisj12 hDisj13 hDisj23 hRoom₁ hRoom₂
  have hFull_clear : Disjoint (A_full.F '' cdx25B_annulus) Z_allObs := by
    refine Set.disjoint_left.mpr fun y hy hbad => ?_
    rcases hFull_sub hy with (((hB | hV1) | hL) | hV2) | hAb
    · exact Set.disjoint_left.mp hBshell_clear hB (Or.inl hbad)
    · exact hV1 (Or.inl (Or.inl hbad))
    · exact Set.disjoint_left.mp hAlink_clear hL hbad
    · exact hV2 (Or.inl hbad)
    · exact Set.disjoint_left.mp (hAbase_clear.mono_left hAbt_sub) hAb hbad
  refine ⟨A_full, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_4, Z_allObsᶜ,
    by dsimp only [R_v]; linarith [h2δeff_le],
    by dsimp only [R_v]; linarith [h2δeff_le],
    hδeff0, hqeff0, hρeff0, hρeff_le, hR3_gt1.trans hR3_lt_R4, hR4_lt,
    hZallObs_cl.isOpen_compl, hFull_clear.subset_compl_right, disjoint_compl_left,
    ?_, ?_, hFull_clear, ?_⟩
  · intro q; rw [hFull_in q]
    change (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc.F (handleToEuc4 q.1))) = _
    rw [hAe_in q, hAe0_in q]
  · intro q; rw [hFull_out q, hAbt_out q]
  · -- 8. `W3` sharp entrance-side separation across the torus exterior:
    intro a v ha0 ha1 hQ hv1
    have hK_mem : ∀ hv_le : ‖v‖ ≤ R_v + δ_r / 4,
        (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∈ K_tor_shell := fun hv_le => by
      let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      exact ⟨f_shell ((θ, φ), v), ⟨((θ, φ), v), ⟨hQ, hv_le⟩, rfl⟩,
        by simp [f_shell, sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ]⟩
    have hHit_Aeuc0 : ∀ hv_lt : ‖v‖ < R_v + δ_r / 4,
        ∀ z ∈ cdx25B_annulus, A_full.F z = (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) →
        ∃ z₁ ∈ cdx25B_annulus,
          A_euc0.F z₁ = euc2ProdToEuc4 (a, v) ∧
          A_full.F z = (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc0.F z₁)) := fun hv_lt z hz hEqz => by
      have hyK := hK_mem hv_lt.le
      rcases hFull_sub ⟨z, hz, hEqz⟩ with (((⟨z_b, hz_b, hEqb⟩ | hV1) | hL) | hV2) | hAb
      · have hw_av : sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) ∈ Metric.thickening r_tor modelPuncturedTorus4D := by
          let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
          let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
          have h := Metric.thickening_mono (min_le_left r_tor r_Abase) _
            (hThick_of_rad (θ := θ) (φ := φ) hQ (hv_lt.le.trans (by dsimp only [R_v]; linarith)))
          simpa [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ] using h
        have hweq := hrtor_inj (hAe_sub_thick z_b hz_b) hw_av hEqb
        have hfull := swP1Wire03B3_torusThick_full_eq
          (θ₁ := rotAngle2D ((euc4ToEuc2Prod (A_euc.F z_b)).1 0) torusBaseE0)
          (φ₁ := rotAngle2D ((euc4ToEuc2Prod (A_euc.F z_b)).1 1) torusBaseE0)
          (v₁ := (euc4ToEuc2Prod (A_euc.F z_b)).2)
          (θ₂ := rotAngle2D (a 0) torusBaseE0) (φ₂ := rotAngle2D (a 1) torusBaseE0) (v₂ := v)
          (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
          (by rw [norm_rotAngle2D, norm_torusBaseE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])
          ((hAe_rad_le z_b hz_b).trans_lt (by dsimp only [R_1]; linarith))
          (hv_lt.trans (by dsimp only [R_v]; linarith))
          (by simpa [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4] using hweq)
        rcases hAe_sub ⟨z_b, hz_b, rfl⟩ with (⟨z₁, hz₁, hEq1⟩ | hV) | ⟨z₂, hz₂, hEq2⟩
        · have ha_K := (hAe0_bd z₁ hz₁).1
          rw [hEq1] at ha_K
          have ha0' : |(euc4ToEuc2Prod (A_euc.F z_b)).1 0| < Real.pi := (hKang_good _ ha_K).1.trans (by linarith)
          have ha1' : |(euc4ToEuc2Prod (A_euc.F z_b)).1 1| < Real.pi := (hKang_good _ ha_K).2.1.trans (by linarith)
          have heq_a : (euc4ToEuc2Prod (A_euc.F z_b)).1 = a := by
            ext idx; fin_cases idx
            · exact swP1Wire03B_rotAngle2D_inj_Ioo ha0' ha0 hfull.1
            · exact swP1Wire03B_rotAngle2D_inj_Ioo ha1' ha1 hfull.2.1
          have heq_w : A_euc0.F z₁ = euc2ProdToEuc4 (a, v) := by
            rw [hEq1, ← euc2ProdToEuc4_euc4ToEuc2Prod (A_euc.F z_b)]
            congr 1; exact Prod.ext heq_a hfull.2.2
          exact ⟨z₁, hz₁, heq_w, by rw [hEqz, heq_w]⟩
        · exfalso; have := hV.1.1.2.1; rw [hfull.2.2] at this; linarith
        · exfalso; have := (hBuf_bd z₂ hz₂).2.2.1; rw [hEq2, hfull.2.2] at this; dsimp only [R_1a] at this; linarith
      · exact absurd (Or.inr hyK) hV1
      · exact absurd hyK (Set.disjoint_right.mp hKshell_disj_Alink hL)
      · exact absurd (Or.inr hyK) hV2
      · exact absurd hyK (Set.disjoint_right.mp (hKshell_disj_Abase.mono_right hAbt_sub) hAb)
    refine ⟨?_, ?_, ?_⟩
    · rintro hv_lt ⟨z, hz, hEqz⟩
      obtain ⟨z₁, hz₁, heq_w, _⟩ := hHit_Aeuc0 (hv_lt.trans (by linarith [h2δeff_le, hδeff0])) z hz hEqz
      have hbd := (hAe0_bd z₁ hz₁).2.1
      rw [heq_w, euc4ToEuc2Prod_euc2ProdToEuc4] at hbd; linarith
    · rintro hv_lt hneg ⟨z, hz, hEqz⟩
      obtain ⟨z₁, hz₁, heq_w, _⟩ := hHit_Aeuc0 (hv_lt.trans_le (by linarith)) z hz hEqz
      have hbd := (hAe0_bd z₁ hz₁).2.2.2.1
      rw [heq_w, euc4ToEuc2Prod_euc2ProdToEuc4] at hbd
      rcases hbd with hrad | hdir
      · linarith
      · linarith
    · intro hv_lt hle z hz h1z hEqz
      obtain ⟨z₁, hz₁, heq_w, hF_eq⟩ := hHit_Aeuc0 (hv_lt.trans_le (by linarith)) z hz hEqz
      have h1_lt : 1 < ‖(euc4ToEuc2Prod z₁).1‖ := lt_of_le_of_ne hz₁.1 fun h1 => by
        let q₁ : attachingRegion :=
          ⟨(⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr h1.symm.le⟩,
            ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁.2.2⟩),
           mem_sphere_zero_iff_norm.mpr h1.symm⟩
        have hqz : handleToEuc4 q₁.1 = z₁ := by simp [handleToEuc4, q₁, euc2ProdToEuc4_euc4ToEuc2Prod]
        have hq_mem : handleToEuc4 q₁.1 ∈ cdx25B_annulus := by
          simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q₁
        have hFeq : A_full.F z = A_full.F (handleToEuc4 q₁.1) := by
          rw [hF_eq, hFull_in q₁]
          change (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc0.F z₁)) =
            (S1.t k).torusMap j (sub24Prot_torAngleChart (A_euc.F (handleToEuc4 q₁.1)))
          rw [hAe_in q₁, hqz]
        have hzEq := A_full.hinj hz hq_mem hFeq
        have hnorm := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hzEq
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, q₁, ← h1] at hnorm
        linarith
      have hbd := (hAe0_bd z₁ hz₁).2.2.2.2 h1_lt
      rw [heq_w, euc4ToEuc2Prod_euc2ProdToEuc4] at hbd
      rcases hbd with hrad | hdir
      · linarith
      · linarith

end SingleOpenTorW123

#print axioms swP1Wire03B3_torusThick_full_eq
#print axioms swP1Wire03B3_single_exitRim_to_pole_tube

end Poincare4DModern.Core
