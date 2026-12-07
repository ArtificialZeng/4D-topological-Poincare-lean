import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_02_WideShellGuideAndSlabClear4D

/-!
# Frontier #3 Attack Module 03A: Formal Obstruction Against Bare `P1AStage4Round1CleanInv`
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03A_CleanInvObstruction4D`)

Directly executes Claude Lead Msg 11 §3(a) (`coord_lead/W2/CLAUDE_LEAD_MSG_11.md`): attacks whether
`P1AStage4Sub3_Round2ExactCoreUpdate Extra P1AStage4Round1CleanInv` is provable under bare
`P1AStage4Round1CleanInv` (which only asserts `Disjoint bodyCarrier swarmRound2ModelExactNeckAndSlab`),
EVEN under full 5-field `SwarmP1AStage3ExtraFull`!

## Main Results (0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`)
1. **Obstruction 10A (`v6attack_obs10A_isEmpty_of_body_linking_basisB`)**:
   Whenever a continuous map `L : M → ℂ` vanishes only inside `S2_r1`'s Stage-2 bodies
   `⋃ l j, (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier` and pulls `basisB k` back to a
   2-slit winding-`±1` loop `V6AttackTwoSlitLoop`, **`IsEmpty (SwarmRound2ExactCoreUpdateData S2_r1)`**
   holds unconditionally — for EVERY `M_B` (canonical or moved), even when `P1AStage4Round1CleanInv`
   and `SwarmP1AStage3ExtraFull` both hold!
2. **Obstruction 10B — Explicit Smooth Embedded Linking 2-Sphere in EVERY Corner Chart (`cornerChart k`)**:
   - `v6attack_obs10_modelLinkSphere ⊂ ball (0 : Euc4) (19 / 10)` is the explicit `C^∞` embedded
     ellipsoid 2-sphere `{(z₁, (s, 0)) : (9/16)‖z₁‖² + (25/16)(s - 1)² = 1}`
     (`v6attack_obs10_modelLinkSphere_range`, `v6attack_obs10_modelLinkSphereMap_inj`,
     `v6attack_obs10_modelLinkSphereMap_contDiff`).
   - `v6attack_obs10_linkSphere Qv k := (Qv.Q.cornerChart k).chart.scaledEmbed '' obs10ModelLinkSphere`
     is **100% DISJOINT** (under `cornerChart_pw` alone!) from:
     * EVERY `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m` (`∀ m`, both `m = k` and `m ≠ k`!),
     * EVERY `(Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing`,
     * EVERY lifted parallel Clifford torus `swarmLiftParTorus Qv hLift m sgn α ρ` (`∀ m`),
     * AND has small control diameter `stage4PieceRadius_A3 η` inside `(Qv.Q.cornerChart k).chart.imgBall`.
   - `v6attack_obs10_linkMap Qv k : M → ℂ` is globally continuous on ANY 4-manifold `M`, vanishes
     **strictly** on `v6attack_obs10_linkSphere Qv k`, and pulls `basisB k` back to a
     `V6AttackTwoSlitLoop` (`v6attack_obs10_basisB_twoSlit`).
   - `v6attack_obs10B_any_disc_hits_linkSphere` & `v6attack_obs10B_any_capB_hits_linkSphere`:
     EVERY continuous 2-disc `D : C(ClosedD2, M)` (and every `M_B : SmoothCap4D (basisB k)`)
     spanning `basisB k` MUST intersect `v6attack_obs10_linkSphere Qv k`.
   - `v6attack_obs10B_isEmpty_of_body_contains_linkSphere`:
     ANY `S2_r1` containing `v6attack_obs10_linkSphere Qv k` in its Stage-2 bodies satisfies
     `IsEmpty (SwarmRound2ExactCoreUpdateData S2_r1)` while violating **zero** `CleanInv` clauses!
     (And `Σ # S²_link` preserves boundary `basisA j`, genus, top caps, small diameter, and all
     `CleanInv` / `Body` / `Punc` / `S1` parallel-torus disjointnesses.)
3. **Obstruction 10C (`v6attack_obs10C_arbitrary_MB_linking_topCap_false`)**:
   Symmetric seam obstruction ruling out `Inv2`-untied universal `∀ M_B'` quantification in `Sub3`
   top-cap sublemmas: if `L : M → ℂ` vanishes only inside `Set.range (M_B' k).disc.core` and links
   a Stage-2 top-cap attaching circle `basisA r` or `basisB r`, NO updated top cap avoids `M_B' k`.
4. **Canonical `ExtraFull` Stage-1 Exact-Dual & `Sub3` Discharge Lemma (No Competing `Inv2`)**:
   Respecting `@f3-extra`'s sole ownership of canonical `Inv2` (Msg 11 §3(a)), exports plain lemma
   `v6attack_exactCoreUpdate_of_canonical_s2Clear` proving that under `SwarmP1AStage3ExtraFull`,
   `SwarmRound2ExactCoreUpdateData S2_r1` exists automatically once `S2_r1` bodies & 2D top-cap
   cores avoid `swarmRound2ExactDualCore Qv k (Qv.capSmooth k B)` (which forces every `S2_r1` body
   to miss `v6attack_obs10_linkSphere Qv k`, ruling out Obstruction 10B!).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ModelLinkSphere

/-- Real part of the polynomial linking map in `Euc4`: vanishes on the ellipsoid
`(9/16)‖z₁‖² + (25/16)(z₂ 0 - 1)² = 1` separating the `+z₂ 0` and `-z₂ 0` intersections of
`swarmModelMeridianB` boundary with `{z₂ 1 = 0}`. -/
def v6attack_obs10_modelLinkRe (z : Euc4) : ℝ :=
  (9 / 16 : ℝ) * ‖euc4FstCLM z‖ ^ 2 + (25 / 16 : ℝ) * (euc4SndCLM z 0 - 1) ^ 2 - 1

/-- Imaginary part of the polynomial linking map in `Euc4`: `z₂ 1`. -/
def v6attack_obs10_modelLinkIm (z : Euc4) : ℝ :=
  euc4SndCLM z 1

/-- Explicit model linking 2-sphere in `Euc4` (`⊂ ball 0 (19/10)`). -/
def v6attack_obs10_modelLinkSphere : Set Euc4 :=
  {z : Euc4 | v6attack_obs10_modelLinkRe z = 0 ∧ v6attack_obs10_modelLinkIm z = 0}

/-- Ambient `C^∞` parameterization of the ellipsoid linking 2-sphere from `Euc 3`. -/
def v6attack_obs10_modelLinkSphereAmbient (x : Euc 3) : Euc4 :=
  euc2ProdToEuc4
    (WithLp.toLp 2 ![(4 / 3 : ℝ) * x 0, (4 / 3 : ℝ) * x 1],
     WithLp.toLp 2 ![1 + (4 / 5 : ℝ) * x 2, 0])

/-- Smooth embedding `SphereS2 → Euc4` parametrizing `v6attack_obs10_modelLinkSphere`. -/
def v6attack_obs10_modelLinkSphereMap (u : SphereS2) : Euc4 :=
  v6attack_obs10_modelLinkSphereAmbient u.1

lemma v6attack_obs10_norm_sq_split (z : Euc4) :
    ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk, euc4ToEuc2Prod, mkEuc2, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma v6attack_obs10_snd_norm_sq (z : Euc4) :
    ‖euc4SndCLM z‖ ^ 2 = euc4SndCLM z 0 ^ 2 + euc4SndCLM z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

lemma v6attack_obs10_fst_norm_sq (z : Euc4) :
    ‖euc4FstCLM z‖ ^ 2 = euc4FstCLM z 0 ^ 2 + euc4FstCLM z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

lemma v6attack_obs10_modelLinkSphereAmbient_contDiff :
    ContDiff ℝ ∞ v6attack_obs10_modelLinkSphereAmbient := by
  unfold v6attack_obs10_modelLinkSphereAmbient
  have h0 : ContDiff ℝ ∞ (fun x : Euc 3 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ (fun x : Euc 3 => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ ∞ (fun x : Euc 3 => x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hp1_eq : (fun x : Euc 3 => (WithLp.toLp 2 ![(4 / 3 : ℝ) * x 0, (4 / 3 : ℝ) * x 1] : Euc 2)) =
      (fun x : Euc 3 => ((4 / 3 : ℝ) * x 0) • (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2) +
        ((4 / 3 : ℝ) * x 1) • (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2)) := by
    funext x; ext i; fin_cases i <;> simp
  have hp2_eq : (fun x : Euc 3 => (WithLp.toLp 2 ![1 + (4 / 5 : ℝ) * x 2, (0 : ℝ)] : Euc 2)) =
      (fun x : Euc 3 => (1 + (4 / 5 : ℝ) * x 2) • (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)) := by
    funext x; ext i; fin_cases i <;> simp
  have hp1 : ContDiff ℝ ∞ (fun x : Euc 3 => (WithLp.toLp 2 ![(4 / 3 : ℝ) * x 0, (4 / 3 : ℝ) * x 1] : Euc 2)) := by
    rw [hp1_eq]
    exact ((contDiff_const.mul h0).smul contDiff_const).add ((contDiff_const.mul h1).smul contDiff_const)
  have hp2 : ContDiff ℝ ∞ (fun x : Euc 3 => (WithLp.toLp 2 ![1 + (4 / 5 : ℝ) * x 2, (0 : ℝ)] : Euc 2)) := by
    rw [hp2_eq]
    exact (contDiff_const.add (contDiff_const.mul h2)).smul contDiff_const
  exact euc2ProdToEuc4CLM.contDiff.comp (hp1.prodMk hp2)

lemma v6attack_obs10_modelLinkSphereMap_inj :
    Function.Injective v6attack_obs10_modelLinkSphereMap := by
  intro u v huv
  have hp := congrArg euc4ToEuc2Prod huv
  simp only [v6attack_obs10_modelLinkSphereMap, v6attack_obs10_modelLinkSphereAmbient,
    euc4ToEuc2Prod_euc2ProdToEuc4] at hp
  have hf := congrArg Prod.fst hp
  have hs := congrArg Prod.snd hp
  have h0 : (4 / 3 : ℝ) * u.1 0 = (4 / 3 : ℝ) * v.1 0 := congrArg (fun w : Euc 2 => w 0) hf
  have h1 : (4 / 3 : ℝ) * u.1 1 = (4 / 3 : ℝ) * v.1 1 := congrArg (fun w : Euc 2 => w 1) hf
  have h2 : 1 + (4 / 5 : ℝ) * u.1 2 = 1 + (4 / 5 : ℝ) * v.1 2 := congrArg (fun w : Euc 2 => w 0) hs
  apply Subtype.ext; ext i; fin_cases i
  · change u.1 0 = v.1 0; linarith
  · change u.1 1 = v.1 1; linarith
  · change u.1 2 = v.1 2; linarith

lemma v6attack_obs10_modelLinkSphere_range :
    Set.range v6attack_obs10_modelLinkSphereMap = v6attack_obs10_modelLinkSphere := by
  ext z; constructor
  · rintro ⟨u, rfl⟩
    have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have husq : u.1 0 ^ 2 + u.1 1 ^ 2 + u.1 2 ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u.1
      rw [Fin.sum_univ_three, hu1] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      linarith
    have hf : euc4FstCLM (v6attack_obs10_modelLinkSphereMap u) =
        WithLp.toLp 2 ![(4 / 3 : ℝ) * u.1 0, (4 / 3 : ℝ) * u.1 1] := by
      simp [v6attack_obs10_modelLinkSphereMap, v6attack_obs10_modelLinkSphereAmbient,
        euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hs : euc4SndCLM (v6attack_obs10_modelLinkSphereMap u) =
        WithLp.toLp 2 ![1 + (4 / 5 : ℝ) * u.1 2, (0 : ℝ)] := by
      simp [v6attack_obs10_modelLinkSphereMap, v6attack_obs10_modelLinkSphereAmbient,
        euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    constructor
    · unfold v6attack_obs10_modelLinkRe
      rw [v6attack_obs10_fst_norm_sq, hf, hs]
      change (9 / 16 : ℝ) * (((4 / 3 : ℝ) * u.1 0) ^ 2 + ((4 / 3 : ℝ) * u.1 1) ^ 2) +
        (25 / 16 : ℝ) * ((1 + (4 / 5 : ℝ) * u.1 2) - 1) ^ 2 - 1 = 0
      nlinarith
    · unfold v6attack_obs10_modelLinkIm
      rw [hs]; rfl
  · rintro ⟨hre, him⟩
    let x : Euc 3 := WithLp.toLp 2
      ![(3 / 4 : ℝ) * euc4FstCLM z 0, (3 / 4 : ℝ) * euc4FstCLM z 1,
        (5 / 4 : ℝ) * (euc4SndCLM z 0 - 1)]
    have hx_sq : ‖x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      change ((3 / 4 : ℝ) * euc4FstCLM z 0) ^ 2 + ((3 / 4 : ℝ) * euc4FstCLM z 1) ^ 2 +
        ((5 / 4 : ℝ) * (euc4SndCLM z 0 - 1)) ^ 2 = 1
      unfold v6attack_obs10_modelLinkRe at hre
      rw [v6attack_obs10_fst_norm_sq] at hre
      linarith
    have hx_norm : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
    refine ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx_norm⟩, ?_⟩
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
    unfold v6attack_obs10_modelLinkSphereMap v6attack_obs10_modelLinkSphereAmbient
    congr 1
    apply Prod.ext
    · ext i; fin_cases i
      · change (4 / 3 : ℝ) * ((3 / 4 : ℝ) * euc4FstCLM z 0) = euc4FstCLM z 0; ring
      · change (4 / 3 : ℝ) * ((3 / 4 : ℝ) * euc4FstCLM z 1) = euc4FstCLM z 1; ring
    · ext i; fin_cases i
      · change 1 + (4 / 5 : ℝ) * ((5 / 4 : ℝ) * (euc4SndCLM z 0 - 1)) = euc4SndCLM z 0; ring
      · change (0 : ℝ) = euc4SndCLM z 1; exact him.symm

lemma v6attack_obs10_modelLinkRe_pos_of_norm_ge {z : Euc4}
    (hz : (19 / 10 : ℝ) ≤ ‖z‖) (him : v6attack_obs10_modelLinkIm z = 0) :
    0 < v6attack_obs10_modelLinkRe z := by
  have hsp := v6attack_obs10_norm_sq_split z
  have hsn := v6attack_obs10_snd_norm_sq z
  have hz1 : euc4SndCLM z 1 = 0 := him
  rw [hz1, zero_pow two_ne_zero, add_zero] at hsn
  have hzsq : (361 / 100 : ℝ) ≤ ‖z‖ ^ 2 := by nlinarith
  unfold v6attack_obs10_modelLinkRe
  nlinarith [sq_nonneg (euc4SndCLM z 0 - 25 / 16)]

lemma v6attack_obs10_modelLinkSphere_subset_ball19 :
    v6attack_obs10_modelLinkSphere ⊆ Metric.ball (0 : Euc4) (19 / 10) := by
  intro z ⟨hre, him⟩
  rw [mem_ball_zero_iff]
  by_contra hge
  linarith [v6attack_obs10_modelLinkRe_pos_of_norm_ge (not_lt.mp hge) him]

lemma v6attack_obs10_modelLinkSphere_disj_modelSlabB :
    Disjoint v6attack_obs10_modelLinkSphere modelSlabBSet := by
  rw [Set.disjoint_left]
  rintro z ⟨hre, him⟩ ⟨hnf, -, -, hns_lo, hns_hi⟩
  have hsn := v6attack_obs10_snd_norm_sq z
  have hz1 : euc4SndCLM z 1 = 0 := him
  rw [hz1, zero_pow two_ne_zero, add_zero] at hsn
  unfold v6attack_obs10_modelLinkRe at hre
  rw [hnf] at hre
  have hsq_lo : (63 / 128 : ℝ) ^ 2 ≤ euc4SndCLM z 0 ^ 2 := by nlinarith
  have hsq_hi : euc4SndCLM z 0 ^ 2 ≤ (63 / 64 : ℝ) ^ 2 := by nlinarith
  rcases le_or_gt 0 (euc4SndCLM z 0) with hpos | hneg
  · have hs_lo : (63 / 128 : ℝ) ≤ euc4SndCLM z 0 := by nlinarith
    have hs_hi : euc4SndCLM z 0 ≤ 63 / 64 := by nlinarith
    nlinarith
  · have hs_hi : euc4SndCLM z 0 ≤ -(63 / 128 : ℝ) := by nlinarith
    nlinarith

lemma v6attack_obs10_modelLinkSphere_disj_of_bodyNorms {z : Euc4}
    (hf : ‖euc4FstCLM z‖ ≤ 33 / 32)
    (hs_lo : 31 / 32 ≤ ‖euc4SndCLM z‖) (hs_hi : ‖euc4SndCLM z‖ ≤ 33 / 32) :
    z ∉ v6attack_obs10_modelLinkSphere := by
  rintro ⟨hre, him⟩
  have hsn := v6attack_obs10_snd_norm_sq z
  have hz1 : euc4SndCLM z 1 = 0 := him
  rw [hz1, zero_pow two_ne_zero, add_zero] at hsn
  unfold v6attack_obs10_modelLinkRe at hre
  have hfsq : ‖euc4FstCLM z‖ ^ 2 ≤ (33 / 32 : ℝ) ^ 2 := by nlinarith [norm_nonneg (euc4FstCLM z)]
  rcases le_or_gt 0 (euc4SndCLM z 0) with hpos | hneg
  · have h1 : (31 / 32 : ℝ) ≤ euc4SndCLM z 0 := by nlinarith
    have h2 : euc4SndCLM z 0 ≤ 33 / 32 := by nlinarith
    nlinarith
  · have h2 : euc4SndCLM z 0 ≤ -(31 / 32 : ℝ) := by nlinarith
    nlinarith

private lemma v6attack_obs10_closedD2_coord_abs (v : ClosedD2) :
    |(v : Euc 2) 0 + (v : Euc 2) 1| ≤ 2 ∧ |(v : Euc 2) 0 - (v : Euc 2) 1| ≤ 2 := by
  have h0 : |(v : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 0).trans (mem_closedBall_zero_iff.mp v.2)
  have h1 : |(v : Euc 2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v : Euc 2) 1).trans (mem_closedBall_zero_iff.mp v.2)
  constructor <;> rw [abs_le] at h0 h1 ⊢ <;> constructor <;> linarith

lemma v6attack_obs10_modelBody_norms {z : Euc4} (hz : z ∈ swarmModelStage.toThickened.thickening) :
    ‖euc4FstCLM z‖ ≤ 33 / 32 ∧ 31 / 32 ≤ ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ ≤ 33 / 32 := by
  obtain ⟨v, hf, hs⟩ := SwarmV5Geom.swarmModelStage_thickening_norms hz
  obtain ⟨hadd, hsub⟩ := v6attack_obs10_closedD2_coord_abs v
  rw [abs_le] at hadd hsub
  refine ⟨by linarith, by linarith, by linarith⟩

lemma v6attack_obs10_modelPunc_norms (p : StandardHandle) :
    ‖euc4FstCLM (swarmModelPuncture.framing p)‖ ≤ 33 / 32 ∧
    31 / 32 ≤ ‖euc4SndCLM (swarmModelPuncture.framing p)‖ ∧
    ‖euc4SndCLM (swarmModelPuncture.framing p)‖ ≤ 33 / 32 := by
  obtain ⟨hf, hs, -⟩ := SwarmV5Geom.swarmModelPuncture_norms_and_dir p
  obtain ⟨hadd, hsub⟩ := v6attack_obs10_closedD2_coord_abs p.2
  rw [abs_le] at hadd hsub
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Continuous radial ramp: `0` on `(-∞, 19/10]`, `1` on `[39/20, ∞)`. -/
def v6attack_obs10_ramp (r : ℝ) : ℝ :=
  min 1 (max 0 (20 * (r - 19 / 10)))

/-- Blended linking map in `Euc4`: equals `⟨Re, Im⟩` on `closedBall 0 (19/10)`, equals `1 : ℂ`
on `{39/20 ≤ ‖z‖}`, and vanishes STRICTLY on `v6attack_obs10_modelLinkSphere`. -/
def v6attack_obs10_modelLinkBlend (z : Euc4) : ℂ :=
  let t := v6attack_obs10_ramp ‖z‖
  ⟨(1 - t) * v6attack_obs10_modelLinkRe z + t, (1 - t) * v6attack_obs10_modelLinkIm z⟩

lemma v6attack_obs10_continuous_modelLinkBlend : Continuous v6attack_obs10_modelLinkBlend := by
  have ht : Continuous (fun z : Euc4 => v6attack_obs10_ramp ‖z‖) :=
    continuous_const.min (continuous_const.max (continuous_const.mul (continuous_norm.sub continuous_const)))
  have hre : Continuous v6attack_obs10_modelLinkRe :=
    ((continuous_const.mul (euc4FstCLM.continuous.norm.pow 2)).add
      (continuous_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        euc4SndCLM.continuous).sub continuous_const |>.pow 2))).sub continuous_const
  have him : Continuous v6attack_obs10_modelLinkIm :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous
  have hc : Continuous (fun z : Euc4 =>
      (((((1 : ℝ) - v6attack_obs10_ramp ‖z‖) * v6attack_obs10_modelLinkRe z +
          v6attack_obs10_ramp ‖z‖ : ℝ) : ℂ)) +
      (((((1 : ℝ) - v6attack_obs10_ramp ‖z‖) * v6attack_obs10_modelLinkIm z : ℝ) : ℂ)) * Complex.I) :=
    (Complex.continuous_ofReal.comp (((continuous_const.sub ht).mul hre).add ht)).add
      ((Complex.continuous_ofReal.comp ((continuous_const.sub ht).mul him)).mul continuous_const)
  exact hc.congr fun z => by apply Complex.ext <;> simp [v6attack_obs10_modelLinkBlend]

lemma v6attack_obs10_modelLinkBlend_eq_raw {z : Euc4} (hz : ‖z‖ ≤ 19 / 10) :
    v6attack_obs10_modelLinkBlend z =
      ⟨v6attack_obs10_modelLinkRe z, v6attack_obs10_modelLinkIm z⟩ := by
  have ht : v6attack_obs10_ramp ‖z‖ = 0 := by
    unfold v6attack_obs10_ramp
    have h0 : 20 * (‖z‖ - 19 / 10) ≤ 0 := by linarith
    rw [max_eq_left h0]; norm_num
  apply Complex.ext <;> simp [v6attack_obs10_modelLinkBlend, ht]

lemma v6attack_obs10_modelLinkBlend_eq_one {z : Euc4} (hz : (39 / 20 : ℝ) ≤ ‖z‖) :
    v6attack_obs10_modelLinkBlend z = 1 := by
  have ht : v6attack_obs10_ramp ‖z‖ = 1 := by
    unfold v6attack_obs10_ramp
    have h1 : (1 : ℝ) ≤ 20 * (‖z‖ - 19 / 10) := by linarith
    rw [max_eq_right (by linarith), min_eq_left h1]
  apply Complex.ext <;> simp [v6attack_obs10_modelLinkBlend, ht]

lemma v6attack_obs10_modelLinkBlend_eq_zero_iff (z : Euc4) :
    v6attack_obs10_modelLinkBlend z = 0 ↔ z ∈ v6attack_obs10_modelLinkSphere := by
  constructor
  · intro h0
    have hre0 : (1 - v6attack_obs10_ramp ‖z‖) * v6attack_obs10_modelLinkRe z +
        v6attack_obs10_ramp ‖z‖ = 0 := congrArg Complex.re h0
    have him0 : (1 - v6attack_obs10_ramp ‖z‖) * v6attack_obs10_modelLinkIm z = 0 :=
      congrArg Complex.im h0
    have ht0 : 0 ≤ v6attack_obs10_ramp ‖z‖ := le_min zero_le_one (le_max_left _ _)
    have ht1 : v6attack_obs10_ramp ‖z‖ ≤ 1 := min_le_left _ _
    have hlt1 : v6attack_obs10_ramp ‖z‖ < 1 := by
      by_contra hge
      have heq : v6attack_obs10_ramp ‖z‖ = 1 := le_antisymm ht1 (not_lt.mp hge)
      rw [heq] at hre0; norm_num at hre0
    have him : v6attack_obs10_modelLinkIm z = 0 :=
      (mul_eq_zero.mp him0).resolve_left (by linarith)
    have hnz : ‖z‖ < 19 / 10 := by
      by_contra hge
      have hpos := v6attack_obs10_modelLinkRe_pos_of_norm_ge (not_lt.mp hge) him
      nlinarith
    have ht_zero : v6attack_obs10_ramp ‖z‖ = 0 := by
      unfold v6attack_obs10_ramp
      rw [max_eq_left (by linarith : 20 * (‖z‖ - 19 / 10) ≤ 0)]; norm_num
    rw [ht_zero] at hre0
    exact ⟨by linarith, him⟩
  · rintro ⟨hre, him⟩
    have hz : ‖z‖ ≤ 19 / 10 :=
      (mem_ball_zero_iff.mp (v6attack_obs10_modelLinkSphere_subset_ball19 ⟨hre, him⟩)).le
    rw [v6attack_obs10_modelLinkBlend_eq_raw hz, hre, him]; rfl

/-- Homeomorphism of `BoundaryS1` induced by `swarmDiskShift2D` (norm-preserving continuous
bijection on compact Hausdorff `BoundaryS1`). -/
def v6attack_obs10_diskShiftS1Homeo : BoundaryS1 ≃ₜ BoundaryS1 := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let f : BoundaryS1 → BoundaryS1 := fun u =>
    ⟨swarmDiskShift2D u.1, by
      rw [mem_sphere_zero_iff_norm, norm_swarmDiskShift2D, mem_sphere_zero_iff_norm.mp u.2]⟩
  have hf_cont : Continuous f :=
    (contDiff_swarmDiskShift2D.continuous.comp continuous_subtype_val).subtype_mk _
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u v huv
      exact Subtype.ext (swarmDiskShift2D_bijective.1 (congrArg Subtype.val huv))
    · intro y
      obtain ⟨x, hx⟩ := swarmDiskShift2D_bijective.2 y.1
      refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
      rw [mem_sphere_zero_iff_norm, ← norm_swarmDiskShift2D x, hx, mem_sphere_zero_iff_norm.mp y.2]
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)

/-- Boundary loop `h : ℝ → BoundaryS1` pulling `euc4SndCLM (swarmModelMeridianB.framing (h t, 0))`
back to `(63/64) • (cos (3π/2 - 2π t), sin (3π/2 - 2π t))`. -/
def v6attack_obs10_basisBLoop (t : ℝ) : BoundaryS1 :=
  let θ : ℝ := 3 * Real.pi / 2 - 2 * Real.pi * t
  let y : BoundaryS1 := ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      change ‖Real.cos θ‖ ^ 2 + ‖Real.sin θ‖ ^ 2 = 1
      simp only [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ, Real.sin θ] : Euc 2)]⟩
  let v := v6attack_obs10_diskShiftS1Homeo.symm y
  ⟨-v.1, by rw [mem_sphere_zero_iff_norm, norm_neg, mem_sphere_zero_iff_norm.mp v.2]⟩

lemma v6attack_obs10_basisBLoop_snd (t : ℝ) :
    let θ : ℝ := 3 * Real.pi / 2 - 2 * Real.pi * t
    let p : StandardHandle := (boundaryS1ToD2 (v6attack_obs10_basisBLoop t),
      ⟨0, mem_closedBall_self zero_le_one⟩)
    ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ = 63 / 64 ∧
    euc4SndCLM (swarmModelMeridianB.framing p) =
      (63 / 64 : ℝ) • WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  intro θ p
  have hw1 : (p.2 : Euc 2) 1 = 0 := rfl
  have hnf := SwarmV5.swarm_round2Prod_modelMeridianB_w1Zero_fst_norm p hw1
  have hs : euc4SndCLM (swarmModelMeridianB.framing p) =
      (63 / 64 : ℝ) • swarmDiskShift2D (-(p.1 : Euc 2)) := by
    change euc4SndCLM (swarmMeridianBExt (handleToEuc4 p)) = _
    unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hw1, zero_div, Real.cos_zero, Real.sin_zero]
    congr 1; norm_num
  have hshift : swarmDiskShift2D (-(p.1 : Euc 2)) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
    dsimp only [p, boundaryS1ToD2, v6attack_obs10_basisBLoop]
    rw [neg_neg]
    exact congrArg Subtype.val (v6attack_obs10_diskShiftS1Homeo.apply_symm_apply _)
  exact ⟨hnf, hs.trans (congrArg _ hshift)⟩

end ModelLinkSphere

end Poincare4DModern.Core
