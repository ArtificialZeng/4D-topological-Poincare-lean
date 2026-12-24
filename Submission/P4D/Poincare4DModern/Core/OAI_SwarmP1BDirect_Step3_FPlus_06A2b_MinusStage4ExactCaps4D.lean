import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06A2a_MinusStage4Height2Lift4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A1B2_Height2Stage2Balancer4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A1C_ThinStage5CollarRestore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Stage-4 Exact-Collar Balanced Stage-5 Caps (`FPlus_06A2b`)
(`OAI_SwarmP1BDirect_Step3_FPlus_06A2b_MinusStage4ExactCaps4D`)

Consumes the height-2 smooth model grope `H₂ : SmoothModelGrope4D b₄ 2` built by `FPlus_06A2a`
inside an open room `U_open` (avoiding `K_obs ∪ K_r4_col`), and runs the exact 4-stage pipeline:
1. `p1bStep3_uniEng_height2_balance_stage2_outlets` (`04A1B2`): raises & contracts all Stage-5
   outlets into globally pairwise-disjoint balanced smooth caps `Δ x` on `S_A_fin j`, `S_B_fin j`;
2. `fplus_extendBalancedCap_to_thinNormal` (`06A1`) at `ρ = 1/4`: extends each `Δ x` across
   `thinCollarModel4D (1/4) side` onto `S_thin_A j`, `S_thin_B j`, keeping the entire
   `2 * (ρ_tot' * ρ_tor5)` Stage-5 outlet band `B_x` inside `S_cur.torusMap` and pairwise disjoint
   from all other caps and bands inside `Ω_open := U_open \ Φ '' (r₄.image ∪ ⋃ i₄, (r₅ i₄).image)`;
3. `Metric.infDist` Voronoi separation: constructs pairwise-disjoint private open rooms
   `V_priv q ⊆ Ω_open` containing both `C_ext q` and `B_q ∩ Ω_open`;
4. `p1bStep3_uniEng_thinStage5_stdCollar` + `p1bStep3_uniEng_thinStage5_cap_to_exactCollar` (`04A1C`):
   restores exact OAI outlet collar germs `(Φ ∘ ((r₅ q.1).outletCircle q.2).chart) =ᶠ[𝓝ˢ attachingCircle]
   ((C_ex q).extMap ∘ complexTwoToEuc4CLE_A8)` with `discSelfInterSignSum orient (C_ex q) = 0`,
   open core inside `V_priv q`, and full core inside `U_open`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Stage4ExactCaps

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Thin-Collar Band, Core-Surface & Stage-4 Separation Helpers -/

private def fplusThinCollarBand : Set Euc4 :=
  {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

private lemma fplus_isCompact_thinCollarBand : IsCompact fplusThinCollarBand := by
  have hcl : IsClosed fplusThinCollarBand :=
    (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, euc2_norm_sq_expand, Fin.sum_univ_four]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [hz.1, hz.2.1, hz.2.2, norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1,
    norm_nonneg (euc4ToEuc2Prod z).2]

private lemma fplus_torus_avoid_base_of_anti
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (l : Fin S.toThickened.genus)
    {z_m : Euc4} (hzm : z_m ∈ modelPuncturedTorus4D)
    (hanti : (1 : ℝ) < ‖torusThickInvTheta z_m - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z_m - torusBaseE0‖ ^ 2) :
    S.torusMap l z_m ∉
      S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) := by
  intro hbase
  have hinter : S.torusMap l z_m ∈
      (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (S.torusMap l '' modelPuncturedTorus4D) := ⟨hbase, z_m, hzm, rfl⟩
  rw [S.base_inter_torus l] at hinter
  rcases hinter with ⟨_, ⟨q, hq, rfl⟩, hqEq⟩
  have hq' : ‖(q.1 : Euc2) - punctureCenter S.toThickened.genus l‖ =
      punctureRadius S.toThickened.genus := hq
  have hrad_pos := punctureRadius_pos S.genus_pos
  have hnorm1 : ‖(punctureRadius S.toThickened.genus)⁻¹ •
      ((q.1 : Euc2) - punctureCenter S.toThickened.genus l)‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrad_pos, hq', inv_mul_cancel₀ hrad_pos.ne']
  let q_att : attachingRegion :=
    ⟨(⟨(punctureRadius S.toThickened.genus)⁻¹ •
      ((q.1 : Euc2) - punctureCenter S.toThickened.genus l),
      mem_closedBall_zero_iff.mpr hnorm1.le⟩, q.2),
      mem_sphere_zero_iff_norm.mpr hnorm1⟩
  have hseam := S.seam_glue l q_att
  have hpq : punctureSeamMap S.toThickened.genus S.genus_pos l q_att = q := by
    apply Prod.ext
    · apply Subtype.ext
      change punctureCenter S.toThickened.genus l + punctureRadius S.toThickened.genus •
        ((punctureRadius S.toThickened.genus)⁻¹ •
          ((q.1 : Euc2) - punctureCenter S.toThickened.genus l)) = (q.1 : Euc2)
      rw [smul_smul, mul_inv_cancel₀ hrad_pos.ne', one_smul, add_sub_cancel]
    · rfl
  rw [hpq, hqEq] at hseam
  let sp := S.seamParam l ⟨q_att.1.1.1, q_att.2⟩
  have htor_q : torusThickMap sp.1.1.1 sp.1.2.1 (q_att.1.2 : Euc2) ∈ modelPuncturedTorus4D :=
    ⟨(sp.1, q_att.1.2), ⟨le_of_eq sp.2.symm, trivial⟩, rfl⟩
  have heq_tor := S.injOn_torus l hzm htor_q hseam
  have hinv_q := torusThickInv_leftInverse
    (mem_sphere_zero_iff_norm.mp sp.1.1.2)
    (mem_sphere_zero_iff_norm.mp sp.1.2.2)
    (mem_closedBall_zero_iff.mp q_att.1.2.2)
  have hsp_eq : ‖(sp.1.1 : Euc2) - torusBaseE0‖ ^ 2 + ‖(sp.1.2 : Euc2) - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
  rw [heq_tor, hinv_q.1, hinv_q.2.1] at hanti
  linarith

private lemma fplus_thinCollar_anti_and_sign
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (side : Bool)
    {z : Euc4} (hz : z ∈ fplusThinCollarBand) :
    (1 : ℝ) < ‖torusThickInvTheta (thinCollarModel4D ρ side z) - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi (thinCollarModel4D ρ side z) - torusBaseE0‖ ^ 2 ∧
    (side = false → 0 < (torusThickInvV (thinCollarModel4D ρ side z)) 0) ∧
    (side = true → (torusThickInvV (thinCollarModel4D ρ side z)) 0 < 0) := by
  have hdom := thinCollarDom_of_band hρ0 hρ1 hz.1 hz.2.1 hz.2.2
  obtain ⟨hr_pos, _, _, hθ, hφ, hv⟩ := thinCollarModel4D_invCoords hρ1 side hdom
  have hw0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans hz.2.2
  have hw1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hz.2.2
  have hcos_pos : ∀ t : ℝ, |t| ≤ 1 → 0 < Real.cos ((1 / 8 : ℝ) * t) := fun t ht => by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * t)
    have hsq : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    nlinarith
  have hcross_gt1 : (1 : ℝ) < ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have hc := hcos_pos _ hw0
    have h0 : 1 < |(rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0 - torusBaseE0) 0| := by
      rw [PiLp.sub_apply, rotAngle2D_torusAntiE0]
      change 1 < |-Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) - 1|
      rw [abs_of_neg (by linarith)]; linarith
    have hle := PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0 - torusBaseE0) 0
    rw [Real.norm_eq_abs] at hle
    nlinarith [norm_nonneg (rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0 - torusBaseE0)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hθ, hφ]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]
      nlinarith [sq_nonneg ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 - torusBaseE0‖]
    · simp only [↓reduceIte]
      nlinarith [sq_nonneg ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 - torusBaseE0‖]
  · intro hs; subst hs; rw [hv]
    simp only [Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusBaseE0]
    exact mul_pos hr_pos (hcos_pos _ hw1)
  · intro hs; subst hs; rw [hv]
    simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusAntiE0]
    have hc := hcos_pos _ hw1
    change (1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1)) * (-Real.cos _) < 0
    nlinarith

private lemma fplus_thinCollar_disj_coreSurface
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (l : Fin S.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Disjoint (S.torusMap l '' (thinCollarModel4D ρ side '' fplusThinCollarBand))
      S.toThickened.coreSurface := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hcore
  have hmpt := thinCollarModel4D_mem_torus hρ0 hρ1 side hz.1 hz.2.1 hz.2.2
  obtain ⟨hanti, hpos, hneg⟩ := fplus_thinCollar_anti_and_sign hρ0 hρ1 side hz
  rw [S.coreSurface_eq] at hcore
  rcases hcore with ⟨_, ⟨p, ⟨hp, _⟩, rfl⟩, hEq⟩ | htor
  · exact fplus_torus_avoid_base_of_anti S l hmpt hanti ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, hEq⟩
  · rcases mem_iUnion.mp htor with ⟨k, _, ⟨⟨θ, φ⟩, hq, rfl⟩, hEq⟩
    by_cases hkl : k = l
    · subst hkl
      have hmpt0 : torusThickMap θ.1 φ.1 0 ∈ modelPuncturedTorus4D :=
        ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩
      have hzeq := S.injOn_torus k hmpt hmpt0 hEq.symm
      have hinv := torusThickInv_leftInverse
        (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) (by rw [norm_zero]; exact zero_le_one)
      have hv0 : (torusThickInvV (thinCollarModel4D ρ side z)) 0 = 0 := by
        rw [hzeq, hinv.2.2]; rfl
      cases side
      · linarith [hpos rfl]
      · linarith [hneg rfl]
    · exact Set.disjoint_left.mp (S.torus_pw_disjoint hkl)
        ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, trivial⟩, rfl⟩, rfl⟩
        ⟨thinCollarModel4D ρ side z, hmpt, hEq.symm⟩

private lemma fplus_thinCollar_disj_opposite
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (l : Fin S.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Disjoint (S.torusMap l '' (thinCollarModel4D ρ side '' fplusThinCollarBand))
      (S.torusMap l '' (thinCollarModel4D ρ (!side) '' fplusThinCollarBand)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, hEq⟩
  have h1 := thinCollarModel4D_mem_torus hρ0 hρ1 side hz₁.1 hz₁.2.1 hz₁.2.2
  have h2 := thinCollarModel4D_mem_torus hρ0 hρ1 (!side) hz₂.1 hz₂.2.1 hz₂.2.2
  have hzeq := S.injOn_torus l h1 h2 hEq.symm
  have hv_eq : (torusThickInvV (thinCollarModel4D ρ side z₁)) 0 =
      (torusThickInvV (thinCollarModel4D ρ (!side) z₂)) 0 := congrArg (fun u : Euc4 => (torusThickInvV u) 0) hzeq
  obtain ⟨_, hp1, hn1⟩ := fplus_thinCollar_anti_and_sign hρ0 hρ1 side hz₁
  obtain ⟨_, hp2, hn2⟩ := fplus_thinCollar_anti_and_sign hρ0 hρ1 (!side) hz₂
  cases side
  · linarith [hp1 rfl, hn2 rfl]
  · linarith [hn1 rfl, hp2 rfl]

private lemma fplus_grope2_childBody_disj_bdy
    {K : Set M} {b : FramedDiskBoundary M K} (H₂ : SmoothModelGrope4D b 2)
    (j : Fin H₂.stage.toThickened.genus) (isB : Bool) :
    Disjoint (if isB then SmoothModelGrope4D.bodyCarrier (H₂.childB j)
      else SmoothModelGrope4D.bodyCarrier (H₂.childA j)) (Set.range b.map) := by
  rw [Set.disjoint_left]
  intro y hyC ⟨p, hpeq⟩
  have hyS : y ∈ H₂.stage.toThickened.thickening := by
    rw [← hpeq]; exact H₂.stage.toThickened.bdry_subset ⟨p, rfl⟩
  have hy_bas : y ∈ H₂.stage.torusMap j '' modelPuncturedTorus4D := by
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte] at hyC
      have h1 : y ∈ SmoothModelGrope4D.bodyCarrier (H₂.childA j) ∩ H₂.stage.toThickened.thickening := ⟨hyC, hyS⟩
      rw [H₂.childA_inter_stage j] at h1
      exact (H₂.stage.basisA_subset_bdry j h1).1
    · simp only [↓reduceIte] at hyC
      have h1 : y ∈ SmoothModelGrope4D.bodyCarrier (H₂.childB j) ∩ H₂.stage.toThickened.thickening := ⟨hyC, hyS⟩
      rw [H₂.childB_inter_stage j] at h1
      exact (H₂.stage.basisB_subset_bdry j h1).1
  have hp_pb : p.1 ∈ puncturedDiscBase H₂.stage.toThickened.genus H₂.stage.genus_pos :=
    outerAnnulus_subset_puncturedDiscBase H₂.stage.toThickened.genus H₂.stage.genus_pos
      (by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
  have hy_base : y ∈ H₂.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase H₂.stage.toThickened.genus H₂.stage.genus_pos) :=
    ⟨handleToEuc4 p.1, ⟨p.1, hp_pb, rfl⟩, (H₂.stage.agrees_b p).trans hpeq⟩
  have hinter : y ∈ (H₂.stage.baseMap '' (handleToEuc4 '' puncturedDiscBase H₂.stage.toThickened.genus H₂.stage.genus_pos)) ∩
      (H₂.stage.torusMap j '' modelPuncturedTorus4D) := ⟨hy_base, hy_bas⟩
  rw [H₂.stage.base_inter_torus j] at hinter
  rcases hinter with ⟨_, ⟨q, hq, rfl⟩, hqEq⟩
  have hpeq' : handleToEuc4 p.1 = handleToEuc4 q :=
    H₂.stage.injOn_base ⟨p.1, hp_pb, rfl⟩ ⟨q, punctureSeam_subset_puncturedDiscBase H₂.stage.genus_pos j hq, rfl⟩
      ((H₂.stage.agrees_b p).trans (hpeq.trans hqEq.symm))
  have hpq : p.1 = q := isEmbedding_handleToEuc4.injective hpeq'
  have hlt := punctureBall_norm_lt_quarter H₂.stage.genus_pos j (le_of_eq (hpq ▸ hq))
  have h1 := mem_sphere_zero_iff_norm.mp p.2
  linarith

private lemma fplus_thinCollar_disj_stage4_thickening
    {K : Set M} {b_c : FramedDiskBoundary M K}
    {S_orig S_cur : SmoothModelSurfaceStage4D b_c} {ρ_j : ℝ}
    (hThin : Close3AStageThinOf S_orig S_cur ρ_j)
    {S4 : Set M} (hInter : S_orig.toThickened.thickening ∩ S4 ⊆ Set.range b_c.map)
    (l : Fin S_cur.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Disjoint (S_cur.torusMap l '' (thinCollarModel4D ρ side '' fplusThinCollarBand)) S4 := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hyS4
  have hzm := thinCollarModel4D_mem_torus hρ0 hρ1 side hz.1 hz.2.1 hz.2.2
  obtain ⟨hanti, _, _⟩ := fplus_thinCollar_anti_and_sign hρ0 hρ1 side hz
  let l₀ : Fin S_orig.toThickened.genus := l.cast hThin.hgen
  have hcast : l₀.cast hThin.hgen.symm = l := Fin.ext rfl
  have htor_eq : S_cur.torusMap l (thinCollarModel4D ρ side z) =
      S_orig.torusMap l₀ (torusNormalScale ρ_j (thinCollarModel4D ρ side z)) := by
    rw [← hcast]; exact hThin.htorus l₀ hzm
  have hsc_mpt := torusNormalScale_mem_torus hThin.hρ0 hThin.hρ1 hzm
  have hsc_anti : (1 : ℝ) <
      ‖torusThickInvTheta (torusNormalScale ρ_j (thinCollarModel4D ρ side z)) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusNormalScale ρ_j (thinCollarModel4D ρ side z)) - torusBaseE0‖ ^ 2 := by
    rcases hzm with ⟨⟨⟨θ, φ⟩, v⟩, -, hEq_z⟩
    have hθ := mem_sphere_zero_iff_norm.mp θ.2
    have hφ := mem_sphere_zero_iff_norm.mp φ.2
    have hv := mem_closedBall_zero_iff.mp v.2
    have hρv : ‖ρ_j • (v : Euc2)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hThin.hρ0.le]; nlinarith [norm_nonneg (v : Euc2), hThin.hρ1]
    have hinv1 := torusThickInv_leftInverse hθ hφ hv
    have hinv2 := torusThickInv_leftInverse hθ hφ hρv
    rw [← hEq_z, torusNormalScale_torusThickMap hθ hφ hv, hinv2.1, hinv2.2.1]
    rw [← hEq_z, hinv1.1, hinv1.2.1] at hanti
    exact hanti
  have hy_in_bdy : S_orig.torusMap l₀ (torusNormalScale ρ_j (thinCollarModel4D ρ side z)) ∈
      Set.range b_c.map := by
    rw [← htor_eq]
    have hy_th : S_cur.torusMap l (thinCollarModel4D ρ side z) ∈ S_orig.toThickened.thickening :=
      hThin.hthick_sub (by rw [S_cur.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, _, hzm, rfl⟩))
    exact hInter ⟨hy_th, hyS4⟩
  rcases hy_in_bdy with ⟨p, hpeq⟩
  have hp_pb : p.1 ∈ puncturedDiscBase S_orig.toThickened.genus S_orig.genus_pos :=
    outerAnnulus_subset_puncturedDiscBase S_orig.toThickened.genus S_orig.genus_pos
      (by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
  exact fplus_torus_avoid_base_of_anti S_orig l₀ hsc_mpt hsc_anti
    ⟨handleToEuc4 p.1, ⟨p.1, hp_pb, rfl⟩, (S_orig.agrees_b p).trans hpeq⟩

/-! ## Section 2 — Main Theorem (`fplus_stage4_build_exactCaps`) -/

set_option maxHeartbeats 3600000 in
/-- **Exact-Collar Balanced Stage-5 Caps (`fplus_stage4_build_exactCaps`)**:
Turns the Stage-4 height-2 `extCollar` grope `H₂` from `FPlus_06A2a` inside `U_open` into
pairwise-disjoint open rooms `V_priv q ⊆ U_open \ Φ '' (r₄.image ∪ ⋃ i₄, (r₅ i₄).image)` and
balanced, self-transverse, triple-free, finite-DP `CInfFramedDisc`s `C_ex q` with exact OAI
Stage-5 outlet collar germs ready for `l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets`! -/
theorem fplus_stage4_build_exactCaps
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    (r₄ : TowerStage .uncapped) (r₅ : r₄.Outlet → TowerStage .uncapped)
    {W_amb : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W_amb)
    (hΦ_bij : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W_amb)
    (hW_obs : Disjoint (Φ '' W_amb) K_obs)
    (hr₄_W : r₄.surface.image ⊆ W_amb)
    (hr₅_W : ∀ i₄, (r₅ i₄).surface.image ⊆ W_amb)
    (hbdy5_sub : ∀ i₄, (r₅ i₄).surface.attachingBoundary.support ⊆ r₄.surface.image)
    {ρ₄ : ℝ} (hρ₄0 : 0 < ρ₄) (hρtor5_le : ρ₄ / 64 ≤ 1 / (16 * Real.pi))
    {b₄ : FramedDiskBoundary M K_obs} (H₂ : SmoothModelGrope4D b₄ 2)
    (e₄ : Fin H₂.stage.toThickened.genus ≃ r₄.surface.sites.sites)
    {δ_A Λ_A δ_B Λ_B : Fin H₂.stage.toThickened.genus → ℝ}
    (e₅A : ∀ j : Fin H₂.stage.toThickened.genus,
      Fin (H₂.childA j).stage.toThickened.genus ≃ (r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).surface.sites.sites)
    (e₅B : ∀ j : Fin H₂.stage.toThickened.genus,
      Fin (H₂.childB j).stage.toThickened.genus ≃ (r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).surface.sites.sites)
    (U_c4 : r₄.Outlet → Set complexTwoSpace)
    (hUc4_props : ∀ i₄, IsOpen (U_c4 i₄) ∧ U_c4 i₄ ⊆ W_amb ∧
      Disjoint (U_c4 i₄) r₄.surface.image ∧
      (r₅ i₄).surface.image \ (r₅ i₄).surface.attachingBoundary.support ⊆ U_c4 i₄)
    (hUc4_pw : Pairwise (fun i₄ i₄' => Disjoint (U_c4 i₄) (U_c4 i₄')))
    (hA_bds : ∀ j, 0 < δ_A j ∧ δ_A j ≤ 1 / 8 ∧ 0 < Λ_A j ∧ Λ_A j ≤ 1 / 2)
    (hB_bds : ∀ j, 0 < δ_B j ∧ δ_B j ≤ 1 / 8 ∧ 0 < Λ_B j ∧ Λ_B j ≤ 1 / 2)
    (hGA_col : ∀ j (p : StandardHandle), 1 - δ_A j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (H₂.childA j).stage.baseMap (handleToEuc4 p) =
        H₂.stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A j) (handleToEuc4 p))))
    (hGB_col : ∀ j (p : StandardHandle), 1 - δ_B j / 4 ≤ ‖(p.1 : Euc2)‖ →
      (H₂.childB j).stage.baseMap (handleToEuc4 p) =
        H₂.stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B j) (handleToEuc4 p))))
    (hTorA : ∀ j (l : Fin (H₂.childA j).stage.toThickened.genus) (z : Euc4),
      (H₂.childA j).stage.torusMap l z =
        Φ ((r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).surface.chart
          (Prod.map ((r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).surface.sites.torusInclusion (e₅A j l).1) id
            (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ₄ / 64)) (ρ₄ / 64) 1 z))))
    (hTorB : ∀ j (l : Fin (H₂.childB j).stage.toThickened.genus) (z : Euc4),
      (H₂.childB j).stage.torusMap l z =
        Φ ((r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).surface.chart
          (Prod.map ((r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).surface.sites.torusInclusion (e₅B j l).1) id
            (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ₄ / 64)) (ρ₄ / 64) (-1) z))))
    (hCov4 : Φ '' r₄.surface.image ⊆ H₂.stage.toThickened.coreSurface ∪
      Φ '' (r₄.surface.attachingBoundary.chart '' ({z : ℂ | 1 - ρ₄ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))))
    (hCov5A : ∀ j, Φ '' (r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).surface.image ⊆
      (H₂.childA j).stage.toThickened.coreSurface ∪ H₂.stage.toThickened.thickening)
    (hCov5B : ∀ j, Φ '' (r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).surface.image ⊆
      (H₂.childB j).stage.toThickened.coreSurface ∪ H₂.stage.toThickened.thickening)
    (hOut5_dif : ∀ i₄ (i₅ : (r₅ i₄).Outlet),
      DiffeoOn ((r₅ i₄).outletCircle i₅).chart (closedUnitAnnulus (1 - 2 * (ρ₄ / 64)) ×ˢ ({(0 : ℂ)} : Set ℂ)) ∧
      ((r₅ i₄).outletCircle i₅).chart '' (closedUnitAnnulus (1 - 2 * (ρ₄ / 64)) ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆ U_c4 i₄)
    (hOut5_avoid : ∀ i₄ (i₅ : (r₅ i₄).Outlet), ∀ z : ℂ, 1 - 2 * (ρ₄ / 64) ≤ ‖z‖ → ‖z‖ < 1 →
      ((r₅ i₄).outletCircle i₅).chart (z, 0) ∉ (r₅ i₄).support)
    (hOut5_pw : ∀ i₄ (i₅ i₅' : (r₅ i₄).Outlet), i₅ ≠ i₅' →
      Disjoint
        (((r₅ i₄).outletCircle i₅).chart '' ({z : ℂ | 1 - 2 * (ρ₄ / 64) ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))
        (((r₅ i₄).outletCircle i₅').chart '' ({z : ℂ | 1 - 2 * (ρ₄ / 64) ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ))))
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_obs : Disjoint U_open K_obs)
    (hU_disj_Kr4 : Disjoint U_open
      (Φ '' (r₄.surface.attachingBoundary.chart '' ({z : ℂ | 1 - ρ₄ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))))
    (hH2_U : H₂.carrier \ Set.range b₄.map ⊆ U_open) :
    let Idx5 := Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet
    ∃ (V_priv : Idx5 → Set M)
      (b_ex : Idx5 → FramedDiskBoundary M K_obs)
      (C_ex : ∀ q : Idx5, CInfFramedDisc (b_ex q)),
      (∀ q, IsOpen (V_priv q)) ∧
      (∀ q, V_priv q ⊆ U_open \ Φ '' (r₄.surface.image ∪ ⋃ i₄ : r₄.Outlet, (r₅ i₄).surface.image)) ∧
      Pairwise (fun q₁ q₂ => Disjoint (V_priv q₁) (V_priv q₂)) ∧
      (∀ q, (Φ ∘ ((r₅ q.1).outletCircle q.2).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((C_ex q).extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ q, ∀ u ∈ ClosedD2, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((C_ex q).extMap (euc2ProdToEuc4 (u, 0))) ∘ (C_ex q).extMap) (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ q, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D (C_ex q) u = discCoreMap4D (C_ex q) v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ q, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D (C_ex q) u = discCoreMap4D (C_ex q) v →
        IsManifoldTransverseAt 4 (discCoreMap4D (C_ex q)) (discCoreMap4D (C_ex q)) u v) ∧
      (∀ q, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D (C_ex q) u = discCoreMap4D (C_ex q) v →
        discCoreMap4D (C_ex q) u = discCoreMap4D (C_ex q) w → u = v ∨ u = w ∨ v = w) ∧
      (∀ q, discSelfInterSignSum orient (C_ex q) = 0) ∧
      (∀ q, ∀ u : Euc2, ‖u‖ < 1 → (C_ex q).extMap (euc2ProdToEuc4 (u, 0)) ∈ V_priv q) ∧
      (∀ q, Set.range (C_ex q).core ⊆ U_open) := by
  classical
  let ρ_tor5 : ℝ := ρ₄ / 64
  have hρtor5_pos : 0 < ρ_tor5 := by dsimp [ρ_tor5]; positivity
  -- Step 1: Run `04A1B2` to balance ALL Stage-5 outlets simultaneously inside `U_open`!
  obtain ⟨ρ_A, ρ_B, S_A_fin, S_B_fin, Δ, hρAB, hThinA, hThinB,
      hΔ_open, hΔ_rng, hΔ_pw, hΔ_dp, hΔ_sign, hΔ_fin, hΔ_nt, hΔ_bal⟩ :=
    p1bStep3_uniEng_height2_balance_stage2_outlets orient H₂ hA_bds hB_bds hGA_col hGB_col
      U_open hU_open hU_obs hH2_U
  -- Step 2: Thin each `S_A_fin j`, `S_B_fin j` by `ρ_sub = 1/4` (`δ_col = 1/8`).
  let δ_sub : ℝ := 1 / 8
  let ρ_sub : ℝ := 1 / 4
  have hδsub0 : 0 < δ_sub := by dsimp [δ_sub]; norm_num
  have hδsub8 : δ_sub ≤ 1 / 8 := by dsimp [δ_sub]; norm_num
  have hρsub0 : 0 < ρ_sub := by dsimp [ρ_sub]; norm_num
  have hρsub_half : ρ_sub ≤ 1 / 2 := by dsimp [ρ_sub]; norm_num
  have hρsub_lt1 : ρ_sub < 1 := by dsimp [ρ_sub]; norm_num
  let S_thin_A (j : Fin H₂.stage.toThickened.genus) :
      SmoothModelSurfaceStage4D (H₂.stage.toThickened.basisA j) :=
    (S_A_fin j).thinNormal ρ_sub hρsub0 (by linarith)
      (step1_collarFixedThinScalar δ_sub ρ_sub) (contDiff_step1_collarFixedThinScalar δ_sub ρ_sub)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
      (step1_collarFixedThinScalar_bdy hδsub0 (by linarith))
      (step1_collarFixedThinScalar_seam (S_A_fin j).genus_pos hδsub0 hδsub8)
  let S_thin_B (j : Fin H₂.stage.toThickened.genus) :
      SmoothModelSurfaceStage4D (H₂.stage.toThickened.basisB j) :=
    (S_B_fin j).thinNormal ρ_sub hρsub0 (by linarith)
      (step1_collarFixedThinScalar δ_sub ρ_sub) (contDiff_step1_collarFixedThinScalar δ_sub ρ_sub)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
      (step1_collarFixedThinScalar_bdy hδsub0 (by linarith))
      (step1_collarFixedThinScalar_seam (S_B_fin j).genus_pos hδsub0 hδsub8)
  have hThinA_sub : ∀ j, Close3AStageThinOf (S_A_fin j) (S_thin_A j) ρ_sub := fun j =>
    Close3AStageThinOf.of_thinNormal (S_A_fin j) hρsub0 (by linarith) _ _ _ _ _
  have hThinB_sub : ∀ j, Close3AStageThinOf (S_B_fin j) (S_thin_B j) ρ_sub := fun j =>
    Close3AStageThinOf.of_thinNormal (S_B_fin j) hρsub0 (by linarith) _ _ _ _ _
  have hThinA' : ∀ j, Close3AStageThinOf (H₂.childA j).stage (S_thin_A j) (ρ_A j * ρ_sub) := fun j =>
    (hThinA j).trans (hThinA_sub j)
  have hThinB' : ∀ j, Close3AStageThinOf (H₂.childB j).stage (S_thin_B j) (ρ_B j * ρ_sub) := fun j =>
    (hThinB j).trans (hThinB_sub j)
  -- Step 3: Bijection between `Stage2Idx` and `Idx5 := Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet`.
  let Stage2Idx := UniEngStage2OutletIdx S_A_fin S_B_fin
  let Idx5 := Σ i₄ : r₄.Outlet, (r₅ i₄).Outlet
  let ofStage2 : Stage2Idx → Idx5 := fun x =>
    match x with
    | Sum.inl ⟨j, Sum.inl l⟩ => ⟨⟨(e₄ j, .first), Or.inl rfl⟩, ⟨(e₅A j (l.cast (hThinA j).hgen), .first), Or.inl rfl⟩⟩
    | Sum.inl ⟨j, Sum.inr l⟩ => ⟨⟨(e₄ j, .first), Or.inl rfl⟩, ⟨(e₅A j (l.cast (hThinA j).hgen), .second), Or.inl rfl⟩⟩
    | Sum.inr ⟨j, Sum.inl l⟩ => ⟨⟨(e₄ j, .second), Or.inl rfl⟩, ⟨(e₅B j (l.cast (hThinB j).hgen), .first), Or.inl rfl⟩⟩
    | Sum.inr ⟨j, Sum.inr l⟩ => ⟨⟨(e₄ j, .second), Or.inl rfl⟩, ⟨(e₅B j (l.cast (hThinB j).hgen), .second), Or.inl rfl⟩⟩
  have hofStage2_bij : Function.Bijective ofStage2 := by
    constructor
    · rintro (⟨j₁, l₁ | l₁⟩ | ⟨j₁, l₁ | l₁⟩) (⟨j₂, l₂ | l₂⟩ | ⟨j₂, l₂ | l₂⟩) hEq
      · have hj : j₁ = j₂ := e₄.injective (congrArg (fun q : Idx5 => q.1.1.1) hEq)
        subst hj
        have h2 := eq_of_heq (Sigma.mk.inj hEq).2
        have hl : l₁ = l₂ := Fin.ext (by simpa using congrArg Fin.val ((e₅A j₁).injective (congrArg (fun o => o.1.1) h2)))
        subst hl; rfl
      · have hj : j₁ = j₂ := e₄.injective (congrArg (fun q : Idx5 => q.1.1.1) hEq)
        subst hj; exact nomatch congrArg (fun o => o.1.2) (eq_of_heq (Sigma.mk.inj hEq).2)
      · exact nomatch congrArg (fun q : Idx5 => q.1.1.2) hEq
      · exact nomatch congrArg (fun q : Idx5 => q.1.1.2) hEq
      · have hj : j₁ = j₂ := e₄.injective (congrArg (fun q : Idx5 => q.1.1.1) hEq)
        subst hj; exact nomatch congrArg (fun o => o.1.2) (eq_of_heq (Sigma.mk.inj hEq).2)
      · have hj : j₁ = j₂ := e₄.injective (congrArg (fun q : Idx5 => q.1.1.1) hEq)
        subst hj
        have h2 := eq_of_heq (Sigma.mk.inj hEq).2
        have hl : l₁ = l₂ := Fin.ext (by simpa using congrArg Fin.val ((e₅A j₁).injective (congrArg (fun o => o.1.1) h2)))
        subst hl; rfl
      · exact nomatch congrArg (fun q : Idx5 => q.1.1.2) hEq
      · exact nomatch congrArg (fun q : Idx5 => q.1.1.2) hEq
      · exact nomatch congrArg (fun q : Idx5 => q.1.1.2) hEq
      · exact nomatch congrArg (fun q : Idx5 => q.1.1.2) hEq
      · have hj : j₁ = j₂ := e₄.injective (congrArg (fun q : Idx5 => q.1.1.1) hEq)
        subst hj
        have h2 := eq_of_heq (Sigma.mk.inj hEq).2
        have hl : l₁ = l₂ := Fin.ext (by simpa using congrArg Fin.val ((e₅B j₁).injective (congrArg (fun o => o.1.1) h2)))
        subst hl; rfl
      · have hj : j₁ = j₂ := e₄.injective (congrArg (fun q : Idx5 => q.1.1.1) hEq)
        subst hj; exact nomatch congrArg (fun o => o.1.2) (eq_of_heq (Sigma.mk.inj hEq).2)
      · exact nomatch congrArg (fun q : Idx5 => q.1.1.2) hEq
      · exact nomatch congrArg (fun q : Idx5 => q.1.1.2) hEq
      · have hj : j₁ = j₂ := e₄.injective (congrArg (fun q : Idx5 => q.1.1.1) hEq)
        subst hj; exact nomatch congrArg (fun o => o.1.2) (eq_of_heq (Sigma.mk.inj hEq).2)
      · have hj : j₁ = j₂ := e₄.injective (congrArg (fun q : Idx5 => q.1.1.1) hEq)
        subst hj
        have h2 := eq_of_heq (Sigma.mk.inj hEq).2
        have hl : l₁ = l₂ := Fin.ext (by simpa using congrArg Fin.val ((e₅B j₁).injective (congrArg (fun o => o.1.1) h2)))
        subst hl; rfl
    · rintro ⟨⟨⟨s₄, f₄⟩, hf₄⟩, i₅⟩
      let j := e₄.symm s₄
      have hs₄ : e₄ j = s₄ := e₄.apply_symm_apply s₄
      cases f₄
      · have hi₄ : (⟨(s₄, .first), hf₄⟩ : r₄.Outlet) = ⟨(e₄ j, .first), Or.inl rfl⟩ :=
          Subtype.ext (Prod.ext hs₄.symm rfl)
        let i₅' : (r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).Outlet := hi₄ ▸ i₅
        have hEq_i5 : i₅' ≍ i₅ := eqRec_heq (φ := fun o : r₄.Outlet => (r₅ o).Outlet) hi₄ i₅
        rcases i₅' with ⟨⟨s₅, f₅⟩, hf₅⟩
        let l := ((e₅A j).symm s₅).cast (hThinA j).hgen.symm
        have hs₅ : e₅A j (l.cast (hThinA j).hgen) = s₅ := by
          have : l.cast (hThinA j).hgen = (e₅A j).symm s₅ := Fin.ext rfl
          rw [this, (e₅A j).apply_symm_apply]
        cases f₅
        · refine ⟨Sum.inl ⟨j, Sum.inl l⟩, Sigma.ext hi₄.symm ?_⟩
          have h1 : (⟨(e₅A j (l.cast (hThinA j).hgen), .first), Or.inl rfl⟩ :
              (r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).Outlet) = ⟨(s₅, .first), hf₅⟩ :=
            Subtype.ext (Prod.ext hs₅ rfl)
          dsimp only [ofStage2]; rw [h1]; exact hEq_i5
        · refine ⟨Sum.inl ⟨j, Sum.inr l⟩, Sigma.ext hi₄.symm ?_⟩
          have h1 : (⟨(e₅A j (l.cast (hThinA j).hgen), .second), Or.inl rfl⟩ :
              (r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).Outlet) = ⟨(s₅, .second), hf₅⟩ :=
            Subtype.ext (Prod.ext hs₅ rfl)
          dsimp only [ofStage2]; rw [h1]; exact hEq_i5
      · have hi₄ : (⟨(s₄, .second), hf₄⟩ : r₄.Outlet) = ⟨(e₄ j, .second), Or.inl rfl⟩ :=
          Subtype.ext (Prod.ext hs₄.symm rfl)
        let i₅' : (r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).Outlet := hi₄ ▸ i₅
        have hEq_i5 : i₅' ≍ i₅ := eqRec_heq (φ := fun o : r₄.Outlet => (r₅ o).Outlet) hi₄ i₅
        rcases i₅' with ⟨⟨s₅, f₅⟩, hf₅⟩
        let l := ((e₅B j).symm s₅).cast (hThinB j).hgen.symm
        have hs₅ : e₅B j (l.cast (hThinB j).hgen) = s₅ := by
          have : l.cast (hThinB j).hgen = (e₅B j).symm s₅ := Fin.ext rfl
          rw [this, (e₅B j).apply_symm_apply]
        cases f₅
        · refine ⟨Sum.inr ⟨j, Sum.inl l⟩, Sigma.ext hi₄.symm ?_⟩
          have h1 : (⟨(e₅B j (l.cast (hThinB j).hgen), .first), Or.inl rfl⟩ :
              (r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).Outlet) = ⟨(s₅, .first), hf₅⟩ :=
            Subtype.ext (Prod.ext hs₅ rfl)
          dsimp only [ofStage2]; rw [h1]; exact hEq_i5
        · refine ⟨Sum.inr ⟨j, Sum.inr l⟩, Sigma.ext hi₄.symm ?_⟩
          have h1 : (⟨(e₅B j (l.cast (hThinB j).hgen), .second), Or.inl rfl⟩ :
              (r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).Outlet) = ⟨(s₅, .second), hf₅⟩ :=
            Subtype.ext (Prod.ext hs₅ rfl)
          dsimp only [ofStage2]; rw [h1]; exact hEq_i5
  let equivIdx5 : Stage2Idx ≃ Idx5 := Equiv.ofBijective ofStage2 hofStage2_bij
  -- Step 4: Compactness of `K_r4_r5`, `T_col x`, `B_x x`, `K_base x`, and clean open room `Ω_open`.
  let K_r4_r5 : Set M := Φ '' (r₄.surface.image ∪ ⋃ i₄ : r₄.Outlet, (r₅ i₄).surface.image)
  have hKr4r5_cpt : IsCompact K_r4_r5 := by
    have _instO4 : Finite r₄.Outlet := inferInstance
    have h4 : IsCompact r₄.surface.image :=
      r₄.surface.image_eq ▸ r₄.surface.sites.isCompact_zeroSection.image_of_continuousOn r₄.surface.diffeoOn.cont
    have h5 : ∀ i₄, IsCompact (r₅ i₄).surface.image := fun i₄ =>
      (r₅ i₄).surface.image_eq ▸ (r₅ i₄).surface.sites.isCompact_zeroSection.image_of_continuousOn (r₅ i₄).surface.diffeoOn.cont
    exact (h4.union (isCompact_iUnion h5)).image_of_continuousOn
      (hΦ_cd.continuousOn.mono (union_subset hr₄_W (iUnion_subset hr₅_W)))
  let Ω_open : Set M := U_open \ K_r4_r5
  have hΩ_open : IsOpen Ω_open := hU_open.sdiff hKr4r5_cpt.isClosed
  have hAttCpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.mp
      ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hHandleCpt : CompactSpace StandardHandle := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact inferInstance
  let T_col : Stage2Idx → Set M := fun x =>
    match x with
    | Sum.inl ⟨j, Sum.inl l⟩ => (S_A_fin j).torusMap l '' (thinCollarModel4D ρ_sub false '' fplusThinCollarBand)
    | Sum.inl ⟨j, Sum.inr l⟩ => (S_A_fin j).torusMap l '' (thinCollarModel4D ρ_sub true '' fplusThinCollarBand)
    | Sum.inr ⟨j, Sum.inl l⟩ => (S_B_fin j).torusMap l '' (thinCollarModel4D ρ_sub false '' fplusThinCollarBand)
    | Sum.inr ⟨j, Sum.inr l⟩ => (S_B_fin j).torusMap l '' (thinCollarModel4D ρ_sub true '' fplusThinCollarBand)
  let ρ_cur_of : Stage2Idx → ℝ := fun x =>
    match x with | Sum.inl ⟨j, _⟩ => ρ_A j | Sum.inr ⟨j, _⟩ => ρ_B j
  let g_of : Stage2Idx → FramedCircle := fun x => (r₅ (ofStage2 x).1).outletCircle (ofStage2 x).2
  let B_x : Stage2Idx → Set M := fun x =>
    Φ '' ((g_of x).chart '' ({z : ℂ | 1 - 2 * (ρ_cur_of x * ρ_sub * ρ_tor5) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))
  let K_base : Stage2Idx → Set M := fun x => Set.range (Δ x).disc.framing ∪ T_col x
  have hTcol_cpt : ∀ x, IsCompact (T_col x) := by
    have hsub_dom : fplusThinCollarBand ⊆ thinCollarDom ρ_sub := fun z hz =>
      thinCollarDom_of_band hρsub0 hρsub_lt1 hz.1 hz.2.1 hz.2.2
    have hsub_mpt : ∀ side : Bool, thinCollarModel4D ρ_sub side '' fplusThinCollarBand ⊆ modelPuncturedTorus4D := by
      rintro side _ ⟨z, hz, rfl⟩; exact thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 side hz.1 hz.2.1 hz.2.2
    rintro (⟨j, l | l⟩ | ⟨j, l | l⟩)
    · exact (fplus_isCompact_thinCollarBand.image_of_continuousOn
        ((thinCollarModel4D_contDiffOn ρ_sub false).continuousOn.mono hsub_dom)).image_of_continuousOn
        (((S_A_fin j).contMDiffOn_torusMap l).continuousOn.mono ((hsub_mpt false).trans ((S_A_fin j).torus_subset_dom l)))
    · exact (fplus_isCompact_thinCollarBand.image_of_continuousOn
        ((thinCollarModel4D_contDiffOn ρ_sub true).continuousOn.mono hsub_dom)).image_of_continuousOn
        (((S_A_fin j).contMDiffOn_torusMap l).continuousOn.mono ((hsub_mpt true).trans ((S_A_fin j).torus_subset_dom l)))
    · exact (fplus_isCompact_thinCollarBand.image_of_continuousOn
        ((thinCollarModel4D_contDiffOn ρ_sub false).continuousOn.mono hsub_dom)).image_of_continuousOn
        (((S_B_fin j).contMDiffOn_torusMap l).continuousOn.mono ((hsub_mpt false).trans ((S_B_fin j).torus_subset_dom l)))
    · exact (fplus_isCompact_thinCollarBand.image_of_continuousOn
        ((thinCollarModel4D_contDiffOn ρ_sub true).continuousOn.mono hsub_dom)).image_of_continuousOn
        (((S_B_fin j).contMDiffOn_torusMap l).continuousOn.mono ((hsub_mpt true).trans ((S_B_fin j).torus_subset_dom l)))
  have hBx_cpt : ∀ x, IsCompact (B_x x) := fun x => by
    have hρle : 2 * (ρ_cur_of x * ρ_sub * ρ_tor5) ≤ 2 * ρ_tor5 := by
      rcases x with ⟨j, _⟩ | ⟨j, _⟩ <;> dsimp [ρ_cur_of, ρ_sub] <;>
        nlinarith [(hρAB j).1, (hρAB j).2.1, (hρAB j).2.2.1, (hρAB j).2.2.2, hρtor5_pos]
    have hann_cpt : IsCompact ({z : ℂ | 1 - 2 * (ρ_cur_of x * ρ_sub * ρ_tor5) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
      ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun _ hz => mem_closedBall_zero_iff.mpr hz.2)).prod isCompact_singleton
    have hsub_ann : ({z : ℂ | 1 - 2 * (ρ_cur_of x * ρ_sub * ρ_tor5) ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) ⊆
        closedUnitAnnulus (1 - 2 * ρ_tor5) ×ˢ ({(0 : ℂ)} : Set ℂ) :=
      Set.prod_mono (fun _ ⟨hlo, hhi⟩ => ⟨by linarith, hhi⟩) Subset.rfl
    have h1 := hann_cpt.image_of_continuousOn ((hOut5_dif (ofStage2 x).1 (ofStage2 x).2).1.cont.mono hsub_ann)
    exact h1.image_of_continuousOn
      (hΦ_cd.continuousOn.mono ((image_mono hsub_ann).trans
        ((hOut5_dif (ofStage2 x).1 (ofStage2 x).2).2.trans (hUc4_props (ofStage2 x).1).2.1)))
  have hKbase_cpt : ∀ x, IsCompact (K_base x) := fun x =>
    (isCompact_range (Δ x).disc.framing.continuous).union (hTcol_cpt x)
  have hBdy_sub_Tcol : ∀ x, Set.range (uniEngStage2OutletBdy S_A_fin S_B_fin x).map ⊆ T_col x := by
    have hp_band : ∀ p : attachingRegion, handleToEuc4 p.1 ∈ fplusThinCollarBand := fun p =>
      ⟨by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2],
       by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; norm_num,
       by simp [handleToEuc4, mem_closedBall_zero_iff.mp p.1.2.2]⟩
    rintro (⟨j, l | l⟩ | ⟨j, l | l⟩) _ ⟨p, rfl⟩
    · refine ⟨_, ⟨handleToEuc4 p.1, hp_band p, rfl⟩, ?_⟩
      rw [thinCollarModel4D_at_one]; exact ((S_A_fin j).basisA_eq l p).symm
    · refine ⟨_, ⟨handleToEuc4 p.1, hp_band p, rfl⟩, ?_⟩
      rw [thinCollarModel4D_at_one]; exact ((S_A_fin j).basisB_eq l p).symm
    · refine ⟨_, ⟨handleToEuc4 p.1, hp_band p, rfl⟩, ?_⟩
      rw [thinCollarModel4D_at_one]; exact ((S_B_fin j).basisA_eq l p).symm
    · refine ⟨_, ⟨handleToEuc4 p.1, hp_band p, rfl⟩, ?_⟩
      rw [thinCollarModel4D_at_one]; exact ((S_B_fin j).basisB_eq l p).symm
  -- Helper: `g_of x` chart formula
  have hg_chart_eq : ∀ x, (g_of x).chart =
      (r₅ (ofStage2 x).1).surface.chart ∘
        (r₅ (ofStage2 x).1).surface.sites.outletChart (ofStage2 x).2.1.1.1 (ofStage2 x).2.1.2 1 := fun x => by
    dsimp only [g_of]; rw [TowerStage.outletCircle, (r₅ _).surface.outgoingBoundary_eq, (r₅ _).freeFactorUntwisted _ (ofStage2 x).2.2]
  -- Helper: every `B_x x` sits inside the corresponding `S_cur.torusMap l '' modelPuncturedTorus4D`!
  let torOf : Stage2Idx → Set M := fun x =>
    match x with
    | Sum.inl ⟨j, Sum.inl l⟩ => (S_A_fin j).torusMap l '' modelPuncturedTorus4D
    | Sum.inl ⟨j, Sum.inr l⟩ => (S_A_fin j).torusMap l '' modelPuncturedTorus4D
    | Sum.inr ⟨j, Sum.inl l⟩ => (S_B_fin j).torusMap l '' modelPuncturedTorus4D
    | Sum.inr ⟨j, Sum.inr l⟩ => (S_B_fin j).torusMap l '' modelPuncturedTorus4D
  let thickOf : Stage2Idx → Set M := fun x =>
    match x with
    | Sum.inl ⟨j, _⟩ => (S_A_fin j).toThickened.thickening
    | Sum.inr ⟨j, _⟩ => (S_B_fin j).toThickened.thickening
  have hBx_in_tor : ∀ x, B_x x ⊆ torOf x := by
    rintro (⟨j, l | l⟩ | ⟨j, l | l⟩) _ ⟨_, ⟨⟨z, w0⟩, ⟨⟨hz_lo, hz_hi⟩, hw0⟩, rfl⟩, rfl⟩
    · rw [mem_singleton_iff] at hw0; subst hw0
      dsimp only [torOf]
      rw [hg_chart_eq (Sum.inl ⟨j, Sum.inl l⟩)]; dsimp only [ofStage2, Function.comp_apply]
      have hz_lo' : 1 - ρ_A j * ρ_tor5 ≤ ‖z‖ := by
        dsimp only [ρ_cur_of, ρ_sub] at hz_lo; nlinarith [(hρAB j).1, hρtor5_pos]
      obtain ⟨z_m, hzm, heq, _⟩ := fplus_outlet_innerBand_mem_thinTorus (hThinA j)
        (l.cast (hThinA j).hgen) (r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).surface (e₅A j (l.cast (hThinA j).hgen)).1
        hρtor5_pos hρtor5_le (hTorA j (l.cast (hThinA j).hgen)) .first hz_lo' hz_hi
      rw [show (l.cast (hThinA j).hgen).cast (hThinA j).hgen.symm = l from Fin.ext rfl] at heq
      exact ⟨z_m, hzm, heq.symm⟩
    · rw [mem_singleton_iff] at hw0; subst hw0
      dsimp only [torOf]
      rw [hg_chart_eq (Sum.inl ⟨j, Sum.inr l⟩)]; dsimp only [ofStage2, Function.comp_apply]
      have hz_lo' : 1 - ρ_A j * ρ_tor5 ≤ ‖z‖ := by
        dsimp only [ρ_cur_of, ρ_sub] at hz_lo; nlinarith [(hρAB j).1, hρtor5_pos]
      obtain ⟨z_m, hzm, heq, _⟩ := fplus_outlet_innerBand_mem_thinTorus (hThinA j)
        (l.cast (hThinA j).hgen) (r₅ ⟨(e₄ j, .first), Or.inl rfl⟩).surface (e₅A j (l.cast (hThinA j).hgen)).1
        hρtor5_pos hρtor5_le (hTorA j (l.cast (hThinA j).hgen)) .second hz_lo' hz_hi
      rw [show (l.cast (hThinA j).hgen).cast (hThinA j).hgen.symm = l from Fin.ext rfl] at heq
      exact ⟨z_m, hzm, heq.symm⟩
    · rw [mem_singleton_iff] at hw0; subst hw0
      dsimp only [torOf]
      rw [hg_chart_eq (Sum.inr ⟨j, Sum.inl l⟩)]; dsimp only [ofStage2, Function.comp_apply]
      have hz_lo' : 1 - ρ_B j * ρ_tor5 ≤ ‖z‖ := by
        dsimp only [ρ_cur_of, ρ_sub] at hz_lo; nlinarith [(hρAB j).2.2.1, hρtor5_pos]
      obtain ⟨z_m, hzm, heq, _⟩ := fplus_outlet_innerBand_mem_thinTorus (hThinB j)
        (l.cast (hThinB j).hgen) (r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).surface (e₅B j (l.cast (hThinB j).hgen)).1
        hρtor5_pos hρtor5_le (hTorB j (l.cast (hThinB j).hgen)) .first hz_lo' hz_hi
      rw [show (l.cast (hThinB j).hgen).cast (hThinB j).hgen.symm = l from Fin.ext rfl] at heq
      exact ⟨z_m, hzm, heq.symm⟩
    · rw [mem_singleton_iff] at hw0; subst hw0
      dsimp only [torOf]
      rw [hg_chart_eq (Sum.inr ⟨j, Sum.inr l⟩)]; dsimp only [ofStage2, Function.comp_apply]
      have hz_lo' : 1 - ρ_B j * ρ_tor5 ≤ ‖z‖ := by
        dsimp only [ρ_cur_of, ρ_sub] at hz_lo; nlinarith [(hρAB j).2.2.1, hρtor5_pos]
      obtain ⟨z_m, hzm, heq, _⟩ := fplus_outlet_innerBand_mem_thinTorus (hThinB j)
        (l.cast (hThinB j).hgen) (r₅ ⟨(e₄ j, .second), Or.inl rfl⟩).surface (e₅B j (l.cast (hThinB j).hgen)).1
        hρtor5_pos hρtor5_le (hTorB j (l.cast (hThinB j).hgen)) .second hz_lo' hz_hi
      rw [show (l.cast (hThinB j).hgen).cast (hThinB j).hgen.symm = l from Fin.ext rfl] at heq
      exact ⟨z_m, hzm, heq.symm⟩
  -- Helper: every `S_A_fin j` / `S_B_fin j` thickening lies inside `U_open`!
  have hSA_sub_U : ∀ j, (S_A_fin j).toThickened.thickening ⊆ U_open := fun j y hy =>
    hH2_U ⟨Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl ((hThinA j).hthick_sub hy))⟩))),
      Set.disjoint_left.mp (fplus_grope2_childBody_disj_bdy H₂ j false)
        (Or.inl (Or.inl ((hThinA j).hthick_sub hy)))⟩
  have hSB_sub_U : ∀ j, (S_B_fin j).toThickened.thickening ⊆ U_open := fun j y hy =>
    hH2_U ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl ((hThinB j).hthick_sub hy))⟩)),
      Set.disjoint_left.mp (fplus_grope2_childBody_disj_bdy H₂ j true)
        (Or.inl (Or.inl ((hThinB j).hthick_sub hy)))⟩
  have hTcol_sub_thick : ∀ x, T_col x ⊆ thickOf x := by
    rintro (⟨j, l | l⟩ | ⟨j, l | l⟩) _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · dsimp only [thickOf]; rw [(S_A_fin j).thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨l, _, thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2, rfl⟩)
    · dsimp only [thickOf]; rw [(S_A_fin j).thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨l, _, thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2, rfl⟩)
    · dsimp only [thickOf]; rw [(S_B_fin j).thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨l, _, thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2, rfl⟩)
    · dsimp only [thickOf]; rw [(S_B_fin j).thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨l, _, thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2, rfl⟩)
  have hBx_sub_thick : ∀ x, B_x x ⊆ thickOf x := by
    rintro (⟨j, l | l⟩ | ⟨j, l | l⟩) y hy
    · dsimp only [thickOf]; rw [(S_A_fin j).thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hBx_in_tor (Sum.inl ⟨j, Sum.inl l⟩) hy⟩)
    · dsimp only [thickOf]; rw [(S_A_fin j).thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hBx_in_tor (Sum.inl ⟨j, Sum.inr l⟩) hy⟩)
    · dsimp only [thickOf]; rw [(S_B_fin j).thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hBx_in_tor (Sum.inr ⟨j, Sum.inl l⟩) hy⟩)
    · dsimp only [thickOf]; rw [(S_B_fin j).thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hBx_in_tor (Sum.inr ⟨j, Sum.inr l⟩) hy⟩)
  -- Helper: `K_r4_r5 ⊆ K_r4_col ∪ H₂.stage.thickening ∪ (⋃ j, (S_A_fin j).coreSurface) ∪ (⋃ j, (S_B_fin j).coreSurface)`
  have hKr4r5_cov : K_r4_r5 ⊆
      (Φ '' (r₄.surface.attachingBoundary.chart '' ({z : ℂ | 1 - ρ₄ ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))) ∪
      H₂.stage.toThickened.thickening ∪
      (⋃ j, (S_A_fin j).toThickened.coreSurface) ∪
      (⋃ j, (S_B_fin j).toThickened.coreSurface) := by
    rintro _ ⟨w, hw4 | hw5, rfl⟩
    · rcases hCov4 ⟨w, hw4, rfl⟩ with hcs | hcol
      · exact Or.inl (Or.inl (Or.inr (H₂.stage.toThickened.coreSurface_subset hcs)))
      · exact Or.inl (Or.inl (Or.inl hcol))
    · rcases mem_iUnion.mp hw5 with ⟨i₄, hi₄⟩
      rcases i₄ with ⟨⟨s₄, f₄⟩, hf₄⟩
      let j := e₄.symm s₄
      have hs₄ : e₄ j = s₄ := e₄.apply_symm_apply s₄
      cases f₄
      · have hEq : (⟨(s₄, .first), hf₄⟩ : r₄.Outlet) = ⟨(e₄ j, .first), Or.inl rfl⟩ :=
          Subtype.ext (Prod.ext hs₄.symm rfl)
        rw [hEq] at hi₄
        rcases hCov5A j ⟨w, hi₄, rfl⟩ with hcs | hS4
        · rw [← (hThinA j).hcore] at hcs
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hcs⟩))
        · exact Or.inl (Or.inl (Or.inr hS4))
      · have hEq : (⟨(s₄, .second), hf₄⟩ : r₄.Outlet) = ⟨(e₄ j, .second), Or.inl rfl⟩ :=
          Subtype.ext (Prod.ext hs₄.symm rfl)
        rw [hEq] at hi₄
        rcases hCov5B j ⟨w, hi₄, rfl⟩ with hcs | hS4
        · rw [← (hThinB j).hcore] at hcs
          exact Or.inr (mem_iUnion.mpr ⟨j, hcs⟩)
        · exact Or.inl (Or.inl (Or.inr hS4))
  -- Step 5: `K_base x ⊆ Ω_open`, pairwise disjointness of `K_base`, and `Disjoint (K_base x) (B_x x')` for `x ≠ x'`!
  have hTcol_sub_Ω : ∀ x, T_col x ⊆ Ω_open := by
    rintro (⟨j, l | l⟩ | ⟨j, l | l⟩) y hy
    · have hyTh : y ∈ (S_A_fin j).toThickened.thickening := hTcol_sub_thick (Sum.inl ⟨j, Sum.inl l⟩) hy
      refine ⟨hSA_sub_U j hyTh, fun hK => ?_⟩
      rcases hKr4r5_cov hK with ((hcol | hS4) | hA) | hB
      · exact Set.disjoint_left.mp hU_disj_Kr4 (hSA_sub_U j hyTh) hcol
      · exact Set.disjoint_left.mp (fplus_thinCollar_disj_stage4_thickening (hThinA j)
          (fun _ ⟨h1, h2⟩ => (H₂.childA_inter_stage j) ▸ ⟨Or.inl (Or.inl h1), h2⟩) l false hρsub0 hρsub_lt1) hy hS4
      · rcases mem_iUnion.mp hA with ⟨j', hj'⟩
        by_cases hjj : j = j'
        · subst hjj; exact Set.disjoint_left.mp (fplus_thinCollar_disj_coreSurface (S_A_fin j) l false hρsub0 hρsub_lt1) hy hj'
        · exact Set.disjoint_left.mp (H₂.child_body_pw (show (Sum.inl j : Fin _ ⊕ Fin _) ≠ Sum.inl j' from fun h => hjj (Sum.inl.inj h)))
            (Or.inl (Or.inl ((hThinA j).hthick_sub hyTh)))
            (Or.inl (Or.inl ((hThinA j').hthick_sub ((S_A_fin j').toThickened.coreSurface_subset hj'))))
      · rcases mem_iUnion.mp hB with ⟨j', hj'⟩
        exact Set.disjoint_left.mp (H₂.child_body_pw Sum.inl_ne_inr)
          (Or.inl (Or.inl ((hThinA j).hthick_sub hyTh)))
          (Or.inl (Or.inl ((hThinB j').hthick_sub ((S_B_fin j').toThickened.coreSurface_subset hj'))))
    · have hyTh : y ∈ (S_A_fin j).toThickened.thickening := hTcol_sub_thick (Sum.inl ⟨j, Sum.inr l⟩) hy
      refine ⟨hSA_sub_U j hyTh, fun hK => ?_⟩
      rcases hKr4r5_cov hK with ((hcol | hS4) | hA) | hB
      · exact Set.disjoint_left.mp hU_disj_Kr4 (hSA_sub_U j hyTh) hcol
      · exact Set.disjoint_left.mp (fplus_thinCollar_disj_stage4_thickening (hThinA j)
          (fun _ ⟨h1, h2⟩ => (H₂.childA_inter_stage j) ▸ ⟨Or.inl (Or.inl h1), h2⟩) l true hρsub0 hρsub_lt1) hy hS4
      · rcases mem_iUnion.mp hA with ⟨j', hj'⟩
        by_cases hjj : j = j'
        · subst hjj; exact Set.disjoint_left.mp (fplus_thinCollar_disj_coreSurface (S_A_fin j) l true hρsub0 hρsub_lt1) hy hj'
        · exact Set.disjoint_left.mp (H₂.child_body_pw (show (Sum.inl j : Fin _ ⊕ Fin _) ≠ Sum.inl j' from fun h => hjj (Sum.inl.inj h)))
            (Or.inl (Or.inl ((hThinA j).hthick_sub hyTh)))
            (Or.inl (Or.inl ((hThinA j').hthick_sub ((S_A_fin j').toThickened.coreSurface_subset hj'))))
      · rcases mem_iUnion.mp hB with ⟨j', hj'⟩
        exact Set.disjoint_left.mp (H₂.child_body_pw Sum.inl_ne_inr)
          (Or.inl (Or.inl ((hThinA j).hthick_sub hyTh)))
          (Or.inl (Or.inl ((hThinB j').hthick_sub ((S_B_fin j').toThickened.coreSurface_subset hj'))))
    · have hyTh : y ∈ (S_B_fin j).toThickened.thickening := hTcol_sub_thick (Sum.inr ⟨j, Sum.inl l⟩) hy
      refine ⟨hSB_sub_U j hyTh, fun hK => ?_⟩
      rcases hKr4r5_cov hK with ((hcol | hS4) | hA) | hB
      · exact Set.disjoint_left.mp hU_disj_Kr4 (hSB_sub_U j hyTh) hcol
      · exact Set.disjoint_left.mp (fplus_thinCollar_disj_stage4_thickening (hThinB j)
          (fun _ ⟨h1, h2⟩ => (H₂.childB_inter_stage j) ▸ ⟨Or.inl (Or.inl h1), h2⟩) l false hρsub0 hρsub_lt1) hy hS4
      · rcases mem_iUnion.mp hA with ⟨j', hj'⟩
        exact Set.disjoint_left.mp (H₂.child_body_pw Sum.inr_ne_inl)
          (Or.inl (Or.inl ((hThinB j).hthick_sub hyTh)))
          (Or.inl (Or.inl ((hThinA j').hthick_sub ((S_A_fin j').toThickened.coreSurface_subset hj'))))
      · rcases mem_iUnion.mp hB with ⟨j', hj'⟩
        by_cases hjj : j = j'
        · subst hjj; exact Set.disjoint_left.mp (fplus_thinCollar_disj_coreSurface (S_B_fin j) l false hρsub0 hρsub_lt1) hy hj'
        · exact Set.disjoint_left.mp (H₂.child_body_pw (show (Sum.inr j : Fin _ ⊕ Fin _) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h)))
            (Or.inl (Or.inl ((hThinB j).hthick_sub hyTh)))
            (Or.inl (Or.inl ((hThinB j').hthick_sub ((S_B_fin j').toThickened.coreSurface_subset hj'))))
    · have hyTh : y ∈ (S_B_fin j).toThickened.thickening := hTcol_sub_thick (Sum.inr ⟨j, Sum.inr l⟩) hy
      refine ⟨hSB_sub_U j hyTh, fun hK => ?_⟩
      rcases hKr4r5_cov hK with ((hcol | hS4) | hA) | hB
      · exact Set.disjoint_left.mp hU_disj_Kr4 (hSB_sub_U j hyTh) hcol
      · exact Set.disjoint_left.mp (fplus_thinCollar_disj_stage4_thickening (hThinB j)
          (fun _ ⟨h1, h2⟩ => (H₂.childB_inter_stage j) ▸ ⟨Or.inl (Or.inl h1), h2⟩) l true hρsub0 hρsub_lt1) hy hS4
      · rcases mem_iUnion.mp hA with ⟨j', hj'⟩
        exact Set.disjoint_left.mp (H₂.child_body_pw Sum.inr_ne_inl)
          (Or.inl (Or.inl ((hThinB j).hthick_sub hyTh)))
          (Or.inl (Or.inl ((hThinA j').hthick_sub ((S_A_fin j').toThickened.coreSurface_subset hj'))))
      · rcases mem_iUnion.mp hB with ⟨j', hj'⟩
        by_cases hjj : j = j'
        · subst hjj; exact Set.disjoint_left.mp (fplus_thinCollar_disj_coreSurface (S_B_fin j) l true hρsub0 hρsub_lt1) hy hj'
        · exact Set.disjoint_left.mp (H₂.child_body_pw (show (Sum.inr j : Fin _ ⊕ Fin _) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h)))
            (Or.inl (Or.inl ((hThinB j).hthick_sub hyTh)))
            (Or.inl (Or.inl ((hThinB j').hthick_sub ((S_B_fin j').toThickened.coreSurface_subset hj'))))
  have hKbase_sub_Ω : ∀ x, K_base x ⊆ Ω_open := fun x =>
    union_subset (fun y hy => by
      rcases hΔ_rng x hy with ⟨hyU, hyNotTh⟩ | hyBdy
      · refine ⟨hyU, fun hK => ?_⟩
        rcases hKr4r5_cov hK with ((hcol | hS4) | hA) | hB
        · exact Set.disjoint_left.mp hU_disj_Kr4 hyU hcol
        · exact hyNotTh (Or.inl (Or.inl hS4))
        · rcases mem_iUnion.mp hA with ⟨j, hj⟩
          exact hyNotTh (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, (S_A_fin j).toThickened.coreSurface_subset hj⟩)))
        · rcases mem_iUnion.mp hB with ⟨j, hj⟩
          exact hyNotTh (Or.inr (mem_iUnion.mpr ⟨j, (S_B_fin j).toThickened.coreSurface_subset hj⟩))
      · exact hTcol_sub_Ω x (hBdy_sub_Tcol x hyBdy))
      (hTcol_sub_Ω x)
  have hTcol_pw : Pairwise (fun x₁ x₂ => Disjoint (T_col x₁) (T_col x₂)) := by
    have hAB_disj : ∀ j₁ j₂, Disjoint (S_A_fin j₁).toThickened.thickening (S_B_fin j₂).toThickened.thickening := fun j₁ j₂ =>
      (H₂.child_body_pw Sum.inl_ne_inr).mono
        ((hThinA j₁).hthick_sub.trans (subset_union_left.trans subset_union_left))
        ((hThinB j₂).hthick_sub.trans (subset_union_left.trans subset_union_left))
    have hAA_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (S_A_fin j₁).toThickened.thickening (S_A_fin j₂).toThickened.thickening :=
      fun j₁ j₂ hne => (H₂.child_body_pw (fun h => hne (Sum.inl.inj h))).mono
        ((hThinA j₁).hthick_sub.trans (subset_union_left.trans subset_union_left))
        ((hThinA j₂).hthick_sub.trans (subset_union_left.trans subset_union_left))
    have hBB_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (S_B_fin j₁).toThickened.thickening (S_B_fin j₂).toThickened.thickening :=
      fun j₁ j₂ hne => (H₂.child_body_pw (fun h => hne (Sum.inr.inj h))).mono
        ((hThinB j₁).hthick_sub.trans (subset_union_left.trans subset_union_left))
        ((hThinB j₂).hthick_sub.trans (subset_union_left.trans subset_union_left))
    intro x₁ x₂ hne
    have h1 := hTcol_sub_thick x₁
    have h2 := hTcol_sub_thick x₂
    rcases x₁ with ⟨j₁, l₁ | l₁⟩ | ⟨j₁, l₁ | l₁⟩ <;> rcases x₂ with ⟨j₂, l₂ | l₂⟩ | ⟨j₂, l₂ | l₂⟩
    · by_cases hj : j₁ = j₂
      · subst hj; exact ((S_A_fin j₁).torus_pw_disjoint (fun h => hne (by subst h; rfl))).mono
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
      · exact (hAA_disj j₁ j₂ hj).mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj
        by_cases hl : l₁ = l₂
        · subst hl; exact fplus_thinCollar_disj_opposite (S_A_fin j₁) l₁ false hρsub0 hρsub_lt1
        · exact ((S_A_fin j₁).torus_pw_disjoint hl).mono
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
      · exact (hAA_disj j₁ j₂ hj).mono h1 h2
    · exact (hAB_disj j₁ j₂).mono h1 h2
    · exact (hAB_disj j₁ j₂).mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj
        by_cases hl : l₁ = l₂
        · subst hl; exact fplus_thinCollar_disj_opposite (S_A_fin j₁) l₁ true hρsub0 hρsub_lt1
        · exact ((S_A_fin j₁).torus_pw_disjoint hl).mono
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
      · exact (hAA_disj j₁ j₂ hj).mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj; exact ((S_A_fin j₁).torus_pw_disjoint (fun h => hne (by subst h; rfl))).mono
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
      · exact (hAA_disj j₁ j₂ hj).mono h1 h2
    · exact (hAB_disj j₁ j₂).mono h1 h2
    · exact (hAB_disj j₁ j₂).mono h1 h2
    · exact (hAB_disj j₂ j₁).symm.mono h1 h2
    · exact (hAB_disj j₂ j₁).symm.mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj; exact ((S_B_fin j₁).torus_pw_disjoint (fun h => hne (by subst h; rfl))).mono
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
      · exact (hBB_disj j₁ j₂ hj).mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj
        by_cases hl : l₁ = l₂
        · subst hl; exact fplus_thinCollar_disj_opposite (S_B_fin j₁) l₁ false hρsub0 hρsub_lt1
        · exact ((S_B_fin j₁).torus_pw_disjoint hl).mono
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
      · exact (hBB_disj j₁ j₂ hj).mono h1 h2
    · exact (hAB_disj j₂ j₁).symm.mono h1 h2
    · exact (hAB_disj j₂ j₁).symm.mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj
        by_cases hl : l₁ = l₂
        · subst hl; exact fplus_thinCollar_disj_opposite (S_B_fin j₁) l₁ true hρsub0 hρsub_lt1
        · exact ((S_B_fin j₁).torus_pw_disjoint hl).mono
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
      · exact (hBB_disj j₁ j₂ hj).mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj; exact ((S_B_fin j₁).torus_pw_disjoint (fun h => hne (by subst h; rfl))).mono
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
      · exact (hBB_disj j₁ j₂ hj).mono h1 h2
  have hΔ_disj_Tcol : ∀ x₁ x₂, x₁ ≠ x₂ → Disjoint (Set.range (Δ x₁).disc.framing) (T_col x₂) := fun x₁ x₂ hne => by
    rw [Set.disjoint_left]; intro y hyΔ hyT
    rcases hΔ_rng x₁ hyΔ with ⟨_, hyNotTh⟩ | hyBdy
    · have hyT' := hTcol_sub_thick x₂ hyT
      rcases x₂ with ⟨j, _⟩ | ⟨j, _⟩
      · exact hyNotTh (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyT'⟩)))
      · exact hyNotTh (Or.inr (mem_iUnion.mpr ⟨j, hyT'⟩))
    · exact Set.disjoint_left.mp (hTcol_pw hne) (hBdy_sub_Tcol x₁ hyBdy) hyT
  have hKbase_pw : Pairwise (fun x₁ x₂ => Disjoint (K_base x₁) (K_base x₂)) := fun x₁ x₂ hne =>
    Disjoint.union_left
      (Disjoint.union_right (hΔ_pw hne) (hΔ_disj_Tcol x₁ x₂ hne))
      (Disjoint.union_right (hΔ_disj_Tcol x₂ x₁ hne.symm).symm (hTcol_pw hne))
  have hTcol_disj_Bx : ∀ x₁ x₂, x₁ ≠ x₂ → Disjoint (T_col x₁) (B_x x₂) := by
    have hAB_disj : ∀ j₁ j₂, Disjoint (S_A_fin j₁).toThickened.thickening (S_B_fin j₂).toThickened.thickening := fun j₁ j₂ =>
      (H₂.child_body_pw Sum.inl_ne_inr).mono
        ((hThinA j₁).hthick_sub.trans (subset_union_left.trans subset_union_left))
        ((hThinB j₂).hthick_sub.trans (subset_union_left.trans subset_union_left))
    have hAA_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (S_A_fin j₁).toThickened.thickening (S_A_fin j₂).toThickened.thickening :=
      fun j₁ j₂ hne => (H₂.child_body_pw (fun h => hne (Sum.inl.inj h))).mono
        ((hThinA j₁).hthick_sub.trans (subset_union_left.trans subset_union_left))
        ((hThinA j₂).hthick_sub.trans (subset_union_left.trans subset_union_left))
    have hBB_disj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (S_B_fin j₁).toThickened.thickening (S_B_fin j₂).toThickened.thickening :=
      fun j₁ j₂ hne => (H₂.child_body_pw (fun h => hne (Sum.inr.inj h))).mono
        ((hThinB j₁).hthick_sub.trans (subset_union_left.trans subset_union_left))
        ((hThinB j₂).hthick_sub.trans (subset_union_left.trans subset_union_left))
    have hBx_sub_big : ∀ x, B_x x ⊆
        Φ '' ((r₅ (ofStage2 x).1).surface.chart ''
          ((r₅ (ofStage2 x).1).surface.sites.outletChart (ofStage2 x).2.1.1.1 (ofStage2 x).2.1.2 1 ''
            ({z : ℂ | 1 - ρ_cur_of x * ρ_tor5 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))) := fun x => by
      rintro _ ⟨_, ⟨⟨z, w0⟩, ⟨⟨hlo, hhi⟩, hw0⟩, rfl⟩, rfl⟩
      rw [hg_chart_eq x]; refine ⟨_, ⟨_, ⟨(z, w0), ⟨⟨?_, hhi⟩, hw0⟩, rfl⟩, rfl⟩, rfl⟩
      rcases x with ⟨j, _⟩ | ⟨j, _⟩ <;> dsimp only [ρ_cur_of, ρ_sub] at hlo ⊢ <;>
        nlinarith [(hρAB j).1, (hρAB j).2.2.1, hρtor5_pos]
    intro x₁ x₂ hne
    have h1 := hTcol_sub_thick x₁
    have h2 := hBx_sub_thick x₂
    have h2t := hBx_in_tor x₂
    have h2b := hBx_sub_big x₂
    rcases x₁ with ⟨j₁, l₁ | l₁⟩ | ⟨j₁, l₁ | l₁⟩ <;> rcases x₂ with ⟨j₂, l₂ | l₂⟩ | ⟨j₂, l₂ | l₂⟩
    · by_cases hj : j₁ = j₂
      · subst hj; exact ((S_A_fin j₁).torus_pw_disjoint (fun h => hne (by subst h; rfl))).mono
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
          h2t
      · exact (hAA_disj j₁ j₂ hj).mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj
        by_cases hl : l₁ = l₂
        · subst hl
          have hd := fplus_outlet_innerBand_disj_otherSide_thinCollar (hThinA j₁) (l₁.cast (hThinA j₁).hgen)
            (r₅ ⟨(e₄ j₁, .first), Or.inl rfl⟩).surface (e₅A j₁ (l₁.cast (hThinA j₁).hgen)).1
            hρtor5_pos hρtor5_le hρsub0 hρsub_lt1 (hTorA j₁ (l₁.cast (hThinA j₁).hgen)) true
          rw [show (l₁.cast (hThinA j₁).hgen).cast (hThinA j₁).hgen.symm = l₁ from Fin.ext rfl] at hd
          exact hd.symm.mono_right h2b
        · exact ((S_A_fin j₁).torus_pw_disjoint hl).mono
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
            h2t
      · exact (hAA_disj j₁ j₂ hj).mono h1 h2
    · exact (hAB_disj j₁ j₂).mono h1 h2
    · exact (hAB_disj j₁ j₂).mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj
        by_cases hl : l₁ = l₂
        · subst hl
          have hd := fplus_outlet_innerBand_disj_otherSide_thinCollar (hThinA j₁) (l₁.cast (hThinA j₁).hgen)
            (r₅ ⟨(e₄ j₁, .first), Or.inl rfl⟩).surface (e₅A j₁ (l₁.cast (hThinA j₁).hgen)).1
            hρtor5_pos hρtor5_le hρsub0 hρsub_lt1 (hTorA j₁ (l₁.cast (hThinA j₁).hgen)) false
          rw [show (l₁.cast (hThinA j₁).hgen).cast (hThinA j₁).hgen.symm = l₁ from Fin.ext rfl] at hd
          exact hd.symm.mono_right h2b
        · exact ((S_A_fin j₁).torus_pw_disjoint hl).mono
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
            h2t
      · exact (hAA_disj j₁ j₂ hj).mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj; exact ((S_A_fin j₁).torus_pw_disjoint (fun h => hne (by subst h; rfl))).mono
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
          h2t
      · exact (hAA_disj j₁ j₂ hj).mono h1 h2
    · exact (hAB_disj j₁ j₂).mono h1 h2
    · exact (hAB_disj j₁ j₂).mono h1 h2
    · exact (hAB_disj j₂ j₁).symm.mono h1 h2
    · exact (hAB_disj j₂ j₁).symm.mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj; exact ((S_B_fin j₁).torus_pw_disjoint (fun h => hne (by subst h; rfl))).mono
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
          h2t
      · exact (hBB_disj j₁ j₂ hj).mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj
        by_cases hl : l₁ = l₂
        · subst hl
          have hd := fplus_outlet_innerBand_disj_otherSide_thinCollar (hThinB j₁) (l₁.cast (hThinB j₁).hgen)
            (r₅ ⟨(e₄ j₁, .second), Or.inl rfl⟩).surface (e₅B j₁ (l₁.cast (hThinB j₁).hgen)).1
            hρtor5_pos hρtor5_le hρsub0 hρsub_lt1 (hTorB j₁ (l₁.cast (hThinB j₁).hgen)) true
          rw [show (l₁.cast (hThinB j₁).hgen).cast (hThinB j₁).hgen.symm = l₁ from Fin.ext rfl] at hd
          exact hd.symm.mono_right h2b
        · exact ((S_B_fin j₁).torus_pw_disjoint hl).mono
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 false hz.1 hz.2.1 hz.2.2)
            h2t
      · exact (hBB_disj j₁ j₂ hj).mono h1 h2
    · exact (hAB_disj j₂ j₁).symm.mono h1 h2
    · exact (hAB_disj j₂ j₁).symm.mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj
        by_cases hl : l₁ = l₂
        · subst hl
          have hd := fplus_outlet_innerBand_disj_otherSide_thinCollar (hThinB j₁) (l₁.cast (hThinB j₁).hgen)
            (r₅ ⟨(e₄ j₁, .second), Or.inl rfl⟩).surface (e₅B j₁ (l₁.cast (hThinB j₁).hgen)).1
            hρtor5_pos hρtor5_le hρsub0 hρsub_lt1 (hTorB j₁ (l₁.cast (hThinB j₁).hgen)) false
          rw [show (l₁.cast (hThinB j₁).hgen).cast (hThinB j₁).hgen.symm = l₁ from Fin.ext rfl] at hd
          exact hd.symm.mono_right h2b
        · exact ((S_B_fin j₁).torus_pw_disjoint hl).mono
            (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
            h2t
      · exact (hBB_disj j₁ j₂ hj).mono h1 h2
    · by_cases hj : j₁ = j₂
      · subst hj; exact ((S_B_fin j₁).torus_pw_disjoint (fun h => hne (by subst h; rfl))).mono
          (image_mono fun _ ⟨z, hz, hEq⟩ => hEq ▸ thinCollarModel4D_mem_torus hρsub0 hρsub_lt1 true hz.1 hz.2.1 hz.2.2)
          h2t
      · exact (hBB_disj j₁ j₂ hj).mono h1 h2
  have hKbase_disj_Bx : ∀ x₁ x₂, x₁ ≠ x₂ → Disjoint (K_base x₁) (B_x x₂) := fun x₁ x₂ hne => by
    refine Disjoint.union_left ?_ (hTcol_disj_Bx x₁ x₂ hne)
    rw [Set.disjoint_left]; intro y hyΔ hyB
    rcases hΔ_rng x₁ hyΔ with ⟨_, hyNotTh⟩ | hyBdy
    · have hyB' := hBx_sub_thick x₂ hyB
      rcases x₂ with ⟨j, _⟩ | ⟨j, _⟩
      · exact hyNotTh (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyB'⟩)))
      · exact hyNotTh (Or.inr (mem_iUnion.mpr ⟨j, hyB'⟩))
    · exact Set.disjoint_left.mp (hTcol_disj_Bx x₁ x₂ hne) (hBdy_sub_Tcol x₁ hyBdy) hyB
  -- Step 6: Build pairwise-disjoint `V_seam x ⊆ Ω_open` and extend `Δ x → C_ext x` onto `S_thin`!
  let bdySet : Stage2Idx → Set M := fun x => Set.range (uniEngStage2OutletBdy S_A_fin S_B_fin x).map
  have hbdySet_cpt : ∀ x, IsCompact (bdySet x) := fun x =>
    isCompact_range (uniEngStage2OutletBdy S_A_fin S_B_fin x).isEmbedding.continuous
  have hbdySet_ne : ∀ x, (bdySet x).Nonempty := fun x =>
    ⟨(uniEngStage2OutletBdy S_A_fin S_B_fin x).map
      ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩, mem_range_self _⟩
  let V_seam : Stage2Idx → Set M := fun x =>
    {y ∈ Ω_open |
      (∀ x' : Stage2Idx, x' ≠ x → y ∉ K_base x' ∧ y ∉ B_x x') ∧
      (∀ x' : Stage2Idx, x' ≠ x → Metric.infDist y (bdySet x) < Metric.infDist y (bdySet x'))}
  have hVseam_open : ∀ x, IsOpen (V_seam x) := fun x => by
    have hEq : V_seam x = Ω_open ∩
        ((⋂ x' ∈ Finset.univ.filter (· ≠ x), ((K_base x')ᶜ ∩ (B_x x')ᶜ)) ∩
         (⋂ x' ∈ Finset.univ.filter (· ≠ x), {y : M | Metric.infDist y (bdySet x) < Metric.infDist y (bdySet x')})) := by
      ext y; simp [V_seam]; tauto
    rw [hEq]
    exact hΩ_open.inter
      ((isOpen_biInter_finset fun x' _ =>
          (hKbase_cpt x').isClosed.isOpen_compl.inter (hBx_cpt x').isClosed.isOpen_compl).inter
        (isOpen_biInter_finset fun x' _ =>
          isOpen_lt (Metric.continuous_infDist_pt (bdySet x)) (Metric.continuous_infDist_pt (bdySet x'))))
  have hVseam_bdy : ∀ x, bdySet x ⊆ V_seam x := fun x y hy => by
    refine ⟨hTcol_sub_Ω x (hBdy_sub_Tcol x hy), fun x' hne => ⟨?_, ?_⟩, fun x' hne => ?_⟩
    · exact fun hmem => Set.disjoint_left.mp (hKbase_pw hne.symm) (Or.inr (hBdy_sub_Tcol x hy)) hmem
    · exact fun hmem => Set.disjoint_left.mp (hKbase_disj_Bx x x' hne.symm) (Or.inr (hBdy_sub_Tcol x hy)) hmem
    · rw [Metric.infDist_zero_of_mem hy]
      refine (Metric.infDist_pos_iff_notMem_closure (hbdySet_ne x')).mp ?_
      rw [(hbdySet_cpt x').isClosed.closure_eq]
      exact fun hmem => Set.disjoint_left.mp (hTcol_pw hne.symm) (hBdy_sub_Tcol x hy) (hBdy_sub_Tcol x' hmem)
  have hVseam_pw : Pairwise (fun x₁ x₂ => Disjoint (V_seam x₁) (V_seam x₂)) := fun x₁ x₂ hne => by
    dsimp only; rw [Set.disjoint_left]; intro y hy₁ hy₂
    linarith [hy₁.2.2 x₂ hne.symm, hy₂.2.2 x₁ hne]
  have hVseam_sub_Ω : ∀ x, V_seam x ⊆ Ω_open := fun _ _ hy => hy.1
  have hExt_ex : ∀ x : Stage2Idx,
      let b_thin : FramedDiskBoundary M K_obs := uniEngStage2OutletBdy S_thin_A S_thin_B x
      ∃ C_ext : SmoothCap4D b_thin,
        Set.range C_ext.disc.framing ⊆ K_base x ∪ V_seam x ∧
        Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (match x with
            | Sum.inl ⟨j, _⟩ => (S_thin_A j).toThickened.thickening
            | Sum.inr ⟨j, _⟩ => (S_thin_B j).toThickened.thickening) ∧
        (∀ u v : ClosedD2, u ≠ v → C_ext.disc.core u = C_ext.disc.core v → ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1) ∧
        (∀ u v : ClosedD2, u ≠ v → C_ext.disc.core u = C_ext.disc.core v →
          manifoldTransverseSign4D orient (discCoreMap4D C_ext.disc) (discCoreMap4D C_ext.disc) u.1 v.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_ext.disc.core p.1 = C_ext.disc.core p.2}.Finite ∧
        (∀ u v w : ClosedD2, u ≠ v → u ≠ w → v ≠ w →
          C_ext.disc.core u = C_ext.disc.core v → C_ext.disc.core u ≠ C_ext.disc.core w) ∧
        discSelfInterSignSum orient C_ext.disc = 0 := by
    rintro (⟨j, l | l⟩ | ⟨j, l | l⟩)
    · have hC_disj : Disjoint ((Δ (Sum.inl ⟨j, Sum.inl l⟩)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (S_A_fin j).toThickened.thickening := by
        rw [Set.disjoint_left]; intro y hy1 hy2
        exact (hΔ_open (Sum.inl ⟨j, Sum.inl l⟩) hy1).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy2⟩)))
      obtain ⟨C_ext, hRng, hDisj, _, hdp, htr, hfin, hnt, hbal⟩ :=
        fplus_extendBalancedCap_to_thinNormal orient (S_A_fin j) l false hδsub0 hδsub8 hρsub0 hρsub_half
          (Δ (Sum.inl ⟨j, Sum.inl l⟩)) hC_disj (hΔ_dp _) (hΔ_sign _) (hΔ_fin _) (hΔ_nt _)
          ∅ isClosed_empty (disjoint_empty _) (disjoint_empty _) (disjoint_empty _)
          (V_seam (Sum.inl ⟨j, Sum.inl l⟩)) (hVseam_open _) (hVseam_bdy (Sum.inl ⟨j, Sum.inl l⟩))
          (hU_obs.mono_left ((hVseam_sub_Ω _).trans sdiff_subset)) (disjoint_empty _)
      exact ⟨C_ext, hRng, hDisj, hdp, htr, hfin, hnt, hbal.trans (hΔ_bal _)⟩
    · have hC_disj : Disjoint ((Δ (Sum.inl ⟨j, Sum.inr l⟩)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (S_A_fin j).toThickened.thickening := by
        rw [Set.disjoint_left]; intro y hy1 hy2
        exact (hΔ_open (Sum.inl ⟨j, Sum.inr l⟩) hy1).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy2⟩)))
      obtain ⟨C_ext, hRng, hDisj, _, hdp, htr, hfin, hnt, hbal⟩ :=
        fplus_extendBalancedCap_to_thinNormal orient (S_A_fin j) l true hδsub0 hδsub8 hρsub0 hρsub_half
          (Δ (Sum.inl ⟨j, Sum.inr l⟩)) hC_disj (hΔ_dp _) (hΔ_sign _) (hΔ_fin _) (hΔ_nt _)
          ∅ isClosed_empty (disjoint_empty _) (disjoint_empty _) (disjoint_empty _)
          (V_seam (Sum.inl ⟨j, Sum.inr l⟩)) (hVseam_open _) (hVseam_bdy (Sum.inl ⟨j, Sum.inr l⟩))
          (hU_obs.mono_left ((hVseam_sub_Ω _).trans sdiff_subset)) (disjoint_empty _)
      exact ⟨C_ext, hRng, hDisj, hdp, htr, hfin, hnt, hbal.trans (hΔ_bal _)⟩
    · have hC_disj : Disjoint ((Δ (Sum.inr ⟨j, Sum.inl l⟩)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (S_B_fin j).toThickened.thickening := by
        rw [Set.disjoint_left]; intro y hy1 hy2
        exact (hΔ_open (Sum.inr ⟨j, Sum.inl l⟩) hy1).2 (Or.inr (mem_iUnion.mpr ⟨j, hy2⟩))
      obtain ⟨C_ext, hRng, hDisj, _, hdp, htr, hfin, hnt, hbal⟩ :=
        fplus_extendBalancedCap_to_thinNormal orient (S_B_fin j) l false hδsub0 hδsub8 hρsub0 hρsub_half
          (Δ (Sum.inr ⟨j, Sum.inl l⟩)) hC_disj (hΔ_dp _) (hΔ_sign _) (hΔ_fin _) (hΔ_nt _)
          ∅ isClosed_empty (disjoint_empty _) (disjoint_empty _) (disjoint_empty _)
          (V_seam (Sum.inr ⟨j, Sum.inl l⟩)) (hVseam_open _) (hVseam_bdy (Sum.inr ⟨j, Sum.inl l⟩))
          (hU_obs.mono_left ((hVseam_sub_Ω _).trans sdiff_subset)) (disjoint_empty _)
      exact ⟨C_ext, hRng, hDisj, hdp, htr, hfin, hnt, hbal.trans (hΔ_bal _)⟩
    · have hC_disj : Disjoint ((Δ (Sum.inr ⟨j, Sum.inr l⟩)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (S_B_fin j).toThickened.thickening := by
        rw [Set.disjoint_left]; intro y hy1 hy2
        exact (hΔ_open (Sum.inr ⟨j, Sum.inr l⟩) hy1).2 (Or.inr (mem_iUnion.mpr ⟨j, hy2⟩))
      obtain ⟨C_ext, hRng, hDisj, _, hdp, htr, hfin, hnt, hbal⟩ :=
        fplus_extendBalancedCap_to_thinNormal orient (S_B_fin j) l true hδsub0 hδsub8 hρsub0 hρsub_half
          (Δ (Sum.inr ⟨j, Sum.inr l⟩)) hC_disj (hΔ_dp _) (hΔ_sign _) (hΔ_fin _) (hΔ_nt _)
          ∅ isClosed_empty (disjoint_empty _) (disjoint_empty _) (disjoint_empty _)
          (V_seam (Sum.inr ⟨j, Sum.inr l⟩)) (hVseam_open _) (hVseam_bdy (Sum.inr ⟨j, Sum.inr l⟩))
          (hU_obs.mono_left ((hVseam_sub_Ω _).trans sdiff_subset)) (disjoint_empty _)
      exact ⟨C_ext, hRng, hDisj, hdp, htr, hfin, hnt, hbal.trans (hΔ_bal _)⟩
  choose C_ext hCext_rng hCext_disj hCext_dp hCext_sign hCext_fin hCext_nt hCext_bal using hExt_ex
  -- Step 7: Pairwise-disjoint private open rooms `V_priv_idx x ⊆ Ω_open` via `Metric.infDist` on `F_x`!
  let F_x : Stage2Idx → Set M := fun x => Set.range (C_ext x).disc.framing ∪ B_x x
  have hFx_cpt : ∀ x, IsCompact (F_x x) := fun x =>
    (isCompact_range (C_ext x).disc.framing.continuous).union (hBx_cpt x)
  have hFx_ne : ∀ x, (F_x x).Nonempty := fun x =>
    ⟨(C_ext x).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
      Or.inl (mem_range_self _)⟩
  have hCext_sub_Ω : ∀ x, Set.range (C_ext x).disc.framing ⊆ Ω_open := fun x =>
    (hCext_rng x).trans (union_subset (hKbase_sub_Ω x) (hVseam_sub_Ω x))
  have hCext_pw : Pairwise (fun x₁ x₂ => Disjoint (Set.range (C_ext x₁).disc.framing) (Set.range (C_ext x₂).disc.framing)) :=
    fun x₁ x₂ hne => (Disjoint.union_left
      (Disjoint.union_right (hKbase_pw hne)
        (Set.disjoint_left.mpr fun _ hy1 hy2 => (hy2.2.1 x₁ hne).1 hy1))
      (Disjoint.union_right
        (Set.disjoint_left.mpr fun _ hy1 hy2 => (hy1.2.1 x₂ hne.symm).1 hy2)
        (hVseam_pw hne))).mono (hCext_rng x₁) (hCext_rng x₂)
  have hCext_disj_Bx : ∀ x₁ x₂, x₁ ≠ x₂ → Disjoint (Set.range (C_ext x₁).disc.framing) (B_x x₂) := fun x₁ x₂ hne =>
    (Disjoint.union_left (hKbase_disj_Bx x₁ x₂ hne)
      (Set.disjoint_left.mpr fun _ hy1 hy2 => (hy1.2.1 x₂ hne.symm).2 hy2)).mono_left (hCext_rng x₁)
  -- Every point of `B_x x` with `‖z‖ < 1` lies in `Ω_open`, and `B_x x ∩ Ω_open` is pairwise disjoint!
  have hBx_open_in_Ω : ∀ x,
      Φ '' ((g_of x).chart '' ({z : ℂ | 1 - 2 * (ρ_cur_of x * ρ_sub * ρ_tor5) ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) ⊆
        Ω_open := by
    rintro x _ ⟨_, ⟨⟨z, w0⟩, ⟨⟨hlo, hlt⟩, hw0⟩, rfl⟩, rfl⟩
    rw [mem_singleton_iff] at hw0; subst hw0
    have hρle : 2 * (ρ_cur_of x * ρ_sub * ρ_tor5) ≤ 2 * ρ_tor5 := by
      rcases x with ⟨j, _⟩ | ⟨j, _⟩ <;> dsimp [ρ_cur_of, ρ_sub] <;>
        nlinarith [(hρAB j).1, (hρAB j).2.1, (hρAB j).2.2.1, (hρAB j).2.2.2, hρtor5_pos]
    have hB_mem : Φ ((g_of x).chart (z, 0)) ∈ B_x x :=
      ⟨_, ⟨(z, 0), ⟨⟨hlo, hlt.le⟩, rfl⟩, rfl⟩, rfl⟩
    have hyU : Φ ((g_of x).chart (z, 0)) ∈ U_open := by
      have hB_th := hBx_sub_thick x hB_mem
      rcases x with ⟨j, _⟩ | ⟨j, _⟩
      · exact hSA_sub_U j hB_th
      · exact hSB_sub_U j hB_th
    refine ⟨hyU, ?_⟩
    have hlo' : 1 - 2 * (ρ₄ / 64) ≤ ‖z‖ := by
      dsimp only [ρ_tor5] at hρle hlo; linarith
    have hlt' : ‖z‖ < 1 := hlt
    rintro ⟨w, hw4 | hw5, hEq⟩
    · have hgz_Uc4 : (g_of x).chart (z, 0) ∈ U_c4 (ofStage2 x).1 :=
        (hOut5_dif (ofStage2 x).1 (ofStage2 x).2).2 ⟨(z, 0), ⟨⟨hlo', hlt'.le⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp (hUc4_props (ofStage2 x).1).2.2.1 hgz_Uc4
        (hΦ_inj ((hUc4_props _).2.1 hgz_Uc4) (hr₄_W hw4) hEq.symm ▸ hw4)
    · have hgz_Uc4 : (g_of x).chart (z, 0) ∈ U_c4 (ofStage2 x).1 :=
        (hOut5_dif (ofStage2 x).1 (ofStage2 x).2).2 ⟨(z, 0), ⟨⟨hlo', hlt'.le⟩, rfl⟩, rfl⟩
      rcases mem_iUnion.mp hw5 with ⟨i₄', hi₄'⟩
      have hgz_eq := hΦ_inj ((hUc4_props _).2.1 hgz_Uc4) (hr₅_W i₄' hi₄') hEq.symm
      by_cases hi : i₄' = (ofStage2 x).1
      · subst hi
        exact hOut5_avoid (ofStage2 x).1 (ofStage2 x).2 z hlo' hlt'
          (hgz_eq.symm ▸ subset_union_left hi₄')
      · by_cases hbdy : w ∈ (r₅ i₄').surface.attachingBoundary.support
        · exact Set.disjoint_left.mp (hUc4_props (ofStage2 x).1).2.2.1 hgz_Uc4
            (hgz_eq ▸ hbdy5_sub i₄' hbdy)
        · exact Set.disjoint_left.mp (hUc4_pw (Ne.symm hi)) hgz_Uc4
            (hgz_eq ▸ (hUc4_props i₄').2.2.2 ⟨hi₄', hbdy⟩)
  have hBx_Ω_pw : Pairwise (fun x₁ x₂ => Disjoint (B_x x₁ ∩ Ω_open) (B_x x₂ ∩ Ω_open)) := by
    intro x₁ x₂ hne; rw [Set.disjoint_left]
    rintro y ⟨⟨_, ⟨⟨z₁, w₁⟩, ⟨⟨hlo₁, hhi₁⟩, hw₁⟩, rfl⟩, rfl⟩, hyΩ⟩
      ⟨⟨_, ⟨⟨z₂, w₂⟩, ⟨⟨hlo₂, hhi₂⟩, hw₂⟩, rfl⟩, hEq⟩, _⟩
    rw [mem_singleton_iff] at hw₁ hw₂; subst hw₁; subst hw₂
    have hρle₁ : 2 * (ρ_cur_of x₁ * ρ_sub * ρ_tor5) ≤ 2 * ρ_tor5 := by
      rcases x₁ with ⟨j, _⟩ | ⟨j, _⟩ <;> dsimp [ρ_cur_of, ρ_sub] <;>
        nlinarith [(hρAB j).1, (hρAB j).2.1, (hρAB j).2.2.1, (hρAB j).2.2.2, hρtor5_pos]
    have hρle₂ : 2 * (ρ_cur_of x₂ * ρ_sub * ρ_tor5) ≤ 2 * ρ_tor5 := by
      rcases x₂ with ⟨j, _⟩ | ⟨j, _⟩ <;> dsimp [ρ_cur_of, ρ_sub] <;>
        nlinarith [(hρAB j).1, (hρAB j).2.1, (hρAB j).2.2.1, (hρAB j).2.2.2, hρtor5_pos]
    have hlt₁ : ‖z₁‖ < 1 := lt_of_le_of_ne hhi₁ fun h1 => by
      apply hyΩ.2
      refine ⟨(g_of x₁).chart (z₁, 0), Or.inr (mem_iUnion.mpr ⟨(ofStage2 x₁).1, ?_⟩), rfl⟩
      have hmem : (g_of x₁).chart (z₁, 0) ∈ (g_of x₁).support := ⟨(z₁, 0), attachingCircle_iff.mpr ⟨h1, rfl⟩, rfl⟩
      exact ((r₅ (ofStage2 x₁).1).surface.outgoingBoundary_subset_interior _
        (by simpa [g_of, TowerStage.outletCircle] using hmem)).1
    have hlt₂ : ‖z₂‖ < 1 := lt_of_le_of_ne hhi₂ fun h1 => by
      apply hyΩ.2
      refine ⟨(g_of x₂).chart (z₂, 0), Or.inr (mem_iUnion.mpr ⟨(ofStage2 x₂).1, ?_⟩), hEq⟩
      have hmem : (g_of x₂).chart (z₂, 0) ∈ (g_of x₂).support := ⟨(z₂, 0), attachingCircle_iff.mpr ⟨h1, rfl⟩, rfl⟩
      exact ((r₅ (ofStage2 x₂).1).surface.outgoingBoundary_subset_interior _
        (by simpa [g_of, TowerStage.outletCircle] using hmem)).1
    have hlo₁' : 1 - 2 * (ρ₄ / 64) ≤ ‖z₁‖ := by
      dsimp only [ρ_tor5] at hρle₁ hlo₁; linarith
    have hlo₂' : 1 - 2 * (ρ₄ / 64) ≤ ‖z₂‖ := by
      dsimp only [ρ_tor5] at hρle₂ hlo₂; linarith
    have h1_U : ((r₅ (ofStage2 x₁).1).outletCircle (ofStage2 x₁).2).chart (z₁, 0) ∈ U_c4 (ofStage2 x₁).1 :=
      (hOut5_dif (ofStage2 x₁).1 (ofStage2 x₁).2).2 ⟨(z₁, 0), ⟨⟨hlo₁', hhi₁⟩, rfl⟩, rfl⟩
    have h2_U : ((r₅ (ofStage2 x₂).1).outletCircle (ofStage2 x₂).2).chart (z₂, 0) ∈ U_c4 (ofStage2 x₂).1 :=
      (hOut5_dif (ofStage2 x₂).1 (ofStage2 x₂).2).2 ⟨(z₂, 0), ⟨⟨hlo₂', hhi₂⟩, rfl⟩, rfl⟩
    have hch_eq := hΦ_inj ((hUc4_props _).2.1 h1_U) ((hUc4_props _).2.1 h2_U) hEq.symm
    have hof_ne : ofStage2 x₁ ≠ ofStage2 x₂ := fun h => hne (hofStage2_bij.1 h)
    generalize ofStage2 x₁ = o₁ at h1_U hch_eq hof_ne
    generalize ofStage2 x₂ = o₂ at h2_U hch_eq hof_ne
    rcases o₁ with ⟨a₁, b₁⟩
    rcases o₂ with ⟨a₂, b₂⟩
    dsimp only at h1_U h2_U hch_eq
    by_cases hi₄ : a₁ = a₂
    · subst hi₄
      have hi₅_ne : b₁ ≠ b₂ := fun h => hof_ne (by subst h; rfl)
      have hd := hOut5_pw a₁ b₁ b₂ hi₅_ne
      have h1_mem : ((r₅ a₁).outletCircle b₁).chart (z₁, 0) ∈ ((r₅ a₁).outletCircle b₁).chart ''
          ({z : ℂ | 1 - 2 * (ρ₄ / 64) ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
        ⟨(z₁, 0), ⟨⟨hlo₁', hlt₁⟩, rfl⟩, rfl⟩
      have h2_mem : ((r₅ a₁).outletCircle b₂).chart (z₂, 0) ∈ ((r₅ a₁).outletCircle b₂).chart ''
          ({z : ℂ | 1 - 2 * (ρ₄ / 64) ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ)) :=
        ⟨(z₂, 0), ⟨⟨hlo₂', hlt₂⟩, rfl⟩, rfl⟩
      exact Set.disjoint_left.mp hd h1_mem (hch_eq ▸ h2_mem)
    · exact Set.disjoint_left.mp (hUc4_pw hi₄) h1_U (hch_eq ▸ h2_U)
  have hFx_Ω_pw : Pairwise (fun x₁ x₂ => Disjoint (F_x x₁ ∩ Ω_open) (F_x x₂ ∩ Ω_open)) := fun x₁ x₂ hne => by
    dsimp only; rw [Set.disjoint_left]; rintro y ⟨hy1F, hyΩ⟩ ⟨hy2F, _⟩
    rcases hy1F with hy1C | hy1B
    · rcases hy2F with hy2C | hy2B
      · exact Set.disjoint_left.mp (hCext_pw hne) hy1C hy2C
      · exact Set.disjoint_left.mp (hCext_disj_Bx x₁ x₂ hne) hy1C hy2B
    · rcases hy2F with hy2C | hy2B
      · exact Set.disjoint_left.mp (hCext_disj_Bx x₂ x₁ hne.symm) hy2C hy1B
      · exact Set.disjoint_left.mp (hBx_Ω_pw hne) ⟨hy1B, hyΩ⟩ ⟨hy2B, hyΩ⟩
  let V_priv_idx : Stage2Idx → Set M := fun x =>
    {y ∈ Ω_open | ∀ x' : Stage2Idx, x' ≠ x → Metric.infDist y (F_x x) < Metric.infDist y (F_x x')}
  have hVpriv_open : ∀ x, IsOpen (V_priv_idx x) := fun x => by
    have hEq : V_priv_idx x = Ω_open ∩
        ⋂ x' ∈ Finset.univ.filter (· ≠ x), {y : M | Metric.infDist y (F_x x) < Metric.infDist y (F_x x')} := by
      ext y; simp [V_priv_idx]
    rw [hEq]
    exact hΩ_open.inter (isOpen_biInter_finset fun x' _ =>
      isOpen_lt (Metric.continuous_infDist_pt (F_x x)) (Metric.continuous_infDist_pt (F_x x')))
  have hVpriv_sub_Ω : ∀ x, V_priv_idx x ⊆ Ω_open := fun _ _ hy => hy.1
  have hVpriv_pw : Pairwise (fun x₁ x₂ => Disjoint (V_priv_idx x₁) (V_priv_idx x₂)) := fun x₁ x₂ hne => by
    dsimp only; rw [Set.disjoint_left]; intro y hy1 hy2; linarith [hy1.2 x₂ hne.symm, hy2.2 x₁ hne]
  have hFxΩ_sub_Vpriv : ∀ x, F_x x ∩ Ω_open ⊆ V_priv_idx x := fun x y ⟨hyF, hyΩ⟩ => by
    refine ⟨hyΩ, fun x' hne => ?_⟩
    rw [Metric.infDist_zero_of_mem hyF]
    refine (Metric.infDist_pos_iff_notMem_closure (hFx_ne x')).mp ?_
    rw [(hFx_cpt x').isClosed.closure_eq]
    exact fun hmem => Set.disjoint_left.mp (hFx_Ω_pw hne.symm) ⟨hyF, hyΩ⟩ ⟨hmem, hyΩ⟩
  -- Step 8: Run `04A1C` (`stdCollar` + `cap_to_exactCollar`) on every `x : Stage2Idx` inside `V_priv_idx x`!
  have hExact_ex : ∀ x : Stage2Idx,
      ∃ (b_ex : FramedDiskBoundary M K_obs) (C_ex : CInfFramedDisc b_ex),
        (Φ ∘ (g_of x).chart) =ᶠ[𝓝ˢ attachingCircle] (C_ex.extMap ∘ complexTwoToEuc4CLE_A8) ∧
        (∀ u ∈ ClosedD2, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (C_ex.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_ex.extMap) (euc2ProdToEuc4 (u, 0)))) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
          discCoreMap4D C_ex u = discCoreMap4D C_ex v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
          discCoreMap4D C_ex u = discCoreMap4D C_ex v →
          IsManifoldTransverseAt 4 (discCoreMap4D C_ex) (discCoreMap4D C_ex) u v) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
          discCoreMap4D C_ex u = discCoreMap4D C_ex v →
          discCoreMap4D C_ex u = discCoreMap4D C_ex w → u = v ∨ u = w ∨ v = w) ∧
        discSelfInterSignSum orient C_ex = 0 ∧
        (∀ u : Euc2, ‖u‖ < 1 → C_ex.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_priv_idx x) ∧
        Set.range C_ex.core ⊆ U_open := by
    have runOne : ∀ {b_S : FramedDiskBoundary M K_obs}
        {S_orig S_thin : SmoothModelSurfaceStage4D b_S} {ρ_tot : ℝ}
        (hThin : Close3AStageThinOf S_orig S_thin ρ_tot)
        (l : Fin S_thin.toThickened.genus) (side : Bool)
        (x : Stage2Idx)
        (hρ_eq : ρ_tot = ρ_cur_of x * ρ_sub)
        (hC_eq_bdy : (if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l) =
          uniEngStage2OutletBdy S_thin_A S_thin_B x)
        (hC_disj : Disjoint ((C_ext x).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          S_thin.toThickened.thickening)
        {sgn : ℝ} (hsgn : |sgn| = 1)
        (hSide_eq : (ofStage2 x).2.1.2 = if side then .second else .first)
        (hTor : ∀ z : Euc4, S_orig.torusMap (l.cast hThin.hgen) z =
          Φ ((r₅ (ofStage2 x).1).surface.chart
            (Prod.map ((r₅ (ofStage2 x).1).surface.sites.torusInclusion (ofStage2 x).2.1.1.1) id
              (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor5) ρ_tor5 sgn z)))),
        ∃ (b_ex : FramedDiskBoundary M K_obs) (C_ex : CInfFramedDisc b_ex),
          (Φ ∘ (g_of x).chart) =ᶠ[𝓝ˢ attachingCircle] (C_ex.extMap ∘ complexTwoToEuc4CLE_A8) ∧
          (∀ u ∈ ClosedD2, Function.Bijective
            (fderiv ℝ (chartAt Euc4 (C_ex.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_ex.extMap) (euc2ProdToEuc4 (u, 0)))) ∧
          (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
            discCoreMap4D C_ex u = discCoreMap4D C_ex v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
          (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
            discCoreMap4D C_ex u = discCoreMap4D C_ex v →
            IsManifoldTransverseAt 4 (discCoreMap4D C_ex) (discCoreMap4D C_ex) u v) ∧
          (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
            discCoreMap4D C_ex u = discCoreMap4D C_ex v →
            discCoreMap4D C_ex u = discCoreMap4D C_ex w → u = v ∨ u = w ∨ v = w) ∧
          discSelfInterSignSum orient C_ex = 0 ∧
          (∀ u : Euc2, ‖u‖ < 1 → C_ex.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_priv_idx x) ∧
          Set.range C_ex.core ⊆ U_open := by
      intro b_S S_orig S_thin ρ_tot hThin l side x hρ_eq hC_eq_bdy hC_disj sgn hsgn hSide_eq hTor
      let l₀ : Fin S_orig.toThickened.genus := l.cast hThin.hgen
      have hcast : l₀.cast hThin.hgen.symm = l := Fin.ext rfl
      have hC_bdy : uniEngStage2OutletBdy S_thin_A S_thin_B x =
          (if side then S_thin.toThickened.basisB (l₀.cast hThin.hgen.symm)
            else S_thin.toThickened.basisA (l₀.cast hThin.hgen.symm)) := by rw [hcast]; exact hC_eq_bdy.symm
      have hcast_props : ∀ {b₁ b₂ : FramedDiskBoundary M K_obs} (hb : b₁ = b₂) (C : SmoothCap4D b₁),
          let C' : SmoothCap4D b₂ := hb ▸ C
          (∀ p, C'.disc.framing p = C.disc.framing p) ∧
          (∀ u, C'.disc.core u = C.disc.core u) ∧
          discCoreMap4D C'.disc = discCoreMap4D C.disc ∧
          C'.disc.extMap = C.disc.extMap ∧
          discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc := by
        intro b₁ b₂ hb C; subst hb; exact ⟨fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩
      let C_in : SmoothCap4D (if side then S_thin.toThickened.basisB (l₀.cast hThin.hgen.symm)
          else S_thin.toThickened.basisA (l₀.cast hThin.hgen.symm)) := hC_bdy ▸ C_ext x
      obtain ⟨hCin_fr, hCin_core, _, hCin_ext, hCin_bal_eq⟩ := hcast_props hC_bdy (C_ext x)
      have hCin_bal : discSelfInterSignSum orient C_in.disc = 0 := hCin_bal_eq.trans (hCext_bal x)
      have hCin_disj : Disjoint (C_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          S_thin.toThickened.thickening := by
        have hEqImg : C_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
            (C_ext x).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
          ext m; constructor <;> rintro ⟨p, hp, rfl⟩
          · exact ⟨p, hp, (hCin_fr p).symm⟩
          · exact ⟨p, hp, hCin_fr p⟩
        rw [hEqImg]; exact hC_disj
      have hVseam_bdy' : Set.range (if side then S_thin.toThickened.basisB (l₀.cast hThin.hgen.symm)
          else S_thin.toThickened.basisA (l₀.cast hThin.hgen.symm)).map ⊆ V_priv_idx x := by
        rintro _ ⟨p, rfl⟩
        have hmem : C_in.disc.framing p.1 ∈ Set.range (C_ext x).disc.framing := by
          rw [hCin_fr]; exact mem_range_self _
        rw [C_in.disc.agrees_boundary p] at hmem
        exact hFxΩ_sub_Vpriv x ⟨Or.inl hmem, hCext_sub_Ω x hmem⟩
      obtain ⟨C_std, δ_s, Λ_s, hδs0, hδs8, hΛs0, hΛs2, _, hCstd_ev, hCstd_col, hCstd_open,
          hCstd_rng, hCstd_dp_iff, hCstd_dp_lt, hCstd_sign⟩ :=
        p1bStep3_uniEng_thinStage5_stdCollar orient hThin l₀ side C_in hCin_disj
          (V_priv_idx x) (hVpriv_open x) (hU_obs.mono_left ((hVpriv_sub_Ω x).trans sdiff_subset)) hVseam_bdy'
      have hCstd_col' : ∀ p : StandardHandle, 1 - δ_s / 4 ≤ ‖(p.1 : Euc2)‖ →
          C_std.disc.framing p =
            Φ ((r₅ (ofStage2 x).1).surface.chart
              (Prod.map ((r₅ (ofStage2 x).1).surface.sites.torusInclusion (ofStage2 x).2.1.1.1) id
                (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor5) ρ_tor5 sgn
                  (torusNormalScale ρ_tot (extBasisModel4D side (collarLinMap Λ_s (handleToEuc4 p))))))) :=
        fun p hp => (hCstd_col p hp).trans (hTor _)
      have hCstd_dp_open : ∀ u v : ClosedD2, u ≠ v → C_std.disc.core u = C_std.disc.core v →
          ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1 := fun u v huv hEq => by
        obtain ⟨hu, hv⟩ := hCstd_dp_lt u v huv hEq; exact ⟨by linarith, by linarith⟩
      have hCstd_tr : ∀ u v : ClosedD2, u ≠ v → C_std.disc.core u = C_std.disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D C_std.disc) (discCoreMap4D C_std.disc) u.1 v.1 := fun u v huv hEq => by
        obtain ⟨hu, hv⟩ := hCstd_dp_lt u v huv hEq
        have hEq_in : (C_ext x).disc.core u = (C_ext x).disc.core v := by
          rw [← hCin_core, ← hCin_core]; exact (hCstd_dp_iff u v huv).mp hEq
        have htr_in := isManifoldTransverseAt_of_sign_ne_zero_A8 orient (hCext_sign x u v huv hEq_in)
        have hgerm_u : discCoreMap4D C_std.disc =ᶠ[𝓝 u.1] discCoreMap4D (C_ext x).disc := by
          have h1 := hCstd_ev (euc2ProdToEuc4 (u.1, 0)) (by simpa using hu) (by simp)
          have h2 : ContinuousAt (fun t : Euc2 => euc2ProdToEuc4 (t, (0 : Euc2))) u.1 :=
            (euc2ProdToEuc4CLE_A8.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
          filter_upwards [h2.preimage_mem_nhds h1] with t ht
          change C_std.disc.extMap _ = (C_ext x).disc.extMap _; rw [← hCin_ext]; exact ht
        have hgerm_v : discCoreMap4D C_std.disc =ᶠ[𝓝 v.1] discCoreMap4D (C_ext x).disc := by
          have h1 := hCstd_ev (euc2ProdToEuc4 (v.1, 0)) (by simpa using hv) (by simp)
          have h2 : ContinuousAt (fun t : Euc2 => euc2ProdToEuc4 (t, (0 : Euc2))) v.1 :=
            (euc2ProdToEuc4CLE_A8.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
          filter_upwards [h2.preimage_mem_nhds h1] with t ht
          change C_std.disc.extMap _ = (C_ext x).disc.extMap _; rw [← hCin_ext]; exact ht
        intro hEq_cm
        have hEq_cm' : discCoreMap4D (C_ext x).disc u.1 = discCoreMap4D (C_ext x).disc v.1 := by
          rw [← hgerm_u.self_of_nhds, ← hgerm_v.self_of_nhds]; exact hEq_cm
        have htr' := htr_in hEq_cm'
        have hfu : fderiv ℝ (chartAt Euc4 (discCoreMap4D C_std.disc u.1) ∘ discCoreMap4D C_std.disc) u.1 =
            fderiv ℝ (chartAt Euc4 (discCoreMap4D (C_ext x).disc u.1) ∘ discCoreMap4D (C_ext x).disc) u.1 := by
          rw [hgerm_u.self_of_nhds]; exact (hgerm_u.fun_comp _).fderiv_eq
        have hfv : fderiv ℝ (chartAt Euc4 (discCoreMap4D C_std.disc u.1) ∘ discCoreMap4D C_std.disc) v.1 =
            fderiv ℝ (chartAt Euc4 (discCoreMap4D (C_ext x).disc u.1) ∘ discCoreMap4D (C_ext x).disc) v.1 := by
          rw [hgerm_u.self_of_nhds]; exact (hgerm_v.fun_comp _).fderiv_eq
        change (LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D C_std.disc u.1) ∘ discCoreMap4D C_std.disc) u.1).toLinearMap) ⊔
          (LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D C_std.disc u.1) ∘ discCoreMap4D C_std.disc) v.1).toLinearMap) = ⊤
        rw [hfu, hfv]; exact htr'
      have hCstd_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_std.disc.core p.1 = C_std.disc.core p.2}.Finite := by
        have hEqSet : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_std.disc.core p.1 = C_std.disc.core p.2} =
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C_ext x).disc.core p.1 = (C_ext x).disc.core p.2} := by
          ext p; constructor
          · rintro ⟨hne, heq⟩; refine ⟨hne, ?_⟩; rw [← hCin_core, ← hCin_core]; exact (hCstd_dp_iff _ _ hne).mp heq
          · rintro ⟨hne, heq⟩; refine ⟨hne, (hCstd_dp_iff _ _ hne).mpr ?_⟩; rwa [hCin_core, hCin_core]
        rw [hEqSet]; exact hCext_fin x
      have hCstd_nt : ∀ u v w : ClosedD2, C_std.disc.core u = C_std.disc.core v →
          C_std.disc.core u = C_std.disc.core w → u = v ∨ u = w ∨ v = w := fun u v w huv huw => by
        by_contra h; push Not at h
        have huv' : (C_ext x).disc.core u = (C_ext x).disc.core v := by
          rw [← hCin_core, ← hCin_core]; exact (hCstd_dp_iff _ _ h.1).mp huv
        have huw' : (C_ext x).disc.core u = (C_ext x).disc.core w := by
          rw [← hCin_core, ← hCin_core]; exact (hCstd_dp_iff _ _ h.2.1).mp huw
        exact hCext_nt x u v w h.1 h.2.1 h.2.2 huv' huw'
      have hCstd_open_V : C_std.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ⊆ V_priv_idx x := by
        rintro _ ⟨u, hu, rfl⟩
        have hfr : C_std.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
            C_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
        rcases hCstd_open hfr with ⟨p, _, hpEq⟩ | ⟨hV, _⟩
        · rw [hCin_fr] at hpEq
          exact hFxΩ_sub_Vpriv x ⟨Or.inl ⟨p, hpEq⟩, hCext_sub_Ω x ⟨p, hpEq⟩⟩
        · exact hV
      have hCstd_open_disj_thin : Disjoint (C_std.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
          S_thin.toThickened.thickening := by
        rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hSth
        have hfr : C_std.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
            C_std.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu, rfl⟩
        rcases hCstd_open hfr with hIn | ⟨_, hNot⟩
        · exact Set.disjoint_left.mp hCin_disj hIn hSth
        · exact hNot hSth
      have hCstd_disj_outer : Disjoint (C_std.disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
          (Φ '' ((g_of x).chart '' ({z : ℂ | 1 - ρ_tot * ρ_tor5 ≤ ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ)))) := by
        refine hCstd_open_disj_thin.mono_right ?_
        rintro _ ⟨_, ⟨⟨z, w0⟩, ⟨⟨hz_lo, hz_hi⟩, hw0⟩, rfl⟩, rfl⟩
        rw [mem_singleton_iff] at hw0; subst hw0
        rw [hg_chart_eq, Function.comp_apply]
        obtain ⟨z_m, hzm, heq, _⟩ := fplus_outlet_innerBand_mem_thinTorus hThin l₀
          (r₅ (ofStage2 x).1).surface (ofStage2 x).2.1.1.1 hρtor5_pos hρtor5_le hTor
          (ofStage2 x).2.1.2 hz_lo hz_hi
        rw [heq, S_thin.thickening_eq]
        exact Or.inr (mem_iUnion.mpr ⟨l₀.cast hThin.hgen.symm, z_m, hzm, rfl⟩)
      have hρtot_le1 : 2 * (ρ_tot * ρ_tor5) ≤ 2 * ρ_tor5 := by
        nlinarith [hThin.hρ0, hThin.hρ1, hρtor5_pos]
      have hg_ann_sub : closedUnitAnnulus (1 - 2 * (ρ_tot * ρ_tor5)) ×ˢ ({(0 : ℂ)} : Set ℂ) ⊆
          closedUnitAnnulus (1 - 2 * ρ_tor5) ×ˢ ({(0 : ℂ)} : Set ℂ) :=
        Set.prod_mono (fun _ ⟨hlo, hhi⟩ => ⟨by linarith, hhi⟩) Subset.rfl
      have hg_in_V : Φ '' ((g_of x).chart '' ({z : ℂ | 1 - ρ_tot * ρ_tor5 ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) ⊆
          V_priv_idx x := by
        rintro _ ⟨_, ⟨⟨z, w0⟩, ⟨⟨hlo, hlt⟩, hw0⟩, rfl⟩, rfl⟩
        have hlo2 : 1 - 2 * (ρ_cur_of x * ρ_sub * ρ_tor5) ≤ ‖z‖ := by
          rw [← hρ_eq]; linarith [mul_pos hThin.hρ0 hρtor5_pos]
        have hy' : Φ ((g_of x).chart (z, w0)) ∈
            Φ '' ((g_of x).chart '' ({z : ℂ | 1 - 2 * (ρ_cur_of x * ρ_sub * ρ_tor5) ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ({(0 : ℂ)} : Set ℂ))) :=
          ⟨_, ⟨(z, w0), ⟨⟨hlo2, hlt⟩, hw0⟩, rfl⟩, rfl⟩
        have hyB : Φ ((g_of x).chart (z, w0)) ∈ B_x x :=
          ⟨_, ⟨(z, w0), ⟨⟨hlo2, hlt.le⟩, hw0⟩, rfl⟩, rfl⟩
        exact hFxΩ_sub_Vpriv x ⟨Or.inr hyB, hBx_open_in_Ω x hy'⟩
      obtain ⟨b_ex, C_ex, hcol, hbij, hdp_ex, htr_ex, hnt_ex, hbal_ex, hint_ex, hrng_ex⟩ :=
        p1bStep3_uniEng_thinStage5_cap_to_exactCollar orient (r₅ (ofStage2 x).1).surface
          (ofStage2 x).2.1.1.1 side (g_of x) (by rw [hg_chart_eq, hSide_eq])
          hWo hΦ_cd hΦ_bij hΦ_inj hW_obs hρtor5_pos hρtor5_le hThin.hρ0 hThin.hρ1 hsgn
          hδs0 hδs8 hΛs0 hΛs2 C_std hCstd_col' hCstd_dp_open hCstd_tr hCstd_fin hCstd_nt
          (hCstd_sign.trans hCin_bal)
          ((hOut5_dif (ofStage2 x).1 (ofStage2 x).2).1.mono hg_ann_sub)
          ((image_mono hg_ann_sub).trans ((hOut5_dif (ofStage2 x).1 (ofStage2 x).2).2.trans (hUc4_props _).2.1))
          hCstd_disj_outer hCstd_open_V hg_in_V
      have hrng_U : Set.range C_ex.core ⊆ U_open := by
        refine hrng_ex.trans (union_subset ?_ ?_)
        · rintro _ ⟨u, rfl⟩
          have hmem : C_std.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ Set.range C_std.disc.framing :=
            mem_range_self _
          rcases hCstd_rng hmem with ⟨p, hpEq⟩ | hV
          · rw [hCin_fr] at hpEq; exact (hCext_sub_Ω x ⟨p, hpEq⟩).1
          · exact (hVpriv_sub_Ω x hV).1
        · intro y hy
          have hyB : y ∈ B_x x := by
            rcases hy with ⟨w, ⟨⟨z, w0⟩, ⟨⟨hlo, hhi⟩, hw0⟩, rfl⟩, rfl⟩
            have hlo2 : 1 - 2 * (ρ_cur_of x * ρ_sub * ρ_tor5) ≤ ‖z‖ := by
              rw [← hρ_eq]; linarith [mul_pos hThin.hρ0 hρtor5_pos]
            exact ⟨_, ⟨(z, w0), ⟨⟨hlo2, hhi⟩, hw0⟩, rfl⟩, rfl⟩
          have hB_th := hBx_sub_thick x hyB
          rcases x with ⟨j, _⟩ | ⟨j, _⟩
          · exact hSA_sub_U j hB_th
          · exact hSB_sub_U j hB_th
      exact ⟨b_ex, C_ex, hcol, hbij, hdp_ex, htr_ex, hnt_ex, hbal_ex, hint_ex, hrng_U⟩
    rintro (⟨j, l | l⟩ | ⟨j, l | l⟩)
    · exact runOne (hThinA' j) l false (Sum.inl ⟨j, Sum.inl l⟩) rfl rfl (hCext_disj _) (by norm_num) rfl
        (fun z => hTorA j (l.cast (hThinA' j).hgen) z)
    · exact runOne (hThinA' j) l true (Sum.inl ⟨j, Sum.inr l⟩) rfl rfl (hCext_disj _) (by norm_num) rfl
        (fun z => hTorA j (l.cast (hThinA' j).hgen) z)
    · exact runOne (hThinB' j) l false (Sum.inr ⟨j, Sum.inl l⟩) rfl rfl (hCext_disj _) (by norm_num) rfl
        (fun z => hTorB j (l.cast (hThinB' j).hgen) z)
    · exact runOne (hThinB' j) l true (Sum.inr ⟨j, Sum.inr l⟩) rfl rfl (hCext_disj _) (by norm_num) rfl
        (fun z => hTorB j (l.cast (hThinB' j).hgen) z)
  choose b_idx C_idx hCol_idx hBij_idx hDp_idx hTr_idx hNt_idx hBal_idx hInt_idx hRng_idx using hExact_ex
  -- Step 9: Transport from `Stage2Idx` to `Idx5` via `equivIdx5.symm`!
  have hof_symm : ∀ q : Idx5, ofStage2 (equivIdx5.symm q) = q := fun q => equivIdx5.apply_symm_apply q
  have hgo_eq : ∀ q : Idx5, g_of (equivIdx5.symm q) = (r₅ q.1).outletCircle q.2 := fun q => by
    dsimp only [g_of]; rw [hof_symm q]
  refine ⟨fun q => V_priv_idx (equivIdx5.symm q),
    fun q => b_idx (equivIdx5.symm q),
    fun q => C_idx (equivIdx5.symm q),
    fun q => hVpriv_open (equivIdx5.symm q),
    fun q => hVpriv_sub_Ω (equivIdx5.symm q),
    fun q₁ q₂ hne => hVpriv_pw (fun h => hne (equivIdx5.symm.injective h)),
    fun q => by rw [← hgo_eq q]; exact hCol_idx (equivIdx5.symm q),
    fun q => hBij_idx (equivIdx5.symm q),
    fun q => hDp_idx (equivIdx5.symm q),
    fun q => hTr_idx (equivIdx5.symm q),
    fun q => hNt_idx (equivIdx5.symm q),
    fun q => hBal_idx (equivIdx5.symm q),
    fun q => hInt_idx (equivIdx5.symm q),
    fun q => hRng_idx (equivIdx5.symm q)⟩

end Stage4ExactCaps

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_stage4_build_exactCaps
