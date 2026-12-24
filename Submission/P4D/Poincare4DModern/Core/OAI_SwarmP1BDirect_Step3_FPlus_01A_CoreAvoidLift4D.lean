import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage0Prep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Core-Avoiding Mode-I Polar Lifts (`OAI_SwarmP1BDirect_Step3_FPlus_01A_CoreAvoidLift4D`)

Strengthens `P1BStep3PolarLiftSpec` (`E_caps = E_open = ∅`) with explicit zero-section core avoidance
under `SmoothModelGrope4D.subGrope` and `SmoothModelGrope4D.subGropeRot` for any nonzero normal shift
`0 < |α| ≤ gropeShiftBound d`, `0 < ρ ≤ |Real.sin α| / 4`:
- Every point of `S.subStage α ρ` has `w ≠ 0` on base (strictly off coordinate circles of tori)
  and `w.im ≠ 0` on tori.
- Every point of `S.rotNegPiDivTwo.subStage α ρ` satisfies the exact same property (since
  `collarRotMap (-π/2)` is a normal isometry on the base and fixes `torusMap` identically).
- Every point of `fplusTowerBody T` (`r₁..r₅`, excluding Stage-6 interiors) has `w = 0` on its own
  stage and `w.im = 0` along child exit collars.
Hence `(G.subGrope α ρ).1.carrier` and `(G.subGropeRot α ρ).1.carrier` are **100% disjoint** from
`Φ '' fplusTowerBody T`!

Exports:
- `fplus_lift_oaiStage6_framedDisk_coreAvoid` (`d = 0`, arbitrary `FramedDisk d U_box`)
- `fplus_lift_oaiStage6_inner_coreAvoid` (`d = 0`, inner-contracted Stage 6)
- `fplus_lift_oaiTower_step_coreAvoid` (`d → d + 1`)
- `fplus_lift_stage2_child_coreAvoid` (`d = 3`, internal Mode-I lift of `dec.h₂ i₁ i₂`)
- `fplus_lift_stage3_child_coreAvoid` (`d = 2`, lift of `dec.h₃ i₁ i₂ i₃` over given Stage-5 `FramedDisk`s)
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Normal-Strip & Polar-Collar Nonvanishing Helpers -/

section StripNonvanishing

lemma fplus_abs_sin_pos {α : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ 1 / 16) : 0 < |Real.sin α| := by
  have hpi : (1 / 16 : ℝ) < Real.pi := by have := Real.two_le_pi; linarith
  rcases lt_or_gt_of_ne (abs_pos.mp hα0) with hlt | hgt
  · have hpos : 0 < Real.sin (-α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by rw [abs_of_neg hlt] at hα; linarith)
    rw [Real.sin_neg] at hpos
    rw [abs_of_neg (by linarith)]; linarith
  · have hpos : 0 < Real.sin α :=
      Real.sin_pos_of_pos_of_lt_pi hgt (by rw [abs_of_pos hgt] at hα; linarith)
    rw [abs_of_pos hpos]; exact hpos

lemma fplus_rho_le_32 {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ : ρ ≤ |Real.sin α| / 4) :
    ρ ≤ 1 / 32 := by
  have h1 : |Real.sin α| ≤ |α| := Real.abs_sin_le_abs
  linarith

lemma fplus_normalStripBlend_y_ne_zero {α ρ : ℝ}
    (hα0 : 0 < |α|) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin α| / 4)
    {u v : Euc 2} (hv : ‖v‖ ≤ 1) :
    (normalStripBlendMap α ρ u v) 1 ≠ 0 := by
  have hband := normalStripBlendMap_y_in_band hα hρ0 (fplus_rho_le_32 hα hρ) (u := u) hv
  have hsin_pos := fplus_abs_sin_pos hα0 hα
  intro h0
  rw [h0, zero_sub, abs_neg] at hband
  linarith

lemma fplus_normalStrip_y_ne_zero {α ρ : ℝ}
    (hα0 : 0 < |α|) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin α| / 4)
    {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    (normalStripMap α ρ v) 1 ≠ 0 := by
  have heq : normalStripMap α ρ v = normalStripBlendMap α ρ 0 v :=
    (normalStripBlendMap_eq_strip (by simp)).symm
  rw [heq]
  exact fplus_normalStripBlend_y_ne_zero hα0 hα hρ0 hρ hv

lemma fplus_affine_y_ne_zero {α ρ : ℝ}
    (hα0 : 0 < |α|) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ |Real.sin α| / 4)
    {v : Euc 2} (hv : ‖v‖ ≤ 1) :
    Real.sin α + ρ * v 1 ≠ 0 := by
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
  have hsin_pos := fplus_abs_sin_pos hα0 hα
  have hmul : |ρ * v 1| ≤ ρ := by
    rw [abs_mul, abs_of_pos hρ0]; nlinarith
  intro h0
  have heq : |Real.sin α| = |ρ * v 1| := by
    rw [show Real.sin α = -(ρ * v 1) by linarith, abs_neg]
  linarith

lemma fplus_arcsin_eight_shift {h : ℕ} {α ρ : ℝ}
    (hα0 : 0 < |α|) (hα : |α| ≤ gropeShiftBound (h + 1)) (hρ : ρ ≤ |Real.sin α| / 4) :
    0 < |Real.arcsin (8 * α)| ∧
    |Real.arcsin (8 * α)| ≤ gropeShiftBound h ∧
    ρ ≤ |Real.sin (Real.arcsin (8 * α))| / 4 := by
  have hα200 : |α| ≤ 1 / 200 := hα.trans (gropeShiftBound_le_200 (h + 1))
  have h8 : |8 * α| ≤ 1 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  have hsin_arc : Real.sin (Real.arcsin (8 * α)) = 8 * α :=
    Real.sin_arcsin (abs_le.mp h8).1 (abs_le.mp h8).2
  have habs_sin : |Real.sin (Real.arcsin (8 * α))| = 8 * |α| := by
    rw [hsin_arc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  refine ⟨?_, abs_arcsin_eight_le_gropeShiftBound hα, ?_⟩
  · by_contra hle
    have h0 : Real.arcsin (8 * α) = 0 := abs_eq_zero.mp (le_antisymm (not_lt.mp hle) (abs_nonneg _))
    rw [h0, Real.sin_zero, abs_zero] at habs_sin
    linarith
  · have hle : |Real.sin α| ≤ |α| := Real.abs_sin_le_abs
    rw [habs_sin]; linarith

lemma fplus_polarCollarMap_re_eq (η ρ sgn : ℝ) (z : Euc4) :
    (p1bStep3_polarCollarMap η ρ sgn z).2.re = (ρ / 8) * (euc4ToEuc2Prod z).2 0 := by
  by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
  · rw [p1bStep3_polarCollarMap_eq_inner hle]
  · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]

lemma fplus_polarCollarMap_im_ne_zero {η ρ sgn : ℝ}
    (hρ0 : 0 < ρ) (hsgn : |sgn| = 1) {z : Euc4}
    (hv1_bd : |(euc4ToEuc2Prod z).2 1| ≤ 1) (hv1_ne : (euc4ToEuc2Prod z).2 1 ≠ 0) :
    (p1bStep3_polarCollarMap η ρ sgn z).2.im ≠ 0 := by
  have hsgn_ne : sgn ≠ 0 := by intro h0; rw [h0, abs_zero] at hsgn; norm_num at hsgn
  set v1 : ℝ := (euc4ToEuc2Prod z).2 1
  have hpi : (1 / 8 : ℝ) < Real.pi := by have := Real.two_le_pi; linarith
  by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
  · rw [p1bStep3_polarCollarMap_eq_inner hle]
    change sgn * ((ρ / 8) * v1) ≠ 0
    exact mul_ne_zero hsgn_ne (mul_ne_zero (by positivity) hv1_ne)
  · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]
    change sgn * ((1 - p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖) * (ρ / 8) * v1 +
      p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖ * ρ * Real.sin (v1 / 8)) ≠ 0
    refine mul_ne_zero hsgn_ne ?_
    set χ := p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖
    have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
    have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
    rcases lt_or_gt_of_ne hv1_ne with hneg | hpos
    · have hsin_neg : Real.sin (v1 / 8) < 0 := by
        have h1 : 0 < Real.sin (-(v1 / 8)) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_le.mp hv1_bd).1])
        rw [Real.sin_neg] at h1; linarith
      by_cases hχz : χ = 0
      · rw [hχz]; simp only [sub_zero, one_mul, zero_mul, add_zero]
        exact mul_ne_zero (by positivity) hneg.ne
      · have hχp : 0 < χ := lt_of_le_of_ne hχ0 (Ne.symm hχz)
        have ht1 : (1 - χ) * (ρ / 8) * v1 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by positivity)) hneg.le
        have ht2 : χ * ρ * Real.sin (v1 / 8) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hχp hρ0) hsin_neg
        linarith
    · have hsin_pos : 0 < Real.sin (v1 / 8) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(abs_le.mp hv1_bd).2])
      by_cases hχz : χ = 0
      · rw [hχz]; simp only [sub_zero, one_mul, zero_mul, add_zero]
        exact mul_ne_zero (by positivity) hpos.ne'
      · have hχp : 0 < χ := lt_of_le_of_ne hχ0 (Ne.symm hχz)
        have ht1 : 0 ≤ (1 - χ) * (ρ / 8) * v1 :=
          mul_nonneg (mul_nonneg (by linarith) (by positivity)) hpos.le
        have ht2 : 0 < χ * ρ * Real.sin (v1 / 8) :=
          mul_pos (mul_pos hχp hρ0) hsin_pos
        linarith

lemma fplus_polarCollarMap_snd_ne_zero {η ρ sgn : ℝ}
    (hρ0 : 0 < ρ) (hsgn : |sgn| = 1) {z : Euc4}
    (hv_bd : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) (hv_ne : (euc4ToEuc2Prod z).2 ≠ 0) :
    (p1bStep3_polarCollarMap η ρ sgn z).2 ≠ 0 := by
  by_cases h0 : (euc4ToEuc2Prod z).2 0 = 0
  · have h1 : (euc4ToEuc2Prod z).2 1 ≠ 0 := by
      intro h1; apply hv_ne; ext i; fin_cases i <;> assumption
    intro hw
    have him := congrArg Complex.im hw
    rw [Complex.zero_im] at him
    exact fplus_polarCollarMap_im_ne_zero hρ0 hsgn
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hv_bd) h1 him
  · intro hw
    have hre := congrArg Complex.re hw
    rw [Complex.zero_re, fplus_polarCollarMap_re_eq] at hre
    exact mul_ne_zero (by positivity : (ρ / 8) ≠ 0) h0 hre

lemma fplus_polarCollarMap_snd_norm_le {η ρ sgn : ℝ}
    (hρ0 : 0 < ρ) (hsgn : |sgn| = 1) {z : Euc4} (hv_bd : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    ‖(p1bStep3_polarCollarMap η ρ sgn z).2‖ ≤ 2 * ρ := by
  have hv0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans hv_bd
  have hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hv_bd
  have hre : |(p1bStep3_polarCollarMap η ρ sgn z).2.re| ≤ ρ / 8 := by
    rw [fplus_polarCollarMap_re_eq, abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith
  have him : |(p1bStep3_polarCollarMap η ρ sgn z).2.im| ≤ ρ := by
    by_cases hle : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2
    · rw [p1bStep3_polarCollarMap_eq_inner hle]
      change |sgn * ((ρ / 8) * (euc4ToEuc2Prod z).2 1)| ≤ ρ
      rw [abs_mul, hsgn, one_mul, abs_mul, abs_of_pos (by positivity : 0 < ρ / 8)]; nlinarith
    · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]
      set χ := p1bStep3_collarChi η ‖(euc4ToEuc2Prod z).1‖
      have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
      have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
      change |sgn * ((1 - χ) * (ρ / 8) * (euc4ToEuc2Prod z).2 1 +
        χ * ρ * Real.sin ((euc4ToEuc2Prod z).2 1 / 8))| ≤ ρ
      rw [abs_mul, hsgn, one_mul]
      calc |(1 - χ) * (ρ / 8) * (euc4ToEuc2Prod z).2 1 + χ * ρ * Real.sin ((euc4ToEuc2Prod z).2 1 / 8)|
          ≤ |(1 - χ) * (ρ / 8) * (euc4ToEuc2Prod z).2 1| + |χ * ρ * Real.sin ((euc4ToEuc2Prod z).2 1 / 8)| :=
            abs_add_le _ _
        _ ≤ (1 - χ) * (ρ / 8) * 1 + χ * ρ * 1 := by
            apply add_le_add
            · rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos (by positivity : 0 < ρ / 8)]
              exact mul_le_mul_of_nonneg_left hv1 (by nlinarith)
            · rw [abs_mul, abs_mul, abs_of_nonneg hχ0, abs_of_pos hρ0]
              exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by nlinarith)
        _ ≤ ρ := by nlinarith
  have hsq : ‖(p1bStep3_polarCollarMap η ρ sgn z).2‖ ^ 2 ≤ (2 * ρ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hr2 : (p1bStep3_polarCollarMap η ρ sgn z).2.re ^ 2 ≤ (ρ / 8) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (p1bStep3_polarCollarMap η ρ sgn z).2.re]
    have hi2 : (p1bStep3_polarCollarMap η ρ sgn z).2.im ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (p1bStep3_polarCollarMap η ρ sgn z).2.im]
    nlinarith
  nlinarith [norm_nonneg (p1bStep3_polarCollarMap η ρ sgn z).2]

lemma fplus_planeInclusion_ne_coordinateCircle {C : HandleSites} {z : ℂ} {p : ScaledDisk}
    (hp : p ∈ C.sites) (hz : z ∈ C.puncturedDisk) (f : TorusFactor) (θ : unitCircle) :
    C.planeInclusion z ≠ C.torusInclusion p (f.coordinateCircle θ) := by
  intro hEq
  have hax : f.coordinateCircle θ ∈ axes := coordinateCircle_axes f θ
  have hpt : f.coordinateCircle θ ∈ puncturedTorus := axes_subset_puncturedTorus hax
  obtain ⟨x, hx, _, ht⟩ := C.exists_circle_coordinates hp hz.2 hpt hEq
  rw [ht] at hax
  have hx1 : ‖x‖ ≤ 1 := (mem_unitCircleSet.mp hx).le
  have hz_open : punctureDisk.parametrize x ∈ openUnitSquare :=
    punctureDisk_mem_openUnitSquare (hx1.trans one_le_two)
  rcases hax with h1 | h2
  · have heq : circleParam (punctureDisk.parametrize x).re = circleParam 0 := by
      simpa [diskInTorus, torusParam, circleParam_zero] using h1
    have hre := (circleParam_eq_of_close (by
      rw [abs_lt]; constructor <;> linarith [hz_open.1.1, hz_open.1.2])).mp heq
    linarith [hz_open.1.1]
  · have heq : circleParam (punctureDisk.parametrize x).im = circleParam 0 := by
      simpa [diskInTorus, torusParam, circleParam_zero] using h2
    have him := (circleParam_eq_of_close (by
      rw [abs_lt]; constructor <;> linarith [hz_open.2.1, hz_open.2.2])).mp heq
    linarith [hz_open.2.1]

end StripNonvanishing

/-! ## Section 2 — Tower Body Support Splitting & Stage `subStage` Core-Avoidance -/

section TowerBodyAndStageAvoid

/-- The `.uncapped` body support of a `Tower`, keeping only `attachingBoundary.support` at
`.partiallyCapped` stages (so Stage-6 interiors are excluded). -/
def fplusTowerBody : Tower → Set complexTwoSpace
  | .terminal g => g.support
  | @Tower.attach .uncapped r h => r.support ∪ ⋃ o : r.Outlet, fplusTowerBody (h o)
  | @Tower.attach .partiallyCapped r _ => r.surface.attachingBoundary.support

lemma fplusTowerBody_subset_support : ∀ T : Tower, fplusTowerBody T ⊆ T.support
  | .terminal _ => Subset.rfl
  | @Tower.attach .uncapped _r h =>
      union_subset (Tower.stage h) (iUnion_subset fun o =>
        (fplusTowerBody_subset_support (h o)).trans (Tower.child_subset h o))
  | @Tower.attach .partiallyCapped r _ =>
      (r.surface.attachingBoundary_subset_image.trans subset_union_left).trans (Tower.stage _)

lemma fplus_towerBody_split {T : Tower} (hadm : T.Admissible) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ K_in : Set complexTwoSpace,
      IsCompact K_in ∧ K_in ⊆ T.interiorSupport ∧
      ∀ x ∈ fplusTowerBody T,
        x ∈ K_in ∨ ∃ z : ℂ, 1 - δ < ‖z‖ ∧ ‖z‖ ≤ 1 ∧ x = T.attachingBoundary.chart (z, 0) := by
  classical
  cases T with
  | terminal g =>
      refine ⟨∅, isCompact_empty, empty_subset _, fun x hx => Or.inr ?_⟩
      rcases hx with ⟨⟨z, w⟩, hzw, rfl⟩
      obtain ⟨hz, hw⟩ := attachingCircle_iff.mp hzw
      subst hw
      exact ⟨z, by linarith, hz.le, rfl⟩
  | @attach m r h =>
      cases m with
      | partiallyCapped =>
          refine ⟨∅, isCompact_empty, empty_subset _, fun x hx => Or.inr ?_⟩
          rcases hx with ⟨⟨z, w⟩, hzw, rfl⟩
          obtain ⟨hz, hw⟩ := attachingCircle_iff.mp hzw
          subst hw
          exact ⟨z, by linarith, hz.le, rfl⟩
      | uncapped =>
          obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta r.surface.sites
          let η : ℝ := min η₀ δ
          have hη0 : 0 < η := lt_min hη₀_pos hδ0
          have hη1 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) hη₀_half
          have hη_sites : ∀ p ∈ r.surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η :=
            fun p hp => by linarith [hη₀_sites p hp, min_le_left η₀ δ]
          obtain ⟨hKs_cpt, hKs_sub, hKs_disj⟩ :=
            p1bStep3_oai_surface_innerCore_compact r.surface hη0 hη1 hη_sites
          let K_s0 : Set complexTwoSpace := r.surface.chart ''
            ((r.surface.sites.planeInclusion ''
                (r.surface.sites.puncturedDisk ∩ closedBall (0 : ℂ) (1 - η / 8)) ∪
              ⋃ p ∈ r.surface.sites.sites, r.surface.sites.torusInclusion p '' puncturedTorus) ×ˢ
              ({(0 : ℂ)} : Set ℂ))
          have hKs0_cpt : IsCompact K_s0 :=
            (hKs_cpt.prod isCompact_singleton).image_of_continuousOn
              (r.surface.diffeoOn.cont.mono fun _ h => ⟨hKs_sub h.1, h.2⟩)
          have : Finite r.Outlet := inferInstance
          let K_in : Set complexTwoSpace := K_s0 ∪ ⋃ o : r.Outlet, (h o).support
          refine ⟨K_in, hKs0_cpt.union (isCompact_iUnion fun o => (h o).compact_support), ?_, ?_⟩
          · refine union_subset ?_ (iUnion_subset fun o x hx => ?_)
            · rintro _ ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
              have hw0 : w = 0 := hw; subst hw0
              exact Tower.stageInterior_subset h (Or.inl ⟨⟨s, hKs_sub hs, rfl⟩,
                Set.disjoint_left.mp hKs_disj ⟨(s, 0), ⟨hs, rfl⟩, rfl⟩⟩)
            · refine ⟨Tower.child_subset h o hx, fun hb => ?_⟩
              have hr : x ∈ r.support := subset_union_left (r.surface.attachingBoundary_subset_image hb)
              have hc : x ∈ (h o).attachingBoundary.support := (hadm.contact o) ▸ ⟨hr, hx⟩
              rw [(hadm.entry o).framedCircle_image_eq] at hc
              exact (r.surface.outgoingBoundary_subset_interior o.1 hc).2 hb
          · intro x hx
            rcases hx with hr | hch
            · have himg : x ∈ r.surface.image := by
                rcases hr with h1 | ⟨hEq, _⟩
                · exact h1
                · cases hEq
              rcases himg with ⟨s, hs, rfl⟩
              rw [r.surface.sites.mem_surface_iff] at hs
              rcases hs with ⟨z, hz_pd, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
              · by_cases hle : ‖z‖ ≤ 1 - η / 8
                · exact Or.inl (Or.inl ⟨(r.surface.sites.planeInclusion z, 0),
                    ⟨Or.inl ⟨z, ⟨hz_pd, mem_closedBall_zero_iff.mpr hle⟩, rfl⟩, rfl⟩, rfl⟩)
                · refine Or.inr ⟨z, by linarith [not_le.mp hle, min_le_right η₀ δ],
                    mem_closedBall_zero_iff.mp hz_pd.1, ?_⟩
                  change r.surface.chart (r.surface.sites.planeInclusion z, 0) =
                    r.surface.attachingBoundary.chart (z, 0)
                  rw [r.surface.attachingBoundary_eq]; rfl
              · exact Or.inl (Or.inl ⟨(r.surface.sites.torusInclusion p t, 0),
                  ⟨Or.inr (mem_iUnion₂.mpr ⟨p, hp, t, ht, rfl⟩), rfl⟩, rfl⟩)
            · rcases mem_iUnion.mp hch with ⟨o, ho⟩
              exact Or.inl (Or.inr (mem_iUnion.mpr ⟨o, fplusTowerBody_subset_support (h o) ho⟩))

/-- `SameBoundaryGerm g₁ g₂` implies `g₁ (z, 0) = g₂ (z, 0)` on `{1 - δ ≤ ‖z‖ ≤ 1}` for some `δ > 0`. -/
lemma fplus_sameBoundaryGerm_zero_eq {g₁ g₂ : FramedCircle} (h : SameBoundaryGerm g₁.chart g₂.chart) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ z : ℂ, 1 - δ ≤ ‖z‖ → ‖z‖ ≤ 1 → g₁.chart (z, 0) = g₂.chart (z, 0) := by
  obtain ⟨V, hV_nhd, hV_eq⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨V', hV'_o, hAC_V', hV'_V⟩ := _root_.mem_nhdsSet_iff_exists.mp hV_nhd
  obtain ⟨ε, hε0, hthick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV'_o hAC_V'
  refine ⟨min (ε / 2) (1 / 4), lt_min (by positivity) (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun z hlo hhi => ?_⟩
  have hzp : 0 < ‖z‖ := by linarith [min_le_right (ε / 2) (1 / 4)]
  let u : ℂ := (‖z‖⁻¹ : ℝ) • z
  have hu1 : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzp.le), inv_mul_cancel₀ hzp.ne']
  have hmem : (z, (0 : ℂ)) ∈ Metric.thickening ε attachingCircle := by
    refine Metric.mem_thickening_iff.mpr ⟨(u, 0), attachingCircle_iff.mpr ⟨hu1, rfl⟩, ?_⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    have hsub : z - u = (1 - ‖z‖⁻¹) • z := by
      dsimp only [u]; simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
      have : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ hzp).mpr hhi; linarith)]
    have hcalc : -(1 - ‖z‖⁻¹) * ‖z‖ = 1 - ‖z‖ := by field_simp [hzp.ne']; ring
    linarith [min_le_left (ε / 2) (1 / 4)]
  exact hV_eq _ (hV'_V (hthick hmem))

lemma fplus_outletChart_zero_eq (C : HandleSites) (p : ScaledDisk) (f : TorusFactor) (z : ℂ) :
    C.outletChart p f 1 (z, 0) =
      (C.torusInclusion p (f.coordinateCircle (radialDirection z)),
        toComplex (f.signedDistance (1 - ‖z‖)) 0) := by
  simp only [HandleSites.outletChart, rotateNormal_one, Function.comp_apply, Prod.map_apply, id_eq,
    TorusFactor.outletCoordinates, Complex.zero_re, Complex.zero_im, circleParam_zero]
  cases f <;> rfl

lemma fplus_signedDistance_norm {f : TorusFactor} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖toComplex (f.signedDistance (1 - ‖z‖)) 0‖ = 1 - ‖z‖ := by
  have hsq : ‖toComplex (f.signedDistance (1 - ‖z‖)) 0‖ ^ 2 = (1 - ‖z‖) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    cases f <;> simp [TorusFactor.signedDistance, toComplex] <;> ring
  nlinarith [norm_nonneg (toComplex (f.signedDistance (1 - ‖z‖)) 0)]

set_option maxHeartbeats 800000 in
/-- Both `S.subStage α ρ` and `S.rotNegPiDivTwo.subStage α ρ` avoid `Φ '' r.image` and every child
zero-section exit ray `Φ (r.chart (r.sites.outletChart p f 1 (z, 0)))` for `0 < |α| ≤ 1/200`,
`0 < ρ ≤ |Real.sin α| / 4`. -/
lemma fplus_oaiStage_subStage_avoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (r : FramedSurface)
    {W : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hΦ_inj : InjOn Φ W)
    {e_r : OpenPartialHomeomorph (r.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf : Set r.sites.ambientSurface} {ρ_tube0 : ℝ}
    (he_eq : ⇑e_r = r.chart) (hsurf_sub : r.sites.surface ⊆ U_surf)
    (htube_sub0 : U_surf ×ˢ ball (0 : ℂ) ρ_tube0 ⊆ e_r.source ∩ r.chart ⁻¹' W)
    {η ρ_base sgn : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 2) (hρ0 : 0 < ρ_base) (hsgn : |sgn| = 1)
    (hρ_tube0 : 2 * ρ_base < ρ_tube0) (hρ_eta : ρ_base < η / 2)
    {TW : Euc4 → Euc4}
    (hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
    (hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
    (hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
    (hη_sites : ∀ p ∈ r.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η)
    (hρ_lam : 2 * Real.pi * (ρ_base / 8) ≤ 1)
    {instF : Fintype r.sites.sites}
    (e : Fin (Fintype.card r.sites.sites) ≃ r.sites.sites)
    (S : SmoothModelSurfaceStage4D b) (hG : S.toThickened.genus = Fintype.card r.sites.sites)
    (hS_torus : ∀ (j : Fin (Fintype.card r.sites.sites)) (z : Euc4),
      S.torusMap (j.cast hG.symm) z =
        Φ (r.chart (Prod.map (r.sites.torusInclusion (e j).1) id
          (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_base / 8)) (ρ_base / 8) sgn z))))
    (hS_base : ∀ p : StandardHandle, p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos →
      ∃ u' : ClosedD2,
        (∀ j : Fin (Fintype.card r.sites.sites), (e j).1.radius ≤ ‖euc2ToComplex_A9 u'.1 - (e j).1.center‖) ∧
        S.baseMap (handleToEuc4 p) =
          Φ (r.chart (r.sites.thickenedBase
            (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', p.2)))))))
    {α ρ : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ 1 / 200) (hρs0 : 0 < ρ) (hρs : ρ ≤ |Real.sin α| / 4) :
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 (hα.trans (by norm_num)) hρs
    (Disjoint (S.subStage hα hρs0 hρ32).toThickened.thickening (Φ '' r.image) ∧
     ∀ (p : ScaledDisk) (_hp : p ∈ r.sites.sites) (f : TorusFactor) (z : ℂ),
       1 - ρ_tube0 < ‖z‖ → ‖z‖ ≤ 1 →
       Φ (r.chart (r.sites.outletChart p f 1 (z, 0))) ∉
         (S.subStage hα hρs0 hρ32).toThickened.thickening) ∧
    (Disjoint (S.rotNegPiDivTwo.subStage hα hρs0 hρ32).toThickened.thickening (Φ '' r.image) ∧
     ∀ (p : ScaledDisk) (_hp : p ∈ r.sites.sites) (f : TorusFactor) (z : ℂ),
       1 - ρ_tube0 < ‖z‖ → ‖z‖ ≤ 1 →
       Φ (r.chart (r.sites.outletChart p f 1 (z, 0))) ∉
         (S.rotNegPiDivTwo.subStage hα hρs0 hρ32).toThickened.thickening) := by
  have hα16 : |α| ≤ 1 / 16 := hα.trans (by norm_num)
  have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
  have hlam0 : 0 < 2 * Real.pi * (ρ_base / 8) := by positivity
  have hρtor0 : 0 < ρ_base / 8 := by positivity
  have hsgn_ne : sgn ≠ 0 := by intro h0; rw [h0, abs_zero] at hsgn; norm_num at hsgn
  have hbase_avoid : ∀ (u' v' : ClosedD2), v'.1 ≠ 0 →
      (∀ j : Fin (Fintype.card r.sites.sites), (e j).1.radius ≤ ‖euc2ToComplex_A9 u'.1 - (e j).1.center‖) →
      let y := Φ (r.chart (r.sites.thickenedBase
        (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 (u', v'))))))
      y ∉ Φ '' r.image ∧
      ∀ (p : ScaledDisk) (_hp : p ∈ r.sites.sites) (f : TorusFactor) (z : ℂ),
        1 - ρ_tube0 < ‖z‖ → ‖z‖ ≤ 1 → y ≠ Φ (r.chart (r.sites.outletChart p f 1 (z, 0))) := by
    intro u' v' hv_ne hrad
    set ztw := TW (handleToEuc4 (u', v'))
    set pc := p1bStep3_polarCollarMap η ρ_base sgn ztw
    have hv_eq : (euc4ToEuc2Prod ztw).2 = v'.1 := by
      dsimp only [ztw]; rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hv_le : ‖(euc4ToEuc2Prod ztw).2‖ ≤ 1 := by
      rw [hv_eq]; exact mem_closedBall_zero_iff.mp v'.2
    have hpc2_ne : pc.2 ≠ 0 := fplus_polarCollarMap_snd_ne_zero hρ0 hsgn hv_le (hv_eq ▸ hv_ne)
    have hpc2_lt : ‖pc.2‖ < ρ_tube0 :=
      lt_of_le_of_lt (fplus_polarCollarMap_snd_norm_le hρ0 hsgn hv_le) hρ_tube0
    have hu_le : ‖(euc4ToEuc2Prod ztw).1‖ ≤ 1 := by
      dsimp only [ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact mem_closedBall_zero_iff.mp u'.2
    have hpc1_pd : pc.1 ∈ r.sites.puncturedDisk := by
      change (p1bStep3_polarCollarMap η ρ_base sgn ztw).1 ∈ r.sites.puncturedDisk
      by_cases hle : ‖(euc4ToEuc2Prod ztw).1‖ ≤ 1 - η / 2
      · rw [p1bStep3_polarCollarMap_eq_inner hle]
        have htw_id : ztw = handleToEuc4 (u', v') := by
          apply hTW_id; rw [← hTW_norm]; exact hle
        rw [htw_id]
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨mem_closedBall_zero_iff.mpr (by simpa using mem_closedBall_zero_iff.mp u'.2), ?_⟩
        intro hmem; rcases mem_iUnion₂.mp hmem with ⟨q, hq, x, hx, hxq⟩
        have hlt : ‖euc2ToComplex_A9 u'.1 - q.center‖ < q.radius := by
          rw [← hxq]; simp only [ScaledDisk.parametrize, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg q.radius_pos.le]
          nlinarith [mem_ball_zero_iff.mp hx, q.radius_pos]
        have hge := hrad (e.symm ⟨q, hq⟩)
        rw [Equiv.apply_symm_apply] at hge
        linarith
      · rw [p1bStep3_polarCollarMap_eq_outer (lt_of_not_ge hle)]
        push Not at hle
        set ut := (euc4ToEuc2Prod ztw).1
        set vt := (euc4ToEuc2Prod ztw).2
        have hv1_le : |vt 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vt (1 : Fin 2)).trans hv_le
        have hcos_pos : 0 ≤ Real.cos (vt 1 / 8) := by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := vt 1 / 8)
          have h2 : (vt 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (vt 1)]
          nlinarith
        have hcos_le : Real.cos (vt 1 / 8) ≤ 1 := Real.cos_le_one _
        have hχ0 : 0 ≤ p1bStep3_collarChi η ‖ut‖ := Real.smoothTransition.nonneg _
        have hχ1 : p1bStep3_collarChi η ‖ut‖ ≤ 1 := Real.smoothTransition.le_one _
        have hprod_le : ρ_base * p1bStep3_collarChi η ‖ut‖ * Real.cos (vt 1 / 8) ≤ ρ_base :=
          calc ρ_base * p1bStep3_collarChi η ‖ut‖ * Real.cos (vt 1 / 8)
              ≤ ρ_base * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hχ1 hρ0.le) hcos_le hcos_pos (by positivity)
            _ = ρ_base := by ring
        have hprod_nn : 0 ≤ ρ_base * p1bStep3_collarChi η ‖ut‖ * Real.cos (vt 1 / 8) :=
          mul_nonneg (mul_nonneg hρ0.le hχ0) hcos_pos
        have hrn1_gt : 1 - η < (p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 := by
          dsimp [p1bStep3_radNorm2D]; linarith
        have hrn1_pos : 0 < (p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 := by linarith
        have hrn1_le : (p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 ≤ 1 := by
          dsimp [p1bStep3_radNorm2D]; linarith
        have hnorm_pc1 : ‖((p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 / ‖ut‖) • euc2ToComplex_A9 ut‖ =
            (p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrn1_pos.le (by linarith)),
            LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith)]
        refine ⟨mem_closedBall_zero_iff.mpr (by rw [hnorm_pc1]; exact hrn1_le), ?_⟩
        intro hmem; rcases mem_iUnion₂.mp hmem with ⟨q, hq, x, hx, hxq⟩
        have hlt_q : ‖((p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 / ‖ut‖) • euc2ToComplex_A9 ut - q.center‖ <
            q.radius := by
          dsimp only at hxq
          rw [← hxq]; simp only [ScaledDisk.parametrize, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg q.radius_pos.le]
          nlinarith [mem_ball_zero_iff.mp hx, q.radius_pos]
        have htri : ‖((p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 / ‖ut‖) • euc2ToComplex_A9 ut‖ ≤
            ‖((p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 / ‖ut‖) • euc2ToComplex_A9 ut - q.center‖ + ‖q.center‖ := by
          simpa using norm_add_le
            (((p1bStep3_radNorm2D η ρ_base sgn ‖ut‖ (vt 1)).1 / ‖ut‖) • euc2ToComplex_A9 ut - q.center) q.center
        rw [hnorm_pc1] at htri
        linarith [hη_sites q hq, q.radius_pos]
    have hmem_src : (r.sites.planeInclusion pc.1, pc.2) ∈ e_r.source ∩ r.chart ⁻¹' W :=
      htube_sub0 ⟨hsurf_sub (r.sites.plane_mem_surface hpc1_pd), mem_ball_zero_iff.mpr hpc2_lt⟩
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hEq⟩
      have hs_src : (s, (0 : ℂ)) ∈ e_r.source ∩ r.chart ⁻¹' W :=
        htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith)⟩
      have h1 := hΦ_inj hs_src.2 hmem_src.2 hEq
      have h2 := e_r.injOn hs_src.1 hmem_src.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      exact hpc2_ne (congrArg Prod.snd h2).symm
    · intro p hp f z hlo hhi hEq
      rw [fplus_outletChart_zero_eq] at hEq
      have hpt : f.coordinateCircle (radialDirection z) ∈ puncturedTorus :=
        axes_subset_puncturedTorus (coordinateCircle_axes f _)
      have hwn : ‖toComplex (f.signedDistance (1 - ‖z‖)) 0‖ < ρ_tube0 := by
        rw [fplus_signedDistance_norm hhi]; linarith
      have ho_src : (r.sites.torusInclusion p (f.coordinateCircle (radialDirection z)),
          toComplex (f.signedDistance (1 - ‖z‖)) 0) ∈ e_r.source ∩ r.chart ⁻¹' W :=
        htube_sub0 ⟨hsurf_sub (r.sites.torus_mem_surface hp _ hpt), mem_ball_zero_iff.mpr hwn⟩
      have h1 := hΦ_inj hmem_src.2 ho_src.2 hEq
      have h2 := e_r.injOn hmem_src.1 ho_src.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      exact fplus_planeInclusion_ne_coordinateCircle hp hpc1_pd f _ (congrArg Prod.fst h2)
  have htorus_avoid : ∀ (j : Fin S.toThickened.genus) (z : Euc4), z ∈ modelPuncturedTorus4D →
      let y := S.torusMap j (torusStripMap α ρ z)
      y ∉ Φ '' r.image ∧
      ∀ (p : ScaledDisk) (_hp : p ∈ r.sites.sites) (f : TorusFactor) (zc : ℂ),
        1 - ρ_tube0 < ‖zc‖ → ‖zc‖ ≤ 1 → y ≠ Φ (r.chart (r.sites.outletChart p f 1 (zc, 0))) := by
    intro j z hz
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hq, -⟩, rfl⟩
    have hθ : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
    have hφ : ‖φ.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ.2
    have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    have hstrip_mem : torusStripMap α ρ (torusThickMap θ.1 φ.1 v.1) ∈ modelPuncturedTorus4D :=
      torusStripMap_maps_modelPuncturedTorus4D hα16 hρs0 hρ32 ⟨_, ⟨((θ, φ), v), ⟨hq, trivial⟩, rfl⟩, rfl⟩
    rw [torusStripMap_on_thick hθ hφ hv] at hstrip_mem ⊢
    rcases hstrip_mem with ⟨⟨⟨θ', φ'⟩, v'⟩, ⟨hq', -⟩, hEq_st⟩
    have hθ' : ‖θ'.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ'.2
    have hφ' : ‖φ'.1‖ = 1 := mem_sphere_zero_iff_norm.mp φ'.2
    have hv' : ‖v'.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v'.2
    have hv_eq : v'.1 = normalStripMap α ρ v.1 := by
      have h1 := (torusThickInv_leftInverse hθ' hφ' hv').2.2
      dsimp only at hEq_st
      rw [hEq_st] at h1
      have hnv : ‖normalStripMap α ρ v.1‖ ≤ 1 := by
        have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32 (u := 0) hv
        rwa [normalStripBlendMap_eq_strip (by simp)] at this
      have h2 := (torusThickInv_leftInverse ((norm_circlePinchMap (thetaPinchScale ρ v.1) θ.1).trans hθ)
        ((norm_circlePinchMap (phiPinchScale ρ v.1) φ.1).trans hφ) hnv).2.2
      exact h1.symm.trans h2
    let jc : Fin (Fintype.card r.sites.sites) := j.cast hG
    have hj_eq : S.torusMap j (torusThickMap θ'.1 φ'.1 v'.1) =
        Φ (r.chart (Prod.map (r.sites.torusInclusion (e jc).1) id
          (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_base / 8)) (ρ_base / 8) sgn
            (torusThickMap θ'.1 φ'.1 v'.1)))) := by
      have hc : jc.cast hG.symm = j := Fin.ext rfl
      rw [← hc]; exact hS_torus jc _
    set tw := p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * (ρ_base / 8)) (ρ_base / 8) sgn
      (torusThickMap θ'.1 φ'.1 v'.1)
    have htw1 : tw.1 ∈ puncturedTorus :=
      p1bStep3_oaiTorusPinchedMapSigned_mem_puncturedTorus hlam0 hρ_lam hq' v'
    have htw2_eq : tw.2 = p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1) := by
      dsimp only [tw, p1bStep3_oaiTorusPinchedMapSigned]
      rw [p1bStep3_oaiTorusPinchedMap_torusThickMap hθ' hφ' hv']
    have htw2_lt : ‖tw.2‖ < ρ_tube0 := by
      rw [htw2_eq]
      have hns : ‖p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1)‖ =
          ‖(ρ_base / 8) • euc2ToComplex_A9 v'.1‖ := by
        have hsq : ‖p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1)‖ ^ 2 =
            ‖(ρ_base / 8) • euc2ToComplex_A9 v'.1‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_apply, Complex.normSq_apply]
          have hs2 : sgn ^ 2 = 1 := by rw [← sq_abs, hsgn]; norm_num
          simp only [p1bStep3_normalSign]
          have : (sgn * ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im) *
              (sgn * ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im) =
              ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im * ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im := by
            linear_combination ((ρ_base / 8) • euc2ToComplex_A9 v'.1).im ^ 2 * hs2
          linarith
        nlinarith [norm_nonneg (p1bStep3_normalSign sgn ((ρ_base / 8) • euc2ToComplex_A9 v'.1)),
          norm_nonneg ((ρ_base / 8) • euc2ToComplex_A9 v'.1)]
      rw [hns, norm_smul, Real.norm_of_nonneg hρtor0.le, LinearIsometryEquiv.norm_map]
      nlinarith
    have htw2_im : tw.2.im ≠ 0 := by
      rw [htw2_eq, hv_eq]
      have hy_ne := fplus_normalStrip_y_ne_zero hα0 hα16 hρs0 hρs hv
      simp only [p1bStep3_normalSign, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      exact mul_ne_zero hsgn_ne (mul_ne_zero hρtor0.ne' hy_ne)
    have ht_src : (r.sites.torusInclusion (e jc).1 tw.1, tw.2) ∈ e_r.source ∩ r.chart ⁻¹' W :=
      htube_sub0 ⟨hsurf_sub (r.sites.torus_mem_surface (e jc).2 _ htw1),
        mem_ball_zero_iff.mpr htw2_lt⟩
    dsimp only; rw [← hEq_st, hj_eq]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, hEq⟩
      have hs_src : (s, (0 : ℂ)) ∈ e_r.source ∩ r.chart ⁻¹' W :=
        htube_sub0 ⟨hsurf_sub hs, mem_ball_zero_iff.mpr (by rw [norm_zero]; linarith)⟩
      have h1 := hΦ_inj hs_src.2 ht_src.2 hEq
      have h2 := e_r.injOn hs_src.1 ht_src.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      exact htw2_im (congrArg (fun q : r.sites.ambientSurface × ℂ => q.2.im) h2).symm
    · intro p hp f zc hlo hhi hEq
      rw [fplus_outletChart_zero_eq] at hEq
      have hpt := axes_subset_puncturedTorus (coordinateCircle_axes f (radialDirection zc))
      have hwn : ‖toComplex (f.signedDistance (1 - ‖zc‖)) 0‖ < ρ_tube0 := by
        rw [fplus_signedDistance_norm hhi]; linarith
      have ho_src : (r.sites.torusInclusion p (f.coordinateCircle (radialDirection zc)),
          toComplex (f.signedDistance (1 - ‖zc‖)) 0) ∈ e_r.source ∩ r.chart ⁻¹' W :=
        htube_sub0 ⟨hsurf_sub (r.sites.torus_mem_surface hp _ hpt), mem_ball_zero_iff.mpr hwn⟩
      have h1 := hΦ_inj ht_src.2 ho_src.2 hEq
      have h2 := e_r.injOn ht_src.1 ho_src.1 (by rw [congrFun he_eq, congrFun he_eq]; exact h1)
      exact htw2_im (congrArg (fun q : r.sites.ambientSurface × ℂ => q.2.im) h2)
  have hpt_plain : ∀ y ∈ (S.subStage hα hρs0 hρ32).toThickened.thickening,
      y ∉ Φ '' r.image ∧
      ∀ (p : ScaledDisk) (_hp : p ∈ r.sites.sites) (f : TorusFactor) (zc : ℂ),
        1 - ρ_tube0 < ‖zc‖ → ‖zc‖ ≤ 1 → y ≠ Φ (r.chart (r.sites.outletChart p f 1 (zc, 0))) := by
    intro y hy
    rw [(S.subStage hα hρs0 hρ32).thickening_eq] at hy
    rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | htor
    · let v' : ClosedD2 := ⟨normalStripBlendMap α ρ p.1.1 p.2.1,
        mem_closedBall_zero_iff.mpr (normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
          (mem_closedBall_zero_iff.mp p.2.2))⟩
      have hv'_ne : v'.1 ≠ 0 := fun h0 =>
        fplus_normalStripBlend_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
          (congrFun (congrArg (fun w : Euc 2 => (w : Fin 2 → ℝ)) h0) 1)
      obtain ⟨u', hrad, hbeq⟩ := hS_base (p.1, v') hp
      have hbe : (S.subStage hα hρs0 hρ32).baseMap (handleToEuc4 p) = S.baseMap (handleToEuc4 (p.1, v')) := by
        change S.baseMap (baseStripMap4D α ρ (handleToEuc4 p)) = _
        exact congrArg S.baseMap (by
          simp only [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v'])
      rw [hbe, hbeq]; exact hbase_avoid u' v' hv'_ne hrad
    · rcases mem_iUnion.mp htor with ⟨j, z, hz, rfl⟩
      exact htorus_avoid j z hz
  have hpt_rot : ∀ y ∈ (S.rotNegPiDivTwo.subStage hα hρs0 hρ32).toThickened.thickening,
      y ∉ Φ '' r.image ∧
      ∀ (p : ScaledDisk) (_hp : p ∈ r.sites.sites) (f : TorusFactor) (zc : ℂ),
        1 - ρ_tube0 < ‖zc‖ → ‖zc‖ ≤ 1 → y ≠ Φ (r.chart (r.sites.outletChart p f 1 (zc, 0))) := by
    intro y hy
    rw [(S.rotNegPiDivTwo.subStage hα hρs0 hρ32).thickening_eq] at hy
    rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | htor
    · let v1 : Euc 2 := normalStripBlendMap α ρ p.1.1 p.2.1
      have hv1_le : ‖v1‖ ≤ 1 := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
        (mem_closedBall_zero_iff.mp p.2.2)
      have hv1_ne : v1 ≠ 0 := fun h0 =>
        fplus_normalStripBlend_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
          (congrFun (congrArg (fun w : Euc 2 => (w : Fin 2 → ℝ)) h0) 1)
      let zc := collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v1))
      have hnorm_v2 : ‖(euc4ToEuc2Prod zc).2‖ = ‖v1‖ := by
        simp only [zc, collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
      let v2 : ClosedD2 := ⟨(euc4ToEuc2Prod zc).2, mem_closedBall_zero_iff.mpr (hnorm_v2.symm ▸ hv1_le)⟩
      have hv2_ne : v2.1 ≠ 0 := norm_pos_iff.mp (hnorm_v2 ▸ norm_pos_iff.mpr hv1_ne)
      obtain ⟨u', hrad, hbeq⟩ := hS_base (p.1, v2) hp
      have hbe : (S.rotNegPiDivTwo.subStage hα hρs0 hρ32).baseMap (handleToEuc4 p) =
          S.baseMap (handleToEuc4 (p.1, v2)) := by
        change S.baseMap (collarRotMap (-(Real.pi / 2)) (baseStripMap4D α ρ (handleToEuc4 p))) = _
        apply congrArg S.baseMap
        have hbs : baseStripMap4D α ρ (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, v1) := by
          simp only [baseStripMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v1]
        rw [hbs]
        have hfst : (euc4ToEuc2Prod zc).1 = p.1.1 := by
          simp only [zc, collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4]
        calc zc = euc2ProdToEuc4 (euc4ToEuc2Prod zc) := (euc2ProdToEuc4_euc4ToEuc2Prod zc).symm
          _ = euc2ProdToEuc4 (p.1.1, v2.1) := congrArg euc2ProdToEuc4 (Prod.ext hfst rfl)
      rw [hbe, hbeq]; exact hbase_avoid u' v2 hv2_ne hrad
    · rcases mem_iUnion.mp htor with ⟨j, z, hz, rfl⟩
      exact htorus_avoid j z hz
  exact ⟨⟨Set.disjoint_left.mpr fun y hy => (hpt_plain y hy).1,
      fun p hp f z hlo hhi hm => (hpt_plain _ hm).2 p hp f z hlo hhi rfl⟩,
    ⟨Set.disjoint_left.mpr fun y hy => (hpt_rot y hy).1,
      fun p hp f z hlo hhi hm => (hpt_rot _ hm).2 p hp f z hlo hhi rfl⟩⟩

end TowerBodyAndStageAvoid

/-! ## Section 3 — Core-Avoiding Polar Lift Spec & Inductive Constructor -/

section CoreAvoidLiftSpec

/-- Core-avoiding Mode-I polar lift specification: strengthens `P1BStep3PolarLiftSpec`
(`E_caps = E_open = ∅`) by certifying that `(G.subGrope α ρ).1.carrier` AND
`(G.subGropeRot α ρ).1.carrier` are **100% disjoint** from `Φ '' fplusTowerBody T` for every
nonzero shift `0 < |α| ≤ gropeShiftBound d`, `0 < ρ ≤ |Real.sin α| / 4`! -/
def FPlusPolarLiftCoreSpec
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (d : ℕ) (T : Tower) (W U_box : Set complexTwoSpace)
    (Φ : complexTwoSpace → M) : Prop :=
  ∃ η_max : ℝ, 0 < η_max ∧ η_max ≤ 1 / 2 ∧
    ∀ {η : ℝ}, 0 < η → η < η_max →
      ∃ (ρ_max : ℝ) (K_body : Set complexTwoSpace),
        0 < ρ_max ∧
        IsCompact K_body ∧ K_body ⊆ U_box ∧
        ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max →
          ∀ {b : FramedDiskBoundary M K} {TW : Euc4 → Euc4}
            (_hTW_cd : ContDiff ℝ ∞ TW)
            (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
            (_hTW_inj : Function.Injective TW)
            (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
            (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
            (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η / 2 → TW z = z)
            {sgn : ℝ} (_hsgn : |sgn| = 1),
            (∀ p : attachingRegion,
              b.map p = Φ (T.attachingBoundary.chart
                (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p.1))))) →
            ∃ G : SmoothModelGrope4D b d,
              SmoothModelGrope4D.bodyCarrier G ⊆ Φ '' W ∧
              (∀ y ∈ SmoothModelGrope4D.bodyCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.capsCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ y ∈ SmoothModelGrope4D.openCapsCarrier G,
                y ∈ Φ '' K_body ∨
                ∃ p : StandardHandle, 1 - η / 8 ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1 ∧
                  y = Φ (T.attachingBoundary.chart
                    (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 p))))) ∧
              (∀ {α ρ : ℝ} (hα0 : 0 < |α|) (hα : |α| ≤ gropeShiftBound d)
                (hρs0 : 0 < ρ) (hρs : ρ ≤ |Real.sin α| / 4),
                have hρ32 : ρ ≤ 1 / 32 :=
                  fplus_rho_le_32 ((hα.trans (gropeShiftBound_le_200 d)).trans (by norm_num)) hρs
                Disjoint (G.subGrope hα hρs0 hρ32).1.carrier (Φ '' fplusTowerBody T) ∧
                Disjoint (G.subGropeRot hα hρs0 hρ32).1.carrier (Φ '' fplusTowerBody T))

/-- Base Case `d = 0` for ANY `.partiallyCapped` single/attached tower with an inner `FramedDisk d U_box`. -/
theorem fplus_lift_oaiStage6_framedDisk_coreAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (d_cap : ambientSelfMap)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hg_W : r₆.surface.attachingBoundary.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support)
    (hd : FramedDisk d_cap U_box)
    (hgerm : SameBoundaryGerm d_cap r₆.surface.attachingBoundary.chart) :
    FPlusPolarLiftCoreSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ := by
  classical
  let g := r₆.surface.attachingBoundary
  obtain ⟨e_g, hg_src, _, hg_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hV_o : IsOpen (e_g.source ∩ g.chart ⁻¹' W) :=
    (hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source hWo
  have hV_sub : attachingCircle ⊆ e_g.source ∩ g.chart ⁻¹' W :=
    fun w hw => ⟨hg_src hw, hg_W ⟨w, hw, rfl⟩⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hV_o hV_sub
  refine ⟨min (1 / 2) (2 * ε₀), lt_min (by norm_num) (by positivity), min_le_left _ _,
    fun {η} hη0 hη_lt => ?_⟩
  have hη1 : η < 1 / 2 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_eps : η < 2 * ε₀ := lt_of_lt_of_le hη_lt (min_le_right _ _)
  obtain ⟨K_in, ρ_cap, hKin_cpt, hKin_sub, hρc_pos, hCap⟩ :=
    p1bStep3_framedDisk_to_smoothCap g d_cap hWo hΦ_cd hΦ_bij hΦ_inj hW_K
      hUbox_o hUbox_W hg_W hUbox_disj_bdy hd hgerm hη0 hη1
  refine ⟨min ρ_cap (min (ε₀ / 8) (1 / 8)), K_in,
    lt_min hρc_pos (lt_min (by positivity) (by norm_num)), hKin_cpt, hKin_sub,
    fun ρ_base hρ0 hρ_lt {b TW} hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id {sgn} hsgn hb_eq => ?_⟩
  have hρ_c : ρ_base < ρ_cap := lt_of_lt_of_le hρ_lt (min_le_left _ _)
  have hρ_e : ρ_base < ε₀ / 8 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_8 : ρ_base < 1 / 8 := lt_of_lt_of_le hρ_lt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C, hCrng, hCzone⟩ :=
    hCap ρ_base hρ0 hρ_c hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  have hcol_avoid : ∀ q : StandardHandle, 1 - η / 8 ≤ ‖(q.1 : Euc2)‖ → q.2.1 ≠ 0 →
      Φ (g.chart (p1bStep3_polarCollarMap η ρ_base sgn (TW (handleToEuc4 q)))) ∉ Φ '' g.support := by
    intro q hge hq_ne ⟨_, ⟨w, hw_ac, rfl⟩, hEq⟩
    set ztw := TW (handleToEuc4 q)
    set pc := p1bStep3_polarCollarMap η ρ_base sgn ztw
    have hv_eq : (euc4ToEuc2Prod ztw).2 = q.2.1 := by
      dsimp [ztw]; rw [hTW_snd, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hv_le : ‖(euc4ToEuc2Prod ztw).2‖ ≤ 1 := by rw [hv_eq]; exact mem_closedBall_zero_iff.mp q.2.2
    have hpc2_ne : pc.2 ≠ 0 := fplus_polarCollarMap_snd_ne_zero hρ0 hsgn hv_le (hv_eq ▸ hq_ne)
    have hpc2_le : ‖pc.2‖ ≤ 2 * ρ_base := fplus_polarCollarMap_snd_norm_le hρ0 hsgn hv_le
    set ut := (euc4ToEuc2Prod ztw).1
    have hut_lo : 1 - η / 8 ≤ ‖ut‖ := by
      dsimp [ut, ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hge
    have hut_le : ‖ut‖ ≤ 1 := by
      dsimp [ut, ztw]; rw [hTW_norm, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact mem_closedBall_zero_iff.mp q.1.2
    have hgt : 1 - η / 2 < ‖ut‖ := by linarith
    have hpc1_eq : pc.1 = ((‖ut‖ - ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8)) / ‖ut‖) •
        euc2ToComplex_A9 ut := by
      change (p1bStep3_polarCollarMap η ρ_base sgn ztw).1 = _
      rw [p1bStep3_polarCollarMap_eq_outer hgt]
      simp [p1bStep3_radNorm2D, p1bStep3_collarChi_one hη0 hut_lo, ut]
    have hcos_pos : 0 ≤ Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := (euc4ToEuc2Prod ztw).2 1 / 8)
      have hv1 : |(euc4ToEuc2Prod ztw).2 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod ztw).2 (1 : Fin 2)).trans hv_le
      have h2 : ((euc4ToEuc2Prod ztw).2 1) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((euc4ToEuc2Prod ztw).2 1)]
      nlinarith
    have hcos_le : Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) ≤ 1 := Real.cos_le_one _
    let udir : ℂ := (‖ut‖⁻¹ : ℝ) • euc2ToComplex_A9 ut
    have hudir1 : ‖udir‖ = 1 := by
      dsimp only [udir]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        LinearIsometryEquiv.norm_map, inv_mul_cancel₀ (by linarith)]
    have hpc_th : pc ∈ Metric.thickening ε₀ attachingCircle := by
      refine Metric.mem_thickening_iff.mpr ⟨(udir, 0), attachingCircle_iff.mpr ⟨hudir1, rfl⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm, hpc1_eq]
        have hsub : ((‖ut‖ - ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8)) / ‖ut‖) • euc2ToComplex_A9 ut -
            udir = ((‖ut‖ - ρ_base * Real.cos ((euc4ToEuc2Prod ztw).2 1 / 8) - 1) / ‖ut‖) • euc2ToComplex_A9 ut := by
          dsimp only [udir]; rw [← sub_smul]; congr 1; ring
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < ‖ut‖),
          LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ (by linarith : ‖ut‖ ≠ 0),
          abs_of_nonpos (by nlinarith)]
        nlinarith
      · rw [dist_zero_right]; linarith
    have hpc_src := hε₀_thick hpc_th
    have hw_src := hV_sub hw_ac
    have h1 := hΦ_inj hw_src.2 hpc_src.2 hEq
    have h2 := e_g.injOn hw_src.1 hpc_src.1 (by rw [congrFun hg_eq, congrFun hg_eq]; exact h1)
    exact hpc2_ne ((congrArg Prod.snd h2).symm.trans (attachingCircle_iff.mp hw_ac).2)
  have hq_avoid : ∀ q : StandardHandle, q.2.1 ≠ 0 → C.disc.framing q ∉ Φ '' g.support := by
    intro q hq_ne
    by_cases hlt : ‖(q.1 : Euc2)‖ < 1
    · rcases hCzone q hlt with ⟨x, hx, hEq⟩ | ⟨hge, hEq⟩
      · rintro ⟨y, hy, hxy⟩
        have he := hΦ_inj (hg_W hy) (hUbox_W (hKin_sub hx)) (hxy.trans hEq.symm)
        exact Set.disjoint_left.mp hUbox_disj_bdy (hKin_sub hx) (he ▸ hy)
      · rw [hEq]; exact hcol_avoid q hge hq_ne
    · have h1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hlt)
      have hb : C.disc.framing q = b.map ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩ :=
        C.disc.agrees_boundary ⟨q, mem_sphere_zero_iff_norm.mpr h1⟩
      rw [hb, hb_eq]; exact hcol_avoid q (by linarith) hq_ne
  refine ⟨C, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; rw [← C.disc.agrees_boundary p]; exact hCrng ⟨p.1, rfl⟩
  · rintro _ ⟨p, rfl⟩; exact Or.inr ⟨p.1, by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith, hb_eq p⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · rcases hCzone p hlt with hK | ⟨hge, hEq⟩
      · exact Or.inl hK
      · exact Or.inr ⟨p, hge, hEq⟩
    · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      exact Or.inr ⟨p, by linarith, (C.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩).trans (hb_eq _)⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
    rcases hCzone p hlt with hK | ⟨hge, hEq⟩
    · exact Or.inl hK
    · exact Or.inr ⟨p, hge, hlt, hEq⟩
  · intro α ρ hα0 hα hρs0 hρs
    have hα16 : |α| ≤ 1 / 16 := (hα.trans (gropeShiftBound_le_200 0)).trans (by norm_num)
    have hρ32 : ρ ≤ 1 / 32 := fplus_rho_le_32 hα16 hρs
    have hcarrier_sub : ∀ {b' : FramedDiskBoundary M K} (D : SmoothCap4D b'),
        SmoothModelGrope4D.carrier (h := 0) D = Set.range D.disc.framing := fun D => by
      change Set.range _ ∪ Set.range D.disc.framing = Set.range D.disc.framing
      exact union_eq_right.mpr (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, D.disc.agrees_boundary p⟩)
    have hsub_disj : Disjoint (SmoothModelGrope4D.carrier (h := 0) (C.subCap hα16 hρs0 hρ32))
        (Φ '' g.support) := by
      rw [hcarrier_sub, Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      let v' : ClosedD2 := ⟨WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1],
        mem_closedBall_zero_iff.mpr (by
          have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
            (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
          rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this)⟩
      have hv'_ne : v'.1 ≠ 0 := fun h0 =>
        fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
          (by simpa [v'] using congrFun (congrArg (fun w : Euc 2 => (w : Fin 2 → ℝ)) h0) 1)
      have heq : (C.subCap hα16 hρs0 hρ32).disc.framing p = C.disc.framing (p.1, v') := by
        rw [← (C.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C.disc.extMap_eq (p.1, v')]
        rfl
      rw [heq]; exact hq_avoid (p.1, v') hv'_ne
    have hrot_disj : Disjoint
        (SmoothModelGrope4D.carrier (h := 0) (C.rotNegPiDivTwo.subCap hα16 hρs0 hρ32))
        (Φ '' g.support) := by
      rw [hcarrier_sub, Set.disjoint_left]; rintro _ ⟨p, rfl⟩
      let v1 : Euc 2 := WithLp.toLp 2 ![ρ * p.2.1 0, Real.sin α + ρ * p.2.1 1]
      have hv1_le : ‖v1‖ ≤ 1 := by
        have := normalStripBlendMap_maps_closedD2 hα16 hρs0 hρ32
          (u := torusBaseE0) (mem_closedBall_zero_iff.mp p.2.2)
        rwa [normalStripBlendMap_eq_affine (by rw [p1bStep3_norm_torusBaseE0]; norm_num)] at this
      have hv1_ne : v1 ≠ 0 := fun h0 =>
        fplus_affine_y_ne_zero hα0 hα16 hρs0 hρs (mem_closedBall_zero_iff.mp p.2.2)
          (by simpa [v1] using congrFun (congrArg (fun w : Euc 2 => (w : Fin 2 → ℝ)) h0) 1)
      let zc := collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4 (p.1.1, v1))
      have hnv2 : ‖(euc4ToEuc2Prod zc).2‖ = ‖v1‖ := by
        simp only [zc, collarRotMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_rotAngle2D]
      let v2 : ClosedD2 := ⟨(euc4ToEuc2Prod zc).2, mem_closedBall_zero_iff.mpr (hnv2.symm ▸ hv1_le)⟩
      have hv2_ne : v2.1 ≠ 0 := norm_pos_iff.mp (hnv2 ▸ norm_pos_iff.mpr hv1_ne)
      have heq : (C.rotNegPiDivTwo.subCap hα16 hρs0 hρ32).disc.framing p = C.disc.framing (p.1, v2) := by
        rw [← (C.rotNegPiDivTwo.subCap hα16 hρs0 hρ32).disc.extMap_eq p, ← C.disc.extMap_eq (p.1, v2)]
        change C.disc.extMap (collarRotMap (-(Real.pi / 2)) (euc2ProdToEuc4
          ((euc4ToEuc2Prod (handleToEuc4 p)).1,
            WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod (handleToEuc4 p)).2 0,
              Real.sin α + ρ * (euc4ToEuc2Prod (handleToEuc4 p)).2 1]))) =
          C.disc.extMap (handleToEuc4 (p.1, v2))
        apply congrArg C.disc.extMap
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v2, zc, collarRotMap, v1]
      rw [heq]; exact hq_avoid (p.1, v2) hv2_ne
    constructor
    · exact hsub_disj
    · unfold SmoothModelGrope4D.subGropeRot SmoothModelGrope4D.carrier
      dsimp only
      rw [eqRec_smoothModelGrope4D_bodyCarrier, eqRec_smoothModelGrope4D_capsCarrier]
      exact hrot_disj

/-- Base Case `d = 0` for any inner-contracted Stage-6 `r₆ : TowerStage .partiallyCapped`. -/
theorem fplus_lift_oaiStage6_inner_coreAvoid
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M}
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    {W U_box : Set complexTwoSpace} {Φ : complexTwoSpace → M}
    (hWo : IsOpen W)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W)
    (hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hΦ_inj : InjOn Φ W)
    (hr₆_W : r₆.support ⊆ W)
    (hW_K : Disjoint (Φ '' W) K)
    (hUbox_o : IsOpen U_box) (hUbox_W : U_box ⊆ W) (hUbox_sub : r₆.interiorSupport ⊆ U_box)
    (hUbox_disj_bdy : Disjoint U_box r₆.surface.attachingBoundary.support) :
    FPlusPolarLiftCoreSpec (K := K) 0 (Tower.attach r₆ h₆) W U_box Φ := by
  obtain ⟨d, hgerm, hd⟩ := p1bStep3_stage6_innerContract r₆ hUbox_o hUbox_sub
  exact fplus_lift_oaiStage6_framedDisk_coreAvoid r₆ h₆ d hWo hΦ_cd hΦ_bij hΦ_inj
    (r₆.surface.attachingBoundary_subset_image.trans (subset_union_left.trans hr₆_W))
    hW_K hUbox_o hUbox_W hUbox_disj_bdy hd hgerm

end CoreAvoidLiftSpec

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_oaiStage_subStage_avoid
#print axioms Poincare4DModern.Core.fplus_lift_oaiStage6_inner_coreAvoid
