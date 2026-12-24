import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_02A_UnifiedSpec4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 13 (Part 2C0b2) — Direct 3-Leg Symmetric-Sphere Ribbon Fillers

Provides:
- `swarmW13_part2C_segHomotopy_to_disc`: converts any `SwarmW09BSegHomotopy X γ₀ γ₁` into a
  continuous disc `D : C(ClosedD2, X)` with boundary `if 0 ≤ z.1 1 then γ₀ (swarmV5FinalBdyParam z)
  else γ₁ (swarmV5FinalBdyParam z)` and `range D ⊆ range H`.
- `swarmW13_part2C_pathRev`, `swarmW13_part2C_homotopyRevT`: reverses the `t`-parameter of a path
  and segment homotopy (so opposite-sign pairings work symmetrically in both `true → false` and
  `false → true` directions!).
- `swarmW13_part2C_sym_ribbonB_fill`, `swarmW13_part2C_sym_ribbonA_fill`: direct 3-leg
  (`legN ++ symRibArc{B,A} ++ legS`) symmetric-sphere ribbon fillers for arbitrary endpoints
  `u_pos, u_neg : ClosedD2`, avoiding `symHitPole`, staying inside
  `range M_{B,A}.framing ∪ C.scaledEmbed '' (ball 0 2 ∩ swarmW09CSymRibUnivBox) ∪ range H_fib`.

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section DiscConversion

/-- Converts any endpoint-fixed segment homotopy `H : SwarmW09BSegHomotopy X γ₀ γ₁` into a
continuous disc `D : C(ClosedD2, X)` matching `SwarmV5FinalM2`'s exact boundary loop
using `swarmV5FinalBdyParam`, with `Set.range D ⊆ Set.range H.toContinuousMap`. -/
def swarmW13_part2C_segHomotopy_to_disc {X : Type*} [TopologicalSpace X]
    {γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, X)} (H : SwarmW09BSegHomotopy X γ₀ γ₁) :
    {D : C(ClosedD2, X) //
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        if 0 ≤ z.1 1 then γ₀ (swarmV5FinalBdyParam z) else γ₁ (swarmV5FinalBdyParam z)) ∧
      Set.range D ⊆ Set.range H.toContinuousMap} := by
  let tFun : ClosedD2 → Set.Icc (0 : ℝ) 1 := fun x => swarmClampIcc ((1 - x.1 0) / 2)
  have ht_cont : Continuous tFun :=
    continuous_swarmClampIcc.comp
      ((continuous_const.sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).div_const 2)
  let sFun : ClosedD2 → Set.Icc (0 : ℝ) 1 := fun x =>
    if 1 - x.1 0 ^ 2 = 0 then swarmUnitI0
    else swarmClampIcc ((1 - x.1 1 / Real.sqrt (1 - x.1 0 ^ 2)) / 2)
  let f : ClosedD2 → X := fun x => H.toContinuousMap (sFun x, tFun x)
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]; intro x
    have hx_le : |x.1 0| ≤ 1 :=
      (show |x.1 0| ≤ ‖x.1‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.1 0).trans
        (norm_le_one_of_closedD2 x)
    by_cases hsq : 1 - x.1 0 ^ 2 = 0
    · have ht_val : tFun x = swarmUnitI0 ∨ tFun x = swarmUnitI1 := by
        rcases sq_eq_one_iff.mp (by linarith : x.1 0 ^ 2 = 1) with h | h
        · left; exact Subtype.ext (by change max 0 (min 1 ((1 - x.1 0) / 2)) = 0; rw [h]; norm_num)
        · right; exact Subtype.ext (by change max 0 (min 1 ((1 - x.1 0) / 2)) = 1; rw [h]; norm_num)
      have hconst : ∀ s : Set.Icc (0 : ℝ) 1, H.toContinuousMap (s, tFun x) = f x := fun s => by
        rcases ht_val with ht | ht <;> simp only [f, ht, H.left_eq, H.right_eq]
      rw [continuousAt_def]; intro U hU
      obtain ⟨U₀, hU₀_sub, hUo, hfxU⟩ := mem_nhds_iff.mp hU
      have hprod : (Set.univ : Set (Set.Icc (0 : ℝ) 1)) ×ˢ ({tFun x} : Set (Set.Icc (0 : ℝ) 1)) ⊆
          H.toContinuousMap ⁻¹' U₀ := by
        rintro ⟨s, t⟩ ⟨_, rfl⟩; change H.toContinuousMap (s, tFun x) ∈ U₀; rwa [hconst s]
      obtain ⟨W, V, _, hVo, hW, htxV, hUV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
        (hUo.preimage H.toContinuousMap.continuous) hprod
      filter_upwards [ht_cont.continuousAt.preimage_mem_nhds (hVo.mem_nhds (htxV rfl))] with y hy
      exact hU₀_sub (hUV ⟨hW (Set.mem_univ _), hy⟩)
    · have hx0_sq : x.1 0 ^ 2 ≤ 1 := by
        have hab := abs_le.mp hx_le; nlinarith
      have hrad_pos : 0 < 1 - x.1 0 ^ 2 := lt_of_le_of_ne (by linarith) (Ne.symm hsq)
      have hopen : IsOpen {y : ClosedD2 | 0 < 1 - y.1 0 ^ 2} :=
        isOpen_lt continuous_const (continuous_const.sub
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).pow 2))
      let sSmooth : ClosedD2 → Set.Icc (0 : ℝ) 1 := fun y =>
        swarmClampIcc ((1 - y.1 1 / Real.sqrt (1 - y.1 0 ^ 2)) / 2)
      have hs_at : ContinuousAt sSmooth x := by
        have hc0 : ContinuousAt (fun y : ClosedD2 => Real.sqrt (1 - y.1 0 ^ 2)) x :=
          (Real.continuous_sqrt.comp (continuous_const.sub
            (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).pow 2))).continuousAt
        have hc1 : ContinuousAt (fun y : ClosedD2 => y.1 1) x :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).continuousAt
        exact continuous_swarmClampIcc.continuousAt.comp
          ((continuousAt_const.sub (hc1.div hc0 (Real.sqrt_pos.mpr hrad_pos).ne')).div_const 2)
      have hev : f =ᶠ[𝓝 x] fun y => H.toContinuousMap (sSmooth y, tFun y) := by
        filter_upwards [hopen.mem_nhds hrad_pos] with y hy
        simp only [f, sFun, hy.ne', ↓reduceIte, sSmooth]
      have hcomp : ContinuousAt (fun y : ClosedD2 => H.toContinuousMap (sSmooth y, tFun y)) x :=
        (H.toContinuousMap.continuous.comp (continuous_id : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => p))).continuousAt.comp
          (hs_at.prodMk ht_cont.continuousAt)
      exact hcomp.congr hev.symm
  refine ⟨⟨f, hf_cont⟩, fun z => ?_, ?_⟩
  swap
  · rintro _ ⟨x, rfl⟩; exact ⟨(sFun x, tFun x), rfl⟩
  have hz_sq : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
    have h1 : ‖z.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp z.2, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
  have ht_eq : tFun (boundaryS1ToD2 z) = swarmV5FinalBdyParam z := by
    apply Subtype.ext
    have hm : 0 ≤ (1 - z.1 0) / 2 ∧ (1 - z.1 0) / 2 ≤ 1 := (swarmV5FinalBdyParam z).2
    change max (0 : ℝ) (min 1 ((1 - z.1 0) / 2)) = (1 - z.1 0) / 2
    rw [min_eq_right hm.2, max_eq_right hm.1]
  change H.toContinuousMap (sFun (boundaryS1ToD2 z), tFun (boundaryS1ToD2 z)) = _
  rw [ht_eq]
  rcases lt_trichotomy (z.1 1) 0 with hneg | hzero | hpos
  · have hrad : 1 - z.1 0 ^ 2 = z.1 1 ^ 2 := by linarith
    have hne : 1 - z.1 0 ^ 2 ≠ 0 := by rw [hrad]; exact pow_ne_zero 2 hneg.ne
    have hrt : Real.sqrt (1 - z.1 0 ^ 2) = -z.1 1 := by rw [hrad, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
    have hs1 : sFun (boundaryS1ToD2 z) = swarmUnitI1 := Subtype.ext <| by
      have hsf : sFun (boundaryS1ToD2 z) = swarmClampIcc ((1 - z.1 1 / Real.sqrt (1 - z.1 0 ^ 2)) / 2) := by
        dsimp only [sFun, boundaryS1ToD2]; simp [hne]
      rw [hsf]; change max (0 : ℝ) (min 1 ((1 - z.1 1 / Real.sqrt (1 - z.1 0 ^ 2)) / 2)) = 1
      rw [hrt, div_neg, div_self hneg.ne]; norm_num
    rw [hs1, H.bot_eq]; simp [not_le.mpr hneg]
  · have hrad : 1 - z.1 0 ^ 2 = 0 := by linarith [show z.1 1 ^ 2 = 0 by simp [hzero]]
    have hs0 : sFun (boundaryS1ToD2 z) = swarmUnitI0 := by
      dsimp only [sFun, boundaryS1ToD2]; simp [hrad]
    rw [hs0, H.top_eq]; simp [hzero.ge]
  · have hrad : 1 - z.1 0 ^ 2 = z.1 1 ^ 2 := by linarith
    have hne : 1 - z.1 0 ^ 2 ≠ 0 := by rw [hrad]; exact pow_ne_zero 2 hpos.ne'
    have hrt : Real.sqrt (1 - z.1 0 ^ 2) = z.1 1 := by rw [hrad, Real.sqrt_sq hpos.le]
    have hs0 : sFun (boundaryS1ToD2 z) = swarmUnitI0 := Subtype.ext <| by
      have hsf : sFun (boundaryS1ToD2 z) = swarmClampIcc ((1 - z.1 1 / Real.sqrt (1 - z.1 0 ^ 2)) / 2) := by
        dsimp only [sFun, boundaryS1ToD2]; simp [hne]
      rw [hsf]; change max (0 : ℝ) (min 1 ((1 - z.1 1 / Real.sqrt (1 - z.1 0 ^ 2)) / 2)) = 0
      rw [hrt, div_self hpos.ne']; norm_num
    rw [hs0, H.top_eq]; simp [hpos.le]

/-- Reverses a path `γ : C(Icc 0 1, X)` via `t ↦ 1 - t`. -/
def swarmW13_part2C_pathRev {X : Type*} [TopologicalSpace X] (γ : C(Set.Icc (0 : ℝ) 1, X)) :
    C(Set.Icc (0 : ℝ) 1, X) :=
  ⟨fun t => γ ⟨1 - t.1, sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩,
    γ.continuous.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _)⟩

lemma swarmW13_part2C_pathRev_zero {X : Type*} [TopologicalSpace X] (γ : C(Set.Icc (0 : ℝ) 1, X)) :
    swarmW13_part2C_pathRev γ swarmUnitI0 = γ swarmUnitI1 :=
  congrArg γ (Subtype.ext (by norm_num))

lemma swarmW13_part2C_pathRev_one {X : Type*} [TopologicalSpace X] (γ : C(Set.Icc (0 : ℝ) 1, X)) :
    swarmW13_part2C_pathRev γ swarmUnitI1 = γ swarmUnitI0 :=
  congrArg γ (Subtype.ext (by norm_num))

lemma swarmW13_part2C_pathRev_closedD2Seg (a b : ClosedD2) :
    swarmW13_part2C_pathRev (closedD2SegPath a b) = closedD2SegPath b a := by
  ext t i
  change (1 - (1 - t.1)) * a.1 i + (1 - t.1) * b.1 i = (1 - t.1) * b.1 i + t.1 * a.1 i
  ring

/-- Reverses a homotopy in the `t` direction (`t ↦ 1 - t`). -/
def swarmW13_part2C_homotopyRevT {X : Type*} [TopologicalSpace X]
    {γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, X)} (H : SwarmW09BSegHomotopy X γ₀ γ₁) :
    SwarmW09BSegHomotopy X (swarmW13_part2C_pathRev γ₀) (swarmW13_part2C_pathRev γ₁) where
  toContinuousMap :=
    ⟨fun p => H.toContinuousMap (p.1, ⟨1 - p.2.1, sub_nonneg.mpr p.2.2.2, by linarith [p.2.2.1]⟩),
      H.toContinuousMap.continuous.comp
        (continuous_fst.prodMk ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).subtype_mk _))⟩
  top_eq _ := H.top_eq _
  bot_eq _ := H.bot_eq _
  left_eq s := by
    have h1 : (⟨1 - (0 : ℝ), sub_nonneg.mpr zero_le_one, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = swarmUnitI1 :=
      Subtype.ext (by norm_num)
    change H.toContinuousMap (s, _) = γ₀ _; rw [h1, H.right_eq]
  right_eq s := by
    have h0 : (⟨1 - (1 : ℝ), sub_nonneg.mpr le_rfl, by norm_num⟩ : Set.Icc (0 : ℝ) 1) = swarmUnitI0 :=
      Subtype.ext (by norm_num)
    change H.toContinuousMap (s, _) = γ₀ _; rw [h0, H.left_eq]

lemma swarmW13_part2C_homotopyRevT_range {X : Type*} [TopologicalSpace X]
    {γ₀ γ₁ : C(Set.Icc (0 : ℝ) 1, X)} (H : SwarmW09BSegHomotopy X γ₀ γ₁) :
    Set.range (swarmW13_part2C_homotopyRevT H).toContinuousMap ⊆ Set.range H.toContinuousMap := by
  rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩

/-- Transport a `SwarmW09BSegHomotopy` along equalities of top and bottom paths. -/
def swarmW13_part2C_segHomotopy_cast {X : Type*} [TopologicalSpace X]
    {α₀ α₁ β₀ β₁ : C(Set.Icc (0 : ℝ) 1, X)}
    (H : SwarmW09BSegHomotopy X α₀ α₁) (h0 : α₀ = β₀) (h1 : α₁ = β₁) :
    SwarmW09BSegHomotopy X β₀ β₁ := by subst h0; subst h1; exact H

lemma swarmW13_part2C_segHomotopy_cast_range {X : Type*} [TopologicalSpace X]
    {α₀ α₁ β₀ β₁ : C(Set.Icc (0 : ℝ) 1, X)}
    (H : SwarmW09BSegHomotopy X α₀ α₁) (h0 : α₀ = β₀) (h1 : α₁ = β₁) :
    Set.range (swarmW13_part2C_segHomotopy_cast H h0 h1).toContinuousMap = Set.range H.toContinuousMap := by
  subst h0; subst h1; rfl

end DiscConversion

section DirectRibbonManifold

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma part2C_symArcAngle0_cos_le (t : Set.Icc (0 : ℝ) 1) :
    Real.cos (symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1) ≤ -3 / 32 := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  set θ := symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1
  have hθ : θ ∈ Set.Icc symArcAngle0 (2 * Real.pi - symArcAngle0) :=
    ⟨by nlinarith [symArcAngle0_mem.2, t.2.1], by nlinarith [symArcAngle0_mem.2, t.2.2]⟩
  by_cases hpi : θ ≤ Real.pi
  · exact hcos0 ▸ Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [symArcAngle0_mem.1, Real.pi_pos], symArcAngle0_mem.2.le⟩
      ⟨by linarith [hθ.1, symArcAngle0_mem.1, Real.pi_pos], hpi⟩ hθ.1
  · push Not at hpi; rw [← Real.cos_two_pi_sub θ]
    exact hcos0 ▸ Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [symArcAngle0_mem.1, Real.pi_pos], symArcAngle0_mem.2.le⟩
      ⟨by linarith [hθ.2, symArcAngle0_mem.1, Real.pi_pos], by linarith⟩ (by linarith [hθ.2])

private lemma part2C_symArcAngle0_sin :
    Real.sin symArcAngle0 = Real.sqrt (1 - (-3 / 32 : ℝ) ^ 2) := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith [symArcAngle0_mem.1, Real.pi_pos]) symArcAngle0_mem.2
  have h1 := Real.cos_sq_add_sin_sq symArcAngle0; rw [hcos0] at h1
  rw [← Real.sqrt_sq hpos.le]; congr 1; linarith

private lemma part2C_symRibEntryU_ge_half : (1 / 2 : ℝ) ≤ ‖(symRibEntryU : Euc 2)‖ := by
  have hsq : ‖(symRibEntryU : Euc 2)‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
    change ‖(WithLp.toLp 2 ![-3 / 4, 0] : Euc 2)‖ ^ 2 = _
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (symRibEntryU : Euc 2)]

private def part2C_chartClamp {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    C(Euc4, M) :=
  ⟨C.scaledEmbed ∘ a4BallClamp,
    ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.comp_contMDiff contDiff_a4BallClamp.contMDiff fun z =>
      Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (a4BallClamp_mem_ball3 z)).continuous⟩

private lemma part2C_chartClamp_eq {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius)
    {z : Euc4} (hz : z ∈ Metric.ball (0 : Euc4) 2) :
    part2C_chartClamp C hR z = C.scaledEmbed z := by
  change C.scaledEmbed (a4BallClamp z) = _; rw [a4BallClamp_eq_self (Metric.ball_subset_closedBall hz)]

private lemma part2C_threeLeg_homotopy
    {K : Set M} {b_M : FramedDiskBoundary M K} (M_disc : CInfFramedDisc b_M)
    (coreS : C(SphereS2, M))
    (capPt : ClosedD2 → Bool → SphereS2) (hcap_cont : ∀ s, Continuous fun u => capPt u s)
    (hcap_ne : ∀ u s, capPt u s ≠ symHitPole)
    (w_pos w_neg : ClosedD2)
    (hcap_core : ∀ u s, coreS (capPt u s) = M_disc.framing (u, if s then w_pos else w_neg))
    (ribArc : C(Set.Icc (0 : ℝ) 1, SphereS2))
    (hrib0 : ribArc swarmUnitI0 = capPt symRibEntryU true)
    (hrib1 : ribArc swarmUnitI1 = capPt symRibEntryU false)
    (hrib_ne : ∀ t, ribArc t ≠ symHitPole)
    (H_neck : SwarmW09BSegHomotopy M (coreS.comp ribArc)
      (M_disc.framing.comp ((ContinuousMap.const _ symRibEntryU).prodMk (closedD2SegPath w_pos w_neg))))
    (u_pos u_neg : ClosedD2) {γ₂ : C(Set.Icc (0 : ℝ) 1, M)}
    (H_fib : SwarmW09BSegHomotopy M
      (M_disc.framing.comp ((closedD2SegPath u_pos u_neg).prodMk (closedD2SegPath w_pos w_neg)))
      γ₂) :
    ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (H : SwarmW09BSegHomotopy M (coreS.comp γS) γ₂),
      γS swarmUnitI0 = capPt u_pos true ∧
      γS swarmUnitI1 = capPt u_neg false ∧
      (∀ t, γS t ≠ symHitPole) ∧
      Set.range H.toContinuousMap ⊆
        Set.range M_disc.framing ∪ Set.range H_neck.toContinuousMap ∪ Set.range H_fib.toContinuousMap := by
  let αN := closedD2SegPath u_pos symRibEntryU
  let αS := closedD2SegPath symRibEntryU u_neg
  let legN : C(Set.Icc (0 : ℝ) 1, SphereS2) := ⟨fun t => capPt (αN t) true, (hcap_cont true).comp αN.continuous⟩
  let legS : C(Set.Icc (0 : ℝ) 1, SphereS2) := ⟨fun t => capPt (αS t) false, (hcap_cont false).comp αS.continuous⟩
  have h1 : legN swarmUnitI1 = ribArc swarmUnitI0 := by
    change capPt (αN swarmUnitI1) true = _; rw [closedD2SegPath_one, hrib0]
  have h2 : ribArc swarmUnitI1 = legS swarmUnitI0 := by
    change _ = capPt (αS swarmUnitI0) false; rw [closedD2SegPath_zero, hrib1]
  let γS : C(Set.Icc (0 : ℝ) 1, SphereS2) :=
    swarmPathConcat legN (swarmPathConcat ribArc legS h2) (by rw [swarmPathConcat_zero]; exact h1)
  let H_mid := SwarmW09BSegHomotopy.replaceMiddle (coreS.comp legN) H_neck (coreS.comp legS)
    (congrArg coreS h1) (congrArg coreS h2)
  let neckShort_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    (ContinuousMap.const _ symRibEntryU).prodMk (closedD2SegPath w_pos w_neg)
  let legN_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) := αN.prodMk (ContinuousMap.const _ w_pos)
  let legS_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) := αS.prodMk (ContinuousMap.const _ w_neg)
  let path3_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    swarmPathConcat legN_H (swarmPathConcat neckShort_H legS_H
      (Prod.ext (closedD2SegPath_zero _ _).symm (closedD2SegPath_one _ _)))
      (by rw [swarmPathConcat_zero]; exact Prod.ext (closedD2SegPath_one _ _) (closedD2SegPath_zero _ _).symm)
  let fib_H : C(Set.Icc (0 : ℝ) 1, StandardHandle) :=
    (closedD2SegPath u_pos u_neg).prodMk (closedD2SegPath w_pos w_neg)
  let H_handle : SwarmW09BSegHomotopy M (M_disc.framing.comp path3_H) (M_disc.framing.comp fib_H) :=
    (SwarmW09BSegHomotopy.ofStandardHandle path3_H fib_H
      (by rw [swarmPathConcat_zero]; exact Prod.ext ((closedD2SegPath_zero _ _).trans (closedD2SegPath_zero _ _).symm) (closedD2SegPath_zero _ _).symm)
      (by rw [swarmPathConcat_one, swarmPathConcat_one]; exact Prod.ext ((closedD2SegPath_one _ _).trans (closedD2SegPath_one _ _).symm) (closedD2SegPath_one _ _).symm)).map M_disc.framing
  have htop_eq : coreS.comp γS =
      swarmPathConcat (coreS.comp legN)
        (swarmPathConcat (coreS.comp ribArc) (coreS.comp legS) (congrArg coreS h2))
        (by rw [swarmPathConcat_zero]; exact congrArg coreS h1) := by
    ext t; simp only [γS, swarmPathConcat, ContinuousMap.comp_apply, ContinuousMap.coe_mk]; split_ifs <;> rfl
  have hbot_eq : M_disc.framing.comp path3_H =
      swarmPathConcat (coreS.comp legN)
        (swarmPathConcat (M_disc.framing.comp neckShort_H) (coreS.comp legS)
          (by rw [H_neck.end_eq_one]; exact congrArg coreS h2))
        (by rw [swarmPathConcat_zero, H_neck.end_eq_zero]; exact congrArg coreS h1) := by
    ext t; simp only [path3_H, legN_H, legS_H, swarmPathConcat, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, ContinuousMap.prodMk, ContinuousMap.const_apply]
    split_ifs
    · exact (hcap_core _ true).symm
    · rfl
    · exact (hcap_core _ false).symm
  let H_mid' := swarmW13_part2C_segHomotopy_cast H_mid htop_eq.symm hbot_eq.symm
  let H := H_mid'.trans (H_handle.trans H_fib)
  refine ⟨γS, H, ?_, ?_, ?_, ?_⟩
  · rw [swarmPathConcat_zero]
    change capPt (αN swarmUnitI0) true = _; rw [closedD2SegPath_zero]
  · rw [swarmPathConcat_one, swarmPathConcat_one]
    change capPt (αS swarmUnitI1) false = _; rw [closedD2SegPath_one]
  · intro t; dsimp only [γS, swarmPathConcat, ContinuousMap.coe_mk]; split_ifs
    · exact hcap_ne _ true
    · exact hrib_ne _
    · exact hcap_ne _ false
  · refine (SwarmW09BSegHomotopy.trans_range H_mid' _).trans ?_
    rintro x (hx | hx)
    · rw [swarmW13_part2C_segHomotopy_cast_range] at hx
      rcases SwarmW09BSegHomotopy.replaceMiddle_range _ _ _ _ _ hx with (⟨t, rfl⟩ | hnk) | ⟨t, rfl⟩
      · exact Or.inl (Or.inl ⟨_, (hcap_core _ true).symm⟩)
      · exact Or.inl (Or.inr hnk)
      · exact Or.inl (Or.inl ⟨_, (hcap_core _ false).symm⟩)
    · rcases SwarmW09BSegHomotopy.trans_range H_handle H_fib hx with hh | hf
      · rw [SwarmW09BSegHomotopy.map_range] at hh; exact Or.inl (Or.inl (Set.image_subset_range _ _ hh))
      · exact Or.inr hf

private lemma part2C_symRibArcB_zero : symRibArcB swarmUnitI0 = symCapBPoint symRibEntryU true := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  apply Subtype.ext; ext i; fin_cases i
  · simp [symRibArcB, swarmUnitI0, symCapBPoint, symRibEntryU, hcos0]; norm_num
  · simp [symRibArcB, swarmUnitI0, symCapBPoint, symRibEntryU]
  · simp [symRibArcB, swarmUnitI0, symCapBPoint, symRibEntryU, part2C_symArcAngle0_sin]; congr 1; norm_num

private lemma part2C_symRibArcB_one : symRibArcB swarmUnitI1 = symCapBPoint symRibEntryU false := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hθ1 : symArcAngle0 + 2 * (Real.pi - symArcAngle0) = 2 * Real.pi - symArcAngle0 := by ring
  apply Subtype.ext; ext i; fin_cases i
  · simp [symRibArcB, swarmUnitI1, symCapBPoint, symRibEntryU, hθ1, Real.cos_two_pi_sub, hcos0]; norm_num
  · simp [symRibArcB, swarmUnitI1, symCapBPoint, symRibEntryU]
  · simp [symRibArcB, swarmUnitI1, symCapBPoint, symRibEntryU, hθ1, Real.sin_two_pi_sub,
      part2C_symArcAngle0_sin]; congr 1; norm_num

private lemma part2C_symRibArcB_ne (t : Set.Icc (0 : ℝ) 1) : symRibArcB t ≠ symHitPole := fun heq => by
  have h0 : Real.cos (symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1) = 1 := by
    simpa [symRibArcB, symHitPole] using congrArg (fun q : SphereS2 => q.1 0) heq
  linarith [part2C_symArcAngle0_cos_le t]

private lemma part2C_symRibArcB_core {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) (t : Set.Icc (0 : ℝ) 1) :
    C.scaledEmbed (symCore ε (symRibArcB t).1) = S.sphere.core (symRibArcB t) := by
  have hradB : 1 / 128 < symRadSqB (symRibArcB t).1 := by
    have hdiff : (symRibArcB t).1 0 - symAxisB ((symRibArcB t).1 2) ≤ -3 / 32 := by
      change Real.cos _ - symAxisB _ ≤ -3 / 32
      linarith [(symAxisB_bounds ((symRibArcB t).1 2)).1, part2C_symArcAngle0_cos_le t]
    unfold symRadSqB; nlinarith only [hdiff, sq_nonneg ((symRibArcB t).1 1)]
  have hradA : 1 / 128 < symRadSqA (symRibArcB t).1 := by
    have h0 : (symRibArcB t).1 1 = 0 := rfl
    have hax : symAxisA ((symRibArcB t).1 1) = -(1 / 4) := by
      rw [h0]; unfold symAxisA; rw [symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; ring
    have hsq : (symRibArcB t).1 0 ^ 2 + (symRibArcB t).1 2 ^ 2 = 1 := by
      have := sphereS2_coord_sq_sum (symRibArcB t); rw [h0] at this; linarith
    have hge : -1 ≤ (symRibArcB t).1 0 := Real.neg_one_le_cos _
    unfold symRadSqA; rw [hax]; nlinarith only [hsq, hge]
  change _ = S.sphere.framing (symRibArcB t, ⟨0, mem_closedBall_self zero_le_one⟩)
  rw [S.model_agree _ _ hradB hradA, symModel_zero]

private lemma part2C_symRibShortB {K : Set M} {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_B : FramedDiskBoundary M K} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (t : Set.Icc (0 : ℝ) 1) :
    part2C_chartClamp C hR (WithLp.toLp 2 ![-1, (1 - 2 * t.1) * ε, -3 / 32, 0]) =
      M_B.framing (symRibEntryU, closedD2Seg (symSheetOffset hε0 hηM hεM true)
        (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2) := by
  have hmem2 : (WithLp.toLp 2 ![-1, (1 - 2 * t.1) * ε, -3 / 32, 0] : Euc4) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have h12 : |(1 - 2 * t.1) * ε| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hε0]
      have : |1 - 2 * t.1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
      nlinarith
    have hsq : ‖(WithLp.toLp 2 ![-1, (1 - 2 * t.1) * ε, -3 / 32, 0] : Euc4)‖ ^ 2 < 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_le_sq_of_abs_le h12]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-1, (1 - 2 * t.1) * ε, -3 / 32, 0] : Euc4)]
  have hw0 : (closedD2Seg (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2 : Euc 2) 0 = 0 := by
    simp [closedD2Seg, symSheetOffset]
  have hw1 : (closedD2Seg (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2 : Euc 2) 1 =
      (1 - 2 * t.1) * (ε / η_M) := by
    simp only [closedD2Seg, symSheetOffset, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, Bool.false_eq_true]; ring
  have hu0 : (symRibEntryU : Euc 2) 0 = -3 / 4 := rfl
  have hu1 : (symRibEntryU : Euc 2) 1 = 0 := rfl
  let p_h : StandardHandle := (symRibEntryU, closedD2Seg (symSheetOffset hε0 hηM hεM true)
    (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2)
  refine (part2C_chartClamp_eq C hR hmem2).trans ((congrArg C.scaledEmbed ?_).trans
    (hMB_col p_h part2C_symRibEntryU_ge_half).symm)
  unfold symFlatMeridianB; dsimp only [p_h]; rw [hw0, hw1, hu0, hu1]
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_); fin_cases i
  · change (-1 : ℝ) = -1 + η_M * 0; ring
  · change (1 - 2 * t.1) * ε = η_M * ((1 - 2 * t.1) * (ε / η_M))
    rw [← mul_assoc, mul_comm η_M, mul_assoc, mul_div_cancel₀ _ hηM.ne']
  · change (-3 / 32 : ℝ) = (1 / 8 : ℝ) * (-3 / 4); norm_num
  · change (0 : ℝ) = (1 / 8 : ℝ) * 0; norm_num

/-- **Direct 3-Leg Cap-B Ribbon Filler** for arbitrary `u_pos, u_neg : ClosedD2`. -/
theorem swarmW13_part2C_sym_ribbonB_fill
    {K : Set M} {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (hMB_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_B.framing p = C.scaledEmbed (symFlatMeridianB η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (u_pos u_neg : ClosedD2) {γ₂ : C(Set.Icc (0 : ℝ) 1, M)}
    (H_fib : SwarmW09BSegHomotopy M
      (M_B.framing.comp ((closedD2SegPath u_pos u_neg).prodMk
        (closedD2SegPath (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false))))
      γ₂) :
    ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (H : SwarmW09BSegHomotopy M (S.sphere.core.comp γS) γ₂),
      γS swarmUnitI0 = symCapBPoint u_pos true ∧
      γS swarmUnitI1 = symCapBPoint u_neg false ∧
      (∀ t, γS t ≠ symHitPole) ∧
      Set.range H.toContinuousMap ⊆
        Set.range M_B.framing ∪
          C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox) ∪
          Set.range H_fib.toContinuousMap := by
  let w_pos := symSheetOffset hε0 hηM hεM true
  let w_neg := symSheetOffset hε0 hηM hεM false
  obtain ⟨Hrib, hHrib⟩ := symCore_ribbonB_segHomotopy hε0 hε1
  have harc_core : ∀ t, part2C_chartClamp C hR (symCore ε (symRibArcB t).1) = S.sphere.core (symRibArcB t) := fun t =>
    (part2C_chartClamp_eq C hR (symCore_mem_ball2 hε0 hε1 (symRibArcB t))).trans (part2C_symRibArcB_core S t)
  have hneck_ex : ∃ H_neck : SwarmW09BSegHomotopy M (S.sphere.core.comp symRibArcB)
      (M_B.framing.comp ((ContinuousMap.const _ symRibEntryU).prodMk (closedD2SegPath w_pos w_neg))),
      Set.range H_neck.toContinuousMap ⊆
        C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox) := by
    refine ⟨swarmW13_part2C_segHomotopy_cast (Hrib.symm.map (part2C_chartClamp C hR))
      (ContinuousMap.ext harc_core) (ContinuousMap.ext (part2C_symRibShortB hR hε0 hε1 hηM hεM hMB_col)), ?_⟩
    rw [swarmW13_part2C_segHomotopy_cast_range, SwarmW09BSegHomotopy.map_range]
    rintro _ ⟨z, ⟨p, rfl⟩, rfl⟩
    have hp := hHrib (⟨1 - p.1.1, sub_nonneg.mpr p.1.2.2, by linarith [p.1.2.1]⟩, p.2)
    exact ⟨_, ⟨hp.1, Metric.ball_subset_closedBall hp.1,
      Or.inl ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩, (part2C_chartClamp_eq C hR hp.1).symm⟩
  obtain ⟨H_neck, hR_neck⟩ := hneck_ex
  obtain ⟨γS, H, h0, h1, hne, hrng⟩ := part2C_threeLeg_homotopy M_B S.sphere.core symCapBPoint
    continuous_symCapBPoint symCapBPoint_ne_hitPole w_pos w_neg
    (fun u s => by cases s <;> exact symCapBPoint_core_eq hε0 hηM hεM S u _)
    symRibArcB part2C_symRibArcB_zero part2C_symRibArcB_one part2C_symRibArcB_ne H_neck u_pos u_neg H_fib
  exact ⟨γS, H, h0, h1, hne, hrng.trans
    (Set.union_subset_union_left _ (Set.union_subset_union_right _ hR_neck))⟩

private lemma part2C_symRibArcA_zero : symRibArcA swarmUnitI0 = symCapAPoint symRibEntryU true := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  apply Subtype.ext; ext i; fin_cases i
  · simp [symRibArcA, symRibArcB, swarmUnitI0, symCapAPoint, symRibEntryU, hcos0]; norm_num
  · simp [symRibArcA, symRibArcB, swarmUnitI0, symCapAPoint, symRibEntryU, part2C_symArcAngle0_sin]; congr 1; norm_num
  · simp [symRibArcA, symRibArcB, swarmUnitI0, symCapAPoint, symRibEntryU]

private lemma part2C_symRibArcA_one : symRibArcA swarmUnitI1 = symCapAPoint symRibEntryU false := by
  have hcos0 : Real.cos symArcAngle0 = -3 / 32 := Real.cos_arccos (by norm_num) (by norm_num)
  have hθ1 : symArcAngle0 + 2 * (Real.pi - symArcAngle0) = 2 * Real.pi - symArcAngle0 := by ring
  apply Subtype.ext; ext i; fin_cases i
  · simp [symRibArcA, symRibArcB, swarmUnitI1, symCapAPoint, symRibEntryU, hθ1, Real.cos_two_pi_sub, hcos0]; norm_num
  · simp [symRibArcA, symRibArcB, swarmUnitI1, symCapAPoint, symRibEntryU, hθ1, Real.sin_two_pi_sub,
      part2C_symArcAngle0_sin]; congr 1; norm_num
  · simp [symRibArcA, symRibArcB, swarmUnitI1, symCapAPoint, symRibEntryU]

private lemma part2C_symRibArcA_ne (t : Set.Icc (0 : ℝ) 1) : symRibArcA t ≠ symHitPole := fun heq => by
  have h0 : Real.cos (symArcAngle0 + 2 * (Real.pi - symArcAngle0) * t.1) = 1 := by
    simpa [symRibArcA, symRibArcB, symHitPole] using congrArg (fun q : SphereS2 => q.1 0) heq
  linarith [part2C_symArcAngle0_cos_le t]

private lemma part2C_symRibArcA_core {K : Set M} {C : SmoothChart4D M K} {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M) (t : Set.Icc (0 : ℝ) 1) :
    C.scaledEmbed (symCore ε (symRibArcA t).1) = S.sphere.core (symRibArcA t) := by
  have hradA : 1 / 128 < symRadSqA (symRibArcA t).1 := by
    have h0 : (symRibArcA t).1 2 = 0 := rfl
    have hsq : (symRibArcA t).1 0 ^ 2 + (symRibArcA t).1 1 ^ 2 = 1 := by
      have := sphereS2_coord_sq_sum (symRibArcA t); rw [h0] at this; linarith
    have hc0 : (symRibArcA t).1 0 ≤ -3 / 32 := part2C_symArcAngle0_cos_le t
    unfold symRadSqA
    by_cases h78 : 7 / 8 ≤ |(symRibArcA t).1 1|
    · have hax : symAxisA ((symRibArcA t).1 1) = 0 := by
        unfold symAxisA; rw [symB2_eq_one h78]; ring
      rw [hax]; nlinarith only [hc0, sq_nonneg ((symRibArcA t).1 2)]
    · push Not at h78
      have h1sq : (symRibArcA t).1 1 ^ 2 < (7 / 8 : ℝ) ^ 2 := by
        have hab := abs_lt.mp h78; nlinarith only [hab.1, hab.2]
      have h0lt : (symRibArcA t).1 0 < -15 / 32 := by nlinarith only [hsq, h1sq, hc0]
      have hax := (symAxisA_bounds ((symRibArcA t).1 1)).1
      nlinarith only [h0lt, hax, sq_nonneg ((symRibArcA t).1 2)]
  have hradB : 1 / 128 < symRadSqB (symRibArcA t).1 := by
    have h0 : (symRibArcA t).1 2 = 0 := rfl
    have hax : symAxisB ((symRibArcA t).1 2) = 1 / 4 := by
      rw [h0]; unfold symAxisB; rw [symB2_eq_zero (by norm_num : |(0 : ℝ)| ≤ 13 / 16)]; ring
    have hsq : (symRibArcA t).1 0 ^ 2 + (symRibArcA t).1 1 ^ 2 = 1 := by
      have := sphereS2_coord_sq_sum (symRibArcA t); rw [h0] at this; linarith
    have hc0 : (symRibArcA t).1 0 ≤ -3 / 32 := part2C_symArcAngle0_cos_le t
    unfold symRadSqB; rw [hax]; nlinarith only [hsq, hc0]
  change _ = S.sphere.framing (symRibArcA t, ⟨0, mem_closedBall_self zero_le_one⟩)
  rw [S.model_agree _ _ hradB hradA, symModel_zero]

private lemma part2C_symRibShortA {K : Set M} {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A : FramedDiskBoundary M K} {M_A : CInfFramedDisc b_A} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (t : Set.Icc (0 : ℝ) 1) :
    part2C_chartClamp C hR (WithLp.toLp 2 ![-3 / 32, 0, -1, (1 - 2 * t.1) * ε]) =
      M_A.framing (symRibEntryU, closedD2Seg (symSheetOffset hε0 hηM hεM true)
        (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2) := by
  have hmem2 : (WithLp.toLp 2 ![-3 / 32, 0, -1, (1 - 2 * t.1) * ε] : Euc4) ∈ Metric.ball (0 : Euc4) 2 := by
    rw [mem_ball_zero_iff]
    have h12 : |(1 - 2 * t.1) * ε| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_pos hε0]
      have : |1 - 2 * t.1| ≤ 1 := abs_le.mpr ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
      nlinarith
    have hsq : ‖(WithLp.toLp 2 ![-3 / 32, 0, -1, (1 - 2 * t.1) * ε] : Euc4)‖ ^ 2 < 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      nlinarith [sq_le_sq_of_abs_le h12]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![-3 / 32, 0, -1, (1 - 2 * t.1) * ε] : Euc4)]
  have hw0 : (closedD2Seg (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2 : Euc 2) 0 = 0 := by
    simp [closedD2Seg, symSheetOffset]
  have hw1 : (closedD2Seg (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2 : Euc 2) 1 =
      (1 - 2 * t.1) * (ε / η_M) := by
    simp only [closedD2Seg, symSheetOffset, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, Bool.false_eq_true]; ring
  have hu0 : (symRibEntryU : Euc 2) 0 = -3 / 4 := rfl
  have hu1 : (symRibEntryU : Euc 2) 1 = 0 := rfl
  let p_h : StandardHandle := (symRibEntryU, closedD2Seg (symSheetOffset hε0 hηM hεM true)
    (symSheetOffset hε0 hηM hεM false) t.1 t.2.1 t.2.2)
  refine (part2C_chartClamp_eq C hR hmem2).trans ((congrArg C.scaledEmbed ?_).trans
    (hMA_col p_h part2C_symRibEntryU_ge_half).symm)
  unfold symFlatMeridianA; dsimp only [p_h]; rw [hw0, hw1, hu0, hu1]
  refine congrArg (WithLp.toLp 2) (funext fun i => ?_); fin_cases i
  · change (-3 / 32 : ℝ) = (1 / 8 : ℝ) * (-3 / 4); norm_num
  · change (0 : ℝ) = (1 / 8 : ℝ) * 0; norm_num
  · change (-1 : ℝ) = -1 + η_M * 0; ring
  · change (1 - 2 * t.1) * ε = η_M * ((1 - 2 * t.1) * (ε / η_M))
    rw [← mul_assoc, mul_comm η_M, mul_assoc, mul_div_cancel₀ _ hηM.ne']

/-- **Direct 3-Leg Cap-A Ribbon Filler**: exact symmetric twin of `swarmW13_part2C_sym_ribbonB_fill`. -/
theorem swarmW13_part2C_sym_ribbonA_fill
    {K : Set M} {C : SmoothChart4D M K} (hR : 4 * C.scale < C.radius)
    {b_A b_B : FramedDiskBoundary M K}
    {M_A : CInfFramedDisc b_A} {M_B : CInfFramedDisc b_B} {ε η_M : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hηM : 0 < η_M) (hεM : ε ≤ η_M / 2)
    (hMA_col : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      M_A.framing p = C.scaledEmbed (symFlatMeridianA η_M p))
    (S : SwarmW13SymContractionSphere C M_A M_B ε η_M)
    (u_pos u_neg : ClosedD2) {γ₂ : C(Set.Icc (0 : ℝ) 1, M)}
    (H_fib : SwarmW09BSegHomotopy M
      (M_A.framing.comp ((closedD2SegPath u_pos u_neg).prodMk
        (closedD2SegPath (symSheetOffset hε0 hηM hεM true) (symSheetOffset hε0 hηM hεM false))))
      γ₂) :
    ∃ (γS : C(Set.Icc (0 : ℝ) 1, SphereS2)) (H : SwarmW09BSegHomotopy M (S.sphere.core.comp γS) γ₂),
      γS swarmUnitI0 = symCapAPoint u_pos true ∧
      γS swarmUnitI1 = symCapAPoint u_neg false ∧
      (∀ t, γS t ≠ symHitPole) ∧
      Set.range H.toContinuousMap ⊆
        Set.range M_A.framing ∪
          C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox) ∪
          Set.range H_fib.toContinuousMap := by
  let w_pos := symSheetOffset hε0 hηM hεM true
  let w_neg := symSheetOffset hε0 hηM hεM false
  obtain ⟨Hrib, hHrib⟩ := symCore_ribbonA_segHomotopy hε0 hε1
  have harc_core : ∀ t, part2C_chartClamp C hR (symCore ε (symRibArcA t).1) = S.sphere.core (symRibArcA t) := fun t =>
    (part2C_chartClamp_eq C hR (symCore_mem_ball2 hε0 hε1 (symRibArcA t))).trans (part2C_symRibArcA_core S t)
  have hneck_ex : ∃ H_neck : SwarmW09BSegHomotopy M (S.sphere.core.comp symRibArcA)
      (M_A.framing.comp ((ContinuousMap.const _ symRibEntryU).prodMk (closedD2SegPath w_pos w_neg))),
      Set.range H_neck.toContinuousMap ⊆
        C.scaledEmbed '' (Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox) := by
    refine ⟨swarmW13_part2C_segHomotopy_cast (Hrib.symm.map (part2C_chartClamp C hR))
      (ContinuousMap.ext harc_core) (ContinuousMap.ext (part2C_symRibShortA hR hε0 hε1 hηM hεM hMA_col)), ?_⟩
    rw [swarmW13_part2C_segHomotopy_cast_range, SwarmW09BSegHomotopy.map_range]
    rintro _ ⟨z, ⟨p, rfl⟩, rfl⟩
    have hp := hHrib (⟨1 - p.1.1, sub_nonneg.mpr p.1.2.2, by linarith [p.1.2.1]⟩, p.2)
    exact ⟨_, ⟨hp.1, Metric.ball_subset_closedBall hp.1,
      Or.inr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩, (part2C_chartClamp_eq C hR hp.1).symm⟩
  obtain ⟨H_neck, hR_neck⟩ := hneck_ex
  obtain ⟨γS, H, h0, h1, hne, hrng⟩ := part2C_threeLeg_homotopy M_A S.sphere.core symCapAPoint
    continuous_symCapAPoint symCapAPoint_ne_hitPole w_pos w_neg
    (fun u s => by cases s <;> exact symCapAPoint_core_eq hε0 hηM hεM S u _)
    symRibArcA part2C_symRibArcA_zero part2C_symRibArcA_one part2C_symRibArcA_ne H_neck u_pos u_neg H_fib
  exact ⟨γS, H, h0, h1, hne, hrng.trans
    (Set.union_subset_union_left _ (Set.union_subset_union_right _ hR_neck))⟩

end DirectRibbonManifold

end Poincare4DModern.Core
