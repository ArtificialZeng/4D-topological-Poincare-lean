/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.SmoothCInfDET

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `SwMultiGlue_01B`: Guarded Local-Exit & Convex Patch Path-Connectivity (`hPath_clear`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01B_GuardedExitPathClear4D`)

Compact (<25 KB), ultra-fast-compiling 2D Euclidean path-connectivity engine proving `V3B`
`hPath_clear` across arbitrarily many pairwise-disjoint guarded interior obstacles inside
`ball (0 : Euc 2) 1` (combining excised puncture closed balls `closedBall (p j) (δ j)` AND
isolated interior `b_B`-contact patches — whether convex boxes/1D segments `Γ_±` OR general
local-exit patches like `ball \ (Γ_+ ∪ Γ_-)`!):

1. `swMultiGlue_sphere_arc_joinedIn`: continuous circular arc joining any two points of `sphere c R`.
2. `swMultiGlue_convex_ray_exit`: straight-ray exit from any `x ∈ ball c R \ K` (`Convex ℝ K`) to
   `sphere c R` inside `closedBall c R \ K`.
3. `swMultiGlue_disk_minus_guarded_exit_pathConnected`: general finite induction (`0 .. M`) showing
   `ball (0 : Euc 2) 1 \ ⋃ m, K m` is path-connected for ANY guarded obstacles `K m ⊆ closedBall (c m) (r m)`
   (`r m < R m`, pairwise-disjoint `closedBall (c m) (R m) ⊆ ball 0 1`) admitting a local exit to `sphere (c m) (R m)`.
4. `swMultiGlue_disk_minus_guarded_convex_pathConnected`: 1-line specialization to convex obstacles.
5. `swMultiGlue_fin_crossing_hPath_clear_of_localExit`: direct `V3B` `hPath_clear` theorem for ANY
   framed disc `W_N : CInfFramedDisc b` with `g` excised punctures + `N` isolated interior crossing
   balls `closedBall (u i) (r i) ⊆ ball 0 1` whose `K_bB`-hit sets admit local exits, taking the
   EXACT `V3B` hypothesis `W_N.extMap (euc2ProdToEuc4 (w₀, 0)) ∉ K_bB` (NO extra box-avoidance assumption!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical unitInterval

section GuardedExitPathClear

/-- Any two points on `sphere c R` (`R > 0`) in `Euc 2` are joined by a continuous arc in `sphere c R`. -/
theorem swMultiGlue_sphere_arc_joinedIn (c : Euc 2) {R : ℝ} (hR : 0 < R)
    {a b : Euc 2} (ha : a ∈ sphere c R) (hb : b ∈ sphere c R) :
    JoinedIn (sphere c R) a b := by
  let u : Euc 2 := R⁻¹ • (a - c)
  let v : Euc 2 := R⁻¹ • (b - c)
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mem_sphere_iff_norm.mp ha,
      inv_mul_cancel₀ hR.ne']
  have hv : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), mem_sphere_iff_norm.mp hb,
      inv_mul_cancel₀ hR.ne']
  have hnormC : ∀ w : Euc 2, ‖w‖ = 1 → ‖(⟨w 0, w 1⟩ : ℂ)‖ = 1 := fun w hw => by
    have hsq : w 0 * w 0 + w 1 * w 1 = 1 := by
      have h := EuclideanSpace.norm_sq_eq w
      rw [Fin.sum_univ_two, hw, one_pow] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      rw [← sq, ← sq]
      exact h.symm
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [hsq]
  have harg : ∀ (w : Euc 2) (hw : ‖w‖ = 1),
      Real.cos (Complex.arg (⟨w 0, w 1⟩ : ℂ)) = w 0 ∧
      Real.sin (Complex.arg (⟨w 0, w 1⟩ : ℂ)) = w 1 := fun w hw => by
    have hzc := hnormC w hw
    have hne : (⟨w 0, w 1⟩ : ℂ) ≠ 0 := fun h => by rw [h, norm_zero] at hzc; norm_num at hzc
    exact ⟨by rw [Complex.cos_arg hne, hzc, div_one], by rw [Complex.sin_arg, hzc, div_one]⟩
  let θ₁ := Complex.arg (⟨u 0, u 1⟩ : ℂ)
  let θ₂ := Complex.arg (⟨v 0, v 1⟩ : ℂ)
  let f : unitInterval → Euc 2 := fun s =>
    c + WithLp.toLp 2 ![R * Real.cos ((1 - (s : ℝ)) * θ₁ + (s : ℝ) * θ₂),
      R * Real.sin ((1 - (s : ℝ)) * θ₁ + (s : ℝ) * θ₂)]
  have hf_cont : Continuous f := by
    have hθ : Continuous (fun s : unitInterval => (1 - (s : ℝ)) * θ₁ + (s : ℝ) * θ₂) :=
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have hvec : Continuous (fun s : unitInterval =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![R * Real.cos ((1 - (s : ℝ)) * θ₁ + (s : ℝ) * θ₂),
            R * Real.sin ((1 - (s : ℝ)) * θ₁ + (s : ℝ) * θ₂)]) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by
          fin_cases i
          · exact continuous_const.mul (Real.continuous_cos.comp hθ)
          · exact continuous_const.mul (Real.continuous_sin.comp hθ))
    exact continuous_const.add hvec
  refine ⟨⟨⟨f, hf_cont⟩, ?_, ?_⟩, fun s => ?_⟩
  · ext i
    fin_cases i
    · change c 0 + R * Real.cos ((1 - (0 : ℝ)) * θ₁ + (0 : ℝ) * θ₂) = a 0
      rw [sub_zero, one_mul, zero_mul, add_zero, (harg u hu).1]
      change c 0 + R * (R⁻¹ * (a 0 - c 0)) = a 0
      field_simp [hR.ne']; ring
    · change c 1 + R * Real.sin ((1 - (0 : ℝ)) * θ₁ + (0 : ℝ) * θ₂) = a 1
      rw [sub_zero, one_mul, zero_mul, add_zero, (harg u hu).2]
      change c 1 + R * (R⁻¹ * (a 1 - c 1)) = a 1
      field_simp [hR.ne']; ring
  · ext i
    fin_cases i
    · change c 0 + R * Real.cos ((1 - (1 : ℝ)) * θ₁ + (1 : ℝ) * θ₂) = b 0
      rw [sub_self, zero_mul, one_mul, zero_add, (harg v hv).1]
      change c 0 + R * (R⁻¹ * (b 0 - c 0)) = b 0
      field_simp [hR.ne']; ring
    · change c 1 + R * Real.sin ((1 - (1 : ℝ)) * θ₁ + (1 : ℝ) * θ₂) = b 1
      rw [sub_self, zero_mul, one_mul, zero_add, (harg v hv).2]
      change c 1 + R * (R⁻¹ * (b 1 - c 1)) = b 1
      field_simp [hR.ne']; ring
  · rw [mem_sphere_iff_norm]
    change ‖f s - c‖ = R
    dsimp only [f]
    rw [add_sub_cancel_left]
    have hsq : ‖(WithLp.toLp 2 ![R * Real.cos ((1 - (s : ℝ)) * θ₁ + (s : ℝ) * θ₂),
        R * Real.sin ((1 - (s : ℝ)) * θ₁ + (s : ℝ) * θ₂)] : Euc 2)‖ ^ 2 = R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      calc (R * Real.cos _) ^ 2 + (R * Real.sin _) ^ 2
          = R ^ 2 * (Real.cos _ ^ 2 + Real.sin _ ^ 2) := by ring
        _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![R * Real.cos ((1 - (s : ℝ)) * θ₁ + (s : ℝ) * θ₂),
        R * Real.sin ((1 - (s : ℝ)) * θ₁ + (s : ℝ) * θ₂)] : Euc 2)]

/-- Convex straight-ray exit: any `x ∈ ball c R \ K` (`Convex ℝ K`) connects inside
`closedBall c R \ K` to some `y ∈ sphere c R`. -/
theorem swMultiGlue_convex_ray_exit (c : Euc 2) {R : ℝ}
    {K : Set (Euc 2)} (hConv : Convex ℝ K)
    {x : Euc 2} (hx : x ∈ ball c R) (hxK : x ∉ K) :
    ∃ y ∈ sphere c R, JoinedIn (closedBall c R \ K) x y := by
  have hR_pos : 0 < R := by linarith [norm_nonneg (x - c), mem_ball_iff_norm.mp hx]
  by_cases hKne : K.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hKne
    have hxy : x ≠ y₀ := fun h => hxK (h ▸ hy₀)
    let v : Euc 2 := x - y₀
    have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let f : ℝ → ℝ := fun t => ‖(y₀ + t • v) - c‖
    have hf_cont : Continuous f :=
      ((continuous_const.add (continuous_id.smul continuous_const)).sub continuous_const).norm
    have hf1 : f 1 < R := by
      dsimp only [f, v]; rw [one_smul, add_sub_cancel]; exact mem_ball_iff_norm.mp hx
    let T : ℝ := 1 + 2 * R / ‖v‖
    have hT_gt : 1 < T := by dsimp only [T]; linarith [div_pos (by linarith : 0 < 2 * R) hv]
    have hfT : R < f T := by
      have hdecomp : (y₀ + T • v) - c = (2 * R / ‖v‖) • v + (x - c) := by
        dsimp only [T, v]; module
      dsimp only [f]; rw [hdecomp]
      have h1 : ‖(2 * R / ‖v‖) • v‖ = 2 * R := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hv.le), div_mul_cancel₀ _ hv.ne']
      have h2 := norm_sub_le ((2 * R / ‖v‖) • v + (x - c)) (x - c)
      rw [add_sub_cancel_right, h1] at h2
      linarith [mem_ball_iff_norm.mp hx]
    let S : Set ℝ := {t : ℝ | 1 ≤ t ∧ R ≤ f t}
    have hS_ne : S.Nonempty := ⟨T, hT_gt.le, hfT.le⟩
    have hS_bdd : BddBelow S := ⟨1, fun _ ht => ht.1⟩
    have hS_cl : IsClosed S := (isClosed_le continuous_const continuous_id).inter
      (isClosed_le continuous_const hf_cont)
    let t_star := sInf S
    have ht_mem : t_star ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have ht_gt1 : 1 < t_star := lt_of_le_of_ne ht_mem.1 (fun h => by linarith [h ▸ ht_mem.2])
    have ht_eq : f t_star = R := by
      apply le_antisymm _ ht_mem.2
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, hBall⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f t_star - R) (sub_pos.mpr hgt)
      let t' := max 1 (t_star - δ / 2)
      have ht'_lt : t' < t_star := max_lt ht_gt1 (by linarith)
      have ht'_dist : dist t' t_star < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
        have : t_star - δ / 2 ≤ t' := le_max_right _ _
        linarith
      have hft' : R ≤ f t' := by
        have := hBall ht'_dist; rw [Real.dist_eq] at this; linarith [(abs_lt.mp this).1]
      exact (not_lt_of_ge (csInf_le hS_bdd ⟨le_max_left _ _, hft'⟩)) ht'_lt
    let y : Euc 2 := y₀ + t_star • v
    refine ⟨y, mem_sphere_iff_norm.mpr ht_eq, ?_⟩
    let γ : unitInterval → Euc 2 := fun s => y₀ + (1 + (s : ℝ) * (t_star - 1)) • v
    have hγ_cont : Continuous γ :=
      continuous_const.add
        ((continuous_const.add (continuous_subtype_val.mul continuous_const)).smul continuous_const)
    refine ⟨⟨⟨γ, hγ_cont⟩, ?_, ?_⟩, fun s => ⟨?_, ?_⟩⟩
    · dsimp only [γ, v]; simp
    · dsimp only [γ, y]; simp
    · rw [mem_closedBall_iff_norm]
      let ts : ℝ := 1 + (s : ℝ) * (t_star - 1)
      have hts_ge : 1 ≤ ts := by dsimp only [ts]; nlinarith [s.2.1, ht_gt1]
      have hts_le : ts ≤ t_star := by dsimp only [ts]; nlinarith [s.2.2, ht_gt1]
      by_cases heq : ts = t_star
      · change f ts ≤ R; rw [heq, ht_eq]
      · have hlt : ts < t_star := lt_of_le_of_ne hts_le heq
        by_contra hgt; push Not at hgt
        exact (not_lt_of_ge (csInf_le hS_bdd ⟨hts_ge, hgt.le⟩)) hlt
    · intro hmem
      let ts : ℝ := 1 + (s : ℝ) * (t_star - 1)
      have hts_ge : 1 ≤ ts := by dsimp only [ts]; nlinarith [s.2.1, ht_gt1]
      have hts_pos : 0 < ts := by linarith
      have ha : 0 ≤ 1 - ts⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hts_ge)
      have hb : 0 ≤ ts⁻¹ := inv_nonneg.mpr hts_pos.le
      have hab : (1 - ts⁻¹) + ts⁻¹ = 1 := sub_add_cancel _ _
      have hx_eq : (1 - ts⁻¹) • y₀ + ts⁻¹ • γ s = x := by
        dsimp only [γ, v]
        change (1 - ts⁻¹) • y₀ + ts⁻¹ • (y₀ + ts • (x - y₀)) = x
        rw [smul_add, smul_smul, inv_mul_cancel₀ hts_pos.ne', one_smul, sub_smul, one_smul]
        abel
      exact hxK (hx_eq ▸ hConv hy₀ hmem ha hb hab)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    let e₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
    have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀]
    let y : Euc 2 := c + R • e₀
    have hy : y ∈ sphere c R := by
      rw [mem_sphere_iff_norm]; dsimp only [y]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_pos.le, he₀, mul_one]
    refine ⟨y, hy, JoinedIn.of_segment_subset ?_⟩
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨(convex_closedBall c R) (ball_subset_closedBall hx) (sphere_subset_closedBall hy) ha hb hab,
      Set.notMem_empty _⟩

/-- **General Guarded Local-Exit Path-Connectivity (`swMultiGlue_disk_minus_guarded_exit_pathConnected`)**:
If `K : Fin M → Set (Euc 2)` are arbitrary obstacles inside pairwise-disjoint closed guard balls
`closedBall (c m) (R m) ⊆ ball 0 1` with `K m ⊆ ball (c m) (R m)` and each `m` admits a local exit
from `ball (c m) (R m) \ K m` to `sphere (c m) (R m)` inside `closedBall (c m) (R m) \ K m`, then
`ball (0 : Euc 2) 1 \ ⋃ m, K m` is path-connected! -/
theorem swMultiGlue_disk_minus_guarded_exit_pathConnected {M : ℕ}
    (c : Fin M → Euc 2) (R : Fin M → ℝ) (K : Fin M → Set (Euc 2))
    (hBall_in : ∀ m, closedBall (c m) (R m) ⊆ ball (0 : Euc 2) 1)
    (hDisj : Pairwise fun m₁ m₂ => Disjoint (closedBall (c m₁) (R m₁)) (closedBall (c m₂) (R m₂)))
    (hKsub : ∀ m, K m ⊆ ball (c m) (R m))
    (hLocalExit : ∀ m, ∀ x ∈ ball (c m) (R m), x ∉ K m →
      ∃ y ∈ sphere (c m) (R m), JoinedIn (closedBall (c m) (R m) \ K m) x y)
    {x₀ x₁ : Euc 2}
    (hx₀ : x₀ ∈ ball (0 : Euc 2) 1 \ ⋃ m, K m)
    (hx₁ : x₁ ∈ ball (0 : Euc 2) 1 \ ⋃ m, K m) :
    JoinedIn (ball (0 : Euc 2) 1 \ ⋃ m, K m) x₀ x₁ := by
  classical
  have hExit : ∀ x ∈ ball (0 : Euc 2) 1 \ ⋃ m, K m,
      ∃ y ∈ ball (0 : Euc 2) 1 \ ⋃ m, ball (c m) (R m),
        JoinedIn (ball (0 : Euc 2) 1 \ ⋃ m, K m) x y := by
    intro x hx
    by_cases hin : ∃ m, x ∈ ball (c m) (R m)
    · obtain ⟨m, hm⟩ := hin
      have hxKm : x ∉ K m := fun h => hx.2 (mem_iUnion.mpr ⟨m, h⟩)
      obtain ⟨y, hyS, hJoin⟩ := hLocalExit m x hm hxKm
      have hSub : closedBall (c m) (R m) \ K m ⊆ ball (0 : Euc 2) 1 \ ⋃ m', K m' := by
        intro w hw
        refine ⟨hBall_in m hw.1, fun hm' => ?_⟩
        obtain ⟨m', hm'⟩ := mem_iUnion.mp hm'
        by_cases heq : m' = m
        · subst heq; exact hw.2 hm'
        · exact Set.disjoint_left.mp (hDisj heq) (ball_subset_closedBall (hKsub m' hm')) hw.1
      refine ⟨y, ⟨hBall_in m (sphere_subset_closedBall hyS), fun hm' => ?_⟩, hJoin.mono hSub⟩
      obtain ⟨m', hm'⟩ := mem_iUnion.mp hm'
      by_cases heq : m' = m
      · subst heq; linarith [mem_sphere_iff_norm.mp hyS, mem_ball_iff_norm.mp hm']
      · exact Set.disjoint_left.mp (hDisj heq) (ball_subset_closedBall hm') (sphere_subset_closedBall hyS)
    · push Not at hin
      exact ⟨x, ⟨hx.1, fun h => by obtain ⟨m, hm⟩ := mem_iUnion.mp h; exact hin m hm⟩, JoinedIn.refl hx⟩
  obtain ⟨y₀, hy₀, hJ₀⟩ := hExit x₀ hx₀
  obtain ⟨y₁, hy₁, hJ₁⟩ := hExit x₁ hx₁
  suffices hOuter : ∀ (k : ℕ) (hk : k ≤ M),
      JoinedIn (ball (0 : Euc 2) 1 \ ⋃ m : {m : Fin M // m.val < k}, ball (c m.1) (R m.1)) y₀ y₁ by
    have hSub : ball (0 : Euc 2) 1 \ ⋃ m : {m : Fin M // m.val < M}, ball (c m.1) (R m.1) ⊆
        ball (0 : Euc 2) 1 \ ⋃ m : Fin M, K m := fun w hw =>
      ⟨hw.1, fun h => hw.2 (by obtain ⟨m, hm⟩ := mem_iUnion.mp h; exact mem_iUnion.mpr ⟨⟨m, m.isLt⟩, hKsub m hm⟩)⟩
    exact (hJ₀.trans ((hOuter M le_rfl).mono hSub)).trans hJ₁.symm
  intro k
  induction k with
  | zero =>
    intro _
    refine JoinedIn.of_segment_subset ?_
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨(convex_ball (0 : Euc 2) 1) hy₀.1 hy₁.1 ha hb hab,
      fun hm => by obtain ⟨⟨_, hlt⟩, _⟩ := mem_iUnion.mp hm; exact Nat.not_lt_zero _ hlt⟩
  | succ k ih =>
    intro hk
    obtain ⟨γ, hγ⟩ := ih (Nat.le_of_succ_le hk)
    let m₀ : Fin M := ⟨k, hk⟩
    by_cases hhit : ∃ s : unitInterval, γ s ∈ ball (c m₀) (R m₀)
    · let S : Set ℝ := {t : ℝ | ∃ ht : t ∈ unitInterval, γ ⟨t, ht⟩ ∈ closedBall (c m₀) (R m₀)}
      have hS_ne : S.Nonempty := by obtain ⟨s, hs⟩ := hhit; exact ⟨s.1, s.2, ball_subset_closedBall hs⟩
      have hS_bddB : BddBelow S := ⟨0, fun _ ht => ht.1.1⟩
      have hS_bddA : BddAbove S := ⟨1, fun _ ht => ht.1.2⟩
      have hS_cl : IsClosed S := by
        have hEq : S = Subtype.val '' {s : unitInterval | γ s ∈ closedBall (c m₀) (R m₀)} := by
          ext t; constructor
          · rintro ⟨ht, hm⟩; exact ⟨⟨t, ht⟩, hm, rfl⟩
          · rintro ⟨s, hs, rfl⟩; exact ⟨s.2, hs⟩
        rw [hEq]
        exact ((isClosed_closedBall.preimage γ.continuous).isCompact.image continuous_subtype_val).isClosed
      let t₀ := sInf S
      let t₁ := sSup S
      obtain ⟨ht₀_I, hγt₀_cl⟩ := hS_cl.csInf_mem hS_ne hS_bddB
      obtain ⟨ht₁_I, hγt₁_cl⟩ := hS_cl.csSup_mem hS_ne hS_bddA
      have hR₀_pos : 0 < R m₀ := by
        obtain ⟨s, hs⟩ := hhit; linarith [norm_nonneg (γ s - c m₀), mem_ball_iff_norm.mp hs]
      have hγt₀_sph : γ ⟨t₀, ht₀_I⟩ ∈ sphere (c m₀) (R m₀) := by
        rw [mem_sphere_iff_norm]
        apply le_antisymm (mem_closedBall_iff_norm.mp hγt₀_cl)
        by_contra hlt; push Not at hlt
        by_cases hz : t₀ = 0
        · have hy0_in : y₀ ∈ ball (c m₀) (R m₀) := by
            have h0 : (⟨t₀, ht₀_I⟩ : unitInterval) = 0 := Subtype.ext hz
            rw [h0, γ.source] at hlt; exact mem_ball_iff_norm.mpr hlt
          exact hy₀.2 (mem_iUnion.mpr ⟨m₀, hy0_in⟩)
        · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_I.1 (Ne.symm hz)
          obtain ⟨δ, hδ, hBall⟩ := Metric.continuousAt_iff.mp
            ((γ.continuous.sub (continuous_const (y := c m₀))).norm.continuousAt (x := ⟨t₀, ht₀_I⟩))
            (R m₀ - ‖γ ⟨t₀, ht₀_I⟩ - c m₀‖) (sub_pos.mpr hlt)
          let t' := max 0 (t₀ - δ / 2)
          have ht'_I : t' ∈ unitInterval := ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht₀_I.2])⟩
          have ht'_lt : t' < t₀ := max_lt ht₀_pos (by linarith)
          have hdist : dist (⟨t', ht'_I⟩ : unitInterval) ⟨t₀, ht₀_I⟩ < δ := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
            have : t₀ - δ / 2 ≤ t' := le_max_right _ _; linarith
          have hcl' : γ ⟨t', ht'_I⟩ ∈ closedBall (c m₀) (R m₀) := by
            rw [mem_closedBall_iff_norm]
            have := hBall hdist; rw [Real.dist_eq] at this; simp only [Pi.sub_apply] at this
            linarith [(abs_lt.mp this).2]
          exact (not_lt_of_ge (csInf_le hS_bddB ⟨ht'_I, hcl'⟩)) ht'_lt
      have hγt₁_sph : γ ⟨t₁, ht₁_I⟩ ∈ sphere (c m₀) (R m₀) := by
        rw [mem_sphere_iff_norm]
        apply le_antisymm (mem_closedBall_iff_norm.mp hγt₁_cl)
        by_contra hlt; push Not at hlt
        by_cases ho : t₁ = 1
        · have hy1_in : y₁ ∈ ball (c m₀) (R m₀) := by
            have h1 : (⟨t₁, ht₁_I⟩ : unitInterval) = 1 := Subtype.ext ho
            rw [h1, γ.target] at hlt; exact mem_ball_iff_norm.mpr hlt
          exact hy₁.2 (mem_iUnion.mpr ⟨m₀, hy1_in⟩)
        · have ht₁_lt1 : t₁ < 1 := lt_of_le_of_ne ht₁_I.2 ho
          obtain ⟨δ, hδ, hBall⟩ := Metric.continuousAt_iff.mp
            ((γ.continuous.sub (continuous_const (y := c m₀))).norm.continuousAt (x := ⟨t₁, ht₁_I⟩))
            (R m₀ - ‖γ ⟨t₁, ht₁_I⟩ - c m₀‖) (sub_pos.mpr hlt)
          let t' := min 1 (t₁ + δ / 2)
          have ht'_I : t' ∈ unitInterval := ⟨le_min zero_le_one (by linarith [ht₁_I.1]), min_le_left _ _⟩
          have ht'_gt : t₁ < t' := lt_min ht₁_lt1 (by linarith)
          have hdist : dist (⟨t', ht'_I⟩ : unitInterval) ⟨t₁, ht₁_I⟩ < δ := by
            rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
            have : t' ≤ t₁ + δ / 2 := min_le_right _ _; linarith
          have hcl' : γ ⟨t', ht'_I⟩ ∈ closedBall (c m₀) (R m₀) := by
            rw [mem_closedBall_iff_norm]
            have := hBall hdist; rw [Real.dist_eq] at this; simp only [Pi.sub_apply] at this
            linarith [(abs_lt.mp this).2]
          exact (not_lt_of_ge (le_csSup hS_bddA ⟨ht'_I, hcl'⟩)) ht'_gt
      have hAvoid_set : ∀ w : Euc 2,
          (w ∈ ball (0 : Euc 2) 1 \ ⋃ m : {m : Fin M // m.val < k}, ball (c m.1) (R m.1) ∧
           w ∉ ball (c m₀) (R m₀)) →
          w ∈ ball (0 : Euc 2) 1 \ ⋃ m : {m : Fin M // m.val < k + 1}, ball (c m.1) (R m.1) := by
        intro w ⟨hw, hwm₀⟩
        refine ⟨hw.1, fun hm => ?_⟩
        obtain ⟨⟨m, hm_lt⟩, hwm⟩ := mem_iUnion.mp hm
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm_lt with hlt | heq
        · exact hw.2 (mem_iUnion.mpr ⟨⟨m, hlt⟩, hwm⟩)
        · have : m = m₀ := Fin.ext heq; subst this; exact hwm₀ hwm
      have hSeg1 : JoinedIn (ball (0 : Euc 2) 1 \ ⋃ m : {m : Fin M // m.val < k + 1}, ball (c m.1) (R m.1))
          y₀ (γ ⟨t₀, ht₀_I⟩) := by
        let τ : unitInterval → unitInterval := fun s =>
          ⟨(s : ℝ) * t₀, mul_nonneg s.2.1 ht₀_I.1, by nlinarith [s.2.1, s.2.2, ht₀_I.1, ht₀_I.2]⟩
        refine ⟨⟨⟨γ ∘ τ, γ.continuous.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)⟩,
          by change γ ⟨0 * t₀, _⟩ = y₀; simp [γ.source],
          by change γ ⟨1 * t₀, _⟩ = γ ⟨t₀, ht₀_I⟩; simp⟩, fun s => hAvoid_set _ ⟨hγ (τ s), ?_⟩⟩
        change γ (τ s) ∉ ball (c m₀) (R m₀)
        by_cases hs1 : (s : ℝ) = 1
        · have : τ s = ⟨t₀, ht₀_I⟩ := Subtype.ext (by dsimp only [τ]; rw [hs1, one_mul])
          rw [this]; intro hb; linarith [mem_sphere_iff_norm.mp hγt₀_sph, mem_ball_iff_norm.mp hb]
        · by_cases ht0 : t₀ = 0
          · have : τ s = ⟨t₀, ht₀_I⟩ := Subtype.ext (by dsimp only [τ]; rw [ht0, mul_zero])
            rw [this]; intro hb; linarith [mem_sphere_iff_norm.mp hγt₀_sph, mem_ball_iff_norm.mp hb]
          · have hlt : (τ s : ℝ) < t₀ := by
              dsimp only [τ]
              nlinarith [lt_of_le_of_ne s.2.2 hs1, lt_of_le_of_ne ht₀_I.1 (Ne.symm ht0)]
            exact fun hb => (not_lt_of_ge (csInf_le hS_bddB ⟨(τ s).2, ball_subset_closedBall hb⟩)) hlt
      have hArc : JoinedIn (ball (0 : Euc 2) 1 \ ⋃ m : {m : Fin M // m.val < k + 1}, ball (c m.1) (R m.1))
          (γ ⟨t₀, ht₀_I⟩) (γ ⟨t₁, ht₁_I⟩) :=
        (swMultiGlue_sphere_arc_joinedIn (c m₀) hR₀_pos hγt₀_sph hγt₁_sph).mono fun w hw => by
          refine ⟨hBall_in m₀ (sphere_subset_closedBall hw), fun hm => ?_⟩
          obtain ⟨⟨m, _⟩, hwm⟩ := mem_iUnion.mp hm
          by_cases heq : m = m₀
          · subst heq; linarith [mem_sphere_iff_norm.mp hw, mem_ball_iff_norm.mp hwm]
          · exact Set.disjoint_left.mp (hDisj heq) (ball_subset_closedBall hwm) (sphere_subset_closedBall hw)
      have hSeg2 : JoinedIn (ball (0 : Euc 2) 1 \ ⋃ m : {m : Fin M // m.val < k + 1}, ball (c m.1) (R m.1))
          (γ ⟨t₁, ht₁_I⟩) y₁ := by
        let τ : unitInterval → unitInterval := fun s =>
          ⟨t₁ + (s : ℝ) * (1 - t₁), by nlinarith [ht₁_I.1, ht₁_I.2, s.2.1],
            by nlinarith [ht₁_I.1, ht₁_I.2, s.2.2]⟩
        refine ⟨⟨⟨γ ∘ τ, γ.continuous.comp ((continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _)⟩,
          by change γ ⟨t₁ + 0 * (1 - t₁), _⟩ = γ ⟨t₁, ht₁_I⟩; simp,
          by change γ ⟨t₁ + 1 * (1 - t₁), _⟩ = y₁; simp [γ.target]⟩, fun s => hAvoid_set _ ⟨hγ (τ s), ?_⟩⟩
        change γ (τ s) ∉ ball (c m₀) (R m₀)
        by_cases hs0 : (s : ℝ) = 0
        · have : τ s = ⟨t₁, ht₁_I⟩ := Subtype.ext (by dsimp only [τ]; rw [hs0, zero_mul, add_zero])
          rw [this]; intro hb; linarith [mem_sphere_iff_norm.mp hγt₁_sph, mem_ball_iff_norm.mp hb]
        · by_cases ht1 : t₁ = 1
          · have : τ s = ⟨t₁, ht₁_I⟩ := Subtype.ext (by dsimp only [τ]; rw [ht1]; ring)
            rw [this]; intro hb; linarith [mem_sphere_iff_norm.mp hγt₁_sph, mem_ball_iff_norm.mp hb]
          · have hgt : t₁ < (τ s : ℝ) := by
              dsimp only [τ]
              nlinarith [lt_of_le_of_ne s.2.1 (Ne.symm hs0), lt_of_le_of_ne ht₁_I.2 ht1]
            exact fun hb => (not_lt_of_ge (le_csSup hS_bddA ⟨(τ s).2, ball_subset_closedBall hb⟩)) hgt
      exact (hSeg1.trans hArc).trans hSeg2
    · push Not at hhit
      refine ⟨γ, fun s => ⟨(hγ s).1, fun hm => ?_⟩⟩
      obtain ⟨⟨m, hm_lt⟩, hwm⟩ := mem_iUnion.mp hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm_lt with hlt | heq
      · exact (hγ s).2 (mem_iUnion.mpr ⟨⟨m, hlt⟩, hwm⟩)
      · have : m = m₀ := Fin.ext heq; subst this; exact hhit s hwm

/-- 1-line specialization of `swMultiGlue_disk_minus_guarded_exit_pathConnected` to convex obstacles. -/
theorem swMultiGlue_disk_minus_guarded_convex_pathConnected {M : ℕ}
    (c : Fin M → Euc 2) (r R : Fin M → ℝ) (K : Fin M → Set (Euc 2))
    (hrR : ∀ m, r m < R m)
    (hBall_in : ∀ m, closedBall (c m) (R m) ⊆ ball (0 : Euc 2) 1)
    (hDisj : Pairwise fun m₁ m₂ => Disjoint (closedBall (c m₁) (R m₁)) (closedBall (c m₂) (R m₂)))
    (hConv : ∀ m, Convex ℝ (K m))
    (hKsub : ∀ m, K m ⊆ closedBall (c m) (r m))
    {x₀ x₁ : Euc 2}
    (hx₀ : x₀ ∈ ball (0 : Euc 2) 1 \ ⋃ m, K m)
    (hx₁ : x₁ ∈ ball (0 : Euc 2) 1 \ ⋃ m, K m) :
    JoinedIn (ball (0 : Euc 2) 1 \ ⋃ m, K m) x₀ x₁ :=
  swMultiGlue_disk_minus_guarded_exit_pathConnected c R K hBall_in hDisj
    (fun m => (hKsub m).trans (closedBall_subset_ball (hrR m)))
    (fun m _ hx hxK => swMultiGlue_convex_ray_exit (c m) (hConv m) hx hxK)
    hx₀ hx₁

/-- **Exact `V3B` `hPath_clear` Theorem for Multi-Crossing Framed Discs (`swMultiGlue_fin_crossing_hPath_clear_of_localExit`)**:
Takes the EXACT `V3B` endpoints `W_N.extMap (euc2ProdToEuc4 (w₀, 0)) ∉ K_bB` and
`W_N.extMap (euc2ProdToEuc4 (w₁, 0)) ∉ K_bB` (no extra box-avoidance assumption!), combining `g`
excised puncture closed balls `(p j, δ j)` with `N` isolated crossing balls `closedBall (u i) (r i)`
whose exact `K_bB`-hit sets `H_i := {w ∈ ball (u i) (r i) | W_N.extMap (w, 0) ∈ K_bB}` admit local exits! -/
theorem swMultiGlue_fin_crossing_hPath_clear_of_localExit
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (W_N : CInfFramedDisc b) {K_bB : Set M}
    {g N : ℕ}
    (p : Fin g → Euc 2) (δ R_p : Fin g → ℝ)
    (hδ_lt : ∀ j, δ j < R_p j)
    (hP_in : ∀ j, closedBall (p j) (R_p j) ⊆ ball (0 : Euc 2) 1)
    (hP_disj : Pairwise fun j₁ j₂ => Disjoint (closedBall (p j₁) (R_p j₁)) (closedBall (p j₂) (R_p j₂)))
    (u : Fin N → Euc 2) (r : Fin N → ℝ)
    (hU_in : ∀ i, closedBall (u i) (r i) ⊆ ball (0 : Euc 2) 1)
    (hU_disj : Pairwise fun i₁ i₂ => Disjoint (closedBall (u i₁) (r i₁)) (closedBall (u i₂) (r i₂)))
    (hPU_disj : ∀ j i, Disjoint (closedBall (p j) (R_p j)) (closedBall (u i) (r i)))
    (hConf : ∀ w : Euc 2, ‖w‖ < 1 → W_N.extMap (euc2ProdToEuc4 (w, 0)) ∈ K_bB → ∃ i, w ∈ ball (u i) (r i))
    (hLocalExit : ∀ i, ∀ w ∈ ball (u i) (r i), W_N.extMap (euc2ProdToEuc4 (w, 0)) ∉ K_bB →
      ∃ y ∈ sphere (u i) (r i),
        JoinedIn (closedBall (u i) (r i) \ {z ∈ ball (u i) (r i) | W_N.extMap (euc2ProdToEuc4 (z, 0)) ∈ K_bB}) w y)
    {w₀ w₁ : Euc 2}
    (hw₀_1 : ‖w₀‖ < 1) (hw₁_1 : ‖w₁‖ < 1)
    (hw₀_p : ∀ j, δ j < ‖w₀ - p j‖) (hw₁_p : ∀ j, δ j < ‖w₁ - p j‖)
    (hw₀_bB : W_N.extMap (euc2ProdToEuc4 (w₀, 0)) ∉ K_bB)
    (hw₁_bB : W_N.extMap (euc2ProdToEuc4 (w₁, 0)) ∉ K_bB) :
    ∃ α : C(unitInterval, Euc 2), α 0 = w₀ ∧ α 1 = w₁ ∧
      ∀ s : unitInterval, ‖α s‖ < 1 ∧ (∀ j, δ j < ‖α s - p j‖) ∧
        W_N.extMap (euc2ProdToEuc4 (α s, 0)) ∉ K_bB := by
  let e : Fin (g + N) ≃ Fin g ⊕ Fin N := finSumFinEquiv.symm
  let c : Fin (g + N) → Euc 2 := fun m => Sum.elim p u (e m)
  let R_hi : Fin (g + N) → ℝ := fun m => Sum.elim R_p r (e m)
  let K_obs : Fin (g + N) → Set (Euc 2) := fun m =>
    Sum.elim (fun j => closedBall (p j) (δ j))
      (fun i => {z ∈ ball (u i) (r i) | W_N.extMap (euc2ProdToEuc4 (z, 0)) ∈ K_bB}) (e m)
  have hin : ∀ m, closedBall (c m) (R_hi m) ⊆ ball (0 : Euc 2) 1 := fun m => by
    dsimp only [c, R_hi]; cases e m with | inl j => exact hP_in j | inr i => exact hU_in i
  have hdisj : Pairwise fun m₁ m₂ => Disjoint (closedBall (c m₁) (R_hi m₁)) (closedBall (c m₂) (R_hi m₂)) := by
    intro m₁ m₂ hne
    have hne' : e m₁ ≠ e m₂ := e.injective.ne hne
    dsimp only [c, R_hi]
    cases h1 : e m₁ with
    | inl j₁ =>
      cases h2 : e m₂ with
      | inl j₂ => exact hP_disj (fun h => hne' (by rw [h1, h2, h]))
      | inr i₂ => exact hPU_disj j₁ i₂
    | inr i₁ =>
      cases h2 : e m₂ with
      | inl j₂ => exact (hPU_disj j₂ i₁).symm
      | inr i₂ => exact hU_disj (fun h => hne' (by rw [h1, h2, h]))
  have hksub : ∀ m, K_obs m ⊆ ball (c m) (R_hi m) := fun m => by
    dsimp only [K_obs, c, R_hi]
    cases e m with
    | inl j => exact closedBall_subset_ball (hδ_lt j)
    | inr i => exact fun _ hz => hz.1
  have hexit : ∀ m, ∀ x ∈ ball (c m) (R_hi m), x ∉ K_obs m →
      ∃ y ∈ sphere (c m) (R_hi m), JoinedIn (closedBall (c m) (R_hi m) \ K_obs m) x y := fun m x hx hxK => by
    dsimp only [c, R_hi, K_obs] at hx hxK ⊢
    cases h : e m with
    | inl j =>
      simp only [h, Sum.elim_inl] at hx hxK ⊢
      exact swMultiGlue_convex_ray_exit (p j) (convex_closedBall _ _) hx hxK
    | inr i =>
      simp only [h, Sum.elim_inr] at hx hxK ⊢
      exact hLocalExit i x hx (fun hhit => hxK ⟨hx, hhit⟩)
  have hmem : ∀ w : Euc 2, ‖w‖ < 1 → (∀ j, δ j < ‖w - p j‖) →
      W_N.extMap (euc2ProdToEuc4 (w, 0)) ∉ K_bB → w ∈ ball (0 : Euc 2) 1 \ ⋃ m, K_obs m :=
    fun w hw1 hwp hwbB => by
      refine ⟨mem_ball_zero_iff.mpr hw1, fun hm => ?_⟩
      obtain ⟨m, hm⟩ := mem_iUnion.mp hm
      dsimp only [K_obs] at hm
      cases h : e m with
      | inl j => rw [h] at hm; exact (not_le_of_gt (hwp j)) (mem_closedBall_iff_norm.mp hm)
      | inr i => rw [h] at hm; exact hwbB hm.2
  obtain ⟨γ, hγ⟩ := swMultiGlue_disk_minus_guarded_exit_pathConnected c R_hi K_obs
    hin hdisj hksub hexit (hmem w₀ hw₀_1 hw₀_p hw₀_bB) (hmem w₁ hw₁_1 hw₁_p hw₁_bB)
  refine ⟨⟨γ, γ.continuous⟩, γ.source, γ.target, fun s => ?_⟩
  have hs1 : ‖γ s‖ < 1 := mem_ball_zero_iff.mp (hγ s).1
  refine ⟨hs1, fun j => ?_, fun hhit => ?_⟩
  · by_contra hle; push Not at hle
    exact (hγ s).2 (mem_iUnion.mpr ⟨e.symm (Sum.inl j), by
      dsimp only [K_obs]; rw [Equiv.apply_symm_apply]; exact mem_closedBall_iff_norm.mpr hle⟩)
  · obtain ⟨i, hi⟩ := hConf (γ s) hs1 hhit
    exact (hγ s).2 (mem_iUnion.mpr ⟨e.symm (Sum.inr i), by
      dsimp only [K_obs]; rw [Equiv.apply_symm_apply]; exact ⟨hi, hhit⟩⟩)

end GuardedExitPathClear

#print axioms swMultiGlue_sphere_arc_joinedIn
#print axioms swMultiGlue_convex_ray_exit
#print axioms swMultiGlue_disk_minus_guarded_exit_pathConnected
#print axioms swMultiGlue_disk_minus_guarded_convex_pathConnected
#print axioms swMultiGlue_fin_crossing_hPath_clear_of_localExit

end Poincare4DModern.Core
