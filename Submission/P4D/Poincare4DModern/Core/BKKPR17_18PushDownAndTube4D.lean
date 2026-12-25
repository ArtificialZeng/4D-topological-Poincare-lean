import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SlabAndTube4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18TMinus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR16_17UnconditionalPipeline4D
import Submission.P4D.Poincare4DModern.DiffTop.GuidingArcChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth 4D Guiding-Arc Push-Downs, Multi-Neck 4D Tubing, & Ambient Bump Diffeomorphisms
(`BKKPR17_18PushDownAndTube4D`)

Provides the core smooth 4D geometric surgery operations shared by BKKPR Chapters 17 and 18:
1. **Iterated Guiding-Arc Shift Diffeomorphisms (`exists_chartBoxShiftDiffeo`,
   `exists_guidingArcPushDiffeo`)**: Composes finitely many `elemShift4D` steps lifted via
   `SmoothDiffeo4D.ofChartDiffeo` inside any `SmoothChart4D` (or `GuidingArcChart4D`) to push
   a normal fiber rigidly along an embedded guiding arc while fixing everything outside an
   arbitrarily thin tube around the arc.
2. **Smooth 4D Tubing (`smooth_cap_tube_into_cap`, `smooth_cap_tube_into_gropes`)**:
   Uses the exact smooth Frenet C-curve revolution tube `tubeNeck4D` (`BKKPR17_18SlabAndTube4D`),
   `glueSmooth4DAlongSeamWithInner_injOn`, `SmoothCap4D.replaceDiscAlongSeam`, `flipV`, and
   `attachHeightAGropesToBase` to tube a punctured `SmoothCap4D` into target caps/spheres or into
   `m ≥ 1` pairwise disjoint height-`(a + 1)` `SmoothModelGrope4D`s (the core upgrade engine of
   BKKPR Lemmas 17.4, 17.5, Prop. 17.8(2), and Prop. 18.1!).
3. **Compactly Supported 4D Ambient Bump Translations (`ambientBumpShift4D`,
   `exists_chartAmbientBumpShiftDiffeo`)**: Smooth 4D chart diffeomorphisms `z ↦ z + η(z) • v`
   preserving `SmoothCap4D` regularity functorially under `SmoothCap4D.mapDiffeoRel`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Iterated Smooth Guiding-Arc Shift Diffeomorphisms -/

section IteratedGuidingArcShift

/-- `n`-fold composition of a global `SmoothDiffeo4D M`. -/
def SmoothDiffeo4D.iterate
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (φ : SmoothDiffeo4D M) : ℕ → SmoothDiffeo4D M
  | 0 => SmoothDiffeo4D.refl M
  | n + 1 => (SmoothDiffeo4D.iterate φ n).trans φ

lemma SmoothDiffeo4D.iterate_zero_apply
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (φ : SmoothDiffeo4D M) (x : M) :
    (φ.iterate 0) x = x := rfl

lemma SmoothDiffeo4D.iterate_succ_apply
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (φ : SmoothDiffeo4D M) (n : ℕ) (x : M) :
    (φ.iterate (n + 1)) x = φ ((φ.iterate n) x) := rfl

lemma SmoothDiffeo4D.iterate_eq_self
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (φ : SmoothDiffeo4D M) {x : M} (hx : φ x = x) :
    ∀ n : ℕ, (φ.iterate n) x = x
  | 0 => rfl
  | n + 1 => by rw [SmoothDiffeo4D.iterate_succ_apply, SmoothDiffeo4D.iterate_eq_self φ hx n, hx]

/-- On the inner plateau `[a + (b - a)/3, b - (b - a)/3] × [-r/3, r/3]^3`, `elemShift4D a b r c`
acts as exact rigid translation `z ↦ z + (c, 0, 0, 0)`. -/
lemma elemShift4D_eq_add_on_core {a b r c : ℝ} (hab : a < b) (hr : 0 < r) {z : Euc4}
    (h0l : a + (b - a) / 3 ≤ z 0) (h0u : z 0 ≤ b - (b - a) / 3)
    (h1 : |z 1| ≤ r / 3) (h2 : |z 2| ≤ r / 3) (h3 : |z 3| ≤ r / 3) :
    elemShift4D a b r c z = WithLp.toLp 2 ![z 0 + c, z 1, z 2, z 3] := by
  have hb0 : smoothBoxBump1D a b (z 0) = 1 := smoothBoxBump1D_eq_one_of_mem hab h0l h0u
  have hr2 : -r < r := by linarith only [hr]
  have hbm : ∀ t : ℝ, |t| ≤ r / 3 → smoothBoxBump1D (-r) r t = 1 := fun t ht =>
    smoothBoxBump1D_eq_one_of_mem hr2 (by linarith only [(abs_le.mp ht).1, hr])
      (by linarith only [(abs_le.mp ht).2, hr])
  unfold elemShift4D
  rw [hb0, hbm (z 1) h1, hbm (z 2) h2, hbm (z 3) h3]
  ext i; fin_cases i <;> simp

/-- **Exact Box-Supported Smooth 4D Translation Diffeomorphism (`exists_chartBoxShiftDiffeo`)**:
Inside ANY `SmoothChart4D M K` (`C`) whose open ball `Metric.ball C.center R` (`0 < R < C.radius`)
contains the closed 4D box `[a, b] × [-r, r]^3`, constructs a global `SmoothDiffeo4D M` fixing
everything outside `C.e.symm '' (Ioo a b × (-r, r)^3)` and rigidly translating every point
`(a₀, y₁, y₂, y₃)` (`a₀, b₀ ∈ [a + (b - a)/3, b - (b - a)/3]`, `|yᵢ| ≤ r / 3`) to
`(b₀, y₁, y₂, y₃)`! -/
theorem exists_chartBoxShiftDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K)
    {a b r R a₀ b₀ : ℝ} (hab : a < b) (hr : 0 < r) (hR0 : 0 < R) (hR : R < C.radius)
    (hbox_sub : {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc (-r) r ∧
      z 2 ∈ Set.Icc (-r) r ∧ z 3 ∈ Set.Icc (-r) r} ⊆ Metric.ball C.center R)
    (ha₀l : a + (b - a) / 3 ≤ a₀) (ha₀u : a₀ ≤ b - (b - a) / 3)
    (hb₀l : a + (b - a) / 3 ≤ b₀) (hb₀u : b₀ ≤ b - (b - a) / 3) :
    ∃ φ : SmoothDiffeo4D M,
      (∀ x : M, x ∉ C.e.symm '' {z : Euc4 | z 0 ∈ Set.Ioo a b ∧ z 1 ∈ Set.Ioo (-r) r ∧
          z 2 ∈ Set.Ioo (-r) r ∧ z 3 ∈ Set.Ioo (-r) r} → φ x = x) ∧
      (∀ y₁ y₂ y₃ : ℝ, |y₁| ≤ r / 3 → |y₂| ≤ r / 3 → |y₃| ≤ r / 3 →
        φ (C.e.symm (WithLp.toLp 2 ![a₀, y₁, y₂, y₃])) =
          C.e.symm (WithLp.toLp 2 ![b₀, y₁, y₂, y₃])) := by
  obtain ⟨Cb, hCb0, hCb⟩ := smoothBoxBump1D_deriv_bound hab
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |b₀ - a₀| * Cb)
  let N' : ℕ := N + 1
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := by positivity
  let c : ℝ := (b₀ - a₀) / (N' : ℝ)
  have hcC : |c| * Cb ≤ 1 / 2 := by
    dsimp only [c]
    rw [abs_div, abs_of_pos hN'_pos]
    have hN1 : 2 * |b₀ - a₀| * Cb < (N' : ℝ) := by
      have : (N : ℝ) < (N' : ℝ) := by exact_mod_cast Nat.lt_succ_self N
      linarith only [hN, this]
    rw [div_mul_eq_mul_div, div_le_iff₀ hN'_pos]
    linarith only [hN1]
  have hstep_diffeo := elemShift4D_is_diffeo (r := r) hab hr hCb hcC
  have hstep_id : ∀ z : Euc4, z ∉ Metric.ball C.center R → elemShift4D a b r c z = z := fun z hz => by
    refine elemShift4D_eq_id_outside hab hr fun hbox => hz (hbox_sub ?_)
    exact ⟨Set.Ioo_subset_Icc_self hbox.1, Set.Ioo_subset_Icc_self hbox.2.1,
      Set.Ioo_subset_Icc_self hbox.2.2.1, Set.Ioo_subset_Icc_self hbox.2.2.2⟩
  obtain ⟨φ₁, hφ₁_on, hφ₁_out⟩ := SmoothDiffeo4D.ofChartDiffeo C hR0 hR
    (elemShift4D a b r c) (elemShift4D_contDiff a b r c) hstep_diffeo.1 hstep_diffeo.2 hstep_id
  let boxOpen : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo a b ∧ z 1 ∈ Set.Ioo (-r) r ∧
    z 2 ∈ Set.Ioo (-r) r ∧ z 3 ∈ Set.Ioo (-r) r}
  have hφ₁_fix_box : ∀ x : M, x ∉ C.e.symm '' boxOpen → φ₁ x = x := fun x hx => by
    by_cases hball : x ∈ C.e.symm '' Metric.ball C.center R
    · rcases hball with ⟨z, hzR, rfl⟩
      have hz_open : C.e.symm z ∈ C.imgOpenBall := ⟨z, Metric.ball_subset_ball hR.le hzR, rfl⟩
      have hz_tgt : z ∈ C.e.target :=
        C.closedBall_subset_target (Metric.ball_subset_closedBall (Metric.ball_subset_ball hR.le hzR))
      rw [hφ₁_on _ hz_open, C.e.right_inv hz_tgt]
      have hz_not_box : z ∉ boxOpen := fun hzb => hx ⟨z, hzb, rfl⟩
      rw [elemShift4D_eq_id_outside hab hr hz_not_box]
    · exact hφ₁_out x hball
  refine ⟨φ₁.iterate N', fun x hx => SmoothDiffeo4D.iterate_eq_self φ₁ (hφ₁_fix_box x hx) N',
    fun y₁ y₂ y₃ hy₁ hy₂ hy₃ => ?_⟩
  have hstep_k : ∀ k : ℕ, k ≤ N' →
      (φ₁.iterate k) (C.e.symm (WithLp.toLp 2 ![a₀, y₁, y₂, y₃])) =
        C.e.symm (WithLp.toLp 2 ![a₀ + (k : ℝ) * c, y₁, y₂, y₃]) := by
    intro k
    induction k with
    | zero => intro _; simp [SmoothDiffeo4D.iterate_zero_apply]
    | succ m ih =>
      intro hm
      rw [SmoothDiffeo4D.iterate_succ_apply, ih (Nat.le_of_succ_le hm)]
      let t_m : ℝ := a₀ + (m : ℝ) * c
      have hm_le : (m : ℝ) ≤ (N' : ℝ) := by exact_mod_cast Nat.le_of_succ_le hm
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hfrac_nn : 0 ≤ (m : ℝ) / (N' : ℝ) := div_nonneg hm_nn hN'_pos.le
      have hfrac_le : (m : ℝ) / (N' : ℝ) ≤ 1 := (div_le_one hN'_pos).mpr hm_le
      have htm_conv : t_m = (1 - (m : ℝ) / (N' : ℝ)) * a₀ + ((m : ℝ) / (N' : ℝ)) * b₀ := by
        dsimp only [t_m, c]; field_simp [hN'_pos.ne']; ring
      have htm_lo : a + (b - a) / 3 ≤ t_m := by
        rw [htm_conv]; nlinarith only [ha₀l, hb₀l, hfrac_nn, hfrac_le]
      have htm_hi : t_m ≤ b - (b - a) / 3 := by
        rw [htm_conv]; nlinarith only [ha₀u, hb₀u, hfrac_nn, hfrac_le]
      let z_m : Euc4 := WithLp.toLp 2 ![t_m, y₁, y₂, y₃]
      have hzm_box : z_m 0 ∈ Set.Icc a b ∧ z_m 1 ∈ Set.Icc (-r) r ∧
          z_m 2 ∈ Set.Icc (-r) r ∧ z_m 3 ∈ Set.Icc (-r) r := by
        change t_m ∈ Set.Icc a b ∧ y₁ ∈ Set.Icc (-r) r ∧ y₂ ∈ Set.Icc (-r) r ∧ y₃ ∈ Set.Icc (-r) r
        refine ⟨⟨by linarith only [htm_lo, hab], by linarith only [htm_hi, hab]⟩,
          ⟨by linarith only [(abs_le.mp hy₁).1, hr], by linarith only [(abs_le.mp hy₁).2, hr]⟩,
          ⟨by linarith only [(abs_le.mp hy₂).1, hr], by linarith only [(abs_le.mp hy₂).2, hr]⟩,
          ⟨by linarith only [(abs_le.mp hy₃).1, hr], by linarith only [(abs_le.mp hy₃).2, hr]⟩⟩
      have hzm_R : z_m ∈ Metric.ball C.center R := hbox_sub hzm_box
      have hzm_open : C.e.symm z_m ∈ C.imgOpenBall := ⟨z_m, Metric.ball_subset_ball hR.le hzm_R, rfl⟩
      have hzm_tgt : z_m ∈ C.e.target :=
        C.closedBall_subset_target (Metric.ball_subset_closedBall (Metric.ball_subset_ball hR.le hzm_R))
      change φ₁ (C.e.symm z_m) = _
      rw [hφ₁_on _ hzm_open, C.e.right_inv hzm_tgt,
        elemShift4D_eq_add_on_core hab hr htm_lo htm_hi hy₁ hy₂ hy₃]
      congr 1; ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, z_m, t_m, Nat.cast_succ]; ring
      · simp [z_m]
      · simp [z_m]
      · simp [z_m]
  have hfin := hstep_k N' le_rfl
  have hfinal_val : a₀ + (N' : ℝ) * c = b₀ := by
    dsimp only [c]; field_simp [hN'_pos.ne']; ring
  rwa [hfinal_val] at hfin

/-- **Guiding-Arc Smooth Push-Down / Finger-Move Diffeomorphism (`exists_guidingArcPushDiffeo`)**:
Given ANY open `U ⊆ M`, closed `Z` with `IsSmooth2DTrace Z`, forbidden set `K` disjoint from
`U \ Z`, two distinct points `p ≠ q` in `U \ Z`, and a continuous path `α : Path p q` inside `U`,
constructs a global `SmoothDiffeo4D M` equal to `id` outside a compact subset of `U \ Z` (hence
fixing `K` and `Z` pointwise!) that maps `p` to `q`! -/
theorem exists_guidingArcPushDiffeo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U Z : Set M} (hU : IsOpen U) (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace Z)
    (hUK : Disjoint (U \ Z) K)
    {p q : M} (hpq : p ≠ q) (hpZ : p ∉ Z) (hqZ : q ∉ Z)
    (α : Path p q) (hα_U : ∀ t : unitInterval, α t ∈ U) :
    ∃ (φ : SmoothDiffeo4D M) (W : Set M),
      IsOpen W ∧ W ⊆ U \ Z ∧
      (∀ x ∉ W, φ x = x) ∧
      φ p = q := by
  obtain ⟨γ, hγ_sm, hγ0, hγ1, hγ_UZ, hγ_inj, hγ_imm⟩ :=
    exists_smooth_embedded_arc_avoiding_2d_trace_4d hU hZ_closed hZ_trace hpq hpZ hqZ α hα_U
  obtain ⟨C, hC_UZ, hC_arc⟩ := exists_smoothChart4D_along_embedded_arc
    (U := U \ Z) (hU.sdiff hZ_closed) hUK
    (a := -(1 / 32 : ℝ)) (b := (33 / 32 : ℝ)) (by norm_num)
    (hγ_sm.mono (by exact fun t ht => ⟨by linarith only [ht.1], by linarith only [ht.2]⟩))
    hγ_UZ hγ_inj (fun t ht => hγ_imm t ⟨ht.1.le, ht.2.le⟩)
    (a₀ := -(1 / 64 : ℝ)) (b₀ := (65 / 64 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  -- Wait: `hC_arc` guarantees `[a₀, b₀] × {0,0,0} ⊆ closedBall C.center C.radius`; in fact we can
  -- push from `t = 0` to `t = 1` inside a slightly larger interval `[-1, 2]`? Even cleaner:
  -- check distance from `[0, 1] × {0}^3` to `C.center`!
  -- Actually `exists_smoothChart4D_along_embedded_arc` only guarantees `closedBall C.center C.radius`
  -- contains `[a₀, b₀] × {0}^3` (it might touch the boundary of `closedBall` at `a₀` or `b₀`!).
  -- Because `0, 1 ∈ (a₀, b₀)` strictly, `[0, 1] × {0}^3` lies in the OPEN ball `Metric.ball C.center C.radius`!
  have hseg_in_open : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      WithLp.toLp 2 ![t, (0 : ℝ), 0, 0] ∈ Metric.ball C.center C.radius := by
    intro t ht
    -- Convex combination of `a₀ = -1/64` and `b₀ = 65/64` in `closedBall`!
    -- Since `a₀ < b₀`, the segment midpoint has strictly smaller norm unless `z(a₀) = z(b₀)` (impossible!).
    have ha_mem := (hC_arc (-(1 / 64 : ℝ)) ⟨le_rfl, by norm_num⟩).1
    have hb_mem := (hC_arc (65 / 64 : ℝ) ⟨by norm_num, le_rfl⟩).1
    let t_lam : ℝ := (t - (-(1 / 64 : ℝ))) / ((65 / 64 : ℝ) - (-(1 / 64 : ℝ)))
    have htl0 : 0 < t_lam := div_pos (by linarith only [ht.1]) (by norm_num)
    have htl1 : t_lam < 1 := (div_lt_one (by norm_num)).mpr (by linarith only [ht.2])
    let za : Euc4 := WithLp.toLp 2 ![-(1 / 64 : ℝ), 0, 0, 0]
    let zb : Euc4 := WithLp.toLp 2 ![(65 / 64 : ℝ), 0, 0, 0]
    have hzt : WithLp.toLp 2 ![t, (0 : ℝ), 0, 0] = (1 - t_lam) • za + t_lam • zb := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, za, zb, t_lam]; ring
      · simp [za, zb]
      · simp [za, zb]
      · simp [za, zb]
    have hne : za ≠ zb := by
      intro h
      have h0 := congrArg (fun w : Euc4 => w 0) h
      simp [za, zb] at h0; norm_num at h0
    rw [Metric.mem_ball, dist_eq_norm, hzt]
    have hdiff : (1 - t_lam) • za + t_lam • zb - C.center = (1 - t_lam) • (za - C.center) + t_lam • (zb - C.center) := by
      module
    rw [hdiff]
    have ha_le : ‖za - C.center‖ ≤ C.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm] at ha_mem; exact ha_mem
    have hb_le : ‖zb - C.center‖ ≤ C.radius := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hb_mem; exact hb_mem
    have hsq_strict : ‖(1 - t_lam) • (za - C.center) + t_lam • (zb - C.center)‖ ^ 2 < C.radius ^ 2 := by
      have hpar : ‖(1 - t_lam) • (za - C.center) + t_lam • (zb - C.center)‖ ^ 2 =
          (1 - t_lam) * ‖za - C.center‖ ^ 2 + t_lam * ‖zb - C.center‖ ^ 2 -
            (1 - t_lam) * t_lam * ‖za - zb‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
          Fin.sum_univ_four]
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Real.norm_eq_abs, sq_abs]
        ring
      rw [hpar]
      have hpos_zab : 0 < ‖za - zb‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have hpos_prod : 0 < (1 - t_lam) * t_lam * ‖za - zb‖ ^ 2 := by
        have h1 : 0 < 1 - t_lam := by linarith only [htl1]
        positivity
      have hsqa : ‖za - C.center‖ ^ 2 ≤ C.radius ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) C.radius_pos.le).mpr ha_le
      have hsqb : ‖zb - C.center‖ ^ 2 ≤ C.radius ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) C.radius_pos.le).mpr hb_le
      nlinarith only [hsqa, hsqb, htl0, htl1, hpos_prod]
    nlinarith only [hsq_strict, norm_nonneg ((1 - t_lam) • (za - C.center) + t_lam • (zb - C.center)), C.radius_pos]
  -- Compactness of `[0, 1]` yields a uniform margin `η > 0` inside `Metric.ball C.center R`!
  let segMap : ℝ → Euc4 := fun t => WithLp.toLp 2 ![t, 0, 0, 0]
  have hseg_cont : Continuous segMap := by
    unfold segMap
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  have hd_cont : Continuous (fun t : ℝ => dist (segMap t) C.center) :=
    hseg_cont.dist continuous_const
  obtain ⟨t_max, ht_max_mem, ht_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hd_cont.continuousOn
  have hmax_lt : dist (segMap t_max) C.center < C.radius := hseg_in_open t_max ht_max_mem
  let R : ℝ := (dist (segMap t_max) C.center + C.radius) / 2
  have hR_lt : R < C.radius := by dsimp only [R]; linarith only [hmax_lt]
  have hR_pos : 0 < R := by dsimp only [R]; linarith only [dist_nonneg (x := segMap t_max) (y := C.center), C.radius_pos]
  let m : ℝ := (C.radius - dist (segMap t_max) C.center) / 2
  have hm_pos : 0 < m := by dsimp only [m]; linarith only [hmax_lt]
  -- Choose `s := min (m / 4) (1 / 16)` and push on `[a, b] := [-s, 1 + s]`? Wait: we need
  -- `0, 1 ∈ [a + (b - a)/3, b - (b - a)/3]`, i.e., `a = -1`, `b = 2`! Wait: `[-1, 2]` might not fit in
  -- `Metric.ball C.center R`! Instead, split `[0, 1]` into `K` tiny hops of length `1 / K < s / 4`!
  let s : ℝ := min (m / 4) (1 / 16)
  have hs_pos : 0 < s := lt_min (by positivity) (by norm_num)
  obtain ⟨K_nat, hK_nat⟩ := exists_nat_gt (2 / s)
  let K : ℕ := K_nat + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hstep_small : (1 : ℝ) / (K : ℝ) < s / 2 := by
    have hK_gt : 2 / s < (K : ℝ) := by
      have : (K_nat : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_succ_self K_nat
      linarith only [hK_nat, this]
    rw [div_lt_div_iff₀ hK_pos (by norm_num)]
    have := (div_lt_iff₀ hs_pos).mp hK_gt
    linarith only [this]
  let r_box : ℝ := s / 2
  have hr_box_pos : 0 < r_box := half_pos hs_pos
  -- Build a `SmoothDiffeo4D M` for each hop `j : Fin K` pushing `t = j/K` to `t = (j+1)/K` inside `C.imgOpenBall`!
  have hhop : ∀ j : Fin K, ∃ ψ : SmoothDiffeo4D M,
      (∀ x ∉ C.imgOpenBall, ψ x = x) ∧
      ψ (C.e.symm (segMap ((j.1 : ℝ) / (K : ℝ)))) =
        C.e.symm (segMap (((j.1 : ℝ) + 1) / (K : ℝ))) := fun j => by
    let a₀ : ℝ := (j.1 : ℝ) / (K : ℝ)
    let b₀ : ℝ := ((j.1 : ℝ) + 1) / (K : ℝ)
    let a : ℝ := a₀ - (b₀ - a₀)
    let b : ℝ := b₀ + (b₀ - a₀)
    have hba0 : b₀ - a₀ = 1 / (K : ℝ) := by dsimp only [a₀, b₀]; ring
    have hab : a < b := by dsimp only [a, b]; linarith only [hba0, hK_pos, one_div_pos.mpr hK_pos]
    have hbox_sub : {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 ∈ Set.Icc (-r_box) r_box ∧
        z 2 ∈ Set.Icc (-r_box) r_box ∧ z 3 ∈ Set.Icc (-r_box) r_box} ⊆ Metric.ball C.center R := by
      intro z hz
      have ha0_Icc : a₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hK_pos.le,
        (div_le_one hK_pos).mpr (by exact_mod_cast j.2.le)⟩
      have hd_base : dist (segMap a₀) C.center ≤ dist (segMap t_max) C.center := ht_max ha0_Icc
      have hz0_diff : |z 0 - a₀| ≤ 2 * (1 / (K : ℝ)) := by
        have h1 : a₀ - 1 / (K : ℝ) ≤ z 0 := by
          have := hz.1.1; dsimp only [a] at this; linarith only [this, hba0]
        have h2 : z 0 ≤ a₀ + 2 * (1 / (K : ℝ)) := by
          have := hz.1.2; dsimp only [b] at this; linarith only [this, hba0]
        exact abs_le.mpr ⟨by linarith only [h1, one_div_pos.mpr hK_pos], by linarith only [h2]⟩
      have hz0_s : |z 0 - a₀| < s := by linarith only [hz0_diff, hstep_small]
      have hz1_s : |z 1| ≤ s / 2 := abs_le.mpr hz.2.1
      have hz2_s : |z 2| ≤ s / 2 := abs_le.mpr hz.2.2.1
      have hz3_s : |z 3| ≤ s / 2 := abs_le.mpr hz.2.2.2
      have hdist_z : dist z (segMap a₀) < m := by
        rw [dist_eq_norm]
        have hsq : ‖z - segMap a₀‖ ^ 2 < (2 * s) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          have hs0 : segMap a₀ 0 = a₀ := rfl
          have hs1 : segMap a₀ 1 = 0 := rfl
          have hs2 : segMap a₀ 2 = 0 := rfl
          have hs3 : segMap a₀ 3 = 0 := rfl
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hs0, hs1, hs2, hs3, sub_zero]
          have h0sq : (z 0 - a₀) ^ 2 < s ^ 2 := by
            rw [← sq_abs]; exact (sq_lt_sq₀ (abs_nonneg _) hs_pos.le).mpr hz0_s
          have h1sq : (z 1) ^ 2 ≤ (s / 2) ^ 2 := by
            rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hz1_s
          have h2sq : (z 2) ^ 2 ≤ (s / 2) ^ 2 := by
            rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hz2_s
          have h3sq : (z 3) ^ 2 ≤ (s / 2) ^ 2 := by
            rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hz3_s
          nlinarith only [h0sq, h1sq, h2sq, h3sq, sq_pos_of_pos hs_pos]
        have hlt2s : ‖z - segMap a₀‖ < 2 * s := by
          nlinarith only [hsq, norm_nonneg (z - segMap a₀), hs_pos]
        have h2s_m : 2 * s ≤ m := by
          have : s ≤ m / 4 := min_le_left _ _; linarith only [this, hm_pos]
        linarith only [hlt2s, h2s_m]
      rw [Metric.mem_ball]
      have htri := dist_triangle z (segMap a₀) C.center
      dsimp only [R, m] at hdist_z ⊢
      linarith only [htri, hdist_z, hd_base]
    obtain ⟨ψ, hψ_out, hψ_move⟩ := exists_chartBoxShiftDiffeo C hab hr_box_pos hR_pos hR_lt hbox_sub
      (a₀ := a₀) (b₀ := b₀)
      (by dsimp only [a, b]; linarith only [hba0, one_div_pos.mpr hK_pos])
      (by dsimp only [a, b]; linarith only [hba0, one_div_pos.mpr hK_pos])
      (by dsimp only [a, b]; linarith only [hba0, one_div_pos.mpr hK_pos])
      (by dsimp only [a, b]; linarith only [hba0, one_div_pos.mpr hK_pos])
    refine ⟨ψ, fun x hx => hψ_out x fun hmem => hx ?_, ?_⟩
    · rcases hmem with ⟨z, hz, rfl⟩
      have hzR : z ∈ Metric.ball C.center R := hbox_sub
        ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2.1,
          Set.Ioo_subset_Icc_self hz.2.2.1, Set.Ioo_subset_Icc_self hz.2.2.2⟩
      exact ⟨z, Metric.ball_subset_ball hR_lt.le hzR, rfl⟩
    · exact hψ_move 0 0 0 (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity)
        (by rw [abs_zero]; positivity)
  choose ψ hψ_out hψ_move using hhop
  -- Compose `ψ 0, ψ 1, ..., ψ (K - 1)` by finite induction!
  have hcomp : ∀ n : ℕ, n ≤ K → ∃ Φ : SmoothDiffeo4D M,
      (∀ x ∉ C.imgOpenBall, Φ x = x) ∧
      Φ (C.e.symm (segMap 0)) = C.e.symm (segMap ((n : ℝ) / (K : ℝ))) := by
    intro n
    induction n with
    | zero =>
      intro _; refine ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, by simp [SmoothDiffeo4D.refl]⟩
    | succ m ih =>
      intro hm
      obtain ⟨Φ, hΦ_out, hΦ_mv⟩ := ih (Nat.le_of_succ_le hm)
      let j : Fin K := ⟨m, hm⟩
      refine ⟨Φ.trans (ψ j), fun x hx => ?_, ?_⟩
      · change ψ j (Φ x) = x; rw [hΦ_out x hx, hψ_out j x hx]
      · change ψ j (Φ (C.e.symm (segMap 0))) = _
        rw [hΦ_mv]
        simpa [Nat.cast_succ] using hψ_move j
  obtain ⟨Φ, hΦ_out, hΦ_mv⟩ := hcomp K le_rfl
  refine ⟨Φ, C.imgOpenBall, C.isOpen_imgOpenBall, C.imgOpenBall_subset_imgBall.trans hC_UZ,
    hΦ_out, ?_⟩
  have hp_eq : C.e.symm (segMap 0) = p := by
    rw [(hC_arc 0 ⟨by norm_num, by norm_num⟩).2, hγ0]
  have hq_eq : C.e.symm (segMap 1) = q := by
    rw [(hC_arc 1 ⟨by norm_num, by norm_num⟩).2, hγ1]
  rw [div_self hK_pos.ne'] at hΦ_mv
  rwa [hp_eq, hq_eq] at hΦ_mv

end IteratedGuidingArcShift

/-! ## Part 2 — Smooth 4D Tubing via `tubeNeck4D` (`smooth_cap_tube_into_cap`, `smooth_cap_tube_into_gropes`) -/

section Smooth4DTubing

/-- Rescaling the normal `v`-fiber of `Euc4` by `c : ℝ`: `(u, v) ↦ (u, c • v)`. -/
def scaleV4D (c : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, c • (euc4ToEuc2Prod z).2)

lemma contDiff_scaleV4D (c : ℝ) : ContDiff ℝ ∞ (scaleV4D c) :=
  euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (euc4SndCLM.contDiff.const_smul c))

lemma scaleV4D_leftInv {c : ℝ} (hc : c ≠ 0) (z : Euc4) :
    scaleV4D c⁻¹ (scaleV4D c z) = z := by
  unfold scaleV4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma scaleV4D_bijective_fderiv {c : ℝ} (hc : c ≠ 0) (z : Euc4) :
    Function.Bijective (fderiv ℝ (scaleV4D c) z) := by
  have hcomp : scaleV4D c⁻¹ ∘ scaleV4D c = id := funext (scaleV4D_leftInv hc)
  have hfd : (fderiv ℝ (scaleV4D c⁻¹) (scaleV4D c z)).comp (fderiv ℝ (scaleV4D c) z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z ((contDiff_scaleV4D c⁻¹).differentiable (by simp) _)
      ((contDiff_scaleV4D c).differentiable (by simp) _), hcomp, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (scaleV4D c) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
    calc a = (fderiv ℝ (scaleV4D c⁻¹) (scaleV4D c z)) ((fderiv ℝ (scaleV4D c) z) a) := by simpa using ha.symm
      _ = (fderiv ℝ (scaleV4D c⁻¹) (scaleV4D c z)) ((fderiv ℝ (scaleV4D c) z) b) := by rw [hab]
      _ = b := by simpa using hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Smooth 4D Cap-to-Cap Tubing (`smooth_cap_tube_into_cap`)**:
Given a `SmoothCap4D b`, an interior sub-disc `closedBall u₀ δ₀ ⊂ OpenD2`, a target cap
`D_tgt : SmoothCap4D b_tgt`, and a smooth local tubing chart `φ_tube` (defined on an open
`U_tube ⊇ tubeNeck4D 1 L wScale '' {1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`) whose `‖u‖ = 1` seam matches
`C.disc.extMap ∘ affDisc4D u₀ δ₀` and whose `‖u‖ = 1/2` seam matches `D_tgt.flipV.disc.extMap`
(at scale `2 • u` via `tubeNeck4D_inner_seam`), glues `φ_tube ∘ tubeNeck4D` smoothly to
`D_tgt.flipV` along `‖u‖ = 1/2` and replaces `closedBall u₀ δ₀` in `C` via
`SmoothCap4D.replaceDiscAlongSeam`, yielding a genuine **`SmoothCap4D b`** whose range lies inside
`(C outside B(u₀, δ₀)) ∪ (tube image) ∪ (D_tgt) ∪ V_seam ∪ V_inner`! -/
theorem smooth_cap_tube_into_cap
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b b_tgt : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (D_tgt : SmoothCap4D b_tgt)
    {u₀ : Euc2} {δ₀ L wScale : ℝ}
    (hδ₀ : 0 < δ₀) (hu₀ : ‖u₀‖ + 2 * δ₀ < 1)
    (hL : 0 < L) (hw0 : 0 < wScale) (hw : wScale ≤ tubeMaxWidth)
    {U_tube : Set Euc4} {φ_tube : Euc4 → M} {V_out V_in : Set M}
    (hUtube_open : IsOpen U_tube) (hVout_open : IsOpen V_out) (hVin_open : IsOpen V_in)
    (hTube_sub : tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_tube)
    (hφ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ_tube U_tube)
    (hφ_bij : ∀ w ∈ U_tube, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ_tube w) ∘ φ_tube) w))
    (hφ_inj : Set.InjOn φ_tube (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hC_inj_collar : Set.InjOn C.disc.extMap
      {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧ ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hOuter_match : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      φ_tube (tubeNeck4D 1 L wScale z) = C.disc.extMap (affDisc4D u₀ δ₀ z))
    (hInner_match : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 / 2 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      φ_tube (tubeNeck4D 1 L wScale z) =
        D_tgt.flipV.disc.extMap (euc2ProdToEuc4 ((2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)))
    (hTube_K : Disjoint (φ_tube '' (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) K)
    (hTube_bdy : Disjoint (φ_tube '' (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) (Set.range b.map))
    (hTube_disj_Ccollar : Disjoint
      (φ_tube '' (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      (C.disc.extMap '' {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧
        ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hDtgt_disj_tube : Disjoint
      (D_tgt.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (φ_tube '' (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hDtgt_disj_Ccollar : Disjoint
      (Set.range D_tgt.disc.framing)
      (C.disc.extMap '' {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧
        ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hDtgt_disj_bdy : Disjoint (Set.range D_tgt.disc.framing) (Set.range b.map))
    (hVout_seam : C.disc.extMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - u₀‖ = δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_out)
    (hVout_K : Disjoint V_out K) (hVout_bdy : Disjoint V_out (Set.range b.map))
    (hVin_seam : Set.range b_tgt.map ⊆ V_in)
    (hVin_K : Disjoint V_in K) (hVin_bdy : Disjoint V_in (Set.range b.map))
    (hVin_disj_Ccollar : Disjoint V_in
      (C.disc.extMap '' {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧
        ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) :
    ∃ C' : SmoothCap4D b,
      (∀ p : StandardHandle, (5 / 4 : ℝ) * δ₀ ≤ ‖(p.1 : Euc2) - u₀‖ →
        C'.disc.framing p = C.disc.framing p) ∧
      Set.range C'.disc.framing ⊆
        (C.disc.framing '' {p : StandardHandle | δ₀ ≤ ‖(p.1 : Euc2) - u₀‖}) ∪
        V_out ∪ V_in ∪
        (φ_tube '' (tubeNeck4D 1 L wScale '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
        Set.range D_tgt.disc.framing := by
  -- Step 1: Rescale `D_tgt.flipV` to `{‖u‖ ≤ 1}` and `φ_tube ∘ tubeNeck4D` to `{1 ≤ ‖u‖ ≤ 2}` via
  -- `u ↦ (1/2) • u`, glue along `‖u‖ = 1` using `glueSmooth4DAlongSeam`!
  let F_in_sub : Euc4 → M := D_tgt.flipV.disc.extMap
  let halfU : Euc4 → Euc4 := fun w => euc2ProdToEuc4 ((1 / 2 : ℝ) • (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
  let doubleU : Euc4 → Euc4 := fun w => euc2ProdToEuc4 ((2 : ℝ) • (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
  have hhalfU_cd : ContDiff ℝ ∞ halfU :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (1 / 2 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hdoubleU_cd : ContDiff ℝ ∞ doubleU :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (2 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hhalf_double : ∀ w : Euc4, doubleU (halfU w) = w := fun w => by
    unfold doubleU halfU; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
  have hhalfU_bij : ∀ w : Euc4, Function.Bijective (fderiv ℝ halfU w) := fun w => by
    have hcomp : doubleU ∘ halfU = id := funext hhalf_double
    have hfd : (fderiv ℝ doubleU (halfU w)).comp (fderiv ℝ halfU w) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp w (hdoubleU_cd.differentiable (by simp) _) (hhalfU_cd.differentiable (by simp) _),
        hcomp, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ halfU w) := fun a b hab => by
      have ha := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hfd
      have hb := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T b) hfd
      calc a = (fderiv ℝ doubleU (halfU w)) ((fderiv ℝ halfU w) a) := by simpa using ha.symm
        _ = (fderiv ℝ doubleU (halfU w)) ((fderiv ℝ halfU w) b) := by rw [hab]
        _ = b := by simpa using hb
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hdoubleU_bij : ∀ w : Euc4, Function.Bijective (fderiv ℝ doubleU w) := fun w => by
    have hcomp : halfU ∘ doubleU = id := funext fun z => by
      dsimp only [Function.comp_apply, id_eq, halfU, doubleU]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
    have hfd : (fderiv ℝ halfU (doubleU w)).comp (fderiv ℝ doubleU w) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp w (hhalfU_cd.differentiable (by simp) _) (hdoubleU_cd.differentiable (by simp) _),
        hcomp, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ doubleU w) := fun a b hab => by
      have ha := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hfd
      have hb := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T b) hfd
      calc a = (fderiv ℝ halfU (doubleU w)) ((fderiv ℝ doubleU w) a) := by simpa using ha.symm
        _ = (fderiv ℝ halfU (doubleU w)) ((fderiv ℝ doubleU w) b) := by rw [hab]
        _ = b := by simpa using hb
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let F_out_sub : Euc4 → M := fun w => φ_tube (tubeNeck4D 1 L wScale (halfU w))
  let U_out_sub : Set Euc4 :=
    {w : Euc4 | (euc4ToEuc2Prod w).1 ≠ 0} ∩
    (fun w => tubeNeck4D 1 L wScale (halfU w)) ⁻¹' U_tube ∩
    {w : Euc4 | Function.Bijective (fderiv ℝ (tubeNeck4D 1 L wScale) (halfU w))}
  -- Open neighborhood where `F_out_sub` is `C^∞` and has bijective `fderiv`!
  -- Actually even simpler: on `{1/4 < ‖u‖ < 5/4}`? Wait: `tubeNeck4D_bijective_fderiv` holds on
  -- `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` (which is compact!), so by continuity of `det`, it holds on an open
  -- neighborhood `U_neck_bij` of that compact annulus!
  let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hU_neck_ex : ∃ U_nb : Set Euc4, IsOpen U_nb ∧ K_ann ⊆ U_nb ∧
      (∀ z ∈ U_nb, (euc4ToEuc2Prod z).1 ≠ 0) ∧
      (∀ z ∈ U_nb, tubeNeck4D 1 L wScale z ∈ U_tube) ∧
      (∀ z ∈ U_nb, Function.Bijective (fderiv ℝ (tubeNeck4D 1 L wScale) z)) := by
    let U0 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}
    have hU0_open : IsOpen U0 := isOpen_ne.preimage euc4FstCLM.continuous
    have hcd0 : ContDiffOn ℝ ∞ (tubeNeck4D 1 L wScale) U0 := tubeNeck4D_contDiffOn 1 L wScale
    let U1 : Set Euc4 := U0 ∩ (tubeNeck4D 1 L wScale) ⁻¹' U_tube
    have hU1_open : IsOpen U1 := hcd0.continuousOn.isOpen_inter_preimage hU0_open hUtube_open
    have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (tubeNeck4D 1 L wScale) z).toLinearMap) U1 := by
      have hfd_cont : ContinuousOn (fderiv ℝ (tubeNeck4D 1 L wScale)) U1 :=
        (hcd0.mono inter_subset_left).continuousOn_fderiv_of_isOpen hU1_open (by simp)
      have hmat : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
          Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) := by
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have heval : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
            (T ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
        simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
      have hEq : (fun z => LinearMap.det (fderiv ℝ (tubeNeck4D 1 L wScale) z).toLinearMap) =
          (fun T : Euc4 →L[ℝ] Euc4 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) ∘
            (fderiv ℝ (tubeNeck4D 1 L wScale)) := by
        funext z; exact (LinearMap.det_toMatrix _ _).symm
      rw [hEq]; exact hmat.comp_continuousOn hfd_cont
    refine ⟨U1 ∩ {z | LinearMap.det (fderiv ℝ (tubeNeck4D 1 L wScale) z).toLinearMap ≠ 0},
      hdet_cont.isOpen_inter_preimage hU1_open isOpen_ne, fun z hz => ?_,
      fun _ hz => hz.1.1, fun _ hz => hz.1.2, fun z hz => ?_⟩
    · have hz0 : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hz.1])
      refine ⟨⟨hz0, hTube_sub ⟨z, hz, rfl⟩⟩, ?_⟩
      have hbij := tubeNeck4D_bijective_fderiv zero_lt_one hL hw0 hw hz.1 hz.2.1 hz.2.2
      let eqv := LinearEquiv.ofBijective (fderiv ℝ (tubeNeck4D 1 L wScale) z).toLinearMap hbij
      have hunit : IsUnit (fderiv ℝ (tubeNeck4D 1 L wScale) z).toLinearMap :=
        ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap,
          LinearMap.ext fun x => eqv.apply_symm_apply x,
          LinearMap.ext fun x => eqv.symm_apply_apply x⟩, rfl⟩
      exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    · obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2)
      have hinj : Function.Injective (fderiv ℝ (tubeNeck4D 1 L wScale) z) := fun a b hab => by
        have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab
        change ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (tubeNeck4D 1 L wScale) z).toLinearMap) a =
            ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (tubeNeck4D 1 L wScale) z).toLinearMap) b at h1
        have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (tubeNeck4D 1 L wScale) z).toLinearMap = 1 := by
          rw [← hu]; exact Units.inv_mul u
        simpa [hinv] using h1
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨U_nb, hUnb_open, hKann_sub, hUnb_ne0, hUnb_Utube, hUnb_bij⟩ := hU_neck_ex
  -- Open neighborhood where `D_tgt.flipV.disc.extMap` has bijective `fderiv`!
  have hUin_ex : ∃ Uin_sub : Set Euc4, IsOpen Uin_sub ∧
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ Uin_sub ∧
      ∀ z ∈ Uin_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in_sub z) ∘ F_in_sub) z) := by
    have hpt : ∀ p : StandardHandle, ∃ V : Set Euc4, IsOpen V ∧ handleToEuc4 p ∈ V ∧
        ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in_sub z) ∘ F_in_sub) z) := fun p => by
      let z₀ := handleToEuc4 p
      let e := chartAt Euc4 (F_in_sub z₀)
      let V₀ : Set Euc4 := F_in_sub ⁻¹' e.source
      have hV₀_open : IsOpen V₀ := e.open_source.preimage D_tgt.flipV.disc.contMDiff_extMap.continuous
      have hcd : ContDiffOn ℝ ∞ (e ∘ F_in_sub) V₀ :=
        contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
            D_tgt.flipV.disc.contMDiff_extMap.contMDiffOn (fun _ hx => hx))
      have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ F_in_sub) z).toLinearMap) V₀ := by
        have hfd_cont : ContinuousOn (fderiv ℝ (e ∘ F_in_sub)) V₀ :=
          hcd.continuousOn_fderiv_of_isOpen hV₀_open (by simp)
        have hmat : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) := by
          refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
          have heval : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
              (T ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
          simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
        have hEq : (fun z => LinearMap.det (fderiv ℝ (e ∘ F_in_sub) z).toLinearMap) =
            (fun T : Euc4 →L[ℝ] Euc4 =>
              Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
                (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) ∘ (fderiv ℝ (e ∘ F_in_sub)) := by
          funext z; exact (LinearMap.det_toMatrix _ _).symm
        rw [hEq]; exact hmat.comp_continuousOn hfd_cont
      refine ⟨V₀ ∩ {z | LinearMap.det (fderiv ℝ (e ∘ F_in_sub) z).toLinearMap ≠ 0},
        hdet_cont.isOpen_inter_preimage hV₀_open isOpen_ne, ⟨mem_chart_source Euc4 _, ?_⟩, fun z hz => ?_⟩
      · let eqv := LinearEquiv.ofBijective (fderiv ℝ (e ∘ F_in_sub) z₀).toLinearMap (D_tgt.flipV.bij_fderiv p)
        have hunit : IsUnit (fderiv ℝ (e ∘ F_in_sub) z₀).toLinearMap :=
          ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap,
            LinearMap.ext fun x => eqv.apply_symm_apply x,
            LinearMap.ext fun x => eqv.symm_apply_apply x⟩, rfl⟩
        exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
      · obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2)
        have hinj_e : Function.Injective (fderiv ℝ (e ∘ F_in_sub) z) := fun a b hab => by
          have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab
          change ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ F_in_sub) z).toLinearMap) a =
              ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ F_in_sub) z).toLinearMap) b at h1
          have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ F_in_sub) z).toLinearMap = 1 := by
            rw [← hu]; exact Units.inv_mul u
          simpa [hinv] using h1
        have hbij_e : Function.Bijective (fderiv ℝ (e ∘ F_in_sub) z) :=
          ⟨hinj_e, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_e⟩
        exact (bijective_fderiv_iff_chart_4d D_tgt.flipV.disc.contMDiff_extMap.contMDiffAt
          (IsManifold.chart_mem_maximalAtlas _) hz.1).mpr hbij_e
    choose V hV_open hV_mem hV_bij using hpt
    refine ⟨⋃ p : StandardHandle, V p, isOpen_iUnion hV_open, fun z hz => ?_, fun z hz => ?_⟩
    · let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩)
      have hpz : handleToEuc4 p = z := by
        dsimp only [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
      exact mem_iUnion.mpr ⟨p, hpz ▸ hV_mem p⟩
    · rcases mem_iUnion.mp hz with ⟨p, hzp⟩; exact hV_bij p z hzp
  obtain ⟨Uin_sub, hUin_open, hUin_sub, hUin_bij⟩ := hUin_ex
  let Uout_sub : Set Euc4 := halfU ⁻¹' U_nb
  have hUout_open : IsOpen Uout_sub := hUnb_open.preimage hhalfU_cd.continuous
  have hOut_sub : {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ Uout_sub := fun w hw => by
    apply hKann_sub
    change 1 / 2 ≤ ‖(euc4ToEuc2Prod (halfU w)).1‖ ∧ ‖(euc4ToEuc2Prod (halfU w)).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (halfU w)).2‖ ≤ 1
    simp only [halfU, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact ⟨by linarith only [hw.1], by linarith only [hw.2.1], hw.2.2⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out_sub Uout_sub := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (tubeNeck4D 1 L wScale ∘ halfU) Uout_sub :=
      ((tubeNeck4D_contDiffOn 1 L wScale).mono hUnb_ne0).contMDiffOn.comp hhalfU_cd.contMDiff.contMDiffOn
        (fun _ hw => hw)
    exact hφ_cd.comp h1 (fun w hw => hUnb_Utube (halfU w) hw)
  have hFout_bij : ∀ w ∈ Uout_sub, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out_sub w) ∘ F_out_sub) w) :=
    fun w hw => by
      let e := chartAt Euc4 (F_out_sub w)
      have hφ_at : ContDiffAt ℝ ∞ (e ∘ φ_tube) (tubeNeck4D 1 L wScale (halfU w)) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (tubeNeck4D 1 L wScale (halfU w))
            (hφ_cd.contMDiffAt (hUtube_open.mem_nhds (hUnb_Utube (halfU w) hw))))
      have ht_at : ContDiffAt ℝ ∞ (tubeNeck4D 1 L wScale) (halfU w) :=
        ((tubeNeck4D_contDiffOn 1 L wScale).mono hUnb_ne0).contDiffAt (hUnb_open.mem_nhds hw)
      have h1 := hφ_bij (tubeNeck4D 1 L wScale (halfU w)) (hUnb_Utube (halfU w) hw)
      have h2 := hUnb_bij (halfU w) hw
      have h3 := hhalfU_bij w
      have hc1 : fderiv ℝ ((e ∘ φ_tube) ∘ tubeNeck4D 1 L wScale) (halfU w) =
          (fderiv ℝ (e ∘ φ_tube) (tubeNeck4D 1 L wScale (halfU w))).comp
            (fderiv ℝ (tubeNeck4D 1 L wScale) (halfU w)) :=
        fderiv_comp (halfU w) (hφ_at.differentiableAt (by simp)) (ht_at.differentiableAt (by simp))
      have hc2 : fderiv ℝ (e ∘ F_out_sub) w =
          (fderiv ℝ ((e ∘ φ_tube) ∘ tubeNeck4D 1 L wScale) (halfU w)).comp (fderiv ℝ halfU w) :=
        fderiv_comp w ((hφ_at.comp (halfU w) ht_at).differentiableAt (by simp))
          (hhalfU_cd.differentiable (by simp) w)
      rw [hc2, hc1]
      exact (h1.comp h2).comp h3
  have hFout_inj : Set.InjOn F_out_sub {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
      ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hmem : ∀ w, 1 ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2 →
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1 → halfU w ∈ K_ann := fun w h1 h2 h3 => by
      change 1 / 2 ≤ ‖(euc4ToEuc2Prod (halfU w)).1‖ ∧ ‖(euc4ToEuc2Prod (halfU w)).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod (halfU w)).2‖ ≤ 1
      simp only [halfU, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact ⟨by linarith only [h1], by linarith only [h2], h3⟩
    have hm1 := hmem w₁ hw₁.1 hw₁.2.1 hw₁.2.2
    have hm2 := hmem w₂ hw₂.1 hw₂.2.1 hw₂.2.2
    have h1 := hφ_inj ⟨halfU w₁, hm1, rfl⟩ ⟨halfU w₂, hm2, rfl⟩ hEq
    have h2 := tubeNeck4D_injOn zero_lt_one hL hw0 hw hm1 hm2 h1
    have h3 := congrArg doubleU h2
    rwa [hhalf_double w₁, hhalf_double w₂] at h3
  have hAgree_in : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ = 1 → ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
      F_in_sub w = F_out_sub w := fun w hw1 hw2 => by
    have hhalf1 : ‖(euc4ToEuc2Prod (halfU w)).1‖ = 1 / 2 := by
      simp only [halfU, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hw1]; norm_num
    have hhalf2 : ‖(euc4ToEuc2Prod (halfU w)).2‖ ≤ 1 := by
      simpa [halfU, euc4ToEuc2Prod_euc2ProdToEuc4] using hw2
    symm
    have h := hInner_match (halfU w) hhalf1 hhalf2
    have harg : euc2ProdToEuc4 ((2 : ℝ) • (euc4ToEuc2Prod (halfU w)).1, (euc4ToEuc2Prod (halfU w)).2) = w :=
      hhalf_double w
    rwa [harg] at h
  have hDisj_in : Disjoint
      (F_in_sub '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1})
      (F_out_sub '' {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) := by
    refine hDtgt_disj_tube.mono ?_ ?_
    · rw [← D_tgt.flipV_open_eq]
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hw1.le⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw2⟩)
      refine ⟨p, mem_ball_zero_iff.mpr hw1, ?_⟩
      rw [← D_tgt.flipV.disc.extMap_eq]
      change D_tgt.flipV.disc.extMap (euc2ProdToEuc4 (euc4ToEuc2Prod w)) = D_tgt.flipV.disc.extMap w
      rw [euc2ProdToEuc4_euc4ToEuc2Prod]
    · rintro _ ⟨w, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨tubeNeck4D 1 L wScale (halfU w), ⟨halfU w, ?_, rfl⟩, rfl⟩
      change 1 / 2 ≤ ‖(euc4ToEuc2Prod (halfU w)).1‖ ∧ ‖(euc4ToEuc2Prod (halfU w)).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod (halfU w)).2‖ ≤ 1
      simp only [halfU, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact ⟨by linarith only [h1], by linarith only [h2], h3⟩
  have hSeam_in_Vin : F_out_sub '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ = 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ V_in := by
    refine Subset.trans ?_ hVin_seam
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    rw [← hAgree_in w hw1 hw2]
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr hw1.le⟩,
      ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hw2⟩), mem_sphere_zero_iff_norm.mpr hw1⟩
    have hEq : F_in_sub w = b_tgt.flipV.map p := by
      have hp : handleToEuc4 p.1 = w := by dsimp [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod w
      dsimp only [F_in_sub]
      rw [← hp, D_tgt.flipV.disc.extMap_eq, D_tgt.flipV.disc.agrees_boundary]
    rw [hEq, ← FramedDiskBoundary.range_flipV]
    exact ⟨p, rfl⟩
  obtain ⟨δ_in, W_in, F_glue_in, hδin0, hδin8, hWin_open, hWin_sub, hFgin_cd, hFgin_bij,
      hFgin_inner, hFgin_outer, hFgin_V, hFgin_out_img⟩ :=
    glueSmooth4DAlongSeam (ε₀ := 1 / 2) (ρ := 1) (by norm_num) (by norm_num) zero_lt_one le_rfl
      hUout_open hUin_open hVin_open hOut_sub hUin_sub
      hFout_cd hFout_bij hFout_inj
      (D_tgt.flipV.disc.contMDiff_extMap.contMDiffOn) hUin_bij
      hAgree_in hDisj_in hSeam_in_Vin
  -- Step 2: Patch `F_glue_in` (on `W₁ := W_in ∩ {‖u‖ < 3/2}`) with `F_out_sub`
  -- (on `W₂ := Uout_sub ∩ {11/8 < ‖u‖}`)! On `W₁ ∩ W₂`, `11/8 > 5/4 = 1 + ε₀/2`, so `F_glue_in = F_out_sub`!
  let W₁ : Set Euc4 := W_in ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 3 / 2}
  let W₂ : Set Euc4 := Uout_sub ∩ {w : Euc4 | 11 / 8 < ‖(euc4ToEuc2Prod w).1‖}
  have hW₁_open : IsOpen W₁ :=
    hWin_open.inter (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)
  have hW₂_open : IsOpen W₂ :=
    hUout_open.inter (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous))
  let W_full : Set Euc4 := W₁ ∪ W₂
  have hWfull_open : IsOpen W_full := hW₁_open.union hW₂_open
  let F_full : Euc4 → M := fun w =>
    if ‖(euc4ToEuc2Prod w).1‖ ≤ 11 / 8 then F_glue_in w else F_out_sub w
  have hFfull_eq1 : Set.EqOn F_full F_glue_in W₁ := by
    intro w hw
    dsimp only [F_full]
    split_ifs with hle
    · rfl
    · exact (hFgin_outer w hw.1 (by linarith only [hle])).symm
  have hFfull_eq2 : Set.EqOn F_full F_out_sub W₂ := by
    intro w hw
    dsimp only [F_full]
    split_ifs with hle
    · exfalso; exact absurd hw.2 (not_lt.mpr hle)
    · rfl
  have hFfull_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_full W_full := by
    intro w hw
    rcases hw with hw1 | hw2
    · exact ((hFgin_cd.contMDiffAt (hW₁_open.mem_nhds hw1 |> Filter.mem_of_superset <| inter_subset_left)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW₁_open.mem_nhds hw1) hFfull_eq1)).contMDiffWithinAt
    · exact ((hFout_cd.contMDiffAt (hW₂_open.mem_nhds hw2 |> Filter.mem_of_superset <| inter_subset_left)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW₂_open.mem_nhds hw2) hFfull_eq2)).contMDiffWithinAt
  have hFfull_bij : ∀ w ∈ W_full, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_full w) ∘ F_full) w) := by
    intro w hw
    rcases hw with hw1 | hw2
    · have hev : (chartAt Euc4 (F_full w) ∘ F_full) =ᶠ[𝓝 w] (chartAt Euc4 (F_glue_in w) ∘ F_glue_in) := by
        rw [hFfull_eq1 hw1]
        exact Filter.eventually_of_mem (hW₁_open.mem_nhds hw1) fun y hy => congrArg _ (hFfull_eq1 hy)
      rw [hev.fderiv_eq]; exact hFgin_bij w hw1.1
    · have hev : (chartAt Euc4 (F_full w) ∘ F_full) =ᶠ[𝓝 w] (chartAt Euc4 (F_out_sub w) ∘ F_out_sub) := by
        rw [hFfull_eq2 hw2]
        exact Filter.eventually_of_mem (hW₂_open.mem_nhds hw2) fun y hy => congrArg _ (hFfull_eq2 hy)
      rw [hev.fderiv_eq]; exact hFout_bij w hw2.1
  -- Step 3: Pull back `F_full` by `doubleU` (`z ↦ (2 • u, v)`) onto `{‖u‖ ≤ 1, ‖v‖ ≤ 1}` and apply
  -- `SmoothCap4D.replaceDiscAlongSeam C`!
  let F_in_rep : Euc4 → M := F_full ∘ doubleU
  let U_in_rep : Set Euc4 := doubleU ⁻¹' W_full
  have hUin_rep_open : IsOpen U_in_rep := hWfull_open.preimage hdoubleU_cd.continuous
  have hdouble_mem_Wfull : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      doubleU z ∈ W_full := fun z hz1 hz2 => by
    have hnorm2 : ‖(euc4ToEuc2Prod (doubleU z)).1‖ = 2 * ‖(euc4ToEuc2Prod z).1‖ := by
      simp only [doubleU, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hv2 : ‖(euc4ToEuc2Prod (doubleU z)).2‖ ≤ 1 := by
      simpa [doubleU, euc4ToEuc2Prod_euc2ProdToEuc4] using hz2
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 3 / 4
    · exact Or.inl ⟨hWin_sub ⟨by linarith only [hnorm2, hlt], hv2⟩,
        show ‖(euc4ToEuc2Prod (doubleU z)).1‖ < 3 / 2 by linarith only [hnorm2, hlt]⟩
    · refine Or.inr ⟨hKann_sub ?_,
        show (11 / 8 : ℝ) < ‖(euc4ToEuc2Prod (doubleU z)).1‖ by linarith only [hnorm2, hlt]⟩
      change 1 / 2 ≤ ‖(euc4ToEuc2Prod (halfU (doubleU z))).1‖ ∧
        ‖(euc4ToEuc2Prod (halfU (doubleU z))).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod (halfU (doubleU z))).2‖ ≤ 1
      have hhd : halfU (doubleU z) = z := by
        unfold halfU doubleU; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
      rw [hhd]
      exact ⟨by linarith only [hlt], hz1, hz2⟩
  have hFin_rep_img : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_in_rep z ∈ V_in ∪
        (φ_tube '' (tubeNeck4D 1 L wScale '' K_ann)) ∪
        Set.range D_tgt.disc.framing := fun z hz1 hz2 => by
    have hnorm2 : ‖(euc4ToEuc2Prod (doubleU z)).1‖ = 2 * ‖(euc4ToEuc2Prod z).1‖ := by
      simp only [doubleU, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hv2 : ‖(euc4ToEuc2Prod (doubleU z)).2‖ ≤ 1 := by
      simpa [doubleU, euc4ToEuc2Prod_euc2ProdToEuc4] using hz2
    change F_full (doubleU z) ∈ _
    dsimp only [F_full]
    split_ifs with hle
    · have hw_in : doubleU z ∈ W_in := hWin_sub ⟨by linarith only [hle], hv2⟩
      by_cases hlt1 : ‖(euc4ToEuc2Prod (doubleU z)).1‖ ≤ 1 - δ_in
      · rw [hFgin_inner _ hw_in hlt1]
        right
        rw [← D_tgt.flipV_range_eq]
        let p : StandardHandle := (⟨(euc4ToEuc2Prod (doubleU z)).1,
            mem_closedBall_zero_iff.mpr (by linarith only [hlt1, hδin0])⟩,
          ⟨(euc4ToEuc2Prod (doubleU z)).2, mem_closedBall_zero_iff.mpr hv2⟩)
        refine ⟨p, ?_⟩
        rw [← D_tgt.flipV.disc.extMap_eq]
        change D_tgt.flipV.disc.extMap (euc2ProdToEuc4 (euc4ToEuc2Prod (doubleU z))) = _
        rw [euc2ProdToEuc4_euc4ToEuc2Prod]
      · by_cases hle1 : ‖(euc4ToEuc2Prod (doubleU z)).1‖ ≤ 1
        · exact Or.inl (Or.inl (hFgin_V _ (by linarith only [hlt1]) hle1 hv2))
        · have hout := hFgin_out_img.1 _ (by linarith only [hle1]) (by linarith only [hle]) hv2
          rcases hout with ⟨w', ⟨hw'1, hw'2, hw'3⟩, hEqw⟩
          rw [← hEqw]
          refine Or.inl (Or.inr ⟨tubeNeck4D 1 L wScale (halfU w'), ⟨halfU w', ?_, rfl⟩, rfl⟩)
          change 1 / 2 ≤ ‖(euc4ToEuc2Prod (halfU w')).1‖ ∧ ‖(euc4ToEuc2Prod (halfU w')).1‖ ≤ 1 ∧
            ‖(euc4ToEuc2Prod (halfU w')).2‖ ≤ 1
          simp only [halfU, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact ⟨by linarith only [hw'1], by linarith only [hw'2], hw'3⟩
    · refine Or.inl (Or.inr ⟨tubeNeck4D 1 L wScale z, ⟨z, ?_, rfl⟩, ?_⟩)
      · exact ⟨by linarith only [hle, hnorm2], hz1, hz2⟩
      · change φ_tube (tubeNeck4D 1 L wScale z) = φ_tube (tubeNeck4D 1 L wScale (halfU (doubleU z)))
        have hhd : halfU (doubleU z) = z := by
          unfold halfU doubleU; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
        rw [hhd]
  have hFin_rep_lt1_img : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_in_rep z ∈ V_in ∪
        (φ_tube '' (tubeNeck4D 1 L wScale '' {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
          ‖(euc4ToEuc2Prod w).1‖ < 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1})) ∪
        Set.range D_tgt.disc.framing := fun z hz1 hz2 => by
    have hnorm2 : ‖(euc4ToEuc2Prod (doubleU z)).1‖ = 2 * ‖(euc4ToEuc2Prod z).1‖ := by
      simp only [doubleU, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hv2 : ‖(euc4ToEuc2Prod (doubleU z)).2‖ ≤ 1 := by
      simpa [doubleU, euc4ToEuc2Prod_euc2ProdToEuc4] using hz2
    change F_full (doubleU z) ∈ _
    dsimp only [F_full]
    split_ifs with hle
    · have hw_in : doubleU z ∈ W_in := hWin_sub ⟨by linarith only [hle], hv2⟩
      by_cases hlt1 : ‖(euc4ToEuc2Prod (doubleU z)).1‖ ≤ 1 - δ_in
      · rw [hFgin_inner _ hw_in hlt1]
        right; rw [← D_tgt.flipV_range_eq]
        let p : StandardHandle := (⟨(euc4ToEuc2Prod (doubleU z)).1,
            mem_closedBall_zero_iff.mpr (by linarith only [hlt1, hδin0])⟩,
          ⟨(euc4ToEuc2Prod (doubleU z)).2, mem_closedBall_zero_iff.mpr hv2⟩)
        refine ⟨p, ?_⟩
        rw [← D_tgt.flipV.disc.extMap_eq]
        change D_tgt.flipV.disc.extMap (euc2ProdToEuc4 (euc4ToEuc2Prod (doubleU z))) = _
        rw [euc2ProdToEuc4_euc4ToEuc2Prod]
      · by_cases hle1 : ‖(euc4ToEuc2Prod (doubleU z)).1‖ ≤ 1
        · exact Or.inl (Or.inl (hFgin_V _ (by linarith only [hlt1]) hle1 hv2))
        · have hout := hFgin_out_img.1 _ (by linarith only [hle1]) (by linarith only [hle]) hv2
          rcases hout with ⟨w', ⟨hw'1, hw'2, hw'3⟩, hEqw⟩
          rw [← hEqw]
          refine Or.inl (Or.inr ⟨tubeNeck4D 1 L wScale (halfU w'), ⟨halfU w', ?_, rfl⟩, rfl⟩)
          change 1 / 2 ≤ ‖(euc4ToEuc2Prod (halfU w')).1‖ ∧ ‖(euc4ToEuc2Prod (halfU w')).1‖ < 1 ∧
            ‖(euc4ToEuc2Prod (halfU w')).2‖ ≤ 1
          simp only [halfU, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact ⟨by linarith only [hw'1], by linarith only [hw'2], hw'3⟩
    · refine Or.inl (Or.inr ⟨tubeNeck4D 1 L wScale z, ⟨z, ?_, rfl⟩, ?_⟩)
      · exact ⟨by linarith only [hle, hnorm2], hz1, hz2⟩
      · change φ_tube (tubeNeck4D 1 L wScale z) = φ_tube (tubeNeck4D 1 L wScale (halfU (doubleU z)))
        have hhd : halfU (doubleU z) = z := by
          unfold halfU doubleU; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
        rw [hhd]
  have hFin_rep_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in_rep U_in_rep :=
    hFfull_cd.comp hdoubleU_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hFin_rep_bij : ∀ z ∈ U_in_rep, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in_rep z) ∘ F_in_rep) z) :=
    fun z hz => by
      let e := chartAt Euc4 (F_in_rep z)
      have hcd : ContDiffAt ℝ ∞ (e ∘ F_full) (doubleU z) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (doubleU z)
            (hFfull_cd.contMDiffAt (hWfull_open.mem_nhds hz)))
      change Function.Bijective (fderiv ℝ ((e ∘ F_full) ∘ doubleU) z)
      rw [fderiv_comp z (hcd.differentiableAt (by simp)) (hdoubleU_cd.differentiable (by simp) z)]
      exact (hFfull_bij (doubleU z) hz).comp (hdoubleU_bij z)
  have hFin_rep_agree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_in_rep z = C.disc.extMap (affDisc4D u₀ δ₀ z) := fun z hz1 hz2 => by
    have hnorm2 : ‖(euc4ToEuc2Prod (doubleU z)).1‖ = 2 := by
      simp only [doubleU, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), hz1]; norm_num
    change F_full (doubleU z) = _
    dsimp only [F_full]
    rw [ite_eq_right_iff.mpr (fun h => by linarith only [h, hnorm2])]
    change φ_tube (tubeNeck4D 1 L wScale (halfU (doubleU z))) = _
    have hhd : halfU (doubleU z) = z := by
      unfold halfU doubleU; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
    rw [hhd, hOuter_match z hz1 hz2]
  have hFin_rep_disj_collar : Disjoint
      (F_in_rep '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (C.disc.extMap '' {z : Euc4 | δ₀ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ ∧
        ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ (3 / 2 : ℝ) * δ₀ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    refine ((hVin_disj_Ccollar.union_left hTube_disj_Ccollar).union_left hDtgt_disj_Ccollar).mono_left ?_
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩; exact hFin_rep_lt1_img z hz1 hz2
  have hFin_rep_K : Disjoint
      (F_in_rep '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K := by
    refine ((hVin_K.union_left hTube_K).union_left D_tgt.disc.disjoint_K).mono_left ?_
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩; exact hFin_rep_img z hz1 hz2
  have hFin_rep_bdy : Disjoint
      (F_in_rep '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (Set.range b.map) := by
    refine ((hVin_bdy.union_left hTube_bdy).union_left hDtgt_disj_bdy).mono_left ?_
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩; exact hFin_rep_lt1_img z hz1 hz2
  obtain ⟨_, C', _, _, hC'_out, _, hC'_range⟩ :=
    C.replaceDiscAlongSeam hδ₀ hu₀ hUin_rep_open hVout_open
      (fun z hz => hdouble_mem_Wfull z hz.1 hz.2)
      hC_inj_collar hFin_rep_cd hFin_rep_bij hFin_rep_agree
      hFin_rep_disj_collar hFin_rep_K hFin_rep_bdy hVout_seam hVout_K hVout_bdy
  refine ⟨C', hC'_out, hC'_range.trans ?_⟩
  rintro x ((hx1 | hx2) | ⟨z, ⟨hz1, hz2⟩, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hx1)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hx2)))
  · rcases hFin_rep_img z hz1 hz2 with (h1 | h2) | h3
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3

/-- **Multi-Puncture Smooth 4D Cap-to-Grope Upgrade (`smooth_cap_tube_into_gropes`)**:
Given a `SmoothCap4D b` whose core is embedded outside `m ≥ 1` pairwise disjoint interior discs
`closedBall (c k) (r k) ⊂ OpenD2`, `m` pairwise disjoint height-`(a + 1)` gropes
`G k : SmoothModelGrope4D (b_k k) (a + 1)`, and `m` pairwise disjoint local tubing charts `φ_k`
connecting `∂(closedBall (c k) (r k))` smoothly through `tubeNeck4D 1 (L k) (wScale k)` to
`(b_k k).flipV`, glues all `m` necks onto the punctured cap base and attaches `(G k).flipV` via
`attachHeightAGropesToBase`, producing a literal **`SmoothModelGrope4D b (a + 1)`**!! -/
theorem smooth_cap_tube_into_gropes
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a m : ℕ} (hm : 1 ≤ m)
    (C : SmoothCap4D b)
    (c : Fin m → Euc2) (r : Fin m → ℝ)
    (hr0 : ∀ k, 0 < r k) (hc_in : ∀ k, ‖c k‖ + (3 / 2 : ℝ) * r k < 1)
    (hc_disj : Pairwise fun k₁ k₂ => (3 / 2 : ℝ) * r k₁ + (3 / 2 : ℝ) * r k₂ < ‖c k₁ - c k₂‖)
    (hC_inj_base : Set.InjOn C.disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖}))
    (L wScale : Fin m → ℝ) (hL : ∀ k, 0 < L k) (hw0 : ∀ k, 0 < wScale k)
    (hw : ∀ k, wScale k ≤ tubeMaxWidth)
    (U_tube : Fin m → Set Euc4) (φ_tube : Fin m → Euc4 → M)
    (hUtube_open : ∀ k, IsOpen (U_tube k))
    (hTube_sub : ∀ k, tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_tube k)
    (hφ_cd : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (φ_tube k) (U_tube k))
    (hφ_bij : ∀ k, ∀ w ∈ U_tube k, Function.Bijective (fderiv ℝ (chartAt Euc4 (φ_tube k w) ∘ φ_tube k) w))
    (hφ_inj : ∀ k, Set.InjOn (φ_tube k) (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hOuter_match : ∀ k (z : Euc4), ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      φ_tube k (tubeNeck4D 1 (L k) (wScale k) z) = C.disc.extMap (affDisc4D (c k) (r k) z))
    (b_k : Fin m → FramedDiskBoundary M K)
    (hInner_match : ∀ k (p : attachingRegion),
      (b_k k).flipV.map p =
        φ_tube k (tubeNeck4D 1 (L k) (wScale k)
          (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1))))
    (G : ∀ k : Fin m, SmoothModelGrope4D (b_k k) (a + 1))
    -- Disjointness between base, tubes, grope bodies, grope open caps, and `K`:
    (hTube_K : ∀ k, Disjoint (φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 |
      1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) K)
    (hTube_pw : Pairwise fun k₁ k₂ => Disjoint
      (φ_tube k₁ '' (tubeNeck4D 1 (L k₁) (wScale k₁) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      (φ_tube k₂ '' (tubeNeck4D 1 (L k₂) (wScale k₂) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hTube_disj_base : ∀ k, Disjoint
      (φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin m, r l ≤ ‖(p.1 : Euc2) - c l‖})))
    (hG_pw : Pairwise fun k₁ k₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G k₁)) (SmoothModelGrope4D.bodyCarrier (G k₂)))
    (hG_disj_base : ∀ k, Disjoint (SmoothModelGrope4D.bodyCarrier (G k))
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin m, r l ≤ ‖(p.1 : Euc2) - c l‖})))
    (hG_inter_tube : ∀ k, SmoothModelGrope4D.bodyCarrier (G k) ∩
      (φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) = Set.range (b_k k).map)
    (hG_disj_other_tube : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (SmoothModelGrope4D.bodyCarrier (G k₁))
      (φ_tube k₂ '' (tubeNeck4D 1 (L k₂) (wScale k₂) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hG_openCaps_disj_base : ∀ k, Disjoint (SmoothModelGrope4D.openCapsCarrier (G k))
      (C.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin m, r l ≤ ‖(p.1 : Euc2) - c l‖})))
    (hG_openCaps_disj_tubes : ∀ k₁ k₂, Disjoint (SmoothModelGrope4D.openCapsCarrier (G k₁))
      (φ_tube k₂ '' (tubeNeck4D 1 (L k₂) (wScale k₂) '' {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})))
    (hG_openCaps_disj_bodies : ∀ k₁ k₂, Disjoint (SmoothModelGrope4D.openCapsCarrier (G k₁))
      (SmoothModelGrope4D.bodyCarrier (G k₂)))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_outer_seams : ∀ k, C.disc.extMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - c k‖ = r k ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_amb)
    (hVamb_inner_seams : ∀ k, Set.range (b_k k).map ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K)
    (hVamb_openCaps : ∀ k, Disjoint V_amb (SmoothModelGrope4D.openCapsCarrier (G k))) :
    ∃ G_out : SmoothModelGrope4D b (a + 1),
      SmoothModelGrope4D.bodyCarrier G_out ⊆
        (C.disc.framing '' {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖}) ∪
        (⋃ k : Fin m, φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' {z : Euc4 |
          1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
        (⋃ k : Fin m, SmoothModelGrope4D.bodyCarrier (G k)) ∪ V_amb ∧
      SmoothModelGrope4D.capsCarrier G_out = ⋃ k : Fin m, SmoothModelGrope4D.capsCarrier (G k) ∧
      SmoothModelGrope4D.openCapsCarrier G_out = ⋃ k : Fin m, SmoothModelGrope4D.openCapsCarrier (G k) := by
  classical
  -- Step 1: For each `k : Fin m`, first attach the single flipped grope `(G k).flipV` onto the inner
  -- seam `‖u‖ = 1/2` of the neck `φ_tube k ∘ tubeNeck4D 1 (L k) (wScale k)` via `attachHeightAGropesToBase`
  -- (`m = 1`, `c = 0`, `r = 1/2`)! That turns EACH neck + `G k` into a `SmoothModelGrope4D (b_outer k) (a + 1)`
  -- whose boundary is `C.disc.extMap ∘ affDisc4D (c k) (r k)`!!
  -- Step 2: Then attach all `m` outer-seam gropes onto `C`'s punctured base `{∀ k, r k ≤ ‖u - c k‖}`
  -- in ONE call to `attachHeightAGropesToBase`!!
  -- WHOA: two calls to `attachHeightAGropesToBase` — ZERO duplicate seam-gluing boilerplate!!
  let K_ann : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let tubeImg : Fin m → Set M := fun k => φ_tube k '' (tubeNeck4D 1 (L k) (wScale k) '' K_ann)
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin m, r k ≤ ‖(p.1 : Euc2) - c k‖}
  let baseImg : Set M := C.disc.extMap '' (handleToEuc4 '' P_base)
  let b_outer : Fin m → FramedDiskBoundary M K := fun k =>
    { map := fun p => C.disc.extMap (affDisc4D (c k) (r k) (handleToEuc4 p.1))
      isEmbedding := by
        have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
        have hcl : IsClosed attachingRegion :=
          (isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
        have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hcl.isCompact
        have hcont : Continuous (fun p : attachingRegion =>
            C.disc.extMap (affDisc4D (c k) (r k) (handleToEuc4 p.1))) :=
          C.disc.contMDiff_extMap.continuous.comp
            ((contDiff_affDisc4D (c k) (r k)).continuous.comp
              (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
        refine (hcont.isClosedEmbedding ?_).isEmbedding
        intro p₁ p₂ hEq
        have hmem : ∀ p : attachingRegion,
            affDisc4D (c k) (r k) (handleToEuc4 p.1) ∈ handleToEuc4 '' P_base := fun p => by
          let q : StandardHandle := (⟨c k + r k • p.1.1.1, by
            rw [mem_closedBall_zero_iff]
            calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
              _ = ‖c k‖ + r k := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k),
                  mem_sphere_zero_iff_norm.mp p.2, mul_one]
              _ ≤ 1 := by linarith only [hc_in k, hr0 k]⟩, p.1.2)
          refine ⟨q, fun l => ?_, by simp [affDisc4D, handleToEuc4, q]⟩
          by_cases hlk : l = k
          · subst hlk
            change r l ≤ ‖(c l + r l • p.1.1.1) - c l‖
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          · have hsep := hc_disj hlk
            have htri : ‖c l - c k‖ ≤ ‖(c k + r k • p.1.1.1) - c l‖ + ‖(c k + r k • p.1.1.1) - c k‖ := by
              rw [show c l - c k = ((c k + r k • p.1.1.1) - c k) - ((c k + r k • p.1.1.1) - c l) by abel]
              exact (norm_sub_le _ _).trans (by rw [add_comm])
            have hdk : ‖(c k + r k • p.1.1.1) - c k‖ = r k := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k),
                mem_sphere_zero_iff_norm.mp p.2, mul_one]
            change r l ≤ ‖(c k + r k • p.1.1.1) - c l‖
            linarith only [hsep, htri, hdk, hr0 l, hr0 k]
        have h1 := hC_inj_base (hmem p₁) (hmem p₂) hEq
        have h2 := congrArg (affDisc4DInv (c k) (r k)) h1
        rw [affDisc4D_leftInv (c k) (hr0 k).ne', affDisc4D_leftInv (c k) (hr0 k).ne'] at h2
        exact Subtype.ext (isEmbedding_handleToEuc4.injective h2)
      disjoint_obstacle := C.disc.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩
        let q : StandardHandle := (⟨c k + r k • p.1.1.1, by
          rw [mem_closedBall_zero_iff]
          calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
            _ = ‖c k‖ + r k := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k),
                mem_sphere_zero_iff_norm.mp p.2, mul_one]
            _ ≤ 1 := by linarith only [hc_in k, hr0 k]⟩, p.1.2)
        refine ⟨q, ?_⟩
        rw [← C.disc.extMap_eq]; rfl) }
  -- Step 1: Build pairwise-disjoint neck-extended gropes `G_ext k : SmoothModelGrope4D (b_outer k) (a + 1)`
  -- inside `V_amb` (shrunk per `k` to avoid all other tubes, base, and other grope bodies)!
  have hbk_cpt : ∀ k : Fin m, IsCompact (Set.range (b_k k).map) := fun k => by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed attachingRegion :=
      (isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_range (b_k k).isEmbedding.continuous
  have hbk_pw : Pairwise (Disjoint on fun k : Fin m => Set.range (b_k k).map) := fun k₁ k₂ hne =>
    (hG_pw hne).mono (SmoothModelGrope4D.bdry_subset_bodyCarrier (G k₁))
      (SmoothModelGrope4D.bdry_subset_bodyCarrier (G k₂))
  obtain ⟨U_sep, hUsep_open, hUsep_sub, hUsep_pw⟩ :=
    exists_pairwiseDisjoint_open_nhds_of_compact (fun k => Set.range (b_k k).map) hbk_cpt hbk_pw
  have hKann_cpt : IsCompact K_ann := by
    have hcl : IsClosed K_ann :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hbd : Bornology.IsBounded K_ann := (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod]; ring
      nlinarith only [hsq, norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
        hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hbase_cpt : IsCompact baseImg := by
    have hcl : IsClosed P_base := by
      have hEq : P_base = ⋂ l : Fin m, {p : StandardHandle | r l ≤ ‖(p.1 : Euc2) - c l‖} := by
        ext p; simp [P_base]
      rw [hEq]
      exact isClosed_iInter fun l => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (hcl.isCompact.image isEmbedding_handleToEuc4.continuous).image C.disc.contMDiff_extMap.continuous
  have htube_cpt : ∀ k : Fin m, IsCompact (tubeImg k) := fun k => by
    have hcd : ContinuousOn (tubeNeck4D 1 (L k) (wScale k)) K_ann :=
      (tubeNeck4D_contDiffOn 1 (L k) (wScale k)).continuousOn.mono fun z hz =>
        norm_ne_zero_iff.mp (by linarith only [hz.1])
    exact (hKann_cpt.image_of_continuousOn hcd).image_of_continuousOn
      ((hφ_cd k).continuousOn.mono (hTube_sub k))
  -- Build each `G_ext k : SmoothModelGrope4D (b_outer k) (a + 1)`!
  have hex_Gext : ∀ k : Fin m, ∃ G_ext : SmoothModelGrope4D (b_outer k) (a + 1),
      SmoothModelGrope4D.bodyCarrier G_ext ⊆ tubeImg k ∪ SmoothModelGrope4D.bodyCarrier (G k) ∪
        ((V_amb ∩ U_sep k) \ (baseImg ∪
          (⋃ (l : Fin m) (_ : l ≠ k), tubeImg l) ∪
          (⋃ (l : Fin m) (_ : l ≠ k), SmoothModelGrope4D.bodyCarrier (G l)))) ∧
      SmoothModelGrope4D.capsCarrier G_ext = SmoothModelGrope4D.capsCarrier (G k) ∧
      SmoothModelGrope4D.openCapsCarrier G_ext = SmoothModelGrope4D.openCapsCarrier (G k) := fun k => by
    let F_neck : Euc4 → M := fun z => φ_tube k (tubeNeck4D 1 (L k) (wScale k) z)
    -- Open neighborhood of `K_ann` where `F_neck` is `C^∞` and has bijective `fderiv`!
    let U0 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}
    have hU0_open : IsOpen U0 := isOpen_ne.preimage euc4FstCLM.continuous
    have hcd0 := tubeNeck4D_contDiffOn 1 (L k) (wScale k)
    let U1 : Set Euc4 := U0 ∩ (tubeNeck4D 1 (L k) (wScale k)) ⁻¹' (U_tube k)
    have hU1_open : IsOpen U1 := hcd0.continuousOn.isOpen_inter_preimage hU0_open (hUtube_open k)
    have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k)) z).toLinearMap) U1 := by
      have hfd_cont : ContinuousOn (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k))) U1 :=
        (hcd0.mono inter_subset_left).continuousOn_fderiv_of_isOpen hU1_open (by simp)
      have hmat : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
          Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) := by
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have heval : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
            (T ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
        simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
      have hEq : (fun z => LinearMap.det (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k)) z).toLinearMap) =
          (fun T : Euc4 →L[ℝ] Euc4 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) ∘
            (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k))) := by
        funext z; exact (LinearMap.det_toMatrix _ _).symm
      rw [hEq]; exact hmat.comp_continuousOn hfd_cont
    let U_nk : Set Euc4 := U1 ∩ {z | LinearMap.det (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k)) z).toLinearMap ≠ 0}
    have hUnk_open : IsOpen U_nk := hdet_cont.isOpen_inter_preimage hU1_open isOpen_ne
    have hKann_sub : K_ann ⊆ U_nk := fun z hz => by
      have hz0 : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hz.1])
      refine ⟨⟨hz0, hTube_sub k ⟨z, hz, rfl⟩⟩, ?_⟩
      have hbij := tubeNeck4D_bijective_fderiv zero_lt_one (hL k) (hw0 k) (hw k) hz.1 hz.2.1 hz.2.2
      let eqv := LinearEquiv.ofBijective (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k)) z).toLinearMap hbij
      have hunit : IsUnit (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k)) z).toLinearMap :=
        ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap,
          LinearMap.ext fun x => eqv.apply_symm_apply x,
          LinearMap.ext fun x => eqv.symm_apply_apply x⟩, rfl⟩
      exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    have hFneck_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_neck U_nk :=
      (hφ_cd k).comp ((hcd0.mono fun _ hz => (by exact hz.1.1)).contMDiffOn) (fun _ hz => hz.1.2)
    have hFneck_bij : ∀ z ∈ U_nk, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_neck z) ∘ F_neck) z) := fun z hz => by
      let e := chartAt Euc4 (F_neck z)
      have hφ_at : ContDiffAt ℝ ∞ (e ∘ φ_tube k) (tubeNeck4D 1 (L k) (wScale k) z) :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (tubeNeck4D 1 (L k) (wScale k) z)
            ((hφ_cd k).contMDiffAt ((hUtube_open k).mem_nhds hz.1.2)))
      have ht_at : ContDiffAt ℝ ∞ (tubeNeck4D 1 (L k) (wScale k)) z :=
        (hcd0.mono fun _ hw => (by exact hw.1.1)).contDiffAt (hUnk_open.mem_nhds hz)
      have h1 := hφ_bij k (tubeNeck4D 1 (L k) (wScale k) z) hz.1.2
      obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2)
      have h2_inj : Function.Injective (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k)) z) := fun a b hab => by
        have hEq := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab
        change ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k)) z).toLinearMap) a =
            ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k)) z).toLinearMap) b at hEq
        have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k)) z).toLinearMap = 1 := by
          rw [← hu]; exact Units.inv_mul u
        simpa [hinv] using hEq
      have h2 : Function.Bijective (fderiv ℝ (tubeNeck4D 1 (L k) (wScale k)) z) :=
        ⟨h2_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h2_inj⟩
      change Function.Bijective (fderiv ℝ ((e ∘ φ_tube k) ∘ tubeNeck4D 1 (L k) (wScale k)) z)
      rw [fderiv_comp z (hφ_at.differentiableAt (by simp)) (ht_at.differentiableAt (by simp))]
      exact h1.comp h2
    have hP1_eq : handleToEuc4 '' {p : StandardHandle | ∀ _ : Fin 1, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2) - 0‖} = K_ann := by
      ext z; constructor
      · rintro ⟨p, hp, rfl⟩
        have h1 : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ := by simpa using hp 0
        exact ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using h1,
          by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
          by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h2⟩,
          ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h3⟩), fun _ => by simpa using h1,
          by dsimp [handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    let K_bad : Set M := baseImg ∪ (⋃ (l : Fin m) (_ : l ≠ k), tubeImg l) ∪
      (⋃ (l : Fin m) (_ : l ≠ k), SmoothModelGrope4D.bodyCarrier (G l))
    have hKbad_cl : IsClosed K_bad :=
      ((hbase_cpt.union (isCompact_iUnion fun l => isCompact_iUnion fun _ => htube_cpt l)).union
        (isCompact_iUnion fun l => isCompact_iUnion fun _ => SmoothModelGrope4D.isCompact_bodyCarrier (G l))).isClosed
    let V_k : Set M := (V_amb ∩ U_sep k) \ K_bad
    have hVk_open : IsOpen V_k := (hVamb_open.inter (hUsep_open k)).sdiff hKbad_cl
    have hVk_seam : Set.range (b_k k).flipV.map ⊆ V_k := by
      rw [FramedDiskBoundary.range_flipV]
      refine subset_sdiff.mpr ⟨subset_inter (hVamb_inner_seams k) (hUsep_sub k), ?_⟩
      refine ((hG_disj_base k).mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier (G k)) |>.union_right ?_).union_right ?_
      · refine disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun hne =>
          (hG_disj_other_tube k l hne.symm).mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier (G k))
      · refine disjoint_iUnion_right.mpr fun l => disjoint_iUnion_right.mpr fun hne =>
          (hG_pw hne.symm).mono_left (SmoothModelGrope4D.bdry_subset_bodyCarrier (G k))
    obtain ⟨G_flip, hGflip_body, hGflip_caps, hGflip_open⟩ := SmoothModelGrope4D.flipV (G k)
    obtain ⟨G_ext, hGext_body, hGext_caps, hGext_open⟩ := attachHeightAGropesToBase
      (b := b_outer k) (a := a) (m := 1) le_rfl
      (fun _ => (0 : Euc2)) (fun _ => (1 / 2 : ℝ))
      (fun _ => by norm_num) (fun _ => by norm_num) (fun i₁ i₂ hne => absurd (Subsingleton.elim i₁ i₂) hne)
      F_neck U_nk hUnk_open hFneck_cd hFneck_bij
      (hP1_eq ▸ hKann_sub)
      (hP1_eq ▸ fun z₁ hz₁ z₂ hz₂ hEq => tubeNeck4D_injOn zero_lt_one (hL k) (hw0 k) (hw k) hz₁ hz₂
        (hφ_inj k ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ hEq))
      (hP1_eq ▸ by
        change Disjoint ((φ_tube k ∘ tubeNeck4D 1 (L k) (wScale k)) '' K_ann) K
        rw [Set.image_comp]; exact hTube_K k)
      (fun p => by
        change φ_tube k (tubeNeck4D 1 (L k) (wScale k) (handleToEuc4 p.1)) =
          C.disc.extMap (affDisc4D (c k) (r k) (handleToEuc4 p.1))
        exact hOuter_match k (handleToEuc4 p.1)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_sphere_zero_iff_norm.mp p.2)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2.2))
      (fun _ => (b_k k).flipV)
      (fun _ p => by
        rw [hInner_match k p]
        congr 2; simp [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4])
      (fun _ => G_flip)
      (fun _ => by
        rw [hP1_eq, hGflip_body, FramedDiskBoundary.range_flipV]
        change SmoothModelGrope4D.bodyCarrier (G k) ∩ ((φ_tube k ∘ tubeNeck4D 1 (L k) (wScale k)) '' K_ann) = _
        rw [Set.image_comp]; exact hG_inter_tube k)
      (fun i₁ i₂ hne => absurd (Subsingleton.elim i₁ i₂) hne)
      (fun _ => by
        rw [hP1_eq, hGflip_open]
        change Disjoint _ ((φ_tube k ∘ tubeNeck4D 1 (L k) (wScale k)) '' K_ann)
        rw [Set.image_comp]; exact hG_openCaps_disj_tubes k k)
      (fun _ _ => by rw [hGflip_open, hGflip_body]; exact hG_openCaps_disj_bodies k k)
      V_k hVk_open (fun _ => hVk_seam)
      (hVamb_K.mono_left (sdiff_subset.trans inter_subset_left))
      (fun _ => by rw [hGflip_open]; exact (hVamb_openCaps k).mono_left (sdiff_subset.trans inter_subset_left))
    refine ⟨G_ext, ?_, ?_, ?_⟩
    · refine hGext_body.trans (union_subset (union_subset ?_ (iUnion_subset fun _ => ?_)) subset_union_right)
      · rw [hP1_eq]; change (φ_tube k ∘ tubeNeck4D 1 (L k) (wScale k)) '' K_ann ⊆ _
        rw [Set.image_comp]; exact subset_union_of_subset_left subset_union_left _
      · rw [hGflip_body]; exact subset_union_of_subset_left subset_union_right _
    · rw [hGext_caps, iUnion_const, hGflip_caps]
    · rw [hGext_open, iUnion_const, hGflip_open]
  choose G_ext hGext_body hGext_caps hGext_open using hex_Gext
  -- Step 2: Open neighborhood `U_C` of `handleToEuc4 '' P_base` where `C.disc.extMap` has bijective `fderiv`,
  -- then call `attachHeightAGropesToBase` once on `C.disc.extMap` + `{G_ext k}`!
  have hUC_ex : ∃ U_C : Set Euc4, IsOpen U_C ∧ handleToEuc4 '' P_base ⊆ U_C ∧
      ∀ z ∈ U_C, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := by
    have hpt : ∀ p : StandardHandle, ∃ V : Set Euc4, IsOpen V ∧ handleToEuc4 p ∈ V ∧
        ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z) := fun p => by
      let z₀ := handleToEuc4 p
      let e := chartAt Euc4 (C.disc.extMap z₀)
      let V₀ : Set Euc4 := C.disc.extMap ⁻¹' e.source
      have hV₀_open : IsOpen V₀ := e.open_source.preimage C.disc.contMDiff_extMap.continuous
      have hcd : ContDiffOn ℝ ∞ (e ∘ C.disc.extMap) V₀ :=
        contMDiffOn_iff_contDiffOn.mp
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
            C.disc.contMDiff_extMap.contMDiffOn (fun _ hx => hx))
      have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) V₀ := by
        have hfd_cont : ContinuousOn (fderiv ℝ (e ∘ C.disc.extMap)) V₀ :=
          hcd.continuousOn_fderiv_of_isOpen hV₀_open (by simp)
        have hmat : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) := by
          refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
          have heval : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
              (T ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
          simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
        have hEq : (fun z => LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) =
            (fun T : Euc4 →L[ℝ] Euc4 =>
              Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
                (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) ∘ (fderiv ℝ (e ∘ C.disc.extMap)) := by
          funext z; exact (LinearMap.det_toMatrix _ _).symm
        rw [hEq]; exact hmat.comp_continuousOn hfd_cont
      refine ⟨V₀ ∩ {z | LinearMap.det (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap ≠ 0},
        hdet_cont.isOpen_inter_preimage hV₀_open isOpen_ne, ⟨mem_chart_source Euc4 _, ?_⟩, fun z hz => ?_⟩
      · let eqv := LinearEquiv.ofBijective (fderiv ℝ (e ∘ C.disc.extMap) z₀).toLinearMap (C.bij_fderiv p)
        have hunit : IsUnit (fderiv ℝ (e ∘ C.disc.extMap) z₀).toLinearMap :=
          ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap,
            LinearMap.ext fun x => eqv.apply_symm_apply x,
            LinearMap.ext fun x => eqv.symm_apply_apply x⟩, rfl⟩
        exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
      · obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2)
        have hinj_e : Function.Injective (fderiv ℝ (e ∘ C.disc.extMap) z) := fun a b hab => by
          have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab
          change ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) a =
              ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap) b at h1
          have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ C.disc.extMap) z).toLinearMap = 1 := by
            rw [← hu]; exact Units.inv_mul u
          simpa [hinv] using h1
        have hbij_e : Function.Bijective (fderiv ℝ (e ∘ C.disc.extMap) z) :=
          ⟨hinj_e, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_e⟩
        exact (bijective_fderiv_iff_chart_4d C.disc.contMDiff_extMap.contMDiffAt
          (IsManifold.chart_mem_maximalAtlas _) hz.1).mpr hbij_e
    choose V hV_open hV_mem hV_bij using hpt
    refine ⟨⋃ p : StandardHandle, V p, isOpen_iUnion hV_open,
      fun _ ⟨p, _, hp⟩ => mem_iUnion.mpr ⟨p, hp ▸ hV_mem p⟩, fun z hz => ?_⟩
    rcases mem_iUnion.mp hz with ⟨p, hzp⟩; exact hV_bij p z hzp
  obtain ⟨U_C, hUC_open, hUC_sub, hUC_bij⟩ := hUC_ex
  have hGext_inter_base : ∀ k : Fin m,
      SmoothModelGrope4D.bodyCarrier (G_ext k) ∩ baseImg = Set.range (b_outer k).map := fun k => by
    apply Subset.antisymm
    · rintro x ⟨hxG, hxB⟩
      rcases hGext_body k hxG with (hTube | hGk) | hVk
      · rcases hTube with ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        by_cases hz1 : ‖(euc4ToEuc2Prod z).1‖ < 1
        · exfalso
          exact Set.disjoint_left.mp (hTube_disj_base k)
            ⟨tubeNeck4D 1 (L k) (wScale k) z, ⟨z, ⟨hz.1, hz1, hz.2.2⟩, rfl⟩, rfl⟩ hxB
        · have hz_eq1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := le_antisymm hz.2.1 (le_of_not_gt hz1)
          rw [hOuter_match k z hz_eq1 hz.2.2]
          let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), mem_sphere_zero_iff_norm.mpr hz_eq1⟩
          refine ⟨p, ?_⟩
          change C.disc.extMap (affDisc4D (c k) (r k) (handleToEuc4 p.1)) = C.disc.extMap (affDisc4D (c k) (r k) z)
          have hp : handleToEuc4 p.1 = z := by dsimp [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
          rw [hp]
      · exact False.elim (Set.disjoint_left.mp (hG_disj_base k) hGk hxB)
      · exact False.elim (hVk.2 (Or.inl (Or.inl hxB)))
    · refine subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_ext k)) ?_
      rintro _ ⟨p, rfl⟩
      let q : StandardHandle := (⟨c k + r k • p.1.1.1, by
        rw [mem_closedBall_zero_iff]
        calc ‖c k + r k • p.1.1.1‖ ≤ ‖c k‖ + ‖r k • p.1.1.1‖ := norm_add_le _ _
          _ = ‖c k‖ + r k := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
          _ ≤ 1 := by linarith only [hc_in k, hr0 k]⟩, p.1.2)
      refine ⟨handleToEuc4 q, ⟨q, fun l => ?_, rfl⟩, by simp [b_outer, affDisc4D, handleToEuc4, q]⟩
      by_cases hlk : l = k
      · subst hlk
        change r l ≤ ‖(c l + r l • p.1.1.1) - c l‖
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 l),
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
      · have hsep := hc_disj hlk
        have htri : ‖c l - c k‖ ≤ ‖(c k + r k • p.1.1.1) - c l‖ + ‖(c k + r k • p.1.1.1) - c k‖ := by
          rw [show c l - c k = ((c k + r k • p.1.1.1) - c k) - ((c k + r k • p.1.1.1) - c l) by abel]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        have hdk : ‖(c k + r k • p.1.1.1) - c k‖ = r k := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k),
            mem_sphere_zero_iff_norm.mp p.2, mul_one]
        change r l ≤ ‖(c k + r k • p.1.1.1) - c l‖
        linarith only [hsep, htri, hdk, hr0 l, hr0 k]
  have hGext_pw : Pairwise fun k₁ k₂ : Fin m =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_ext k₁)) (SmoothModelGrope4D.bodyCarrier (G_ext k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hGext_body k₁ hx₁ with (ht1 | hg1) | hv1 <;> rcases hGext_body k₂ hx₂ with (ht2 | hg2) | hv2
    · exact Set.disjoint_left.mp (hTube_pw hne) ht1 ht2
    · exact Set.disjoint_left.mp (hG_disj_other_tube k₂ k₁ hne.symm) hg2 ht1
    · exact hv2.2 (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨k₁, hne, ht1⟩)))
    · exact Set.disjoint_left.mp (hG_disj_other_tube k₁ k₂ hne) hg1 ht2
    · exact Set.disjoint_left.mp (hG_pw hne) hg1 hg2
    · exact hv2.2 (Or.inr (mem_iUnion₂.mpr ⟨k₁, hne, hg1⟩))
    · exact hv1.2 (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨k₂, hne.symm, ht2⟩)))
    · exact hv1.2 (Or.inr (mem_iUnion₂.mpr ⟨k₂, hne.symm, hg2⟩))
    · exact Set.disjoint_left.mp (hUsep_pw hne) hv1.1.2 hv2.1.2
  obtain ⟨G_out, hGout_body, hGout_caps, hGout_open⟩ := attachHeightAGropesToBase
    (b := b) (a := a) (m := m) hm c r hr0
    (fun k => by linarith only [hc_in k, hr0 k])
    (fun k₁ k₂ hne => by linarith only [hc_disj hne, hr0 k₁, hr0 k₂])
    C.disc.extMap U_C hUC_open C.disc.contMDiff_extMap.contMDiffOn hUC_bij
    hUC_sub hC_inj_base
    (C.disc.disjoint_K.mono_left (by rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨p, (C.disc.extMap_eq p).symm⟩))
    (fun p => by rw [C.disc.extMap_eq, C.disc.agrees_boundary])
    b_outer (fun _ _ => rfl) G_ext hGext_inter_base hGext_pw
    (fun k => by rw [hGext_open k]; exact hG_openCaps_disj_base k)
    (fun k₁ k₂ => by
      rw [hGext_open k₁]
      refine ((hG_openCaps_disj_tubes k₁ k₂).union_right (hG_openCaps_disj_bodies k₁ k₂) |>.union_right
        ((hVamb_openCaps k₁).symm.mono_right (sdiff_subset.trans inter_subset_left))).mono_right (hGext_body k₂))
    V_amb hVamb_open
    (fun k => by
      refine Subset.trans ?_ (hVamb_outer_seams k)
      rintro _ ⟨p, rfl⟩
      refine ⟨affDisc4D (c k) (r k) (handleToEuc4 p.1), ?_, rfl⟩
      change ‖(euc4ToEuc2Prod (affDisc4D (c k) (r k) (handleToEuc4 p.1))).1 - c k‖ = r k ∧
        ‖(euc4ToEuc2Prod (affDisc4D (c k) (r k) (handleToEuc4 p.1))).2‖ ≤ 1
      simp only [affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
        norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), mem_sphere_zero_iff_norm.mp p.2, mul_one]
      exact ⟨trivial, mem_closedBall_zero_iff.mp p.1.2.2⟩)
    hVamb_K (fun k => by rw [hGext_open k]; exact hVamb_openCaps k)
  refine ⟨G_out, ?_, ?_, ?_⟩
  · refine hGout_body.trans (union_subset (union_subset ?_ (iUnion_subset fun k => ?_)) subset_union_right)
    · have hEq : C.disc.extMap '' (handleToEuc4 '' P_base) = C.disc.framing '' P_base := by
        ext x; constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (C.disc.extMap_eq p).symm⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, C.disc.extMap_eq p⟩
      rw [hEq]; exact subset_union_of_subset_left (subset_union_of_subset_left subset_union_left _) _
    · refine (hGext_body k).trans (union_subset (union_subset ?_ ?_) ?_)
      · exact (subset_iUnion tubeImg k).trans (subset_union_of_subset_left (subset_union_of_subset_left subset_union_right _) _)
      · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G l)) k).trans (subset_union_of_subset_left subset_union_right _)
      · exact (sdiff_subset.trans inter_subset_left).trans subset_union_right
  · rw [hGout_caps]; simp only [hGext_caps]
  · rw [hGout_open]; simp only [hGext_open]

end Smooth4DTubing

/-! ## Part 3 — Compactly Supported 4D Ambient Bump Translations -/

section AmbientBumpTranslation4D

/-- Smooth 4D box bump supported strictly in `Metric.ball c r` (using `(cᵢ - r/2, cᵢ + r/2)^4`),
equal to `1` on `[cᵢ - r/6, cᵢ + r/6]^4`! -/
def boxBump4D (c : Euc4) (r : ℝ) (z : Euc4) : ℝ :=
  smoothBoxBump1D (c 0 - r / 2) (c 0 + r / 2) (z 0) *
  smoothBoxBump1D (c 1 - r / 2) (c 1 + r / 2) (z 1) *
  smoothBoxBump1D (c 2 - r / 2) (c 2 + r / 2) (z 2) *
  smoothBoxBump1D (c 3 - r / 2) (c 3 + r / 2) (z 3)

lemma contDiff_boxBump4D (c : Euc4) (r : ℝ) : ContDiff ℝ ∞ (boxBump4D c r) := by
  unfold boxBump4D
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => smoothBoxBump1D (c i - r / 2) (c i + r / 2) (z i)) :=
    fun i => (contDiff_smoothBoxBump1D _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (((hc 0).mul (hc 1)).mul (hc 2)).mul (hc 3)

lemma boxBump4D_eq_zero_of_not_mem_ball {c : Euc4} {r : ℝ} (hr : 0 < r) {z : Euc4}
    (hz : z ∉ Metric.ball c r) : boxBump4D c r z = 0 := by
  unfold boxBump4D
  have hnot_all : ¬ (∀ i : Fin 4, z i ∈ Set.Ioo (c i - r / 2) (c i + r / 2)) := by
    intro hall
    apply hz
    rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖z - c‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have hcoord : ∀ i : Fin 4, (z i - c i) ^ 2 < (r / 2) ^ 2 := fun i => by
        have habs : |z i - c i| < r / 2 := abs_lt.mpr ⟨by linarith only [(hall i).1], by linarith only [(hall i).2]⟩
        rw [← sq_abs]; exact (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mpr habs
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      linarith only [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
    nlinarith only [hsq, norm_nonneg (z - c), hr]
  push Not at hnot_all
  obtain ⟨i, hi⟩ := hnot_all
  have h0 : smoothBoxBump1D (c i - r / 2) (c i + r / 2) (z i) = 0 :=
    smoothBoxBump1D_eq_zero_of_not_mem (by linarith only [hr]) hi
  fin_cases i
  · change smoothBoxBump1D (c 0 - r / 2) (c 0 + r / 2) (z 0) = 0 at h0; simp [h0]
  · change smoothBoxBump1D (c 1 - r / 2) (c 1 + r / 2) (z 1) = 0 at h0; simp [h0]
  · change smoothBoxBump1D (c 2 - r / 2) (c 2 + r / 2) (z 2) = 0 at h0; simp [h0]
  · change smoothBoxBump1D (c 3 - r / 2) (c 3 + r / 2) (z 3) = 0 at h0; simp [h0]

lemma boxBump4D_eq_one_on_core {c : Euc4} {r : ℝ} (hr : 0 < r) {z : Euc4}
    (hz : ∀ i : Fin 4, |z i - c i| ≤ r / 6) : boxBump4D c r z = 1 := by
  unfold boxBump4D
  have h1 : ∀ i : Fin 4, smoothBoxBump1D (c i - r / 2) (c i + r / 2) (z i) = 1 := fun i =>
    smoothBoxBump1D_eq_one_of_mem (by linarith only [hr])
      (by linarith only [(abs_le.mp (hz i)).1, hr])
      (by linarith only [(abs_le.mp (hz i)).2, hr])
  rw [h1 0, h1 1, h1 2, h1 3]; ring

/-- Compactly supported 4D ambient bump translation `z ↦ z + boxBump4D c r z • v`. -/
def ambientBumpShift4D (c : Euc4) (r : ℝ) (v : Euc4) (z : Euc4) : Euc4 :=
  z + boxBump4D c r z • v

lemma contDiff_ambientBumpShift4D (c : Euc4) (r : ℝ) (v : Euc4) :
    ContDiff ℝ ∞ (ambientBumpShift4D c r v) :=
  contDiff_id.add ((contDiff_boxBump4D c r).smul contDiff_const)

lemma ambientBumpShift4D_eq_id_outside {c : Euc4} {r : ℝ} (hr : 0 < r) (v : Euc4) {z : Euc4}
    (hz : z ∉ Metric.ball c r) : ambientBumpShift4D c r v z = z := by
  unfold ambientBumpShift4D; rw [boxBump4D_eq_zero_of_not_mem_ball hr hz, zero_smul, add_zero]

/-- For small enough `‖v‖`, `ambientBumpShift4D c r v` is a global `C^∞` diffeomorphism of `Euc4`! -/
theorem ambientBumpShift4D_is_diffeo (c : Euc4) {r : ℝ} (hr : 0 < r) :
    ∃ δ_v : ℝ, 0 < δ_v ∧ ∀ v : Euc4, ‖v‖ < δ_v →
      Function.Bijective (ambientBumpShift4D c r v) ∧
      ∀ z : Euc4, Function.Bijective (fderiv ℝ (ambientBumpShift4D c r v) z) := by
  have hcd := contDiff_boxBump4D c r
  have hfd_cont : Continuous (fderiv ℝ (boxBump4D c r)) :=
    hcd.continuous_fderiv (by simp)
  obtain ⟨B, hB⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn hfd_cont.continuousOn
  let M : ℝ := max 1 B
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hnorm_le : ∀ z : Euc4, ‖fderiv ℝ (boxBump4D c r) z‖ ≤ M := fun z => by
    by_cases hz : z ∈ Metric.closedBall c r
    · exact (hB z hz).trans (le_max_right _ _)
    · have hopen : IsOpen (Metric.closedBall c r)ᶜ := Metric.isClosed_closedBall.isOpen_compl
      have hev : boxBump4D c r =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hz) fun w hw =>
          boxBump4D_eq_zero_of_not_mem_ball hr fun hb => hw (Metric.ball_subset_closedBall hb)
      rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ)]; simp [hM_pos.le]
  refine ⟨1 / (2 * M), by positivity, fun v hv => ?_⟩
  have hlip : ∀ z₁ z₂ : Euc4, ‖(boxBump4D c r z₁ • v) - (boxBump4D c r z₂ • v)‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := boxBump4D c r) (s := Set.univ) (C := M)
      (fun x _ => hcd.differentiable (by simp) x)
      (fun x _ => hnorm_le x) convex_univ (mem_univ z₂) (mem_univ z₁)
    rw [Real.norm_eq_abs] at hmv
    have h1 : |boxBump4D c r z₁ - boxBump4D c r z₂| * ‖v‖ ≤ (M * ‖z₁ - z₂‖) * (1 / (2 * M)) :=
      mul_le_mul hmv hv.le (norm_nonneg v) (by positivity)
    have h2 : (M * ‖z₁ - z₂‖) * (1 / (2 * M)) = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
      field_simp [hM_pos.ne']
    linarith only [h1, h2]
  have hinj : Function.Injective (ambientBumpShift4D c r v) := by
    intro z₁ z₂ hEq
    have hsub : z₁ - z₂ = (boxBump4D c r z₂ • v) - (boxBump4D c r z₁ • v) := by
      unfold ambientBumpShift4D at hEq
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using hEq)
    have hn : ‖z₁ - z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
      calc ‖z₁ - z₂‖ = ‖(boxBump4D c r z₂ • v) - (boxBump4D c r z₁ • v)‖ := by rw [hsub]
        _ ≤ (1 / 2 : ℝ) * ‖z₂ - z₁‖ := hlip z₂ z₁
        _ = (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by rw [norm_sub_rev]
    have h0 : ‖z₁ - z₂‖ = 0 := by linarith only [hn, norm_nonneg (z₁ - z₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hsurj : Function.Surjective (ambientBumpShift4D c r v) := by
    intro y
    -- Banach fixed point for `T(z) = y - boxBump4D c r z • v` (1/2-contraction on complete `Euc4`)!
    let T : Euc4 → Euc4 := fun z => y - boxBump4D c r z • v
    have hT_contr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) T := by
      refine ⟨show (1 / 2 : ℝ) < 1 by norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
      change dist (y - boxBump4D c r z₁ • v) (y - boxBump4D c r z₂ • v) ≤ (1 / 2 : ℝ) * dist z₁ z₂
      rw [dist_eq_norm, dist_eq_norm, show (y - boxBump4D c r z₁ • v) - (y - boxBump4D c r z₂ • v) =
          (boxBump4D c r z₂ • v) - (boxBump4D c r z₁ • v) by abel]
      exact (hlip z₂ z₁).trans (by rw [norm_sub_rev])
    obtain ⟨z, hz_fix, -, -⟩ := hT_contr.exists_fixedPoint 0 (by simp)
    refine ⟨z, ?_⟩
    have h1 : y - boxBump4D c r z • v = z := hz_fix
    unfold ambientBumpShift4D
    have h2 := congrArg (fun w => w + boxBump4D c r z • v) h1
    simpa [sub_add_cancel] using h2.symm
  refine ⟨⟨hinj, hsurj⟩, fun z => ?_⟩
  have hfd_inj : Function.Injective (fderiv ℝ (ambientBumpShift4D c r v) z) := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have hfd_eq : fderiv ℝ (ambientBumpShift4D c r v) z ξ =
        ξ + (fderiv ℝ (boxBump4D c r) z ξ) • v := by
      have h1 : HasFDerivAt (fun w => boxBump4D c r w • v)
          ((fderiv ℝ (boxBump4D c r) z).smulRight v) z :=
        (hcd.differentiable (by simp) z).hasFDerivAt.smul_const v
      have h2 : HasFDerivAt (ambientBumpShift4D c r v)
          ((ContinuousLinearMap.id ℝ Euc4) + (fderiv ℝ (boxBump4D c r) z).smulRight v) z :=
        (hasFDerivAt_id z).add h1
      rw [h2.fderiv]; rfl
    rw [hfd_eq] at hξ
    have hneg : ξ = -((fderiv ℝ (boxBump4D c r) z ξ) • v) := eq_neg_of_add_eq_zero_left hξ
    have hnorm_eq : ‖ξ‖ = ‖(fderiv ℝ (boxBump4D c r) z ξ) • v‖ := by
      conv_lhs => rw [hneg]
      exact norm_neg _
    have hnorm_ξ : ‖ξ‖ ≤ (1 / 2 : ℝ) * ‖ξ‖ := by
      calc ‖ξ‖ = ‖(fderiv ℝ (boxBump4D c r) z ξ) • v‖ := hnorm_eq
        _ = ‖fderiv ℝ (boxBump4D c r) z ξ‖ * ‖v‖ := norm_smul _ _
        _ ≤ (‖fderiv ℝ (boxBump4D c r) z‖ * ‖ξ‖) * (1 / (2 * M)) :=
          mul_le_mul (ContinuousLinearMap.le_opNorm _ _) hv.le (norm_nonneg v) (by positivity)
        _ ≤ (M * ‖ξ‖) * (1 / (2 * M)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hnorm_le z) (norm_nonneg ξ)) (by positivity)
        _ = (1 / 2 : ℝ) * ‖ξ‖ := by field_simp [hM_pos.ne']
    exact norm_eq_zero.mp (by linarith only [hnorm_ξ, norm_nonneg ξ])
  exact ⟨hfd_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hfd_inj⟩

end AmbientBumpTranslation4D

end Poincare4DModern.Core
