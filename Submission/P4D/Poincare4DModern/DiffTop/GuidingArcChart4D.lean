import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.CompactSubmanifoldTube
import Submission.P4D.Poincare4DModern.DiffTop.Smooth4DApproximation
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldTransversality4D
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth 4D Guiding-Arc Tubular Charts & Generic Embedded Arcs Avoiding 2D Traces

This module provides two core unconditional 4D smooth differential-topology engines used across
Pillar 1 (BKKPR Ch. 15–17 finger moves, ambient dual tubing, Clifford tori, and parallel push-offs)
and Pillar 2 (middle-level 4D Whitney arcs and handle slides on `M_{5/2}`):

1. **Part 1 — Global Smooth 4D Tubular Chart Along ANY Smooth Embedded Arc (`exists_smoothChart4D_along_embedded_arc`)**:
   - Builds a smooth orthonormal 3-frame `ν : Fin 3 → ℝ → Euc T.N` normal to `γ'` inside
     `T_{γ(t)} Φ(M)` along any smooth embedded arc `γ : [a, b] ↪ U ⊆ M⁴ \ K`, via 1D orthogonal
     projection `Q(t)` + continuous piecewise Gram–Schmidt + `exists_smooth_approx_euc_compact` +
     smooth 3-vector Gram–Schmidt.
   - Constructs a global `C^∞` diffeomorphism `E : Ω ≃ₜ E '' Ω ⊆ U` via `CompactSubmanifoldTube`
     and packages it as a single maximal-atlas **`SmoothChart4D M K`** whose `imgBall ⊆ U` and
     whose `e.symm` sends the straight segment `t ↦ (t, 0, 0, 0)` (`t ∈ [a₀, b₀]`) identically onto
     `γ(t)`.

2. **Part 2 — Smooth Embedded Arc in Any Open `U ⊆ M⁴` Avoiding Any Closed `IsSmooth2DTrace Z`**:
   - Upgrades any continuous path `α : Path p q` inside `U` (`p ≠ q`, `p, q ∉ Z`) to a smooth
     embedded arc `γ : [-δ, 1 + δ] ↪ U \ Z` fixing `p, q`, via `exists_rel_smooth_approx_manifold`
     and three direct Sard-dimension perturbations (`1 < 4` immersion, `2 < 4` injectivity,
     `3 < 4` 2D-trace avoidance).
   - Combines Parts 1 and 2 into **`exists_smoothChart4D_joining_points_avoiding_2d_trace_4d`**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Part 1 — Smooth 3-Vector Gram–Schmidt & Global Tubular Chart Along a Smooth Embedded Arc -/

section SmoothArcTubularChart4D

/-- Explicit 3-vector Gram–Schmidt orthonormalization in `Euc N`. -/
private def gs3E0 {N : ℕ} (w : Fin 3 → Euc N) : Euc N :=
  ‖w 0‖⁻¹ • w 0

private def gs3V1 {N : ℕ} (w : Fin 3 → Euc N) : Euc N :=
  w 1 - ⟪gs3E0 w, w 1⟫ • gs3E0 w

private def gs3E1 {N : ℕ} (w : Fin 3 → Euc N) : Euc N :=
  ‖gs3V1 w‖⁻¹ • gs3V1 w

private def gs3V2 {N : ℕ} (w : Fin 3 → Euc N) : Euc N :=
  w 2 - ⟪gs3E0 w, w 2⟫ • gs3E0 w - ⟪gs3E1 w, w 2⟫ • gs3E1 w

private def gs3E2 {N : ℕ} (w : Fin 3 → Euc N) : Euc N :=
  ‖gs3V2 w‖⁻¹ • gs3V2 w

private def gs3 {N : ℕ} (w : Fin 3 → Euc N) : Fin 3 → Euc N
  | 0 => gs3E0 w
  | 1 => gs3E1 w
  | 2 => gs3E2 w

private lemma norm_inv_smul_sub_unit {N : ℕ} {x u : Euc N} (hu : ‖u‖ = 1) {δ : ℝ}
    (hδ : ‖x - u‖ < δ) (hδ1 : δ < 1) :
    0 < ‖x‖ ∧ ‖‖x‖⁻¹ • x - u‖ < 2 * δ := by
  have h1 : 1 - δ < ‖x‖ := by
    have := norm_sub_norm_le u x
    rw [hu, norm_sub_rev] at this; linarith
  have hpos : 0 < ‖x‖ := by linarith
  refine ⟨hpos, ?_⟩
  have hEq : ‖x‖⁻¹ • x - u = (x - u) + (‖x‖⁻¹ - 1) • x := by
    rw [sub_smul, one_smul]; abel
  have hnorm2 : ‖(‖x‖⁻¹ - 1) • x‖ = |1 - ‖x‖| := by
    rw [norm_smul, Real.norm_eq_abs]
    have hm : (‖x‖⁻¹ - 1) * ‖x‖ = 1 - ‖x‖ := by field_simp [hpos.ne']
    calc |‖x‖⁻¹ - 1| * ‖x‖ = |‖x‖⁻¹ - 1| * |‖x‖| := by rw [abs_of_pos hpos]
      _ = |(‖x‖⁻¹ - 1) * ‖x‖| := (abs_mul _ _).symm
      _ = |1 - ‖x‖| := by rw [hm]
  have habs : |1 - ‖x‖| < δ := by
    rw [abs_lt]; constructor
    · have := norm_sub_norm_le x u; rw [hu] at this; linarith
    · linarith
  calc ‖‖x‖⁻¹ • x - u‖ = ‖(x - u) + (‖x‖⁻¹ - 1) • x‖ := by rw [hEq]
    _ ≤ ‖x - u‖ + ‖(‖x‖⁻¹ - 1) • x‖ := norm_add_le _ _
    _ = ‖x - u‖ + |1 - ‖x‖| := by rw [hnorm2]
    _ < 2 * δ := by linarith

/-- Explicit quantitative non-vanishing & orthonormality of `gs3 w` whenever `w` is within `1 / 32`
of any orthonormal triple `o : Fin 3 → Euc N`! -/
private lemma gs3_spec {N : ℕ} {w o : Fin 3 → Euc N}
    (ho : ∀ i j : Fin 3, ⟪o i, o j⟫ = if i = j then 1 else 0)
    (hw : ∀ i : Fin 3, ‖w i - o i‖ < 1 / 32) :
    0 < ‖w 0‖ ∧ 0 < ‖gs3V1 w‖ ∧ 0 < ‖gs3V2 w‖ ∧
    (∀ i j : Fin 3, ⟪gs3 w i, gs3 w j⟫ = if i = j then 1 else 0) := by
  have ho_norm : ∀ i : Fin 3, ‖o i‖ = 1 := fun i => by
    have hsq : ‖o i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, ho i i]; simp
    nlinarith [norm_nonneg (o i)]
  have hw_le : ∀ i : Fin 3, ‖w i‖ < 33 / 32 := fun i => by
    have := norm_sub_norm_le (w i) (o i); rw [ho_norm i] at this; linarith [hw i]
  have ⟨hw0_pos, he0_close⟩ := norm_inv_smul_sub_unit (ho_norm 0) (hw 0) (by norm_num)
  change ‖gs3E0 w - o 0‖ < 2 * (1 / 32 : ℝ) at he0_close
  have he0_norm : ‖gs3E0 w‖ = 1 := by
    dsimp only [gs3E0]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hw0_pos.ne']
  have hc01 : |⟪gs3E0 w, w 1⟫| < 1 / 8 := by
    have hsplit : ⟪gs3E0 w, w 1⟫ = ⟪gs3E0 w - o 0, w 1⟫ + ⟪o 0, w 1 - o 1⟫ := by
      rw [inner_sub_left, inner_sub_right, ho 0 1]; simp
    rw [hsplit]
    have h1 : |⟪gs3E0 w - o 0, w 1⟫| ≤ ‖gs3E0 w - o 0‖ * ‖w 1‖ := abs_real_inner_le_norm _ _
    have h2 : |⟪o 0, w 1 - o 1⟫| ≤ ‖o 0‖ * ‖w 1 - o 1‖ := abs_real_inner_le_norm _ _
    rw [ho_norm 0, one_mul] at h2
    have hmul : ‖gs3E0 w - o 0‖ * ‖w 1‖ < (2 * (1 / 32 : ℝ)) * (33 / 32) := by
      nlinarith [he0_close, hw_le 1, norm_nonneg (gs3E0 w - o 0), norm_nonneg (w 1)]
    calc |⟪gs3E0 w - o 0, w 1⟫ + ⟪o 0, w 1 - o 1⟫|
        ≤ |⟪gs3E0 w - o 0, w 1⟫| + |⟪o 0, w 1 - o 1⟫| := abs_add_le _ _
      _ < 1 / 8 := by linarith [hw 1]
  have hv1_close : ‖gs3V1 w - o 1‖ < 5 / 32 := by
    have hEq : gs3V1 w - o 1 = (w 1 - o 1) - ⟪gs3E0 w, w 1⟫ • gs3E0 w := by
      dsimp only [gs3V1]; abel
    rw [hEq]
    calc ‖(w 1 - o 1) - ⟪gs3E0 w, w 1⟫ • gs3E0 w‖
        ≤ ‖w 1 - o 1‖ + ‖⟪gs3E0 w, w 1⟫ • gs3E0 w‖ := norm_sub_le _ _
      _ = ‖w 1 - o 1‖ + |⟪gs3E0 w, w 1⟫| := by rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
      _ < 5 / 32 := by linarith [hw 1]
  have ⟨hv1_pos, he1_close⟩ := norm_inv_smul_sub_unit (ho_norm 1) hv1_close (by norm_num)
  change ‖gs3E1 w - o 1‖ < 2 * (5 / 32 : ℝ) at he1_close
  have he1_norm : ‖gs3E1 w‖ = 1 := by
    dsimp only [gs3E1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hv1_pos.ne']
  have hc02 : |⟪gs3E0 w, w 2⟫| < 1 / 8 := by
    have hsplit : ⟪gs3E0 w, w 2⟫ = ⟪gs3E0 w - o 0, w 2⟫ + ⟪o 0, w 2 - o 2⟫ := by
      rw [inner_sub_left, inner_sub_right, ho 0 2]; simp
    rw [hsplit]
    have h1 : |⟪gs3E0 w - o 0, w 2⟫| ≤ ‖gs3E0 w - o 0‖ * ‖w 2‖ := abs_real_inner_le_norm _ _
    have h2 : |⟪o 0, w 2 - o 2⟫| ≤ ‖o 0‖ * ‖w 2 - o 2‖ := abs_real_inner_le_norm _ _
    rw [ho_norm 0, one_mul] at h2
    have hmul : ‖gs3E0 w - o 0‖ * ‖w 2‖ < (2 * (1 / 32 : ℝ)) * (33 / 32) := by
      nlinarith [he0_close, hw_le 2, norm_nonneg (gs3E0 w - o 0), norm_nonneg (w 2)]
    calc |⟪gs3E0 w - o 0, w 2⟫ + ⟪o 0, w 2 - o 2⟫|
        ≤ |⟪gs3E0 w - o 0, w 2⟫| + |⟪o 0, w 2 - o 2⟫| := abs_add_le _ _
      _ < 1 / 8 := by linarith [hw 2]
  have hc12 : |⟪gs3E1 w, w 2⟫| < 3 / 8 := by
    have hsplit : ⟪gs3E1 w, w 2⟫ = ⟪gs3E1 w - o 1, w 2⟫ + ⟪o 1, w 2 - o 2⟫ := by
      rw [inner_sub_left, inner_sub_right, ho 1 2]; simp
    rw [hsplit]
    have h1 : |⟪gs3E1 w - o 1, w 2⟫| ≤ ‖gs3E1 w - o 1‖ * ‖w 2‖ := abs_real_inner_le_norm _ _
    have h2 : |⟪o 1, w 2 - o 2⟫| ≤ ‖o 1‖ * ‖w 2 - o 2‖ := abs_real_inner_le_norm _ _
    rw [ho_norm 1, one_mul] at h2
    have hmul : ‖gs3E1 w - o 1‖ * ‖w 2‖ < (2 * (5 / 32 : ℝ)) * (33 / 32) := by
      nlinarith [he1_close, hw_le 2, norm_nonneg (gs3E1 w - o 1), norm_nonneg (w 2)]
    calc |⟪gs3E1 w - o 1, w 2⟫ + ⟪o 1, w 2 - o 2⟫|
        ≤ |⟪gs3E1 w - o 1, w 2⟫| + |⟪o 1, w 2 - o 2⟫| := abs_add_le _ _
      _ < 3 / 8 := by linarith [hw 2]
  have hv2_close : ‖gs3V2 w - o 2‖ < 17 / 32 := by
    have hEq : gs3V2 w - o 2 =
        ((w 2 - o 2) - ⟪gs3E0 w, w 2⟫ • gs3E0 w) - ⟪gs3E1 w, w 2⟫ • gs3E1 w := by
      dsimp only [gs3V2]; abel
    rw [hEq]
    calc ‖((w 2 - o 2) - ⟪gs3E0 w, w 2⟫ • gs3E0 w) - ⟪gs3E1 w, w 2⟫ • gs3E1 w‖
        ≤ ‖(w 2 - o 2) - ⟪gs3E0 w, w 2⟫ • gs3E0 w‖ + ‖⟪gs3E1 w, w 2⟫ • gs3E1 w‖ := norm_sub_le _ _
      _ ≤ (‖w 2 - o 2‖ + ‖⟪gs3E0 w, w 2⟫ • gs3E0 w‖) + ‖⟪gs3E1 w, w 2⟫ • gs3E1 w‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖w 2 - o 2‖ + |⟪gs3E0 w, w 2⟫| + |⟪gs3E1 w, w 2⟫| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0_norm, he1_norm,
            mul_one, mul_one]
      _ < 17 / 32 := by linarith [hw 2]
  have ⟨hv2_pos, _⟩ := norm_inv_smul_sub_unit (ho_norm 2) hv2_close (by norm_num)
  have he2_norm : ‖gs3E2 w‖ = 1 := by
    dsimp only [gs3E2]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hv2_pos.ne']
  have h00 : ⟪gs3E0 w, gs3E0 w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he0_norm]; norm_num
  have h11 : ⟪gs3E1 w, gs3E1 w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1_norm]; norm_num
  have h22 : ⟪gs3E2 w, gs3E2 w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he2_norm]; norm_num
  have h01 : ⟪gs3E0 w, gs3E1 w⟫ = 0 := by
    dsimp only [gs3E1, gs3V1]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, h00]; ring
  have h02 : ⟪gs3E0 w, gs3E2 w⟫ = 0 := by
    dsimp only [gs3E2, gs3V2]
    rw [inner_smul_right, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      h00, h01]; ring
  have h12 : ⟪gs3E1 w, gs3E2 w⟫ = 0 := by
    dsimp only [gs3E2, gs3V2]
    rw [inner_smul_right, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      real_inner_comm (gs3E0 w) (gs3E1 w), h01, h11]; ring
  refine ⟨hw0_pos, hv1_pos, hv2_pos, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp only [gs3]
  · simpa only [↓reduceIte] using h00
  · simp [h01]
  · simp [h02]
  · rw [real_inner_comm]; simp [h01]
  · simpa only [↓reduceIte] using h11
  · simp [h12]
  · rw [real_inner_comm]; simp [h02]
  · rw [real_inner_comm]; simp [h12]
  · simpa only [↓reduceIte] using h22

private lemma gs3_of_orthonormal {N : ℕ} {o : Fin 3 → Euc N}
    (ho : ∀ i j : Fin 3, ⟪o i, o j⟫ = if i = j then 1 else 0) (i : Fin 3) :
    gs3 o i = o i := by
  have ho_norm : ∀ j : Fin 3, ‖o j‖ = 1 := fun j => by
    have hsq : ‖o j‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, ho j j]; simp
    nlinarith [norm_nonneg (o j)]
  have he0 : gs3E0 o = o 0 := by dsimp only [gs3E0]; rw [ho_norm 0, inv_one, one_smul]
  have hv1 : gs3V1 o = o 1 := by
    dsimp only [gs3V1]; rw [he0, ho 0 1]; simp
  have he1 : gs3E1 o = o 1 := by dsimp only [gs3E1]; rw [hv1, ho_norm 1, inv_one, one_smul]
  have hv2 : gs3V2 o = o 2 := by
    dsimp only [gs3V2]; rw [he0, he1, ho 0 2, ho 1 2]; simp
  have he2 : gs3E2 o = o 2 := by dsimp only [gs3E2]; rw [hv2, ho_norm 2, inv_one, one_smul]
  fin_cases i
  · exact he0
  · exact he1
  · exact he2

private lemma gs3_mem_subspace {N : ℕ} {P : Euc N →L[ℝ] Euc N}
    {w : Fin 3 → Euc N} (hw : ∀ i, P (w i) = w i) (i : Fin 3) :
    P (gs3 w i) = gs3 w i := by
  have he0 : P (gs3E0 w) = gs3E0 w := by
    dsimp only [gs3E0]; rw [map_smul, hw 0]
  have hv1 : P (gs3V1 w) = gs3V1 w := by
    dsimp only [gs3V1]; rw [map_sub, hw 1, map_smul, he0]
  have he1 : P (gs3E1 w) = gs3E1 w := by
    dsimp only [gs3E1]; rw [map_smul, hv1]
  have hv2 : P (gs3V2 w) = gs3V2 w := by
    dsimp only [gs3V2]; rw [map_sub, map_sub, hw 2, map_smul, he0, map_smul, he1]
  have he2 : P (gs3E2 w) = gs3E2 w := by
    dsimp only [gs3E2]; rw [map_smul, hv2]
  fin_cases i
  · exact he0
  · exact he1
  · exact he2

private lemma continuousOn_gs3 {N : ℕ} {s : Set ℝ} {w : Fin 3 → ℝ → Euc N}
    (hw_cont : ∀ i, ContinuousOn (w i) s)
    (hpos : ∀ t ∈ s, 0 < ‖w 0 t‖ ∧ 0 < ‖gs3V1 (fun i => w i t)‖ ∧ 0 < ‖gs3V2 (fun i => w i t)‖)
    (i : Fin 3) :
    ContinuousOn (fun t => gs3 (fun j => w j t) i) s := by
  have he0 : ContinuousOn (fun t => gs3E0 (fun j => w j t)) s :=
    ((hw_cont 0).norm.inv₀ fun t ht => (hpos t ht).1.ne').smul (hw_cont 0)
  have hv1 : ContinuousOn (fun t => gs3V1 (fun j => w j t)) s :=
    (hw_cont 1).sub ((ContinuousOn.inner (𝕜 := ℝ) he0 (hw_cont 1)).smul he0)
  have he1 : ContinuousOn (fun t => gs3E1 (fun j => w j t)) s :=
    (hv1.norm.inv₀ fun t ht => (hpos t ht).2.1.ne').smul hv1
  have hv2 : ContinuousOn (fun t => gs3V2 (fun j => w j t)) s :=
    ((hw_cont 2).sub ((ContinuousOn.inner (𝕜 := ℝ) he0 (hw_cont 2)).smul he0)).sub
      ((ContinuousOn.inner (𝕜 := ℝ) he1 (hw_cont 2)).smul he1)
  have he2 : ContinuousOn (fun t => gs3E2 (fun j => w j t)) s :=
    (hv2.norm.inv₀ fun t ht => (hpos t ht).2.2.ne').smul hv2
  fin_cases i
  · exact he0
  · exact he1
  · exact he2

private lemma contDiffAt_gs3 {N : ℕ} {t₀ : ℝ} {w : Fin 3 → ℝ → Euc N}
    (hw_cd : ∀ i, ContDiffAt ℝ ∞ (w i) t₀)
    (h0 : 0 < ‖w 0 t₀‖)
    (h1 : 0 < ‖gs3V1 (fun i => w i t₀)‖)
    (h2 : 0 < ‖gs3V2 (fun i => w i t₀)‖)
    (i : Fin 3) :
    ContDiffAt ℝ ∞ (fun t => gs3 (fun j => w j t) i) t₀ := by
  have he0 : ContDiffAt ℝ ∞ (fun t => gs3E0 (fun j => w j t)) t₀ :=
    (((hw_cd 0).norm ℝ (norm_pos_iff.mp h0)).inv h0.ne').smul (hw_cd 0)
  have hv1 : ContDiffAt ℝ ∞ (fun t => gs3V1 (fun j => w j t)) t₀ :=
    (hw_cd 1).sub ((he0.inner ℝ (hw_cd 1)).smul he0)
  have he1 : ContDiffAt ℝ ∞ (fun t => gs3E1 (fun j => w j t)) t₀ :=
    ((hv1.norm ℝ (norm_pos_iff.mp h1)).inv h1.ne').smul hv1
  have hv2 : ContDiffAt ℝ ∞ (fun t => gs3V2 (fun j => w j t)) t₀ :=
    ((hw_cd 2).sub ((he0.inner ℝ (hw_cd 2)).smul he0)).sub ((he1.inner ℝ (hw_cd 2)).smul he1)
  have he2 : ContDiffAt ℝ ∞ (fun t => gs3E2 (fun j => w j t)) t₀ :=
    ((hv2.norm ℝ (norm_pos_iff.mp h2)).inv h2.ne').smul hv2
  fin_cases i
  · exact he0
  · exact he1
  · exact he2

/-- Helper: any 4D subspace `V` of `Euc N` with a unit vector `u₀ ∈ V` admits an orthonormal triple
`o : Fin 3 → Euc N` inside `V` orthogonal to `u₀`! -/
private lemma exists_orthonormal_triple_in_4d_orthog {N : ℕ}
    {A : Euc4 →L[ℝ] Euc N} (hA : Function.Injective A)
    {u₀ : Euc N} (hu₀_mem : u₀ ∈ LinearMap.range A.toLinearMap) (hu₀_norm : ‖u₀‖ = 1) :
    ∃ o : Fin 3 → Euc N,
      (∀ i, o i ∈ LinearMap.range A.toLinearMap) ∧
      (∀ i, ⟪o i, u₀⟫ = 0) ∧
      (∀ i j : Fin 3, ⟪o i, o j⟫ = if i = j then 1 else 0) := by
  let V : Submodule ℝ (Euc N) := LinearMap.range A.toLinearMap
  have hfinV : Module.finrank ℝ V = 4 := by
    have h1 := LinearMap.finrank_range_of_inj (f := A.toLinearMap) hA
    simpa [V] using h1
  let W : Submodule ℝ V := (Submodule.span ℝ ({⟨u₀, hu₀_mem⟩} : Set V))ᗮ
  have hfinSpan : Module.finrank ℝ (Submodule.span ℝ ({⟨u₀, hu₀_mem⟩} : Set V)) = 1 := by
    have hne : (⟨u₀, hu₀_mem⟩ : V) ≠ 0 := by
      intro h; have h0 : u₀ = 0 := congrArg Subtype.val h; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    exact finrank_span_singleton hne
  have hfinW : Module.finrank ℝ W = 3 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({⟨u₀, hu₀_mem⟩} : Set V))
    change Module.finrank ℝ (Submodule.span ℝ ({⟨u₀, hu₀_mem⟩} : Set V)) + Module.finrank ℝ W =
      Module.finrank ℝ V at hsum
    omega
  let b : OrthonormalBasis (Fin 3) ℝ W := stdOrthonormalBasis ℝ W |>.reindex (finCongr hfinW)
  refine ⟨fun i => (b i : V).1, fun i => (b i : V).2, fun i => ?_, fun i j => ?_⟩
  · have hmem : (b i : V) ∈ W := (b i).2
    have horth := (Submodule.mem_orthogonal _ _).mp hmem ⟨u₀, hu₀_mem⟩
      (Submodule.subset_span (Set.mem_singleton _))
    simpa [real_inner_comm] using horth
  · have hor := b.orthonormal
    have hEq := orthonormal_iff_ite.mp hor i j
    simpa using hEq

/-- Helper: given a continuous family of rank-3 orthogonal projections `Q : ℝ → (Euc N →L[ℝ] Euc N)`
on `Icc a b` (`a ≤ b`) with `∀ t ∈ Icc a b, ‖Q t‖ ≤ 1`, `Q t ∘ Q t = Q t`, and an orthonormal
triple `o₀` in `range (Q a)`, constructs a **CONTINUOUS** orthonormal 3-frame `c : Fin 3 → ℝ → Euc N`
on `Icc a b` with `Q t (c i t) = c i t` for all `t ∈ Icc a b`! -/
private lemma exists_continuous_orthonormal_frame_of_proj {N : ℕ}
    {a b : ℝ} (hab : a ≤ b)
    {Q : ℝ → (Euc N →L[ℝ] Euc N)}
    (hQ_cont : ContinuousOn Q (Set.Icc a b))
    (hQ_idem : ∀ t ∈ Set.Icc a b, ∀ v, Q t (Q t v) = Q t v)
    (hQ_norm : ∀ t ∈ Set.Icc a b, ∀ v, ‖Q t v‖ ≤ ‖v‖)
    {o₀ : Fin 3 → Euc N}
    (ho₀_mem : ∀ i, Q a (o₀ i) = o₀ i)
    (ho₀_orth : ∀ i j : Fin 3, ⟪o₀ i, o₀ j⟫ = if i = j then 1 else 0) :
    ∃ c : Fin 3 → ℝ → Euc N,
      (∀ i, ContinuousOn (c i) (Set.Icc a b)) ∧
      (∀ t ∈ Set.Icc a b, ∀ i, Q t (c i t) = c i t) ∧
      (∀ t ∈ Set.Icc a b, ∀ i j : Fin 3, ⟪c i t, c j t⟫ = if i = j then 1 else 0) := by
  by_cases hEq : a = b
  · subst hEq
    refine ⟨fun i _ => o₀ i, fun _ => continuousOn_const, fun t ht i => ?_, fun _ _ => ho₀_orth⟩
    have : t = a := le_antisymm ht.2 ht.1
    rw [this]; exact ho₀_mem i
  have hlt : a < b := lt_of_le_of_ne hab hEq
  have hQ_uc : UniformContinuousOn Q (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hQ_cont
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp hQ_uc (1 / 32) (by norm_num)
  let K : ℕ := Nat.ceil ((b - a) / δ) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hstep_lt : (b - a) / (K : ℝ) < δ := by
    have hK_gt : (b - a) / δ < (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [Nat.le_ceil ((b - a) / δ)]
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hK_pos)]
    have := (div_lt_iff₀ hδ_pos).mp hK_gt
    linarith
  let gridPt : ℕ → ℝ := fun k => a + (k : ℝ) * ((b - a) / (K : ℝ))
  have hgrid_mem : ∀ k ≤ K, gridPt k ∈ Set.Icc a b := fun k hk => by
    dsimp only [gridPt]
    have hnn : 0 ≤ (b - a) / (K : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) k]
    · have hkR : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk
      have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK_pos).ne'
      have h1 : (k : ℝ) * ((b - a) / (K : ℝ)) ≤ (K : ℝ) * ((b - a) / (K : ℝ)) :=
        mul_le_mul_of_nonneg_right hkR hnn
      have h2 : (K : ℝ) * ((b - a) / (K : ℝ)) = b - a := by field_simp [hK_ne]
      linarith
  have hgrid_0 : gridPt 0 = a := by simp [gridPt]
  have hgrid_K : gridPt K = b := by
    dsimp only [gridPt]
    have hK_ne : (K : ℝ) ≠ 0 := (Nat.cast_pos.mpr hK_pos).ne'
    field_simp [hK_ne]; ring
  -- Helper: single-step transport on `[gridPt k, gridPt (k+1)]`!
  have hstep : ∀ (k : ℕ) (hk : k < K) (ok : Fin 3 → Euc N),
      (∀ i, Q (gridPt k) (ok i) = ok i) →
      (∀ i j : Fin 3, ⟪ok i, ok j⟫ = if i = j then 1 else 0) →
      ∀ t ∈ Set.Icc (gridPt k) (gridPt (k + 1)),
        (∀ i, ‖Q t (ok i) - ok i‖ < 1 / 32) ∧
        0 < ‖Q t (ok 0)‖ ∧ 0 < ‖gs3V1 (fun i => Q t (ok i))‖ ∧ 0 < ‖gs3V2 (fun i => Q t (ok i))‖ ∧
        (∀ i, Q t (gs3 (fun j => Q t (ok j)) i) = gs3 (fun j => Q t (ok j)) i) ∧
        (∀ i j : Fin 3, ⟪gs3 (fun l => Q t (ok l)) i, gs3 (fun l => Q t (ok l)) j⟫ =
          if i = j then 1 else 0) := by
    intro k hk ok hok_mem hok_orth t ht
    have htk_mem : gridPt k ∈ Set.Icc a b := hgrid_mem k hk.le
    have htk1_mem : gridPt (k + 1) ∈ Set.Icc a b := hgrid_mem (k + 1) hk
    have ht_ab : t ∈ Set.Icc a b := ⟨htk_mem.1.trans ht.1, ht.2.trans htk1_mem.2⟩
    have hdist_t : dist t (gridPt k) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      have hdiff : gridPt (k + 1) - gridPt k = (b - a) / (K : ℝ) := by
        dsimp only [gridPt]; push_cast; ring
      linarith [ht.2]
    have hQ_close : ‖Q t - Q (gridPt k)‖ < 1 / 32 := by
      simpa [dist_eq_norm] using hδ_uc t ht_ab (gridPt k) htk_mem hdist_t
    have hclose : ∀ i : Fin 3, ‖Q t (ok i) - ok i‖ < 1 / 32 := fun i => by
      have hnorm_o : ‖ok i‖ = 1 := by
        have hsq : ‖ok i‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hok_orth i i]; simp
        nlinarith [norm_nonneg (ok i)]
      calc ‖Q t (ok i) - ok i‖ = ‖(Q t - Q (gridPt k)) (ok i)‖ := by rw [sub_apply, hok_mem i]
        _ ≤ ‖Q t - Q (gridPt k)‖ * ‖ok i‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖Q t - Q (gridPt k)‖ := by rw [hnorm_o, mul_one]
        _ < 1 / 32 := hQ_close
    obtain ⟨h0, h1, h2, horth⟩ := gs3_spec hok_orth hclose
    exact ⟨hclose, h0, h1, h2, fun i => gs3_mem_subspace (fun j => hQ_idem t ht_ab (ok j)) i, horth⟩
  -- Build by induction on `m ≤ K` a continuous orthonormal frame on `Icc a (gridPt m)`!
  have hind : ∀ m : ℕ, m ≤ K →
      ∃ c : Fin 3 → ℝ → Euc N,
        (∀ i, ContinuousOn (c i) (Set.Icc a (gridPt m))) ∧
        (∀ t ∈ Set.Icc a (gridPt m), ∀ i, Q t (c i t) = c i t) ∧
        (∀ t ∈ Set.Icc a (gridPt m), ∀ i j : Fin 3, ⟪c i t, c j t⟫ = if i = j then 1 else 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun i _ => o₀ i, fun _ => continuousOn_const, fun t ht i => ?_, fun _ _ => ho₀_orth⟩
      rw [hgrid_0] at ht
      have hta : t = a := le_antisymm ht.2 ht.1
      rw [hta]; exact ho₀_mem i
    | succ k ih =>
      intro hk1
      have hk : k < K := hk1
      obtain ⟨cPrev, hc_cont, hc_mem, hc_orth⟩ := ih hk.le
      let ok : Fin 3 → Euc N := fun i => cPrev i (gridPt k)
      have hgk_in : gridPt k ∈ Set.Icc a (gridPt k) := ⟨(hgrid_mem k hk.le).1, le_rfl⟩
      have hok_mem : ∀ i, Q (gridPt k) (ok i) = ok i := hc_mem (gridPt k) hgk_in
      have hok_orth : ∀ i j : Fin 3, ⟪ok i, ok j⟫ = if i = j then 1 else 0 := hc_orth (gridPt k) hgk_in
      let cSeg : Fin 3 → ℝ → Euc N := fun i t => gs3 (fun j => Q t (ok j)) i
      let cNew : Fin 3 → ℝ → Euc N := fun i t => if t ≤ gridPt k then cPrev i t else cSeg i t
      have hcSeg_cont : ∀ i, ContinuousOn (cSeg i) (Set.Icc (gridPt k) (gridPt (k + 1))) := fun i => by
        refine continuousOn_gs3 (fun j => ?_) (fun t ht => ?_) i
        · have hsub : Set.Icc (gridPt k) (gridPt (k + 1)) ⊆ Set.Icc a b :=
            fun t ht => ⟨(hgrid_mem k hk.le).1.trans ht.1, ht.2.trans (hgrid_mem (k + 1) hk1).2⟩
          exact (ContinuousLinearMap.apply ℝ (Euc N) (ok j)).continuous.comp_continuousOn (hQ_cont.mono hsub)
        · have hs := hstep k hk ok hok_mem hok_orth t ht
          exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
      have hgl : ∀ i, cSeg i (gridPt k) = cPrev i (gridPt k) := fun i => by
        dsimp only [cSeg]
        have hEq_fn : (fun j => Q (gridPt k) (ok j)) = ok := funext hok_mem
        rw [hEq_fn, gs3_of_orthonormal hok_orth i]
      refine ⟨cNew, fun i => ?_, fun t ht i => ?_, fun t ht i j => ?_⟩
      · have hunion : Set.Icc a (gridPt (k + 1)) =
            Set.Icc a (gridPt k) ∪ Set.Icc (gridPt k) (gridPt (k + 1)) := by
          ext t; simp only [Set.mem_Icc, Set.mem_union]
          have hle1 : a ≤ gridPt k := (hgrid_mem k hk.le).1
          have hle2 : gridPt k ≤ gridPt (k + 1) := by
            dsimp only [gridPt]; push_cast
            have hnn : 0 ≤ (b - a) / (K : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg _)
            nlinarith
          constructor
          · intro ⟨h1, h2⟩
            rcases le_total t (gridPt k) with h | h
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
        rw [hunion]
        have hcNew_left : ContinuousOn (cNew i) (Set.Icc a (gridPt k)) :=
          (hc_cont i).congr fun t ht => by dsimp only [cNew]; rw [ite_eq_left ht.2]
        have hcNew_right : ContinuousOn (cNew i) (Set.Icc (gridPt k) (gridPt (k + 1))) :=
          (hcSeg_cont i).congr fun t ht => by
            dsimp only [cNew]
            by_cases hle : t ≤ gridPt k
            · rw [ite_eq_left hle]
              have ht_eq : t = gridPt k := le_antisymm hle ht.1
              rw [ht_eq, hgl i]
            · rw [ite_eq_right hle]
        exact hcNew_left.union_of_isClosed hcNew_right isClosed_Icc isClosed_Icc
      · dsimp only [cNew]
        by_cases hle : t ≤ gridPt k
        · rw [ite_eq_left hle]; exact hc_mem t ⟨ht.1, hle⟩ i
        · rw [ite_eq_right hle]
          exact (hstep k hk ok hok_mem hok_orth t ⟨le_of_not_ge hle, ht.2⟩).2.2.2.2.1 i
      · dsimp only [cNew]
        by_cases hle : t ≤ gridPt k
        · rw [ite_eq_left hle, ite_eq_left hle]; exact hc_orth t ⟨ht.1, hle⟩ i j
        · rw [ite_eq_right hle, ite_eq_right hle]
          exact (hstep k hk ok hok_mem hok_orth t ⟨le_of_not_ge hle, ht.2⟩).2.2.2.2.2 i j
  obtain ⟨c, hc_cont, hc_mem, hc_orth⟩ := hind K le_rfl
  rw [hgrid_K] at hc_cont hc_mem hc_orth
  exact ⟨c, hc_cont, hc_mem, hc_orth⟩

/-- Helper: upgrading a continuous orthonormal 3-frame `c` in `range (Q t)` on `Icc a b` to a
**`C^∞` orthonormal 3-frame `ν`** on an open neighborhood of `Icc a b` via
`exists_smooth_approx_euc_compact` + `gs3`! -/
private lemma exists_smooth_orthonormal_frame_of_proj {N : ℕ}
    {a b : ℝ} (hab : a ≤ b)
    {V : Set ℝ} (hV_open : IsOpen V) (hIcc_V : Set.Icc a b ⊆ V)
    {Q : ℝ → (Euc N →L[ℝ] Euc N)}
    (hQ_sm : ContDiffOn ℝ ∞ Q V)
    (hQ_idem : ∀ t ∈ V, ∀ v, Q t (Q t v) = Q t v)
    (hQ_norm : ∀ t ∈ V, ∀ v, ‖Q t v‖ ≤ ‖v‖)
    {o₀ : Fin 3 → Euc N}
    (ho₀_mem : ∀ i, Q a (o₀ i) = o₀ i)
    (ho₀_orth : ∀ i j : Fin 3, ⟪o₀ i, o₀ j⟫ = if i = j then 1 else 0) :
    ∃ (ν : Fin 3 → ℝ → Euc N) (V' : Set ℝ),
      IsOpen V' ∧ Set.Icc a b ⊆ V' ∧ V' ⊆ V ∧
      (∀ i, ContDiffOn ℝ ∞ (ν i) V') ∧
      (∀ t ∈ V', ∀ i, Q t (ν i t) = ν i t) ∧
      (∀ t ∈ V', ∀ i j : Fin 3, ⟪ν i t, ν j t⟫ = if i = j then 1 else 0) := by
  obtain ⟨c, hc_cont, hc_mem, hc_orth⟩ :=
    exists_continuous_orthonormal_frame_of_proj hab (hQ_sm.continuousOn.mono hIcc_V)
      (fun t ht => hQ_idem t (hIcc_V ht)) (fun t ht => hQ_norm t (hIcc_V ht)) ho₀_mem ho₀_orth
  -- Extend `c i` continuously to all of `ℝ` via `Set.projIcc a b hab`, and lift to `Euc 1 → Euc N`!
  let e1 : ℝ ≃L[ℝ] Euc 1 :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
  have he1_inv : ∀ t : ℝ, (e1 t) 0 = t := fun _ => rfl
  let cExt : Fin 3 → Euc 1 → Euc N := fun i x => c i (Set.projIcc a b hab (x 0))
  have hcExt_cont : ∀ i, Continuous (cExt i) := fun i =>
    (hc_cont i).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous))
      (fun x => (Set.projIcc a b hab (x 0)).2)
  have hK1_cpt : IsCompact (e1 '' Set.Icc a b) := isCompact_Icc.image e1.continuous
  have hs_ex : ∀ i : Fin 3, ∃ s : ℝ → Euc N,
      ContDiff ℝ ∞ s ∧ ∀ t ∈ Set.Icc a b, ‖s t - c i t‖ < 1 / 32 := fun i => by
    obtain ⟨g, hg_cd, hg_close⟩ :=
      exists_smooth_approx_euc_compact (hcExt_cont i) hK1_cpt (show (0 : ℝ) < 1 / 32 by norm_num)
    refine ⟨g ∘ e1, hg_cd.comp e1.contDiff, fun t ht => ?_⟩
    have h1 := hg_close (e1 t) ⟨t, ht, rfl⟩
    have hproj : Set.projIcc a b hab ((e1 t) 0) = t := by
      rw [he1_inv, Set.projIcc_of_mem hab ht]
    simpa [dist_eq_norm, cExt, hproj] using h1
  choose s hs_cd hs_close using hs_ex
  let w : Fin 3 → ℝ → Euc N := fun i t => Q t (s i t)
  have hw_cd : ∀ i, ContDiffOn ℝ ∞ (w i) V := fun i =>
    hQ_sm.clm_apply (hs_cd i).contDiffOn
  let ν : Fin 3 → ℝ → Euc N := fun i t => gs3 (fun j => w j t) i
  -- Non-vanishing of `gs3` holds on compact `Icc a b` (hence on an open neighborhood `V' ⊆ V`!).
  have hpos_Icc : ∀ t ∈ Set.Icc a b,
      0 < ‖w 0 t‖ ∧ 0 < ‖gs3V1 (fun i => w i t)‖ ∧ 0 < ‖gs3V2 (fun i => w i t)‖ := by
    intro t ht
    have hclose : ∀ i, ‖w i t - c i t‖ < 1 / 32 := fun i => by
      dsimp only [w]
      calc ‖Q t (s i t) - c i t‖ = ‖Q t (s i t - c i t)‖ := by rw [map_sub, hc_mem t ht i]
        _ ≤ ‖s i t - c i t‖ := hQ_norm t (hIcc_V ht) _
        _ < 1 / 32 := hs_close i t ht
    obtain ⟨h0, h1, h2, _⟩ := gs3_spec (hc_orth t ht) hclose
    exact ⟨h0, h1, h2⟩
  -- Define open `V' := {t ∈ V | 0 < ‖w 0 t‖ ∧ 0 < ‖gs3V1 (w · t)‖ ∧ 0 < ‖gs3V2 (w · t)‖}`!
  let V0 : Set ℝ := {t ∈ V | 0 < ‖w 0 t‖}
  have hV0_open : IsOpen V0 :=
    (hw_cd 0).continuousOn.norm.isOpen_inter_preimage hV_open isOpen_Ioi
  have hV0_sub : V0 ⊆ V := fun _ h => h.1
  have he0_cont : ContinuousOn (fun t => gs3E0 (fun j => w j t)) V0 :=
    (((hw_cd 0).continuousOn.mono hV0_sub).norm.inv₀
      fun t ht => (show (0 : ℝ) < ‖w 0 t‖ from ht.2).ne').smul
      ((hw_cd 0).continuousOn.mono hV0_sub)
  have hv1_cont : ContinuousOn (fun t => gs3V1 (fun j => w j t)) V0 :=
    ((hw_cd 1).continuousOn.mono hV0_sub).sub
      ((ContinuousOn.inner (𝕜 := ℝ) he0_cont
        ((hw_cd 1).continuousOn.mono hV0_sub)).smul he0_cont)
  let V1 : Set ℝ := {t ∈ V0 | 0 < ‖gs3V1 (fun j => w j t)‖}
  have hV1_sub : V1 ⊆ V0 := fun _ h => h.1
  have hV1_open : IsOpen V1 := hv1_cont.norm.isOpen_inter_preimage hV0_open isOpen_Ioi
  have he1_cont : ContinuousOn (fun t => gs3E1 (fun j => w j t)) V1 :=
    ((hv1_cont.mono hV1_sub).norm.inv₀
      fun t ht => (show (0 : ℝ) < ‖gs3V1 (fun j => w j t)‖ from ht.2).ne').smul
      (hv1_cont.mono hV1_sub)
  have hv2_cont : ContinuousOn (fun t => gs3V2 (fun j => w j t)) V1 :=
    (((hw_cd 2).continuousOn.mono (hV1_sub.trans hV0_sub)).sub
      ((ContinuousOn.inner (𝕜 := ℝ) (he0_cont.mono hV1_sub)
        ((hw_cd 2).continuousOn.mono (hV1_sub.trans hV0_sub))).smul
        (he0_cont.mono hV1_sub))).sub
      ((ContinuousOn.inner (𝕜 := ℝ) he1_cont
        ((hw_cd 2).continuousOn.mono (hV1_sub.trans hV0_sub))).smul he1_cont)
  let V' : Set ℝ := {t ∈ V1 | 0 < ‖gs3V2 (fun j => w j t)‖}
  have hV'_open : IsOpen V' := hv2_cont.norm.isOpen_inter_preimage hV1_open isOpen_Ioi
  have hV'_V : V' ⊆ V := fun _ ht => ht.1.1.1
  have hIcc_V' : Set.Icc a b ⊆ V' := fun t ht =>
    ⟨⟨⟨hIcc_V ht, (hpos_Icc t ht).1⟩, (hpos_Icc t ht).2.1⟩, (hpos_Icc t ht).2.2⟩
  refine ⟨ν, V', hV'_open, hIcc_V', hV'_V, fun i t ht => ?_, fun t ht i => ?_, fun t ht i j => ?_⟩
  · exact (contDiffAt_gs3 (fun j => (hw_cd j).contDiffAt (hV_open.mem_nhds (hV'_V ht)))
      ht.1.1.2 ht.1.2 ht.2 i).contDiffWithinAt
  · exact gs3_mem_subspace (fun j => hQ_idem t (hV'_V ht) (s j t)) i
  · -- Direct orthonormality from positivity of `‖w 0 t‖`, `‖gs3V1‖`, `‖gs3V2‖`!
    have h0 : 0 < ‖w 0 t‖ := ht.1.1.2
    have h1 : 0 < ‖gs3V1 (fun l => w l t)‖ := ht.1.2
    have h2 : 0 < ‖gs3V2 (fun l => w l t)‖ := ht.2
    have he0_n : ‖gs3E0 (fun l => w l t)‖ = 1 := by
      dsimp only [gs3E0]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ h0.ne']
    have he1_n : ‖gs3E1 (fun l => w l t)‖ = 1 := by
      dsimp only [gs3E1]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ h1.ne']
    have he2_n : ‖gs3E2 (fun l => w l t)‖ = 1 := by
      dsimp only [gs3E2]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ h2.ne']
    have h00 : ⟪gs3E0 (fun l => w l t), gs3E0 (fun l => w l t)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, he0_n]; norm_num
    have h11 : ⟪gs3E1 (fun l => w l t), gs3E1 (fun l => w l t)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, he1_n]; norm_num
    have h22 : ⟪gs3E2 (fun l => w l t), gs3E2 (fun l => w l t)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, he2_n]; norm_num
    have h01 : ⟪gs3E0 (fun l => w l t), gs3E1 (fun l => w l t)⟫ = 0 := by
      dsimp only [gs3E1, gs3V1]; rw [inner_smul_right, inner_sub_right, inner_smul_right, h00]; ring
    have h02 : ⟪gs3E0 (fun l => w l t), gs3E2 (fun l => w l t)⟫ = 0 := by
      dsimp only [gs3E2, gs3V2]
      rw [inner_smul_right, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        h00, h01]; ring
    have h12 : ⟪gs3E1 (fun l => w l t), gs3E2 (fun l => w l t)⟫ = 0 := by
      dsimp only [gs3E2, gs3V2]
      rw [inner_smul_right, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_comm (gs3E0 (fun l => w l t)) (gs3E1 (fun l => w l t)), h01, h11]; ring
    fin_cases i <;> fin_cases j <;> dsimp only [ν, gs3]
    · simpa only [↓reduceIte] using h00
    · simp [h01]
    · simp [h02]
    · rw [real_inner_comm]; simp [h01]
    · simpa only [↓reduceIte] using h11
    · simp [h12]
    · rw [real_inner_comm]; simp [h02]
    · rw [real_inner_comm]; simp [h12]
    · simpa only [↓reduceIte] using h22

/-- **Compact Tubular Immersion-to-Embedding Lemma**:
If `E : Euc4 → M` is continuous on an open neighborhood of the compact segment `S := Icc a b × {0}`,
injective on `S`, and locally injective at every point of `S`, then `∃ r > 0` such that `E` is
globally injective on the closed cylinder `{z : Euc4 | z 0 ∈ Icc a b ∧ ‖(z 1, z 2, z 3)‖ ≤ r}`! -/
private lemma exists_cylinder_injOn_of_segment_injOn
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {a b : ℝ} {E : Euc4 → M} {Ω₀ : Set Euc4}
    (hΩ₀_open : IsOpen Ω₀) (hE_cont : ContinuousOn E Ω₀)
    (hseg_sub : {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ Ω₀)
    (hseg_inj : Set.InjOn E {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0})
    (hloc_inj : ∀ t ∈ Set.Icc a b,
      ∃ r_t > 0, Set.InjOn E (Metric.ball (WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]) r_t)) :
    ∃ r > 0,
      {z : Euc4 | z 0 ∈ Set.Icc a b ∧ ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ≤ r} ⊆ Ω₀ ∧
      Set.InjOn E {z : Euc4 | z 0 ∈ Set.Icc a b ∧ ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ≤ r} := by
  let S : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc a b ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  have hS_eq : S = (fun t : ℝ => WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]) '' Set.Icc a b := by
    ext z; constructor
    · rintro ⟨ht, h1, h2, h3⟩
      refine ⟨z 0, ht, ?_⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
    · rintro ⟨t, ht, rfl⟩; exact ⟨ht, rfl, rfl, rfl⟩
  have hS_cpt : IsCompact S := by
    rw [hS_eq]
    refine isCompact_Icc.image ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
  -- Step 1: Find `r₀ > 0` so the closed `r₀`-cylinder lies inside `Ω₀`!
  have hr0_ex : ∃ r₀ > 0,
      {z : Euc4 | z 0 ∈ Set.Icc a b ∧ ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ≤ r₀} ⊆ Ω₀ := by
    by_cases hS_ne : S.Nonempty
    · have hcov : ∀ z : Euc4, ∃ ρ > 0, z ∈ S → Metric.ball z ρ ⊆ Ω₀ := fun z => by
        by_cases hz : z ∈ S
        · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hΩ₀_open z (hseg_sub hz)
          exact ⟨ρ, hρ, fun _ => hsub⟩
        · exact ⟨1, zero_lt_one, fun h => False.elim (hz h)⟩
      choose ρ hρ_pos hρ_sub using hcov
      have hopen_cov : S ⊆ ⋃ z ∈ S, Metric.ball z (ρ z / 2) := fun z hz =>
        mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball_self (half_pos (hρ_pos z))⟩
      obtain ⟨F, hFS, hF_fin, hF_cov⟩ := hS_cpt.elim_finite_subcover_image
        (fun z _ => Metric.isOpen_ball) hopen_cov
      have hF_ne : F.Nonempty := by
        rcases hS_ne with ⟨z₀, hz₀⟩
        obtain ⟨z₁, hz₁F, _⟩ := mem_iUnion₂.mp (hF_cov hz₀)
        exact ⟨z₁, hz₁F⟩
      let ρFin : Finset Euc4 := hF_fin.toFinset
      have hρFin_ne : ρFin.Nonempty := by simpa [ρFin] using hF_ne
      let r₀ : ℝ := ρFin.inf' hρFin_ne fun z => ρ z / 4
      have hr0_pos : 0 < r₀ := by
        rw [Finset.lt_inf'_iff]; intro z _
        exact div_pos (hρ_pos z) (by norm_num)
      refine ⟨r₀, hr0_pos, fun z hz => ?_⟩
      let z0 : Euc4 := WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0]
      have hz0S : z0 ∈ S := ⟨hz.1, rfl, rfl, rfl⟩
      obtain ⟨w, hwF, hzw⟩ := mem_iUnion₂.mp (hF_cov hz0S)
      have hwS : w ∈ S := hFS hwF
      have hw_mem : w ∈ ρFin := (Set.Finite.mem_toFinset _).mpr hwF
      have hr0_le : r₀ ≤ ρ w / 4 := Finset.inf'_le (f := fun z => ρ z / 4) hw_mem
      have hdz : dist z z0 = ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ := by
        rw [dist_eq_norm]
        have hsq : ‖z - z0‖ ^ 2 = ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [z0, Fin.sum_univ_four, Fin.sum_univ_three]
        nlinarith [norm_nonneg (z - z0), norm_nonneg (WithLp.toLp 2 ![z 1, z 2, z 3])]
      have hdist_w : dist z w < ρ w := by
        rw [Metric.mem_ball] at hzw
        linarith [dist_triangle z z0 w, hz.2]
      exact hρ_sub w hwS (Metric.mem_ball.mpr hdist_w)
    · refine ⟨1, zero_lt_one, fun z hz => False.elim (hS_ne ⟨WithLp.toLp 2 ![z 0, 0, 0, 0], ⟨hz.1, rfl, rfl, rfl⟩⟩)⟩
  obtain ⟨r₀, hr0_pos, hr0_sub⟩ := hr0_ex
  -- Step 2: By contradiction via sequential compactness on `r_n = r₀ / (n + 1)`!
  by_contra hnot
  push Not at hnot
  have hbad : ∀ n : ℕ, ∃ x y : Euc4,
      x 0 ∈ Set.Icc a b ∧ ‖WithLp.toLp 2 ![x 1, x 2, x 3]‖ ≤ r₀ / ((n : ℝ) + 1) ∧
      y 0 ∈ Set.Icc a b ∧ ‖WithLp.toLp 2 ![y 1, y 2, y 3]‖ ≤ r₀ / ((n : ℝ) + 1) ∧
      x ≠ y ∧ E x = E y := by
    intro n
    have hrn_pos : 0 < r₀ / ((n : ℝ) + 1) := div_pos hr0_pos (by positivity)
    have hrn_le : r₀ / ((n : ℝ) + 1) ≤ r₀ :=
      div_le_self hr0_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hrn_sub : {z : Euc4 | z 0 ∈ Set.Icc a b ∧ ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ≤ r₀ / ((n : ℝ) + 1)} ⊆ Ω₀ :=
      fun z hz => hr0_sub ⟨hz.1, hz.2.trans hrn_le⟩
    have hnot_inj := hnot (r₀ / ((n : ℝ) + 1)) hrn_pos hrn_sub
    unfold Set.InjOn at hnot_inj; push Not at hnot_inj
    obtain ⟨x, hx, y, hy, hEq, hne⟩ := hnot_inj
    exact ⟨x, y, hx.1, hx.2, hy.1, hy.2, hne, hEq⟩
  choose xSeq ySeq hx0 hxN hy0 hyN hxy_ne hxy_Eq using hbad
  let Cyl₀ : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc a b ∧ ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ≤ r₀}
  have hCyl_cpt : IsCompact Cyl₀ := by
    have hBdd : Bornology.IsBounded Cyl₀ := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Euc4)]
      refine ⟨max (|a|) (|b|) + r₀, fun z hz => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0 : |z 0| ≤ max (|a|) (|b|) := by
        rw [abs_le]; constructor
        · linarith [hz.1.1, neg_abs_le a, le_max_left (|a|) (|b|)]
        · linarith [hz.1.2, le_abs_self b, le_max_right (|a|) (|b|)]
      have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_four, Fin.sum_univ_three]; ring
      have hsq2 : (z 0) ^ 2 + ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ^ 2 ≤ (max (|a|) (|b|) + r₀) ^ 2 := by
        have h1 : (z 0) ^ 2 ≤ (max (|a|) (|b|)) ^ 2 := by
          rw [← sq_abs (z 0)]; exact sq_le_sq' (by linarith [abs_nonneg (z 0), le_max_left (|a|) (|b|)]) h0
        have h2 : ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ^ 2 ≤ r₀ ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (WithLp.toLp 2 ![z 1, z 2, z 3]), hr0_pos]) hz.2
        have hnn : 0 ≤ max (|a|) (|b|) := (abs_nonneg a).trans (le_max_left _ _)
        nlinarith [hr0_pos]
      nlinarith [norm_nonneg z, (abs_nonneg a).trans (le_max_left (|a|) (|b|)), hr0_pos]
    have hCl : IsClosed Cyl₀ := by
      have hc0 : Continuous (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
      have hc3 : Continuous (fun z : Euc4 => ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖) := by
        refine Continuous.norm ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
      exact (isClosed_Icc.preimage hc0).inter (isClosed_le hc3 continuous_const)
    exact Metric.isCompact_of_isClosed_isBounded hCl hBdd
  have hmem_pair : ∀ n, (xSeq n, ySeq n) ∈ Cyl₀ ×ˢ Cyl₀ := fun n => by
    have hle : r₀ / ((n : ℝ) + 1) ≤ r₀ :=
      div_le_self hr0_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨⟨hx0 n, (hxN n).trans hle⟩, ⟨hy0 n, (hyN n).trans hle⟩⟩
  obtain ⟨⟨xLim, yLim⟩, ⟨hxLim_C, hyLim_C⟩, φ, hφ_mono, hφ_lim⟩ :=
    (hCyl_cpt.prod hCyl_cpt).tendsto_subseq hmem_pair
  have hxLim_t : Tendsto (xSeq ∘ φ) atTop (𝓝 xLim) :=
    (continuous_fst.tendsto (xLim, yLim)).comp hφ_lim
  have hyLim_t : Tendsto (ySeq ∘ φ) atTop (𝓝 yLim) :=
    (continuous_snd.tendsto (xLim, yLim)).comp hφ_lim
  have hnorm_zero : ∀ (seq : ℕ → Euc4) (lim : Euc4),
      (∀ n, ‖WithLp.toLp 2 ![seq n 1, seq n 2, seq n 3]‖ ≤ r₀ / ((n : ℝ) + 1)) →
      Tendsto (seq ∘ φ) atTop (𝓝 lim) → lim 1 = 0 ∧ lim 2 = 0 ∧ lim 3 = 0 := by
    intro seq lim hbd hlim
    have hc3 : Continuous (fun z : Euc4 => ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖) := by
      refine Continuous.norm ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
    have ht1 : Tendsto (fun n => ‖WithLp.toLp 2 ![(seq (φ n)) 1, (seq (φ n)) 2, (seq (φ n)) 3]‖)
        atTop (𝓝 ‖WithLp.toLp 2 ![lim 1, lim 2, lim 3]‖) := (hc3.tendsto lim).comp hlim
    have ht0 : Tendsto (fun n : ℕ => r₀ / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 : Tendsto (fun n : ℕ => r₀ / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop h1
      exact h2.comp hφ_mono.tendsto_atTop
    have hle0 : ‖WithLp.toLp 2 ![lim 1, lim 2, lim 3]‖ ≤ 0 :=
      le_of_tendsto_of_tendsto ht1 ht0 (Eventually.of_forall fun n => hbd (φ n))
    have hzero : WithLp.toLp 2 ![lim 1, lim 2, lim 3] = 0 :=
      norm_le_zero_iff.mp hle0
    exact ⟨congrArg (fun v : Euc 3 => v 0) hzero,
      congrArg (fun v : Euc 3 => v 1) hzero,
      congrArg (fun v : Euc 3 => v 2) hzero⟩
  obtain ⟨hx1, hx2, hx3⟩ := hnorm_zero xSeq xLim hxN hxLim_t
  obtain ⟨hy1, hy2, hy3⟩ := hnorm_zero ySeq yLim hyN hyLim_t
  have hxLim_S : xLim ∈ S := ⟨hxLim_C.1, hx1, hx2, hx3⟩
  have hyLim_S : yLim ∈ S := ⟨hyLim_C.1, hy1, hy2, hy3⟩
  -- By continuity of `E` on `Ω₀`, `E xLim = E yLim`, hence `xLim = yLim` by `hseg_inj`!
  have hEx : Tendsto (fun n => E (xSeq (φ n))) atTop (𝓝 (E xLim)) :=
    (hE_cont.continuousAt (hΩ₀_open.mem_nhds (hseg_sub hxLim_S))).tendsto.comp hxLim_t
  have hEy : Tendsto (fun n => E (ySeq (φ n))) atTop (𝓝 (E yLim)) :=
    (hE_cont.continuousAt (hΩ₀_open.mem_nhds (hseg_sub hyLim_S))).tendsto.comp hyLim_t
  have hEx_eq_Ey : E xLim = E yLim := by
    have hEy' : Tendsto (fun n => E (xSeq (φ n))) atTop (𝓝 (E yLim)) :=
      hEy.congr fun n => (hxy_Eq (φ n)).symm
    exact tendsto_nhds_unique hEx hEy'
  have hxy_lim_eq : xLim = yLim := hseg_inj hxLim_S hyLim_S hEx_eq_Ey
  -- Contradicts local injectivity of `E` at `xLim`!
  have hxLim_pt : xLim = WithLp.toLp 2 ![xLim 0, (0 : ℝ), 0, 0] := by
    ext i; fin_cases i <;> simp [hx1, hx2, hx3]
  obtain ⟨r_x, hrx_pos, hrx_inj⟩ := hloc_inj (xLim 0) hxLim_C.1
  rw [← hxLim_pt] at hrx_inj
  have hEvX : ∀ᶠ n in atTop, xSeq (φ n) ∈ Metric.ball xLim r_x :=
    hxLim_t.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrx_pos))
  have hEvY : ∀ᶠ n in atTop, ySeq (φ n) ∈ Metric.ball xLim r_x := by
    rw [hxy_lim_eq]
    exact hyLim_t.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrx_pos))
  obtain ⟨n, hxn, hyn⟩ := (hEvX.and hEvY).exists
  exact hxy_ne (φ n) (hrx_inj hxn hyn (hxy_Eq (φ n)))

/-- **Package a Global `C^∞` Injective Immersion `E : Ω → M` (`Ω ⊆ Euc4` open) as a Maximal-Atlas
`OpenPartialHomeomorph M Euc4`** (`e.target = Ω`, `e.source = E '' Ω`, `∀ z ∈ Ω, e.symm z = E z`)! -/
private lemma exists_maximalAtlas_chart_of_smooth_inj_immersion_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {Ω : Set Euc4} (hΩ_open : IsOpen Ω) {E : Euc4 → M}
    (hE_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E Ω)
    (hE_inj : Set.InjOn E Ω)
    (hE_imm : ∀ z ∈ Ω,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z)) :
    ∃ e : OpenPartialHomeomorph M Euc4,
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
      e.source = E '' Ω ∧
      e.target = Ω ∧
      (∀ z ∈ Ω, e.symm z = E z) ∧
      (∀ z ∈ Ω, e (E z) = z) := by
  classical
  -- Step 1: At every `z ∈ Ω`, `E` is a local `C^∞` diffeomorphism onto an open neighborhood of `E z`!
  have hloc : ∀ z ∈ Ω, ∃ U_z : Set Euc4, IsOpen U_z ∧ z ∈ U_z ∧ U_z ⊆ Ω ∧
      IsOpen (E '' U_z) ∧
      (∃ inv_z : M → Euc4, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_z (E '' U_z) ∧
        ∀ w ∈ U_z, inv_z (E w) = w) := by
    intro z hz
    let ch := chartAt Euc4 (E z)
    have hch_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E z)
    have hz_src : E z ∈ ch.source := mem_chart_source Euc4 (E z)
    let Ω_z : Set Euc4 := Ω ∩ E ⁻¹' ch.source
    have hΩz_open : IsOpen Ω_z := hE_sm.continuousOn.isOpen_inter_preimage hΩ_open ch.open_source
    have hz_Ωz : z ∈ Ω_z := ⟨hz, hz_src⟩
    have hcomp_cd : ContDiffOn ℝ ∞ (ch ∘ E) Ω_z :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas hch_max).comp (hE_sm.mono Set.inter_subset_left) Set.inter_subset_right)
    have hcomp_at : ContDiffAt ℝ ∞ (ch ∘ E) z := hcomp_cd.contDiffAt (hΩz_open.mem_nhds hz_Ωz)
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ E) z).toLinearMap (hE_imm z hz)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (ch ∘ E) (L : Euc4 →L[ℝ] Euc4) z := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ E) z := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcomp_at.differentiableAt (by simp)).hasFDerivAt
    let ph₀ := hcomp_at.toOpenPartialHomeomorph (ch ∘ E) hfd (by simp)
    have hph₀_src : z ∈ ph₀.source := hcomp_at.mem_toOpenPartialHomeomorph_source hfd (by simp)
    -- Shrink `ph₀.source` into `Ω_z` and `ph₀.symm` target into `ch.target`!
    let V_euc : Set Euc4 := (ph₀.target ∩ ph₀.symm ⁻¹' Ω_z) ∩ ch.target
    have hVeuc_open : IsOpen V_euc :=
      (ph₀.continuousOn_symm.isOpen_inter_preimage ph₀.open_target hΩz_open).inter ch.open_target
    let U_z : Set Euc4 := ph₀.source ∩ ph₀ ⁻¹' V_euc
    have hUz_open : IsOpen U_z :=
      ph₀.continuousOn.isOpen_inter_preimage ph₀.open_source hVeuc_open
    have hz_Uz : z ∈ U_z := by
      refine ⟨hph₀_src, ⟨ph₀.map_source hph₀_src, ?_⟩, ch.map_source hz_src⟩
      change ph₀.symm (ph₀ z) ∈ Ω_z; rw [ph₀.left_inv hph₀_src]; exact hz_Ωz
    have hUz_sub_Ωz : U_z ⊆ Ω_z := fun w hw => by
      have h := hw.2.1.2; change ph₀.symm (ph₀ w) ∈ Ω_z at h
      rwa [ph₀.left_inv hw.1] at h
    -- Also shrink so `fderiv (ch ∘ E)` stays bijective everywhere on `U_z`, giving `ContDiffOn` for `ph₀.symm`!
    have hdf_cont : ContinuousOn (fderiv ℝ (ch ∘ E)) Ω_z :=
      (hcomp_cd.fderiv_of_isOpen hΩz_open (m := 0) (by simp)).continuousOn
    let U_reg : Set Euc4 := {w ∈ Ω_z | Function.Bijective (fderiv ℝ (ch ∘ E) w)}
    have hUreg_open : IsOpen U_reg := isOpen_bijective_clm_on hΩz_open hdf_cont
    let U_z' : Set Euc4 := U_z ∩ U_reg
    have hUz'_open : IsOpen U_z' := hUz_open.inter hUreg_open
    have hz_Uz' : z ∈ U_z' := ⟨hz_Uz, hz_Ωz, hE_imm z hz⟩
    let ph := ph₀.restrOpen U_z' hUz'_open
    have hph_src : ph.source = U_z' := Set.inter_eq_right.mpr fun _ hw => hw.1.1
    have hph_tgt_ch : ph.target ⊆ ch.target := fun y hy => by
      have h := ph.map_target hy; rw [hph_src] at h
      have hpy : ph (ph.symm y) = y := ph.right_inv hy
      rw [← hpy]; exact h.1.2.2
    have hE_img_eq : E '' U_z' = ch.source ∩ ch ⁻¹' ph.target := by
      ext p; constructor
      · rintro ⟨w, hw, rfl⟩
        have hw_Ωz : w ∈ Ω_z := hUz_sub_Ωz hw.1
        refine ⟨hw_Ωz.2, ?_⟩
        change ph w ∈ ph.target
        exact ph.map_source (by rwa [hph_src])
      · rintro ⟨hp_src, hp_tgt⟩
        let w := ph.symm (ch p)
        have hw_Uz' : w ∈ U_z' := by rw [← hph_src]; exact ph.map_target hp_tgt
        have hw_Ωz : w ∈ Ω_z := hUz_sub_Ωz hw_Uz'.1
        refine ⟨w, hw_Uz', ?_⟩
        have hch_eq : ch (E w) = ch p := ph.right_inv hp_tgt
        exact ch.injOn hw_Ωz.2 hp_src hch_eq
    have hEUz'_open : IsOpen (E '' U_z') := by
      rw [hE_img_eq]
      exact ch.continuousOn.isOpen_inter_preimage ch.open_source ph.open_target
    have hph_symm_cd : ContDiffOn ℝ ∞ ph.symm ph.target := fun y hy => by
      have hw : ph.symm y ∈ U_z' := by rw [← hph_src]; exact ph.map_target hy
      have hw_cd : ContDiffAt ℝ ∞ ph (ph.symm y) :=
        hcomp_cd.contDiffAt (hΩz_open.mem_nhds hw.2.1)
      let Lw : Euc4 ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ E) (ph.symm y)).toLinearMap hw.2.2).toContinuousLinearEquiv
      have hLw_fd : HasFDerivAt ph (Lw : Euc4 →L[ℝ] Euc4) (ph.symm y) := by
        have hLeq : (Lw : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ E) (ph.symm y) :=
          ContinuousLinearMap.ext fun _ => rfl
        rw [hLeq]; exact (hw_cd.differentiableAt (by simp)).hasFDerivAt
      exact (ph.contDiffAt_symm hy hLw_fd hw_cd).contDiffWithinAt
    refine ⟨U_z', hUz'_open, hz_Uz', fun w hw => (hUz_sub_Ωz hw.1).1, hEUz'_open,
      ph.symm ∘ ch, ?_, fun w hw => ?_⟩
    · have hsub1 : E '' U_z' ⊆ ch.source := by rw [hE_img_eq]; exact Set.inter_subset_left
      have hmaps : MapsTo ch (E '' U_z') ph.target := by rw [hE_img_eq]; exact Set.inter_subset_right
      exact hph_symm_cd.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas hch_max).mono hsub1) hmaps
    · exact ph.left_inv (by rwa [hph_src])
  -- Step 2: Assemble the global `OpenPartialHomeomorph M Euc4` with `symm = E` on `Ω`!
  have hEΩ_open : IsOpen (E '' Ω) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨U_z, _, hzU, hUΩ, hEU_open, _⟩ := hloc z hz
    exact ⟨E '' U_z, Set.image_mono hUΩ, hEU_open, ⟨z, hzU, rfl⟩⟩
  let invE : M → Euc4 := fun p => if hp : p ∈ E '' Ω then hp.choose else 0
  have hinvE_left : ∀ z ∈ Ω, invE (E z) = z := fun z hz => by
    have hp : E z ∈ E '' Ω := ⟨z, hz, rfl⟩
    dsimp only [invE]; rw [dite_eq_left hp]
    exact hE_inj hp.choose_spec.1 hz hp.choose_spec.2
  have hinvE_right : ∀ p ∈ E '' Ω, E (invE p) = p := fun p hp => by
    dsimp only [invE]; rw [dite_eq_left hp]; exact hp.choose_spec.2
  have hinvE_maps : ∀ p ∈ E '' Ω, invE p ∈ Ω := fun p hp => by
    dsimp only [invE]; rw [dite_eq_left hp]; exact hp.choose_spec.1
  have hinvE_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ invE (E '' Ω) := by
    intro p hp
    rcases hp with ⟨z, hz, rfl⟩
    obtain ⟨U_z, _, hzU, hUΩ, hEU_open, inv_z, hinvz_sm, hinvz_eq⟩ := hloc z hz
    have hev : invE =ᶠ[𝓝 (E z)] inv_z := by
      filter_upwards [hEU_open.mem_nhds ⟨z, hzU, rfl⟩] with q hq
      rcases hq with ⟨w, hw, rfl⟩
      rw [hinvE_left w (hUΩ hw), hinvz_eq w hw]
    exact ((hinvz_sm.contMDiffAt (hEU_open.mem_nhds ⟨z, hzU, rfl⟩)).congr_of_eventuallyEq hev).contMDiffWithinAt
  let e : OpenPartialHomeomorph M Euc4 :=
    { toFun := invE
      invFun := E
      source := E '' Ω
      target := Ω
      map_source' := hinvE_maps
      map_target' := fun z hz => ⟨z, hz, rfl⟩
      left_inv' := hinvE_right
      right_inv' := hinvE_left
      open_source := hEΩ_open
      open_target := hΩ_open
      continuousOn_toFun := hinvE_sm.continuousOn
      continuousOn_invFun := hE_sm.continuousOn }
  -- Step 3: Certify `e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M`!
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    e.mem_maximalAtlas_of_contMDiffOn hinvE_sm hE_sm
  exact ⟨e, he_max, rfl, rfl, fun _ _ => rfl, hinvE_left⟩

private lemma norm_sub_axis_euc4 (t c : ℝ) :
    ‖WithLp.toLp 2 ![t, (0 : ℝ), 0, 0] - WithLp.toLp 2 ![c, (0 : ℝ), 0, 0]‖ = |t - c| := by
  have hsq : ‖WithLp.toLp 2 ![t, (0 : ℝ), 0, 0] - WithLp.toLp 2 ![c, (0 : ℝ), 0, 0]‖ ^ 2 = |t - c| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sq_abs]
    simp [Fin.sum_univ_four]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![t, (0 : ℝ), 0, 0] - WithLp.toLp 2 ![c, (0 : ℝ), 0, 0]), abs_nonneg (t - c)]

private def scaleNormal3Euc4 (ρ : ℝ) (hρ : 0 < ρ) : Euc4 ≃L[ℝ] Euc4 :=
  (LinearEquiv.ofLinearMap
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ) |>.symm.toLinearMap.comp
      (LinearMap.pi fun i : Fin 4 =>
        if i = 0 then (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap
        else ρ • (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap))
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ) |>.symm.toLinearMap.comp
      (LinearMap.pi fun i : Fin 4 =>
        if i = 0 then (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap
        else ρ⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap))
    (by ext z i; fin_cases i <;> simp [hρ.ne'])
    (by ext z i; fin_cases i <;> simp [hρ.ne'])).toContinuousLinearEquiv

private lemma scaleNormal3Euc4_apply0 (ρ : ℝ) (hρ : 0 < ρ) (z : Euc4) :
    scaleNormal3Euc4 ρ hρ z 0 = z 0 := by simp [scaleNormal3Euc4]

private lemma scaleNormal3Euc4_apply1 (ρ : ℝ) (hρ : 0 < ρ) (z : Euc4) :
    scaleNormal3Euc4 ρ hρ z 1 = ρ * z 1 := by simp [scaleNormal3Euc4]

private lemma scaleNormal3Euc4_apply2 (ρ : ℝ) (hρ : 0 < ρ) (z : Euc4) :
    scaleNormal3Euc4 ρ hρ z 2 = ρ * z 2 := by simp [scaleNormal3Euc4]

private lemma scaleNormal3Euc4_apply3 (ρ : ℝ) (hρ : 0 < ρ) (z : Euc4) :
    scaleNormal3Euc4 ρ hρ z 3 = ρ * z 3 := by simp [scaleNormal3Euc4]

private lemma scaleNormal3Euc4_axis (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) :
    scaleNormal3Euc4 ρ hρ (WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]) = WithLp.toLp 2 ![t, (0 : ℝ), 0, 0] := by
  ext i; fin_cases i <;> simp [scaleNormal3Euc4]

/-- **GLOBAL SMOOTH 4D TUBULAR CHART ALONG ANY SMOOTH EMBEDDED ARC (`exists_smoothChart4D_along_embedded_arc`)**:
Given ANY smooth embedded arc `γ : (a, b) ↪ U ⊆ M⁴ \ K` (`a < a₀ < b₀ < b`, `γ([a, b]) ⊆ U`,
injective on `[a, b]`, non-vanishing derivative on `(a, b)`), produces a SINGLE maximal-atlas
`C : SmoothChart4D M K` such that:
1. `C.imgBall ⊆ U` (hence automatically `Disjoint C.imgBall K`, and inherits `HasControlDiameter`!),
2. For EVERY `t ∈ Set.Icc a₀ b₀`, the straight-segment point `WithLp.toLp 2 ![t, 0, 0, 0]` lies in
   `Metric.closedBall C.center C.radius` AND **`C.e.symm (WithLp.toLp 2 ![t, 0, 0, 0]) = γ t`**! -/
theorem exists_smoothChart4D_along_embedded_arc
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U : Set M} (hU_open : IsOpen U) (hUK : Disjoint U K)
    {γ : ℝ → M} {a b : ℝ} (_hab : a < b)
    (hγ_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo a b))
    (hγ_U : ∀ t ∈ Set.Icc a b, γ t ∈ U)
    (hγ_inj : Set.InjOn γ (Set.Icc a b))
    (hγ_imm : ∀ t ∈ Set.Ioo a b, ∀ (e : OpenPartialHomeomorph M Euc4),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ t ∈ e.source →
      deriv (e ∘ γ) t ≠ 0)
    {a₀ b₀ : ℝ} (ha : a < a₀) (hab₀ : a₀ < b₀) (hb : b₀ < b) :
    ∃ C : SmoothChart4D M K,
      C.imgBall ⊆ U ∧
      (∀ t ∈ Set.Icc a₀ b₀,
        WithLp.toLp 2 ![t, (0 : ℝ), 0, 0] ∈ Metric.closedBall C.center C.radius ∧
        C.e.symm (WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]) = γ t) := by
  classical
  have : Nonempty M := ⟨γ a₀⟩
  let a₁ : ℝ := (a + a₀) / 2
  let b₁ : ℝ := (b₀ + b) / 2
  have ha₁_gt : a < a₁ := by dsimp only [a₁]; linarith
  have ha₁_lt : a₁ < a₀ := by dsimp only [a₁]; linarith
  have hb₁_gt : b₀ < b₁ := by dsimp only [b₁]; linarith
  have hb₁_lt : b₁ < b := by dsimp only [b₁]; linarith
  have hIcc1_Ioo : Set.Icc a₁ b₁ ⊆ Set.Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIcc1_Icc : Set.Icc a₁ b₁ ⊆ Set.Icc a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Step 1: Compact submanifold tube `T : CompactSubmanifoldTube 4 M (γ '' Icc a₁ b₁)`.
  let A : Set M := γ '' Set.Icc a₁ b₁
  have hA_cpt : IsCompact A := isCompact_Icc.image_of_continuousOn (hγ_sm.continuousOn.mono hIcc1_Ioo)
  obtain ⟨T⟩ := exists_compactSubmanifoldTube (n := 4) hA_cpt
  let V₀ : Set ℝ := Set.Ioo a b ∩ γ ⁻¹' (T.U₁ ∩ U)
  have hV₀_open : IsOpen V₀ :=
    hγ_sm.continuousOn.isOpen_inter_preimage isOpen_Ioo (T.isOpen_U₁.inter hU_open)
  have hIcc1_V₀ : Set.Icc a₁ b₁ ⊆ V₀ := fun t ht =>
    ⟨hIcc1_Ioo ht, T.K_subset_U₁ ⟨t, ht, rfl⟩, hγ_U t (hIcc1_Icc ht)⟩
  -- Step 2: Embedded curve `α t = T.Φ (γ t)` (`C^∞` on `V₀`) and unit tangent `u₀ t`!
  let α : ℝ → Euc T.N := fun t => T.Φ (γ t)
  have hα_cd : ContDiffOn ℝ ∞ α V₀ :=
    contMDiffOn_iff_contDiffOn.mp (T.contMDiff_Φ.comp_contMDiffOn (hγ_sm.mono Set.inter_subset_left))
  have hα_deriv_ne : ∀ t ∈ V₀, deriv α t ≠ 0 := by
    intro t ht
    let e := chartAt Euc4 (γ t)
    have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (γ t)
    have hsrc : γ t ∈ e.source := mem_chart_source Euc4 (γ t)
    have hev : α =ᶠ[𝓝 t] (T.Φ ∘ e.symm) ∘ (e ∘ γ) := by
      have hO : IsOpen (V₀ ∩ γ ⁻¹' e.source) :=
        (hγ_sm.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage hV₀_open e.open_source
      filter_upwards [hO.mem_nhds ⟨ht, hsrc⟩] with s hs
      change T.Φ (γ s) = T.Φ (e.symm (e (γ s)))
      rw [e.left_inv hs.2]
    have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e (γ t)) :=
      contMDiffAt_iff_contDiffAt.mp <|
        (T.contMDiff_Φ _).comp (e (γ t))
          ((contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hsrc)))
    have heγ_cd : ContDiffAt ℝ ∞ (e ∘ γ) t :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hsrc)).comp t
          (hγ_sm.contMDiffAt (isOpen_Ioo.mem_nhds ht.1))
    have hch : deriv ((T.Φ ∘ e.symm) ∘ (e ∘ γ)) t =
        fderiv ℝ (T.Φ ∘ e.symm) (e (γ t)) (deriv (e ∘ γ) t) :=
      HasFDerivAt.comp_hasDerivAt t (hΦe_cd.differentiableAt (by simp)).hasFDerivAt
        (heγ_cd.differentiableAt (by simp)).hasDerivAt |>.deriv
    rw [hev.deriv_eq, hch]
    intro hzero
    have hinj := T.immersion_Φ (γ t) (T.U₁_subset_U₀ ht.2.1) e he_max hsrc
    have hzero' : deriv (e ∘ γ) t = 0 := hinj (by rw [hzero, map_zero])
    exact hγ_imm t ht.1 e he_max hsrc hzero'
  have hα_tan : ∀ t ∈ V₀, T.P_tan (γ t) (deriv α t) = deriv α t := by
    intro t ht
    let e := chartAt Euc4 (γ t)
    have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (γ t)
    have hsrc : γ t ∈ e.source := mem_chart_source Euc4 (γ t)
    have hev : α =ᶠ[𝓝 t] (T.Φ ∘ e.symm) ∘ (e ∘ γ) := by
      have hO : IsOpen (V₀ ∩ γ ⁻¹' e.source) :=
        (hγ_sm.continuousOn.mono Set.inter_subset_left).isOpen_inter_preimage hV₀_open e.open_source
      filter_upwards [hO.mem_nhds ⟨ht, hsrc⟩] with s hs
      change T.Φ (γ s) = T.Φ (e.symm (e (γ s)))
      rw [e.left_inv hs.2]
    have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e (γ t)) :=
      contMDiffAt_iff_contDiffAt.mp <|
        (T.contMDiff_Φ _).comp (e (γ t))
          ((contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hsrc)))
    have heγ_cd : ContDiffAt ℝ ∞ (e ∘ γ) t :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hsrc)).comp t
          (hγ_sm.contMDiffAt (isOpen_Ioo.mem_nhds ht.1))
    have hch : deriv α t = fderiv ℝ (T.Φ ∘ e.symm) (e (γ t)) (deriv (e ∘ γ) t) := by
      rw [hev.deriv_eq]
      exact (HasFDerivAt.comp_hasDerivAt t (hΦe_cd.differentiableAt (by simp)).hasFDerivAt
        (heγ_cd.differentiableAt (by simp)).hasDerivAt).deriv
    rw [T.P_tan_eq_chart (γ t) (T.U₁_subset_U₀ ht.2.1) e he_max hsrc, hch]
    exact orthoProjOfInj_apply_mem (T.immersion_Φ (γ t) (T.U₁_subset_U₀ ht.2.1) e he_max hsrc) _
  let u₀ : ℝ → Euc T.N := fun t => ‖deriv α t‖⁻¹ • deriv α t
  have hu₀_cd : ContDiffOn ℝ ∞ u₀ V₀ := fun t ht => by
    have hd_cd : ContDiffAt ℝ ∞ (deriv α) t :=
      (hα_cd.deriv_of_isOpen hV₀_open (m := ∞) (by simp)).contDiffAt (hV₀_open.mem_nhds ht)
    have hne : deriv α t ≠ 0 := hα_deriv_ne t ht
    exact ((hd_cd.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hd_cd |>.contDiffWithinAt
  have hu₀_norm : ∀ t ∈ V₀, ‖u₀ t‖ = 1 := fun t ht => by
    dsimp only [u₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hα_deriv_ne t ht))]
  have hu₀_tan : ∀ t ∈ V₀, T.P_tan (γ t) (u₀ t) = u₀ t := fun t ht => by
    dsimp only [u₀]; rw [map_smul, hα_tan t ht]
  -- Step 3: Smooth rank-3 normal projection `Q t v = T.P_tan (γ t) v - ⟪u₀ t, v⟫ • u₀ t`!
  let Q : ℝ → (Euc T.N →L[ℝ] Euc T.N) := fun t =>
    T.P_tan (γ t) - (ContinuousLinearMap.smulRight (innerSL ℝ (u₀ t)) (u₀ t))
  have hQ_apply : ∀ t v, Q t v = T.P_tan (γ t) v - ⟪u₀ t, v⟫ • u₀ t := fun _ _ => rfl
  have hQ_sm : ContDiffOn ℝ ∞ Q V₀ := by
    have h1 : ContDiffOn ℝ ∞ (fun t => T.P_tan (γ t)) V₀ :=
      contMDiffOn_iff_contDiffOn.mp <|
        T.contMDiffOn_P_tan.comp (hγ_sm.mono Set.inter_subset_left) fun t ht => T.U₁_subset_U₀ ht.2.1
    have h2 : ContDiffOn ℝ ∞ (fun t => ContinuousLinearMap.smulRight (innerSL ℝ (u₀ t)) (u₀ t)) V₀ := by
      have hbil : ContDiff ℝ ∞ (fun p : (Euc T.N →L[ℝ] ℝ) × Euc T.N =>
          ContinuousLinearMap.smulRight p.1 p.2) :=
        (ContinuousLinearMap.smulRightL ℝ (Euc T.N) (Euc T.N)).isBoundedBilinearMap.contDiff
      have hinner : ContDiffOn ℝ ∞ (fun t => innerSL ℝ (u₀ t)) V₀ :=
        (InnerProductSpace.toDual ℝ (Euc T.N)).contDiff.comp_contDiffOn hu₀_cd
      exact hbil.comp_contDiffOn (hinner.prodMk hu₀_cd)
    exact h1.sub h2
  have hP_symm_idem : ∀ t ∈ V₀,
      (∀ v, T.P_tan (γ t) (T.P_tan (γ t) v) = T.P_tan (γ t) v) ∧
      (∀ v w, ⟪T.P_tan (γ t) v, w⟫ = ⟪v, T.P_tan (γ t) w⟫) ∧
      (∀ v, ‖T.P_tan (γ t) v‖ ≤ ‖v‖) := by
    intro t ht
    let e := chartAt Euc4 (γ t)
    have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (γ t)
    have hsrc : γ t ∈ e.source := mem_chart_source Euc4 (γ t)
    have hinj := T.immersion_Φ (γ t) (T.U₁_subset_U₀ ht.2.1) e he_max hsrc
    rw [T.P_tan_eq_chart (γ t) (T.U₁_subset_U₀ ht.2.1) e he_max hsrc]
    refine ⟨fun v => orthoProjOfInj_idempotent hinj v, fun v w => orthoProjOfInj_symmetric hinj v w, fun v => ?_⟩
    have horth : ⟪orthoProjOfInj (fderiv ℝ (T.Φ ∘ e.symm) (e (γ t))) v,
        v - orthoProjOfInj (fderiv ℝ (T.Φ ∘ e.symm) (e (γ t))) v⟫ = 0 := by
      let P := orthoProjOfInj (fderiv ℝ (T.Φ ∘ e.symm) (e (γ t)))
      change ⟪P v, v - P v⟫ = 0
      have hEq : ⟪P v, P v⟫ = ⟪P v, v⟫ := by
        rw [← orthoProjOfInj_symmetric hinj (P v) v, orthoProjOfInj_idempotent hinj v]
      rw [inner_sub_right, hEq, sub_self]
    have hpyth : ‖v‖ ^ 2 = ‖orthoProjOfInj (fderiv ℝ (T.Φ ∘ e.symm) (e (γ t))) v‖ ^ 2 +
        ‖v - orthoProjOfInj (fderiv ℝ (T.Φ ∘ e.symm) (e (γ t))) v‖ ^ 2 := by
      have h1 : v = orthoProjOfInj (fderiv ℝ (T.Φ ∘ e.symm) (e (γ t))) v +
          (v - orthoProjOfInj (fderiv ℝ (T.Φ ∘ e.symm) (e (γ t))) v) := by abel
      conv_lhs => rw [h1]
      rw [norm_add_sq_real, horth]; ring
    nlinarith [norm_nonneg v, norm_nonneg (orthoProjOfInj (fderiv ℝ (T.Φ ∘ e.symm) (e (γ t))) v),
      sq_nonneg ‖v - orthoProjOfInj (fderiv ℝ (T.Φ ∘ e.symm) (e (γ t))) v‖]
  have hQ_idem : ∀ t ∈ V₀, ∀ v, Q t (Q t v) = Q t v := fun t ht v => by
    have h1 : ⟪u₀ t, T.P_tan (γ t) v⟫ = ⟪u₀ t, v⟫ := by
      rw [← (hP_symm_idem t ht).2.1 (u₀ t) v, hu₀_tan t ht]
    rw [hQ_apply, hQ_apply, map_sub, map_smul, (hP_symm_idem t ht).1 v, hu₀_tan t ht,
      inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu₀_norm t ht, one_pow,
      mul_one, h1, sub_self, zero_smul, sub_zero]
  have hQ_norm : ∀ t ∈ V₀, ∀ v, ‖Q t v‖ ≤ ‖v‖ := fun t ht v => by
    have h1 : ⟪T.P_tan (γ t) v, u₀ t⟫ = ⟪u₀ t, v⟫ := by
      rw [(hP_symm_idem t ht).2.1 v (u₀ t), hu₀_tan t ht, real_inner_comm]
    have horth : ⟪Q t v, ⟪u₀ t, v⟫ • u₀ t⟫ = 0 := by
      rw [hQ_apply, real_inner_smul_right, inner_sub_left,
        real_inner_smul_left (u₀ t) (u₀ t) ⟪u₀ t, v⟫,
        real_inner_self_eq_norm_sq, hu₀_norm t ht, one_pow, mul_one, h1, sub_self, mul_zero]
    have hpyth : ‖T.P_tan (γ t) v‖ ^ 2 = ‖Q t v‖ ^ 2 + ‖⟪u₀ t, v⟫ • u₀ t‖ ^ 2 := by
      have hEq : T.P_tan (γ t) v = Q t v + ⟪u₀ t, v⟫ • u₀ t := by rw [hQ_apply]; abel
      conv_lhs => rw [hEq]
      rw [norm_add_sq_real, horth]; ring
    have hle1 : ‖Q t v‖ ≤ ‖T.P_tan (γ t) v‖ := by
      nlinarith [norm_nonneg (Q t v), norm_nonneg (T.P_tan (γ t) v), sq_nonneg ‖⟪u₀ t, v⟫ • u₀ t‖]
    exact hle1.trans ((hP_symm_idem t ht).2.2 v)
  -- Initial orthonormal triple `o₀` at `t = a₁` inside `range (Q a₁)`!
  have ha₁_V₀ : a₁ ∈ V₀ := hIcc1_V₀ ⟨le_rfl, by linarith⟩
  let e_a1 := chartAt Euc4 (γ a₁)
  have he_a1_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (γ a₁)
  have ha1_src : γ a₁ ∈ e_a1.source := mem_chart_source Euc4 (γ a₁)
  have hA_a1_inj := T.immersion_Φ (γ a₁) (T.U₁_subset_U₀ ha₁_V₀.2.1) e_a1 he_a1_max ha1_src
  have hu₀_a1_mem : u₀ a₁ ∈ LinearMap.range (fderiv ℝ (T.Φ ∘ e_a1.symm) (e_a1 (γ a₁))).toLinearMap := by
    have h1 := hu₀_tan a₁ ha₁_V₀
    rw [T.P_tan_eq_chart (γ a₁) (T.U₁_subset_U₀ ha₁_V₀.2.1) e_a1 he_a1_max ha1_src] at h1
    rw [← h1]
    exact orthoProjOfInj_mem_range _ (u₀ a₁)
  obtain ⟨o₀, ho₀_rng, ho₀_u0, ho₀_orth⟩ :=
    exists_orthonormal_triple_in_4d_orthog hA_a1_inj hu₀_a1_mem (hu₀_norm a₁ ha₁_V₀)
  have ho₀_Q : ∀ i, Q a₁ (o₀ i) = o₀ i := fun i => by
    rw [hQ_apply, real_inner_comm (o₀ i) (u₀ a₁), ho₀_u0 i, zero_smul, sub_zero,
      T.P_tan_eq_chart (γ a₁) (T.U₁_subset_U₀ ha₁_V₀.2.1) e_a1 he_a1_max ha1_src]
    rcases ho₀_rng i with ⟨v, hv⟩
    rw [← hv]; exact orthoProjOfInj_apply_mem hA_a1_inj v
  -- Step 4: Smooth orthonormal 3-frame `ν : Fin 3 → ℝ → Euc T.N` on open `V' ⊇ Icc a₁ b₁`!
  obtain ⟨ν, V', hV'_open, hIcc1_V', hV'_V₀, hν_cd, hν_Q, hν_orth⟩ :=
    exists_smooth_orthonormal_frame_of_proj (show a₁ ≤ b₁ by linarith) hV₀_open hIcc1_V₀
      hQ_sm hQ_idem hQ_norm ho₀_Q ho₀_orth
  have hν_tan : ∀ t ∈ V', ∀ i, T.P_tan (γ t) (ν i t) = ν i t := fun t ht i => by
    rw [← hν_Q t ht i, hQ_apply, map_sub, map_smul, (hP_symm_idem t (hV'_V₀ ht)).1, hu₀_tan t (hV'_V₀ ht)]
  have hν_u0 : ∀ t ∈ V', ∀ i, ⟪ν i t, u₀ t⟫ = 0 := fun t ht i => by
    have h1 : ⟪T.P_tan (γ t) (ν i t), u₀ t⟫ = ⟪u₀ t, ν i t⟫ := by
      rw [(hP_symm_idem t (hV'_V₀ ht)).2.1, hu₀_tan t (hV'_V₀ ht), real_inner_comm]
    rw [← hν_Q t ht i, hQ_apply, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hu₀_norm t (hV'_V₀ ht), one_pow, mul_one, h1, sub_self]
  -- Step 5: Define the smooth tubular map `E_raw z := T.π (T.Φ (γ (z 0)) + ∑ z_j • ν_{j-1} (z 0))`!
  let F_amb : Euc4 → Euc T.N := fun z =>
    T.Φ (γ (z 0)) + z 1 • ν 0 (z 0) + z 2 • ν 1 (z 0) + z 3 • ν 2 (z 0)
  let E_raw : Euc4 → M := fun z => T.π (F_amb z)
  let Ω_amb : Set Euc4 := {z : Euc4 | z 0 ∈ V' ∧ F_amb z ∈ T.W ∧ E_raw z ∈ U}
  have hF_cd : ContDiffOn ℝ ∞ F_amb {z : Euc4 | z 0 ∈ V'} := by
    have hc0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
    have hc1 : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
    have hc2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
    have hc3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
    have hα0 : ContDiffOn ℝ ∞ (fun z : Euc4 => α (z 0)) {z : Euc4 | z 0 ∈ V'} :=
      (hα_cd.mono hV'_V₀).comp hc0.contDiffOn (fun _ hz => hz)
    have hν0 : ContDiffOn ℝ ∞ (fun z : Euc4 => ν 0 (z 0)) {z : Euc4 | z 0 ∈ V'} :=
      (hν_cd 0).comp hc0.contDiffOn (fun _ hz => hz)
    have hν1 : ContDiffOn ℝ ∞ (fun z : Euc4 => ν 1 (z 0)) {z : Euc4 | z 0 ∈ V'} :=
      (hν_cd 1).comp hc0.contDiffOn (fun _ hz => hz)
    have hν2 : ContDiffOn ℝ ∞ (fun z : Euc4 => ν 2 (z 0)) {z : Euc4 | z 0 ∈ V'} :=
      (hν_cd 2).comp hc0.contDiffOn (fun _ hz => hz)
    exact ((hα0.add (hc1.contDiffOn.smul hν0)).add (hc2.contDiffOn.smul hν1)).add
      (hc3.contDiffOn.smul hν2)
  have hV'0_open : IsOpen {z : Euc4 | z 0 ∈ V'} :=
    hV'_open.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
  have hΩ1_open : IsOpen {z : Euc4 | z 0 ∈ V' ∧ F_amb z ∈ T.W} :=
    hF_cd.continuousOn.isOpen_inter_preimage hV'0_open T.isOpen_W
  have hEraw_sm1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_raw {z : Euc4 | z 0 ∈ V' ∧ F_amb z ∈ T.W} :=
    T.contMDiffOn_π.comp (hF_cd.mono (t := {z : Euc4 | z 0 ∈ V' ∧ F_amb z ∈ T.W}) fun _ hz => hz.1).contMDiffOn (fun _ hz => hz.2)
  have hΩamb_open : IsOpen Ω_amb := by
    have hEq : Ω_amb = {z : Euc4 | z 0 ∈ V' ∧ F_amb z ∈ T.W} ∩ E_raw ⁻¹' U := by
      ext z; simp [Ω_amb, and_assoc]
    rw [hEq]; exact hEraw_sm1.continuousOn.isOpen_inter_preimage hΩ1_open hU_open
  have hEraw_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_raw Ω_amb :=
    hEraw_sm1.mono fun _ hz => ⟨hz.1, hz.2.1⟩
  have hEraw_axis : ∀ t ∈ V', E_raw (WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]) = γ t := fun t ht => by
    change T.π (T.Φ (γ t) + (0 : ℝ) • ν 0 t + (0 : ℝ) • ν 1 t + (0 : ℝ) • ν 2 t) = γ t
    simp only [zero_smul, add_zero]
    exact T.π_comp_Φ (γ t) (hV'_V₀ ht).2.1
  have hseg_Ωamb : {z : Euc4 | z 0 ∈ Set.Icc a₁ b₁ ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ Ω_amb := by
    rintro z ⟨ht, h1, h2, h3⟩
    have hz_eq : z = WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0] := by
      ext i; fin_cases i <;> simp [h1, h2, h3]
    rw [hz_eq]
    have ht' : z 0 ∈ V' := hIcc1_V' ht
    refine ⟨ht', ?_, ?_⟩
    · dsimp only [F_amb]
      have hF0 : T.Φ (γ (z 0)) + (0 : ℝ) • ν 0 (z 0) + (0 : ℝ) • ν 1 (z 0) + (0 : ℝ) • ν 2 (z 0) =
          T.Φ (γ (z 0)) := by simp
      exact hF0.symm ▸ T.Φ_U₁_subset_W ⟨γ (z 0), (hV'_V₀ ht').2.1, rfl⟩
    · rw [hEraw_axis (z 0) ht']; exact (hV'_V₀ ht').2.2
  -- Step 6: Prove `fderiv (e ∘ E_raw)` is BIJECTIVE at every point `(t, 0, 0, 0)` (`t ∈ Icc a₁ b₁`)!
  have haxis_bij : ∀ t ∈ Set.Icc a₁ b₁,
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (E_raw (WithLp.toLp 2 ![t, (0 : ℝ), 0, 0])) ∘ E_raw)
          (WithLp.toLp 2 ![t, (0 : ℝ), 0, 0])) := by
    intro t ht
    let p_t : Euc4 := WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]
    have ht' : t ∈ V' := hIcc1_V' ht
    have htV : t ∈ V₀ := hV'_V₀ ht'
    have hEt : E_raw p_t = γ t := hEraw_axis t ht'
    let ch := chartAt Euc4 (γ t)
    have hch_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (γ t)
    have hsrc : γ t ∈ ch.source := mem_chart_source Euc4 (γ t)
    rw [hEt]
    -- Compute `fderiv (ch ∘ E_raw) p_t` via `T.tubular_exp_fderiv`!
    obtain ⟨hExp_cd, hExp_tan, _⟩ := T.tubular_exp_fderiv htV.2.1 hch_max hsrc
    have hExp_diff : DifferentiableAt ℝ (fun v : Euc T.N => ch (T.π (T.Φ (γ t) + v))) 0 :=
      hExp_cd.differentiableAt (by simp)
    let G : Euc4 → Euc T.N := fun z => F_amb z - T.Φ (γ t)
    have hG0 : G p_t = 0 := by
      change T.Φ (γ t) + (0 : ℝ) • ν 0 t + (0 : ℝ) • ν 1 t + (0 : ℝ) • ν 2 t - T.Φ (γ t) = 0
      simp
    have hG_cd : ContDiffAt ℝ ∞ G p_t :=
      (hF_cd.contDiffAt (hV'0_open.mem_nhds ht')).sub contDiffAt_const
    have hG_diff : DifferentiableAt ℝ G p_t := hG_cd.differentiableAt (by simp)
    have hcomp_eq : ch ∘ E_raw = (fun v : Euc T.N => ch (T.π (T.Φ (γ t) + v))) ∘ G := by
      ext z; simp [E_raw, G, add_sub_cancel]
    have hchain : fderiv ℝ (ch ∘ E_raw) p_t =
        (fderiv ℝ (fun v : Euc T.N => ch (T.π (T.Φ (γ t) + v))) 0).comp (fderiv ℝ G p_t) := by
      rw [hcomp_eq]
      have h1 := HasFDerivAt.comp p_t (hG0.symm ▸ hExp_diff.hasFDerivAt) hG_diff.hasFDerivAt
      simpa [hG0] using h1.fderiv
    -- Evaluate `fderiv G p_t` on the 4 standard basis vectors `eucBasis 4 0..3`!
    have hG_basis0 : fderiv ℝ G p_t (eucBasis 4 0) = deriv α t := by
      let c0 : ℝ → Euc4 := fun s => WithLp.toLp 2 ![s, (0 : ℝ), 0, 0]
      have hc0_d : HasDerivAt c0 (eucBasis 4 0) t := by
        have hlin : c0 = fun s => s • eucBasis 4 0 := by
          ext s i; fin_cases i <;> simp [c0, eucBasis]
        rw [hlin]
        simpa using (hasDerivAt_id t).smul_const (eucBasis 4 0)
      have hGc0 : G ∘ c0 = fun s => α s - α t := by
        funext s; change T.Φ (γ s) + (0 : ℝ) • ν 0 s + (0 : ℝ) • ν 1 s + (0 : ℝ) • ν 2 s - T.Φ (γ t) =
          T.Φ (γ s) - T.Φ (γ t)
        simp
      have h1 : HasDerivAt (G ∘ c0) (fderiv ℝ G p_t (eucBasis 4 0)) t :=
        hG_diff.hasFDerivAt.comp_hasDerivAt t hc0_d
      have h2 : HasDerivAt (G ∘ c0) (deriv α t) t := by
        rw [hGc0]
        exact ((hα_cd.contDiffAt (hV₀_open.mem_nhds htV)).differentiableAt (by simp)).hasDerivAt.sub_const _
      exact h1.unique h2
    have hG_basis_j : ∀ (j : Fin 3), fderiv ℝ G p_t (eucBasis 4 ⟨j.1 + 1, by omega⟩) = ν j t := by
      intro j
      let cj : ℝ → Euc4 := fun s => p_t + s • eucBasis 4 ⟨j.1 + 1, by omega⟩
      have hcj0 : cj 0 = p_t := by simp [cj]
      have hcj_d : HasDerivAt cj (eucBasis 4 ⟨j.1 + 1, by omega⟩) 0 := by
        have h1 := (hasDerivAt_const (0 : ℝ) p_t).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (eucBasis 4 ⟨j.1 + 1, by omega⟩))
        simpa only [zero_add, one_smul, id_eq] using h1
      have hGcj : G ∘ cj = fun s => s • ν j t := by
        ext s; dsimp only [Function.comp_apply, G, F_amb, cj, p_t]
        fin_cases j <;> simp [eucBasis]
      have hG_at : HasFDerivAt G (fderiv ℝ G p_t) (cj 0) := by
        rw [hcj0]; exact hG_diff.hasFDerivAt
      have h1 : HasDerivAt (G ∘ cj) (fderiv ℝ G p_t (eucBasis 4 ⟨j.1 + 1, by omega⟩)) 0 :=
        hG_at.comp_hasDerivAt 0 hcj_d
      have h2 : HasDerivAt (G ∘ cj) (ν j t) 0 := by
        rw [hGcj]; simpa using (hasDerivAt_id (0 : ℝ)).smul_const (ν j t)
      exact h1.unique h2
    -- Prove injectivity (hence bijectivity in dim 4!) of `fderiv (ch ∘ E_raw) p_t`!
    rw [← det_ne_zero_iff_bijective, det_ne_zero_iff_injective]
    intro v₁ v₂ hEq
    have hsub : fderiv ℝ (ch ∘ E_raw) p_t (v₁ - v₂) = 0 := by rw [map_sub, hEq, sub_self]
    let v : Euc4 := v₁ - v₂
    have hv_decomp : v = v 0 • eucBasis 4 0 + v 1 • eucBasis 4 1 + v 2 • eucBasis 4 2 + v 3 • eucBasis 4 3 := by
      ext i; fin_cases i <;> simp [eucBasis]
    have hb1 : fderiv ℝ G p_t (eucBasis 4 1) = ν 0 t := hG_basis_j 0
    have hb2 : fderiv ℝ G p_t (eucBasis 4 2) = ν 1 t := hG_basis_j 1
    have hb3 : fderiv ℝ G p_t (eucBasis 4 3) = ν 2 t := hG_basis_j 2
    have hGv : fderiv ℝ G p_t v =
        v 0 • deriv α t + v 1 • ν 0 t + v 2 • ν 1 t + v 3 • ν 2 t := by
      conv_lhs => rw [hv_decomp]
      rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hG_basis0, hb1, hb2, hb3]
    -- `fderiv G p_t v ∈ range (fderiv (T.Φ ∘ ch.symm) (ch (γ t)))`, so `hExp_tan` detects zero!
    have hGv_tan : T.P_tan (γ t) (fderiv ℝ G p_t v) = fderiv ℝ G p_t v := by
      rw [hGv, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
        hα_tan t htV, hν_tan t ht' 0, hν_tan t ht' 1, hν_tan t ht' 2]
    have hGv_rng : fderiv ℝ G p_t v ∈ LinearMap.range (fderiv ℝ (T.Φ ∘ ch.symm) (ch (γ t))).toLinearMap := by
      rw [← hGv_tan, T.P_tan_eq_chart (γ t) (T.U₁_subset_U₀ htV.2.1) ch hch_max hsrc]
      exact orthoProjOfInj_mem_range _ _
    rcases hGv_rng with ⟨w, hw⟩
    have hw_zero : w = 0 := by
      have h1 : fderiv ℝ (ch ∘ E_raw) p_t v = w := by
        rw [hchain, ContinuousLinearMap.comp_apply, ← hw]; exact hExp_tan w
      exact h1.symm.trans hsub
    have hGv_zero : fderiv ℝ G p_t v = 0 := by rw [← hw, hw_zero, map_zero]
    rw [hGv] at hGv_zero
    -- Take inner products with orthogonal nonzero vectors `u₀ t, ν 0 t, ν 1 t, ν 2 t`!
    have hv0 : v 0 = 0 := by
      have h := congrArg (fun z => ⟪z, u₀ t⟫) hGv_zero
      simp only [inner_zero_left, inner_add_left, real_inner_smul_left, hν_u0 t ht' 0, hν_u0 t ht' 1,
        hν_u0 t ht' 2, mul_zero, add_zero] at h
      have hαu : ⟪deriv α t, u₀ t⟫ = ‖deriv α t‖ := by
        dsimp only [u₀]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [(norm_ne_zero_iff.mpr (hα_deriv_ne t htV))]
      rw [hαu] at h
      rcases mul_eq_zero.mp h with h0 | h0
      · exact h0
      · exact absurd (norm_eq_zero.mp h0) (hα_deriv_ne t htV)
    have hv1 : v 1 = 0 := by
      have h := congrArg (fun z => ⟪z, ν 0 t⟫) hGv_zero
      rw [hv0, zero_smul, zero_add] at h
      simp only [inner_zero_left, inner_add_left, real_inner_smul_left,
        hν_orth t ht' 0 0, hν_orth t ht' 1 0, hν_orth t ht' 2 0,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero] at h
      exact h
    have hv2 : v 2 = 0 := by
      have h := congrArg (fun z => ⟪z, ν 1 t⟫) hGv_zero
      rw [hv0, zero_smul, zero_add] at h
      simp only [inner_zero_left, inner_add_left, real_inner_smul_left,
        hν_orth t ht' 0 1, hν_orth t ht' 1 1, hν_orth t ht' 2 1,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add] at h
      exact h
    have hv3 : v 3 = 0 := by
      have h := congrArg (fun z => ⟪z, ν 2 t⟫) hGv_zero
      rw [hv0, zero_smul, zero_add] at h
      simp only [inner_zero_left, inner_add_left, real_inner_smul_left,
        hν_orth t ht' 0 2, hν_orth t ht' 1 2, hν_orth t ht' 2 2,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, add_zero, zero_add] at h
      exact h
    have hv_zero : v = 0 := by
      ext i; fin_cases i
      · exact hv0
      · exact hv1
      · exact hv2
      · exact hv3
    exact sub_eq_zero.mp hv_zero
  -- Step 7: Open neighborhood `Ω_reg ⊆ Ω_amb` where `fderiv (chartAt ∘ E_raw)` is bijective everywhere!
  let Ω_reg : Set Euc4 := {z ∈ Ω_amb | Function.Bijective (fderiv ℝ (chartAt Euc4 (E_raw z) ∘ E_raw) z)}
  have hΩreg_open : IsOpen Ω_reg := by
    rw [isOpen_iff_forall_mem_open]
    intro z₀ ⟨hz₀_amb, hz₀_bij⟩
    let ch := chartAt Euc4 (E_raw z₀)
    have hch_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E_raw z₀)
    let W₀ : Set Euc4 := Ω_amb ∩ E_raw ⁻¹' ch.source
    have hW₀_open : IsOpen W₀ := hEraw_sm.continuousOn.isOpen_inter_preimage hΩamb_open ch.open_source
    have hz₀_W₀ : z₀ ∈ W₀ := ⟨hz₀_amb, mem_chart_source Euc4 (E_raw z₀)⟩
    have hcomp_cd : ContDiffOn ℝ ∞ (ch ∘ E_raw) W₀ :=
      contMDiffOn_iff_contDiffOn.mp <|
        (contMDiffOn_of_mem_maximalAtlas hch_max).comp (hEraw_sm.mono Set.inter_subset_left) Set.inter_subset_right
    let W₁ : Set Euc4 := {z ∈ W₀ | Function.Bijective (fderiv ℝ (ch ∘ E_raw) z)}
    have hW₁_open : IsOpen W₁ :=
      isOpen_bijective_clm_on hW₀_open (hcomp_cd.fderiv_of_isOpen hW₀_open (m := 0) (by simp)).continuousOn
    refine ⟨W₁, fun z hz => ⟨hz.1.1, ?_⟩, hW₁_open, ⟨hz₀_W₀, hz₀_bij⟩⟩
    -- Bijectivity of `fderiv (chartAt (E_raw z) ∘ E_raw) z` follows from chart-change chain rule!
    let chz := chartAt Euc4 (E_raw z)
    have hchz_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E_raw z)
    have hz_ch : E_raw z ∈ ch.source := hz.1.2
    have hz_chz : E_raw z ∈ chz.source := mem_chart_source Euc4 (E_raw z)
    have htr1 : ContDiffAt ℝ ∞ (chz ∘ ch.symm) (ch (E_raw z)) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas hchz_max).contMDiffAt
          (by rw [ch.left_inv hz_ch]; exact chz.open_source.mem_nhds hz_chz)).comp (ch (E_raw z))
          ((contMDiffOn_symm_of_mem_maximalAtlas hch_max).contMDiffAt (ch.open_target.mem_nhds (ch.map_source hz_ch)))
    have htr2 : ContDiffAt ℝ ∞ (ch ∘ chz.symm) (chz (E_raw z)) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas hch_max).contMDiffAt
          (by rw [chz.left_inv hz_chz]; exact ch.open_source.mem_nhds hz_ch)).comp (chz (E_raw z))
          ((contMDiffOn_symm_of_mem_maximalAtlas hchz_max).contMDiffAt (chz.open_target.mem_nhds (chz.map_source hz_chz)))
    have hcomp_id : (ch ∘ chz.symm) ∘ (chz ∘ ch.symm) =ᶠ[𝓝 (ch (E_raw z))] id := by
      have hO : IsOpen (ch.target ∩ ch.symm ⁻¹' chz.source) :=
        ch.continuousOn_symm.isOpen_inter_preimage ch.open_target chz.open_source
      have hmem : ch (E_raw z) ∈ ch.target ∩ ch.symm ⁻¹' chz.source :=
        ⟨ch.map_source hz_ch, by change ch.symm (ch (E_raw z)) ∈ chz.source; rwa [ch.left_inv hz_ch]⟩
      filter_upwards [hO.mem_nhds hmem] with y hy
      change ch (chz.symm (chz (ch.symm y))) = y
      rw [chz.left_inv hy.2, ch.right_inv hy.1]
    have htr_inj : Function.Injective (fderiv ℝ (chz ∘ ch.symm) (ch (E_raw z))) := by
      have hEq : (chz ∘ ch.symm) (ch (E_raw z)) = chz (E_raw z) := by
        change chz (ch.symm (ch (E_raw z))) = chz (E_raw z); rw [ch.left_inv hz_ch]
      have hfd2_at : HasFDerivAt (ch ∘ chz.symm)
          (fderiv ℝ (ch ∘ chz.symm) (chz (E_raw z))) ((chz ∘ ch.symm) (ch (E_raw z))) := by
        rw [hEq]; exact (htr2.differentiableAt (by simp)).hasFDerivAt
      have hfd1 : HasFDerivAt ((ch ∘ chz.symm) ∘ (chz ∘ ch.symm))
          ((fderiv ℝ (ch ∘ chz.symm) (chz (E_raw z))).comp (fderiv ℝ (chz ∘ ch.symm) (ch (E_raw z))))
          (ch (E_raw z)) :=
        hfd2_at.comp (ch (E_raw z)) (htr1.differentiableAt (by simp)).hasFDerivAt
      have hfd2 : HasFDerivAt ((ch ∘ chz.symm) ∘ (chz ∘ ch.symm)) (ContinuousLinearMap.id ℝ Euc4)
          (ch (E_raw z)) := (hasFDerivAt_id _).congr_of_eventuallyEq hcomp_id
      have hEqL := hfd1.unique hfd2
      intro v₁ v₂ hEqv
      have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁ = L v₂) hEqL
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h
      exact h.mp (congrArg _ hEqv)
    have hev_z : chz ∘ E_raw =ᶠ[𝓝 z] (chz ∘ ch.symm) ∘ (ch ∘ E_raw) := by
      filter_upwards [hW₀_open.mem_nhds hz.1] with w hw
      change chz (E_raw w) = chz (ch.symm (ch (E_raw w)))
      rw [ch.left_inv hw.2]
    have hfd_z : fderiv ℝ (chz ∘ E_raw) z =
        (fderiv ℝ (chz ∘ ch.symm) (ch (E_raw z))).comp (fderiv ℝ (ch ∘ E_raw) z) := by
      have h1 := ((htr1.differentiableAt (by simp)).hasFDerivAt.comp z
        ((hcomp_cd.contDiffAt (hW₀_open.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hev_z
      exact h1.fderiv
    rw [← det_ne_zero_iff_bijective, det_ne_zero_iff_injective, hfd_z]
    exact htr_inj.comp hz.2.1
  have hseg_Ωreg : {z : Euc4 | z 0 ∈ Set.Icc a₁ b₁ ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ Ω_reg := by
    intro z hz
    have hz_eq : z = WithLp.toLp 2 ![z 0, (0 : ℝ), 0, 0] := by
      ext i; fin_cases i <;> simp [hz.2.1, hz.2.2.1, hz.2.2.2]
    refine ⟨hseg_Ωamb hz, ?_⟩
    rw [hz_eq]; exact haxis_bij (z 0) hz.1
  -- Step 8: Local injectivity along `Icc a₁ b₁ × {0}` → global injectivity on closed cylinder of radius `r > 0`!
  have hloc_inj : ∀ t ∈ Set.Icc a₁ b₁,
      ∃ r_t > 0, Set.InjOn E_raw (Metric.ball (WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]) r_t) := by
    intro t ht
    let p_t : Euc4 := WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]
    let ch := chartAt Euc4 (E_raw p_t)
    have hch_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E_raw p_t)
    let W_t : Set Euc4 := Ω_amb ∩ E_raw ⁻¹' ch.source
    have hWt_open : IsOpen W_t := hEraw_sm.continuousOn.isOpen_inter_preimage hΩamb_open ch.open_source
    have hpt_Wt : p_t ∈ W_t := ⟨hseg_Ωamb ⟨ht, rfl, rfl, rfl⟩, mem_chart_source Euc4 _⟩
    have hcomp_at : ContDiffAt ℝ ∞ (ch ∘ E_raw) p_t :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas hch_max).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source Euc4 _))).comp p_t
          (hEraw_sm.contMDiffAt (hΩamb_open.mem_nhds hpt_Wt.1))
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (ch ∘ E_raw) p_t).toLinearMap (haxis_bij t ht)).toContinuousLinearEquiv
    have hfd : HasFDerivAt (ch ∘ E_raw) (L : Euc4 →L[ℝ] Euc4) p_t := by
      have hLeq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (ch ∘ E_raw) p_t := ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]; exact (hcomp_at.differentiableAt (by simp)).hasFDerivAt
    let ph := hcomp_at.toOpenPartialHomeomorph (ch ∘ E_raw) hfd (by simp)
    obtain ⟨r_t, hrt_pos, hrt_sub⟩ := Metric.isOpen_iff.mp ph.open_source p_t
      (hcomp_at.mem_toOpenPartialHomeomorph_source hfd (by simp))
    refine ⟨r_t, hrt_pos, fun x hx y hy hEq => ?_⟩
    exact ph.injOn (hrt_sub hx) (hrt_sub hy) (congrArg ch hEq)
  have hseg_inj : Set.InjOn E_raw {z : Euc4 | z 0 ∈ Set.Icc a₁ b₁ ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} := by
    intro x hx y hy hEq
    have hx_eq : x = WithLp.toLp 2 ![x 0, (0 : ℝ), 0, 0] := by ext i; fin_cases i <;> simp [hx.2.1, hx.2.2.1, hx.2.2.2]
    have hy_eq : y = WithLp.toLp 2 ![y 0, (0 : ℝ), 0, 0] := by ext i; fin_cases i <;> simp [hy.2.1, hy.2.2.1, hy.2.2.2]
    rw [hx_eq, hy_eq, hEraw_axis (x 0) (hIcc1_V' hx.1), hEraw_axis (y 0) (hIcc1_V' hy.1)] at hEq
    have h0 : x 0 = y 0 := hγ_inj (hIcc1_Icc hx.1) (hIcc1_Icc hy.1) hEq
    rw [hx_eq, hy_eq, h0]
  obtain ⟨r_cyl, hrcyl_pos, hcyl_Ωreg, hcyl_inj⟩ :=
    exists_cylinder_injOn_of_segment_injOn hΩreg_open (hEraw_sm.continuousOn.mono (by exact fun _ hz => hz.1))
      hseg_Ωreg hseg_inj hloc_inj
  -- Step 9: Rescale the 3 normal coordinates by `ρ > 0` so `Metric.closedBall center R_ball` sits inside
  -- the open cylinder `Ω_E` while keeping `t ↦ (t, 0, 0, 0)` UNCHANGED (`E (t, 0, 0, 0) = γ t`)!
  let center : Euc4 := WithLp.toLp 2 ![(a₀ + b₀) / 2, (0 : ℝ), 0, 0]
  let margin : ℝ := min ((a₀ - a₁) / 2) ((b₁ - b₀) / 2)
  have hmargin_pos : 0 < margin := lt_min (by linarith) (by linarith)
  let R_ball : ℝ := (b₀ - a₀) / 2 + margin
  have hRball_pos : 0 < R_ball := by dsimp only [R_ball]; linarith
  let ρ : ℝ := r_cyl / (2 * (R_ball + 1))
  have hρ_pos : 0 < ρ := div_pos hrcyl_pos (by positivity)
  let S_lin : Euc4 ≃L[ℝ] Euc4 := scaleNormal3Euc4 ρ hρ_pos
  have hS_apply0 : ∀ z : Euc4, S_lin z 0 = z 0 := scaleNormal3Euc4_apply0 ρ hρ_pos
  have hS_apply1 : ∀ z : Euc4, S_lin z 1 = ρ * z 1 := scaleNormal3Euc4_apply1 ρ hρ_pos
  have hS_apply2 : ∀ z : Euc4, S_lin z 2 = ρ * z 2 := scaleNormal3Euc4_apply2 ρ hρ_pos
  have hS_apply3 : ∀ z : Euc4, S_lin z 3 = ρ * z 3 := scaleNormal3Euc4_apply3 ρ hρ_pos
  let E : Euc4 → M := E_raw ∘ S_lin
  let Ω_cyl_open : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo a₁ b₁ ∧ ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ < r_cyl}
  have hΩcyl_open : IsOpen Ω_cyl_open := by
    have hc0 : Continuous (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    have hc3 : Continuous (fun z : Euc4 => ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖) := by
      refine Continuous.norm ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_))
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
    exact (isOpen_Ioo.preimage hc0).inter (isOpen_lt hc3 continuous_const)
  have hΩcyl_sub : Ω_cyl_open ⊆ {z : Euc4 | z 0 ∈ Set.Icc a₁ b₁ ∧ ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ≤ r_cyl} :=
    fun z hz => ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2.le⟩
  let Ω_E : Set Euc4 := S_lin ⁻¹' Ω_cyl_open
  have hΩE_open : IsOpen Ω_E := hΩcyl_open.preimage S_lin.continuous
  have hE_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E Ω_E :=
    (hEraw_sm.mono fun z hz => (hcyl_Ωreg (hΩcyl_sub hz)).1).comp S_lin.contDiff.contMDiff.contMDiffOn
      (fun _ hz => hz)
  have hE_inj : Set.InjOn E Ω_E := fun x hx y hy hEq =>
    S_lin.injective (hcyl_inj (hΩcyl_sub hx) (hΩcyl_sub hy) hEq)
  have hE_imm : ∀ z ∈ Ω_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z) := by
    intro z hz
    have hSz_reg : S_lin z ∈ Ω_reg := hcyl_Ωreg (hΩcyl_sub hz)
    let ch := chartAt Euc4 (E_raw (S_lin z))
    have hch_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (E_raw (S_lin z))
    have hcomp_at : ContDiffAt ℝ ∞ (ch ∘ E_raw) (S_lin z) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas hch_max).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (S_lin z)
          (hEraw_sm.contMDiffAt (hΩamb_open.mem_nhds hSz_reg.1))
    have hfd : fderiv ℝ (ch ∘ E) z = (fderiv ℝ (ch ∘ E_raw) (S_lin z)).comp (S_lin : Euc4 →L[ℝ] Euc4) :=
      ((hcomp_at.differentiableAt (by simp)).hasFDerivAt.comp z S_lin.hasFDerivAt).fderiv
    change Function.Bijective (fderiv ℝ (ch ∘ E) z)
    rw [hfd]
    exact hSz_reg.2.comp S_lin.bijective
  obtain ⟨e, he_max, _, he_tgt, he_symm, _⟩ :=
    exists_maximalAtlas_chart_of_smooth_inj_immersion_4d hΩE_open hE_sm hE_inj hE_imm
  have hcb_sub_ΩE : Metric.closedBall center R_ball ⊆ Ω_E := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h0_abs : |z 0 - (a₀ + b₀) / 2| ≤ R_ball := by
      have h1 : |z 0 - (a₀ + b₀) / 2| = |(z - center) 0| := by simp [center]
      rw [h1]
      exact (PiLp.norm_apply_le (z - center) (0 : Fin 4)).trans hz
    have h0_Ioo : S_lin z 0 ∈ Set.Ioo a₁ b₁ := by
      rw [hS_apply0]
      have hm1 : margin ≤ (a₀ - a₁) / 2 := min_le_left _ _
      have hm2 : margin ≤ (b₁ - b₀) / 2 := min_le_right _ _
      rw [abs_le] at h0_abs
      dsimp only [R_ball] at h0_abs
      exact ⟨by linarith, by linarith⟩
    have hnorm3 : ‖WithLp.toLp 2 ![S_lin z 1, S_lin z 2, S_lin z 3]‖ < r_cyl := by
      have h3_le : ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ≤ R_ball := by
        have hsq : ‖WithLp.toLp 2 ![z 1, z 2, z 3]‖ ^ 2 ≤ ‖z - center‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [center, Fin.sum_univ_four, Fin.sum_univ_three]
          positivity
        nlinarith [norm_nonneg (WithLp.toLp 2 ![z 1, z 2, z 3]), norm_nonneg (z - center)]
      have hsc : WithLp.toLp 2 ![S_lin z 1, S_lin z 2, S_lin z 3] = ρ • WithLp.toLp 2 ![z 1, z 2, z 3] := by
        ext i; fin_cases i <;> simp [hS_apply1, hS_apply2, hS_apply3]
      rw [hsc, norm_smul, Real.norm_of_nonneg hρ_pos.le]
      have hlt1 : ρ * R_ball < r_cyl := by
        dsimp only [ρ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (R_ball + 1))]
        nlinarith
      nlinarith
    exact ⟨h0_Ioo, hnorm3⟩
  have himg_sub_U : e.symm '' Metric.closedBall center R_ball ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    rw [he_symm z (hcb_sub_ΩE hz)]
    exact (hcyl_Ωreg (hΩcyl_sub (hcb_sub_ΩE hz))).1.2.2
  let C : SmoothChart4D M K :=
    { e := e
      e_mem_atlas := he_max
      center := center
      radius := R_ball
      radius_pos := hRball_pos
      scale := 1
      scale_pos := zero_lt_one
      closedBall_subset_target := by rw [he_tgt]; exact hcb_sub_ΩE
      disjoint_K := hUK.mono_left himg_sub_U }
  refine ⟨C, himg_sub_U, fun t ht => ?_⟩
  let zt : Euc4 := WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]
  have hzt_mem : zt ∈ Metric.closedBall center R_ball := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_axis_euc4]
    have habs : |t - (a₀ + b₀) / 2| ≤ (b₀ - a₀) / 2 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    dsimp only [R_ball]; linarith
  refine ⟨hzt_mem, ?_⟩
  change e.symm zt = γ t
  rw [he_symm zt (hcb_sub_ΩE hzt_mem)]
  change E_raw (scaleNormal3Euc4 ρ hρ_pos zt) = γ t
  rw [scaleNormal3Euc4_axis ρ hρ_pos t]
  exact hEraw_axis t (hIcc1_V' ⟨by linarith [ht.1], by linarith [ht.2]⟩)

end SmoothArcTubularChart4D

/-! ## Part 2 — Smooth Embedded Arc in `U ⊆ M⁴` Avoiding Any Closed `IsSmooth2DTrace Z` -/

section SmoothEmbeddedArcAvoiding2DTrace4D

/-- Smooth 1D bump function `χ : ℝ → ℝ` equal to `1` on `Icc s₁ s₂` and `0` outside `Ioo r₁ r₂`! -/
private lemma exists_smooth_bump_1d {r₁ s₁ s₂ r₂ : ℝ} (h1 : r₁ < s₁) (_h2 : s₁ ≤ s₂) (h3 : s₂ < r₂) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∀ t ∈ Set.Icc s₁ s₂, χ t = 1) ∧
      (∀ t ∉ Set.Ioo r₁ r₂, χ t = 0) := by
  let e1 : ℝ ≃L[ℝ] Euc 1 :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
  have he1_apply : ∀ t : ℝ, (e1 t) 0 = t := fun _ => rfl
  let K : Set (Euc 1) := e1 '' Set.Icc s₁ s₂
  let U : Set (Euc 1) := e1 '' Set.Ioo r₁ r₂
  have hK_cpt : IsCompact K := isCompact_Icc.image e1.continuous
  have hU_open : IsOpen U := by
    have hEq : U = (fun x : Euc 1 => x 0) ⁻¹' Set.Ioo r₁ r₂ := by
      ext x; constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hx; refine ⟨x 0, hx, ?_⟩; ext i; fin_cases i; rfl
    rw [hEq]; exact isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hKU : K ⊆ U := Set.image_mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨g, hg_cd, hg_rng, hg_one, hg_zero⟩ :=
    exists_smooth_cutoff_between_compact_open hK_cpt hU_open hKU
  refine ⟨g ∘ e1, hg_cd.comp e1.contDiff, fun t => hg_rng (e1 t),
    fun t ht => hg_one (e1 t) ⟨t, ht, rfl⟩, fun t ht => hg_zero (e1 t) ?_⟩
  rintro ⟨s, hs, hEq⟩
  have hst : s = t := e1.injective hEq
  exact ht (hst ▸ hs)

/-- Local smooth chart perturbation `pertCurve4D e γ φ r₁ r₂ v` of a curve `γ : ℝ → M` inside
chart `e` along `Ioo r₁ r₂`, where `φ` vanishes outside a strictly smaller open subinterval
`Ioo r₁' r₂' ⊂ Icc r₁' r₂' ⊂ Ioo r₁ r₂`! -/
private def pertCurve4D {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M Euc4) (γ : ℝ → M)
    (φ : ℝ → ℝ) (r₁ r₂ : ℝ) (v : Euc4) (t : ℝ) : M :=
  if t ∈ Set.Ioo r₁ r₂ then e.symm (e (γ t) + φ t • v) else γ t

/-- Joint `C^∞` regularity, derivative formula, and uniform `C⁰`/`C¹`/embedding stability of
`pertCurve4D e γ φ r₁ r₂ v` for sufficiently small `‖v‖ < ε`! -/
private lemma pertCurve4D_regularity_and_stability
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b r₁ r₁' r₂' r₂ : ℝ}
    (hr1 : a < r₁) (hr1' : r₁ < r₁') (hr12 : r₁' < r₂') (hr2' : r₂' < r₂) (hr2 : r₂ < b)
    {γ : ℝ → M} (hγ_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo a b))
    {e : OpenPartialHomeomorph M Euc4}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0) :
    ∃ ε₀ > 0,
      (∀ v : Euc4, ‖v‖ < ε₀ → ∀ t ∈ Set.Icc r₁ r₂, e (γ t) + φ t • v ∈ e.target) ∧
      (∀ v : Euc4, ‖v‖ < ε₀ →
        ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (pertCurve4D e γ φ r₁ r₂ v) (Set.Ioo a b)) ∧
      (∀ v : Euc4, ‖v‖ < ε₀ → ∀ t ∈ Set.Ioo r₁ r₂,
        e (pertCurve4D e γ φ r₁ r₂ v t) = e (γ t) + φ t • v ∧
        deriv (e ∘ pertCurve4D e γ φ r₁ r₂ v) t = deriv (e ∘ γ) t + deriv φ t • v) ∧
      (∀ v : Euc4, ∀ t ∉ Set.Ioo r₁' r₂', pertCurve4D e γ φ r₁ r₂ v t = γ t) ∧
      ContMDiffOn (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞
        (fun p : ℝ × Euc4 => pertCurve4D e γ φ r₁ r₂ p.2 p.1)
        (Set.Ioo a b ×ˢ Metric.ball (0 : Euc4) ε₀) ∧
      (∀ v : Euc4, ‖v‖ < ε₀ → ∀ t ∈ Set.Ioo a b, ∀ (ch : OpenPartialHomeomorph M Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M →
        pertCurve4D e γ φ r₁ r₂ v t ∈ ch.source →
        deriv (ch ∘ pertCurve4D e γ φ r₁ r₂ v) t =
          fderiv ℝ (fun p : ℝ × Euc4 => ch (pertCurve4D e γ φ r₁ r₂ p.2 p.1)) (t, v) (1, 0)) := by
  -- Step 1: Compactness of `e (γ '' Icc r₁ r₂) ⊆ e.target` gives `ε₀ > 0`!
  have hIcc_Ioo : Set.Icc r₁ r₂ ⊆ Set.Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heγ_cd : ContDiffOn ℝ ∞ (e ∘ γ) (Set.Ioo a b ∩ γ ⁻¹' e.source) :=
    contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas he_max).comp (hγ_sm.mono Set.inter_subset_left) Set.inter_subset_right
  have hO_esrc : IsOpen (Set.Ioo a b ∩ γ ⁻¹' e.source) :=
    hγ_sm.continuousOn.isOpen_inter_preimage isOpen_Ioo e.open_source
  have hIcc_O : Set.Icc r₁ r₂ ⊆ Set.Ioo a b ∩ γ ⁻¹' e.source := fun t ht => ⟨hIcc_Ioo ht, hγ_esrc t ht⟩
  have hK_cpt : IsCompact ((e ∘ γ) '' Set.Icc r₁ r₂) :=
    isCompact_Icc.image_of_continuousOn (heγ_cd.continuousOn.mono hIcc_O)
  have hK_tgt : (e ∘ γ) '' Set.Icc r₁ r₂ ⊆ e.target := by
    rintro _ ⟨t, ht, rfl⟩; exact e.map_source (hγ_esrc t ht)
  obtain ⟨δ_tgt, hδtgt_pos, hδtgt_sub⟩ : ∃ δ > 0, ∀ x ∈ (e ∘ γ) '' Set.Icc r₁ r₂, Metric.ball x δ ⊆ e.target := by
    have hcov : ∀ x : Euc4, ∃ ρ > 0, x ∈ (e ∘ γ) '' Set.Icc r₁ r₂ → Metric.ball x ρ ⊆ e.target := fun x => by
      by_cases hx : x ∈ (e ∘ γ) '' Set.Icc r₁ r₂
      · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp e.open_target x (hK_tgt hx)
        exact ⟨ρ, hρ, fun _ => hsub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
    choose ρ hρ_pos hρ_sub using hcov
    have hK_ne : ((e ∘ γ) '' Set.Icc r₁ r₂).Nonempty := ⟨e (γ r₁), r₁, ⟨le_rfl, by linarith⟩, rfl⟩
    obtain ⟨F, hFK, hF_fin, hF_cov⟩ := hK_cpt.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos (hρ_pos x))⟩)
    have hF_ne : F.Nonempty := by
      rcases hK_ne with ⟨x₀, hx₀⟩; obtain ⟨y, hyF, _⟩ := mem_iUnion₂.mp (hF_cov hx₀); exact ⟨y, hyF⟩
    let Ffin := hF_fin.toFinset
    have hFfin_ne : Ffin.Nonempty := by simpa [Ffin] using hF_ne
    let δ : ℝ := Ffin.inf' hFfin_ne fun x => ρ x / 2
    have hδ_pos : 0 < δ := by rw [Finset.lt_inf'_iff]; intro x _; exact half_pos (hρ_pos x)
    refine ⟨δ, hδ_pos, fun x hx y hy => ?_⟩
    obtain ⟨w, hwF, hxw⟩ := mem_iUnion₂.mp (hF_cov hx)
    have hδ_le : δ ≤ ρ w / 2 := Finset.inf'_le (f := fun x => ρ x / 2) ((Set.Finite.mem_toFinset _).mpr hwF)
    rw [Metric.mem_ball] at hxw hy
    exact hρ_sub w (hFK hwF) (Metric.mem_ball.mpr (by linarith [dist_triangle y x w]))
  obtain ⟨Mφ, hMφ_pos, hMφ_bd⟩ : ∃ M > 0, ∀ t ∈ Set.Icc r₁ r₂, |φ t| ≤ M := by
    obtain ⟨t₀, _, ht₀_max⟩ := (isCompact_Icc (a := r₁) (b := r₂)).exists_isMaxOn
      ⟨r₁, le_rfl, by linarith⟩ hφ_cd.continuous.abs.continuousOn
    exact ⟨|φ t₀| + 1, by positivity, fun t ht => by
      have h1 : |φ t| ≤ |φ t₀| := ht₀_max ht
      linarith⟩
  let ε₀ : ℝ := δ_tgt / (Mφ + 1)
  have hε₀_pos : 0 < ε₀ := div_pos hδtgt_pos (by positivity)
  have hmaps_tgt : ∀ v : Euc4, ‖v‖ < ε₀ → ∀ t ∈ Set.Icc r₁ r₂, e (γ t) + φ t • v ∈ e.target := by
    intro v hv t ht
    refine hδtgt_sub (e (γ t)) ⟨t, ht, rfl⟩ ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : |φ t| * ‖v‖ ≤ Mφ * ‖v‖ := mul_le_mul_of_nonneg_right (hMφ_bd t ht) (norm_nonneg v)
    have h2 : Mφ * ε₀ < δ_tgt := by
      dsimp only [ε₀]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < Mφ + 1)]
      nlinarith [hδtgt_pos]
    nlinarith [hMφ_pos]
  have hEq_outside : ∀ v : Euc4, ∀ t ∉ Set.Ioo r₁' r₂', pertCurve4D e γ φ r₁ r₂ v t = γ t := by
    intro v t ht
    dsimp only [pertCurve4D]
    split_ifs with hIoo
    · rw [hφ_supp t ht, zero_smul, add_zero, e.left_inv (hγ_esrc t ⟨hIoo.1.le, hIoo.2.le⟩)]
    · rfl
  -- Step 2: Joint `ContMDiffOn ∞` on `Ioo a b ×ˢ ball 0 ε₀` by covering with TWO open sets!
  have hjoint_sm : ContMDiffOn (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞
      (fun p : ℝ × Euc4 => pertCurve4D e γ φ r₁ r₂ p.2 p.1)
      (Set.Ioo a b ×ˢ Metric.ball (0 : Euc4) ε₀) := by
    intro ⟨t, v⟩ ⟨ht, hv⟩
    rw [Metric.mem_ball, dist_zero_right] at hv
    by_cases hIoo : t ∈ Set.Ioo r₁ r₂
    · have hO : IsOpen (Set.Ioo r₁ r₂ ×ˢ Metric.ball (0 : Euc4) ε₀) := isOpen_Ioo.prod Metric.isOpen_ball
      have hmem : (t, v) ∈ Set.Ioo r₁ r₂ ×ˢ Metric.ball (0 : Euc4) ε₀ :=
        ⟨hIoo, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
      have hadd_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => e (γ p.1) + φ p.1 • p.2)
          (Set.Ioo r₁ r₂ ×ˢ Metric.ball (0 : Euc4) ε₀) :=
        ((heγ_cd.mono (t := Set.Ioo r₁ r₂) fun s hs => hIcc_O ⟨hs.1.le, hs.2.le⟩).comp contDiff_fst.contDiffOn
          fun _ hp => (by exact hp.1)).add
          ((hφ_cd.comp contDiff_fst).contDiffOn.smul contDiff_snd.contDiffOn)
      have hloc_sm : ContMDiffOn (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞
          (fun p : ℝ × Euc4 => e.symm (e (γ p.1) + φ p.1 • p.2))
          (Set.Ioo r₁ r₂ ×ˢ Metric.ball (0 : Euc4) ε₀) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he_max).comp hadd_cd.contMDiffOn
          fun p hp => hmaps_tgt p.2 (by simpa [Metric.mem_ball, dist_zero_right] using hp.2) p.1
            ⟨hp.1.1.le, hp.1.2.le⟩
      have hev : (fun p : ℝ × Euc4 => pertCurve4D e γ φ r₁ r₂ p.2 p.1) =ᶠ[𝓝 (t, v)]
          (fun p : ℝ × Euc4 => e.symm (e (γ p.1) + φ p.1 • p.2)) := by
        filter_upwards [hO.mem_nhds hmem] with p hp
        dsimp only [pertCurve4D]; simp only [hp.1, ↓reduceIte]
      exact ((hloc_sm.contMDiffAt (hO.mem_nhds hmem)).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hnot : t ∉ Set.Icc r₁' r₂' := fun h => hIoo ⟨by linarith [h.1], by linarith [h.2]⟩
      have hO : IsOpen ((Set.Ioo a b \ Set.Icc r₁' r₂') ×ˢ Metric.ball (0 : Euc4) ε₀) :=
        (isOpen_Ioo.sdiff isClosed_Icc).prod Metric.isOpen_ball
      have hmem : (t, v) ∈ (Set.Ioo a b \ Set.Icc r₁' r₂') ×ˢ Metric.ball (0 : Euc4) ε₀ :=
        ⟨⟨ht, hnot⟩, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
      have hev : (fun p : ℝ × Euc4 => pertCurve4D e γ φ r₁ r₂ p.2 p.1) =ᶠ[𝓝 (t, v)]
          (fun p : ℝ × Euc4 => γ p.1) := by
        filter_upwards [hO.mem_nhds hmem] with p hp
        exact hEq_outside p.2 p.1 (fun h => hp.1.2 ⟨h.1.le, h.2.le⟩)
      have hγ_fst : ContMDiffAt (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun p : ℝ × Euc4 => γ p.1) (t, v) :=
        (hγ_sm.contMDiffAt (isOpen_Ioo.mem_nhds ht)).comp (t, v) contDiffAt_fst.contMDiffAt
      exact (hγ_fst.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hv_sm : ∀ v : Euc4, ‖v‖ < ε₀ →
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (pertCurve4D e γ φ r₁ r₂ v) (Set.Ioo a b) := fun v hv =>
    hjoint_sm.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      fun t ht => ⟨ht, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
  refine ⟨ε₀, hε₀_pos, hmaps_tgt, hv_sm, fun v hv t ht => ?_, hEq_outside, hjoint_sm,
    fun v hv t ht ch hch_max hsrc => ?_⟩
  · have he_eq : ∀ s ∈ Set.Ioo r₁ r₂, e (pertCurve4D e γ φ r₁ r₂ v s) = e (γ s) + φ s • v := fun s hs => by
      dsimp only [pertCurve4D]; rw [ite_eq_left hs]
      exact e.right_inv (hmaps_tgt v hv s ⟨hs.1.le, hs.2.le⟩)
    refine ⟨he_eq t ht, ?_⟩
    have hev : (e ∘ pertCurve4D e γ φ r₁ r₂ v) =ᶠ[𝓝 t] fun s => e (γ s) + φ s • v := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact he_eq s hs
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (e ∘ γ) (deriv (e ∘ γ) t) t :=
      ((heγ_cd.contDiffAt (hO_esrc.mem_nhds (hIcc_O ⟨ht.1.le, ht.2.le⟩))).differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (fun s => φ s • v) (deriv φ t • v) t :=
      ((hφ_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt).smul_const v
    exact (hd1.fun_add hd2).deriv
  · -- Partial derivative identity: `deriv (ch ∘ pertCurve v) t = fderiv (ch ∘ pertCurve) (t, v) (1, 0)`!
    have hO_ch : IsOpen ((Set.Ioo a b ×ˢ Metric.ball (0 : Euc4) ε₀) ∩
        (fun p : ℝ × Euc4 => pertCurve4D e γ φ r₁ r₂ p.2 p.1) ⁻¹' ch.source) :=
      hjoint_sm.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod Metric.isOpen_ball) ch.open_source
    have hcd_p : ContDiffAt ℝ ∞ (fun p : ℝ × Euc4 => ch (pertCurve4D e γ φ r₁ r₂ p.2 p.1)) (t, v) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas hch_max).contMDiffAt (ch.open_source.mem_nhds hsrc)).comp (t, v)
          (hjoint_sm.contMDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
            ⟨ht, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩))
    have hline : HasDerivAt (fun s : ℝ => (s, v)) (1, (0 : Euc4)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t v)
    exact ((hcd_p.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline).deriv

/-- **Quantitative Openness / Stability of `pertCurve4D`**:
For any `γ : ℝ → M` (`C^∞` on `Ioo a b`) and chart perturbation `pertCurve4D e γ φ r₁ r₂ v`:
1. If `γ '' K_sub ⊆ W` (`K_sub ⊆ Ioo a b` compact, `W` open), then `∃ ε > 0`, `‖v‖ < ε → pertCurve '' K_sub ⊆ W`.
2. If `deriv (ch ∘ γ) t ≠ 0` on compact `K_imm ⊆ Ioo a b`, then `∃ ε > 0`, `‖v‖ < ε → deriv ≠ 0` on `K_imm`.
3. If `γ` is an injective immersion on `Icc a₁ b₁ ⊆ Ioo a b`, then `∃ ε > 0`, `‖v‖ < ε → Set.InjOn (pertCurve v) (Icc a₁ b₁)`! -/
private lemma pertCurve4D_stability_open_imm_emb
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b r₁ r₁' r₂' r₂ : ℝ}
    (hr1 : a < r₁) (hr1' : r₁ < r₁') (hr12 : r₁' < r₂') (hr2' : r₂' < r₂) (hr2 : r₂ < b)
    {γ : ℝ → M} (hγ_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo a b))
    {e : OpenPartialHomeomorph M Euc4}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0)
    {K_open : Set ℝ} (hKopen_cpt : IsCompact K_open) (hKopen_sub : K_open ⊆ Set.Ioo a b)
    {W : Set M} (hW_open : IsOpen W) (hγ_W : γ '' K_open ⊆ W)
    {K_imm : Set ℝ} (hKimm_cpt : IsCompact K_imm) (hKimm_sub : K_imm ⊆ Set.Ioo a b)
    (hγ_immK : ∀ t ∈ K_imm, ∀ (ch : OpenPartialHomeomorph M Euc4),
      ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) :
    ∃ ε > 0,
      (∀ v : Euc4, ‖v‖ < ε → ∀ t ∈ Set.Icc r₁ r₂, e (γ t) + φ t • v ∈ e.target) ∧
      (∀ v : Euc4, ‖v‖ < ε → ∀ t ∈ K_open, pertCurve4D e γ φ r₁ r₂ v t ∈ W) ∧
      (∀ v : Euc4, ‖v‖ < ε → ∀ t ∈ K_imm, ∀ (ch : OpenPartialHomeomorph M Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M →
        pertCurve4D e γ φ r₁ r₂ v t ∈ ch.source → deriv (ch ∘ pertCurve4D e γ φ r₁ r₂ v) t ≠ 0) ∧
      (∀ (a₁ b₁ : ℝ), Set.Icc a₁ b₁ ⊆ K_imm → Set.InjOn γ (Set.Icc a₁ b₁) →
        ∃ ε_emb > 0, ε_emb ≤ ε ∧ ∀ v : Euc4, ‖v‖ < ε_emb →
          Set.InjOn (pertCurve4D e γ φ r₁ r₂ v) (Set.Icc a₁ b₁)) := by
  obtain ⟨ε₀, hε₀_pos, hmaps_tgt, _, _, _, hjoint_sm, hderiv_eq⟩ :=
    pertCurve4D_regularity_and_stability hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hφ_cd hφ_supp
  let P : ℝ × Euc4 → M := fun p => pertCurve4D e γ φ r₁ r₂ p.2 p.1
  have hP0 : ∀ t ∈ Set.Ioo a b, P (t, 0) = γ t := fun t _ => by
    dsimp only [P, pertCurve4D]; split_ifs with h
    · rw [smul_zero, add_zero, e.left_inv (hγ_esrc t ⟨h.1.le, h.2.le⟩)]
    · rfl
  -- Part A: Tube lemma for `K_open` staying in `W`!
  have hεW_ex : ∃ ε_W > 0, ε_W ≤ ε₀ ∧ ∀ v : Euc4, ‖v‖ < ε_W → ∀ t ∈ K_open, P (t, v) ∈ W := by
    let O_W : Set (ℝ × Euc4) := (Set.Ioo a b ×ˢ Metric.ball (0 : Euc4) ε₀) ∩ P ⁻¹' W
    have hOW_open : IsOpen O_W :=
      hjoint_sm.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod Metric.isOpen_ball) hW_open
    have hsub : K_open ×ˢ ({(0 : Euc4)} : Set Euc4) ⊆ O_W := by
      rintro ⟨t, v⟩ ⟨ht, hv⟩
      rw [Set.mem_singleton_iff] at hv; subst hv
      refine ⟨⟨hKopen_sub ht, Metric.mem_ball_self hε₀_pos⟩, ?_⟩
      change P (t, 0) ∈ W; rw [hP0 t (hKopen_sub ht)]; exact hγ_W ⟨t, ht, rfl⟩
    obtain ⟨U₁, U₂, _, hU₂_open, hKU₁, h0U₂, hprod⟩ :=
      generalized_tube_lemma hKopen_cpt isCompact_singleton hOW_open hsub
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU₂_open 0 (h0U₂ rfl)
    refine ⟨min ε₀ ρ, lt_min hε₀_pos hρ_pos, min_le_left _ _, fun v hv t ht => ?_⟩
    have hv_ball : v ∈ Metric.ball (0 : Euc4) ρ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hv (min_le_right _ _)
    have hmem : (t, v) ∈ O_W := hprod (Set.mk_mem_prod (hKU₁ ht) (hρ_sub hv_ball))
    exact hmem.2
  obtain ⟨ε_W, hεW_pos, hεW_le, hεW_prop⟩ := hεW_ex
  -- Part B: Tube lemma for `deriv ≠ 0` on `K_imm`!
  have hεI_ex : ∃ ε_I > 0, ε_I ≤ ε_W ∧
      ∀ v : Euc4, ‖v‖ < ε_I → ∀ t ∈ K_imm, ∀ (ch : OpenPartialHomeomorph M Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → P (t, v) ∈ ch.source →
        deriv (ch ∘ pertCurve4D e γ φ r₁ r₂ v) t ≠ 0 := by
    have hpt_open : ∀ t₀ ∈ K_imm, ∃ (U_t : Set ℝ) (δ_t : ℝ),
        IsOpen U_t ∧ t₀ ∈ U_t ∧ U_t ⊆ Set.Ioo a b ∧ 0 < δ_t ∧ δ_t ≤ ε_W ∧
        ∀ t ∈ U_t, ∀ v : Euc4, ‖v‖ < δ_t →
          P (t, v) ∈ (chartAt Euc4 (γ t₀)).source ∧
          deriv (chartAt Euc4 (γ t₀) ∘ pertCurve4D e γ φ r₁ r₂ v) t ≠ 0 := by
      intro t₀ ht₀
      let ch₀ := chartAt Euc4 (γ t₀)
      have hch₀_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (γ t₀)
      have hsrc₀ : γ t₀ ∈ ch₀.source := mem_chart_source Euc4 (γ t₀)
      let O₀ : Set (ℝ × Euc4) := (Set.Ioo a b ×ˢ Metric.ball (0 : Euc4) ε_W) ∩ P ⁻¹' ch₀.source
      have hO₀_open : IsOpen O₀ :=
        (hjoint_sm.continuousOn.mono (Set.prod_mono Subset.rfl (Metric.ball_subset_ball hεW_le))).isOpen_inter_preimage
          (isOpen_Ioo.prod Metric.isOpen_ball) ch₀.open_source
      have ht₀0_O₀ : (t₀, (0 : Euc4)) ∈ O₀ :=
        ⟨⟨hKimm_sub ht₀, Metric.mem_ball_self hεW_pos⟩, by change P (t₀, 0) ∈ ch₀.source; rwa [hP0 t₀ (hKimm_sub ht₀)]⟩
      have hcomp_cd : ContDiffOn ℝ ∞ (ch₀ ∘ P) O₀ :=
        contMDiffOn_iff_contDiffOn.mp <|
          (contMDiffOn_of_mem_maximalAtlas hch₀_max).comp
            (hjoint_sm.mono (by exact fun p hp => ⟨hp.1.1, Metric.ball_subset_ball hεW_le hp.1.2⟩)) Set.inter_subset_right
      have hdf_cont : ContinuousOn (fun p : ℝ × Euc4 => fderiv ℝ (ch₀ ∘ P) p (1, 0)) O₀ :=
        ((ContinuousLinearMap.apply ℝ Euc4 ((1 : ℝ), (0 : Euc4))).continuous.comp_continuousOn
          (hcomp_cd.fderiv_of_isOpen hO₀_open (m := 0) (by simp)).continuousOn)
      let O₁ : Set (ℝ × Euc4) := {p ∈ O₀ | fderiv ℝ (ch₀ ∘ P) p (1, 0) ≠ 0}
      have hO₁_open : IsOpen O₁ := hdf_cont.isOpen_inter_preimage hO₀_open isOpen_ne
      have ht₀_O₁ : (t₀, (0 : Euc4)) ∈ O₁ := by
        refine ⟨ht₀0_O₀, ?_⟩
        have hEq_d := hderiv_eq 0 (by simpa using hε₀_pos) t₀ (hKimm_sub ht₀) ch₀ hch₀_max
          (by change P (t₀, 0) ∈ ch₀.source; rwa [hP0 t₀ (hKimm_sub ht₀)])
        have hP0_fn : (ch₀ ∘ pertCurve4D e γ φ r₁ r₂ 0) =ᶠ[𝓝 t₀] (ch₀ ∘ γ) := by
          filter_upwards [isOpen_Ioo.mem_nhds (hKimm_sub ht₀)] with s hs
          change ch₀ (P (s, 0)) = ch₀ (γ s); rw [hP0 s hs]
        change (fderiv ℝ (fun p : ℝ × Euc4 => ch₀ (pertCurve4D e γ φ r₁ r₂ p.2 p.1)) (t₀, 0)) (1, 0) ≠ 0
        rw [← hEq_d, hP0_fn.deriv_eq]
        exact hγ_immK t₀ ht₀ ch₀ hch₀_max hsrc₀
      obtain ⟨U_t, V_v, hUt_open, hVv_open, ht₀U, h0V, hprod⟩ :=
        isOpen_prod_iff.mp hO₁_open t₀ 0 ht₀_O₁
      obtain ⟨δ_t, hδt_pos, hδt_sub⟩ := Metric.isOpen_iff.mp hVv_open 0 h0V
      refine ⟨U_t ∩ Set.Ioo a b, min ε_W δ_t, hUt_open.inter isOpen_Ioo, ⟨ht₀U, hKimm_sub ht₀⟩,
        Set.inter_subset_right, lt_min hεW_pos hδt_pos, min_le_left _ _, fun t ht v hv => ?_⟩
      have hv_V : v ∈ V_v := hδt_sub (by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hv (min_le_right _ _))
      have hmem1 : (t, v) ∈ O₁ := hprod (Set.mk_mem_prod ht.1 hv_V)
      refine ⟨hmem1.1.2, ?_⟩
      rw [hderiv_eq v (lt_of_lt_of_le hv ((min_le_left _ _).trans hεW_le)) t ht.2 ch₀ hch₀_max hmem1.1.2]
      exact hmem1.2
    -- Finite subcover of compact `K_imm`!
    by_cases hKne : K_imm.Nonempty
    · have hcov_all : ∀ t : ℝ, ∃ (U_t : Set ℝ) (δ_t : ℝ),
          IsOpen U_t ∧ (t ∈ K_imm → t ∈ U_t) ∧ 0 < δ_t ∧ δ_t ≤ ε_W ∧
          (t ∈ K_imm → ∀ s ∈ U_t, ∀ v : Euc4, ‖v‖ < δ_t →
            P (s, v) ∈ (chartAt Euc4 (γ t)).source ∧
            deriv (chartAt Euc4 (γ t) ∘ pertCurve4D e γ φ r₁ r₂ v) s ≠ 0) := fun t => by
        by_cases ht : t ∈ K_imm
        · obtain ⟨U_t, δ_t, hUo, htU, _, hδp, hδle, hprop⟩ := hpt_open t ht
          exact ⟨U_t, δ_t, hUo, fun _ => htU, hδp, hδle, fun _ => hprop⟩
        · exact ⟨Set.univ, ε_W, isOpen_univ, fun h => False.elim (ht h), hεW_pos, le_rfl, fun h => False.elim (ht h)⟩
      choose U_t δ_t hUt_open hUt_mem hδt_pos hδt_le hUt_prop using hcov_all
      obtain ⟨F, hFK, hF_fin, hF_cov⟩ := hKimm_cpt.elim_finite_subcover_image
        (fun t _ => hUt_open t) (fun t ht => mem_iUnion₂.mpr ⟨t, ht, hUt_mem t ht⟩)
      have hF_ne : F.Nonempty := by
        rcases hKne with ⟨t₀, ht₀⟩; obtain ⟨t₁, ht₁F, _⟩ := mem_iUnion₂.mp (hF_cov ht₀); exact ⟨t₁, ht₁F⟩
      let Ffin := hF_fin.toFinset
      have hFfin_ne : Ffin.Nonempty := by simpa [Ffin] using hF_ne
      let ε_I : ℝ := Ffin.inf' hFfin_ne δ_t
      have hεI_pos : 0 < ε_I := by rw [Finset.lt_inf'_iff]; intro t _; exact hδt_pos t
      have hεI_le : ε_I ≤ ε_W := by
        rcases hFfin_ne with ⟨t₀, ht₀⟩
        exact (Finset.inf'_le δ_t ht₀).trans (hδt_le t₀)
      refine ⟨ε_I, hεI_pos, hεI_le, fun v hv t ht ch hch_max hsrc => ?_⟩
      obtain ⟨t₀, ht₀F, htU₀⟩ := mem_iUnion₂.mp (hF_cov ht)
      have hv_t0 : ‖v‖ < δ_t t₀ := lt_of_lt_of_le hv (Finset.inf'_le δ_t ((Set.Finite.mem_toFinset _).mpr ht₀F))
      obtain ⟨hsrc0, hne0⟩ := hUt_prop t₀ (hFK ht₀F) t htU₀ v hv_t0
      -- Transfer non-vanishing derivative from `ch₀ = chartAt (γ t₀)` to arbitrary chart `ch`!
      let ch₀ := chartAt Euc4 (γ t₀)
      have hch₀_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (γ t₀)
      have hv_sm_t : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (pertCurve4D e γ φ r₁ r₂ v) t :=
        (hjoint_sm.contMDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
          ⟨hKimm_sub ht, by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hv (hεI_le.trans hεW_le)⟩)).comp t
          (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
      have hev : (ch₀ ∘ pertCurve4D e γ φ r₁ r₂ v) =ᶠ[𝓝 t] (ch₀ ∘ ch.symm) ∘ (ch ∘ pertCurve4D e γ φ r₁ r₂ v) := by
        filter_upwards [hv_sm_t.continuousAt.preimage_mem_nhds (ch.open_source.mem_nhds hsrc)] with s hs
        change ch₀ (pertCurve4D e γ φ r₁ r₂ v s) = ch₀ (ch.symm (ch (pertCurve4D e γ φ r₁ r₂ v s)))
        rw [ch.left_inv hs]
      have htr_cd : ContDiffAt ℝ ∞ (ch₀ ∘ ch.symm) (ch (P (t, v))) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas hch₀_max).contMDiffAt
            (by rw [ch.left_inv hsrc]; exact ch₀.open_source.mem_nhds hsrc0)).comp (ch (P (t, v)))
            ((contMDiffOn_symm_of_mem_maximalAtlas hch_max).contMDiffAt (ch.open_target.mem_nhds (ch.map_source hsrc)))
      have hch_cd : ContDiffAt ℝ ∞ (ch ∘ pertCurve4D e γ φ r₁ r₂ v) t :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas hch_max).contMDiffAt (ch.open_source.mem_nhds hsrc)).comp t hv_sm_t
      have hfd_eq : deriv (ch₀ ∘ pertCurve4D e γ φ r₁ r₂ v) t =
          fderiv ℝ (ch₀ ∘ ch.symm) (ch (P (t, v))) (deriv (ch ∘ pertCurve4D e γ φ r₁ r₂ v) t) := by
        rw [hev.deriv_eq]
        exact ((htr_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
          (hch_cd.differentiableAt (by simp)).hasDerivAt).deriv
      intro hzero
      rw [hzero, map_zero] at hfd_eq
      exact hne0 hfd_eq
    · exact ⟨ε_W, hεW_pos, le_rfl, fun _ _ t ht => False.elim (hKne ⟨t, ht⟩)⟩
  obtain ⟨ε_I, hεI_pos, hεI_le, hεI_prop⟩ := hεI_ex
  refine ⟨ε_I, hεI_pos, fun v hv => hmaps_tgt v (lt_of_lt_of_le hv (hεI_le.trans hεW_le)),
    fun v hv => hεW_prop v (lt_of_lt_of_le hv hεI_le), hεI_prop, ?_⟩
  -- Part C: Global embedding stability on any `Icc a₁ b₁ ⊆ K_imm` via sequential compactness + 1D Rolle's theorem!
  intro a₁ b₁ hIcc_K hγ_inj
  by_contra hnot
  push Not at hnot
  have hbad : ∀ n : ℕ, ∃ (v : Euc4) (s t : ℝ),
      ‖v‖ < ε_I / ((n : ℝ) + 1) ∧ s ∈ Set.Icc a₁ b₁ ∧ t ∈ Set.Icc a₁ b₁ ∧
      s ≠ t ∧ P (s, v) = P (t, v) := by
    intro n
    have hrn_pos : 0 < ε_I / ((n : ℝ) + 1) := div_pos hεI_pos (by positivity)
    have hrn_le : ε_I / ((n : ℝ) + 1) ≤ ε_I :=
      div_le_self hεI_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨v, hv, hnot_inj⟩ := hnot (ε_I / ((n : ℝ) + 1)) hrn_pos hrn_le
    unfold Set.InjOn at hnot_inj; push Not at hnot_inj
    obtain ⟨s, hs, t, ht, hEq, hne⟩ := hnot_inj
    exact ⟨v, s, t, hv, hs, ht, hne, hEq⟩
  choose vSeq sSeq tSeq hvSeq hsSeq htSeq hst_ne hst_Eq using hbad
  obtain ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun n => (sSeq n, tSeq n))
      fun n => ⟨hsSeq n, htSeq n⟩
  have hs_lim : Tendsto (sSeq ∘ ψ) atTop (𝓝 s₀) := (continuous_fst.tendsto (s₀, t₀)).comp hψ_lim
  have ht_lim : Tendsto (tSeq ∘ ψ) atTop (𝓝 t₀) := (continuous_snd.tendsto (s₀, t₀)).comp hψ_lim
  have hv_lim : Tendsto (vSeq ∘ ψ) atTop (𝓝 (0 : Euc4)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun n : ℕ => ε_I / ((ψ n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
        hψ_mono.tendsto_atTop
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hvSeq (ψ n)).le) h1
  have hPs : Tendsto (fun n => P (sSeq (ψ n), vSeq (ψ n))) atTop (𝓝 (γ s₀)) := by
    rw [← hP0 s₀ (hKimm_sub (hIcc_K hs₀))]
    exact (hjoint_sm.continuousOn.continuousAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
      ⟨hKimm_sub (hIcc_K hs₀), Metric.mem_ball_self hε₀_pos⟩)).tendsto.comp (hs_lim.prodMk_nhds hv_lim)
  have hPt : Tendsto (fun n => P (tSeq (ψ n), vSeq (ψ n))) atTop (𝓝 (γ t₀)) := by
    rw [← hP0 t₀ (hKimm_sub (hIcc_K ht₀))]
    exact (hjoint_sm.continuousOn.continuousAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
      ⟨hKimm_sub (hIcc_K ht₀), Metric.mem_ball_self hε₀_pos⟩)).tendsto.comp (ht_lim.prodMk_nhds hv_lim)
  have hs₀_eq_t₀ : s₀ = t₀ := by
    have hEq_lim : γ s₀ = γ t₀ :=
      tendsto_nhds_unique hPs (hPt.congr fun n => (hst_Eq (ψ n)).symm)
    exact hγ_inj hs₀ ht₀ hEq_lim
  subst hs₀_eq_t₀
  -- Rolle's theorem on `s ↦ ⟪ch (P (s, v)), u₀⟫` near `(s₀, 0)`!
  let ch := chartAt Euc4 (γ s₀)
  have hch_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (γ s₀)
  have hsrc₀ : γ s₀ ∈ ch.source := mem_chart_source Euc4 (γ s₀)
  let O_ch : Set (ℝ × Euc4) := (Set.Ioo a b ×ˢ Metric.ball (0 : Euc4) ε₀) ∩ P ⁻¹' ch.source
  have hOch_open : IsOpen O_ch :=
    hjoint_sm.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod Metric.isOpen_ball) ch.open_source
  have hs₀0_O : (s₀, (0 : Euc4)) ∈ O_ch :=
    ⟨⟨hKimm_sub (hIcc_K hs₀), Metric.mem_ball_self hε₀_pos⟩,
     by change P (s₀, 0) ∈ ch.source; rwa [hP0 s₀ (hKimm_sub (hIcc_K hs₀))]⟩
  have hcomp_cd : ContDiffOn ℝ ∞ (ch ∘ P) O_ch :=
    contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas hch_max).comp (hjoint_sm.mono Set.inter_subset_left) Set.inter_subset_right
  let u₀ : Euc4 := deriv (ch ∘ γ) s₀
  have hu₀_ne : u₀ ≠ 0 := hγ_immK s₀ (hIcc_K hs₀) ch hch_max hsrc₀
  have hpos₀ : 0 < ⟪fderiv ℝ (ch ∘ P) (s₀, 0) (1, 0), u₀⟫ := by
    have hEq_d := hderiv_eq 0 (by simpa using hε₀_pos) s₀ (hKimm_sub (hIcc_K hs₀)) ch hch_max
      (by change P (s₀, 0) ∈ ch.source; rwa [hP0 s₀ (hKimm_sub (hIcc_K hs₀))])
    have hP0_fn : (ch ∘ pertCurve4D e γ φ r₁ r₂ 0) =ᶠ[𝓝 s₀] (ch ∘ γ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hKimm_sub (hIcc_K hs₀))] with s hs
      change ch (P (s, 0)) = ch (γ s); rw [hP0 s hs]
    change 0 < ⟪fderiv ℝ (fun p : ℝ × Euc4 => ch (pertCurve4D e γ φ r₁ r₂ p.2 p.1)) (s₀, 0) (1, 0), u₀⟫
    rw [← hEq_d, hP0_fn.deriv_eq, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
  have hsc_cont : ContinuousOn (fun p : ℝ × Euc4 => ⟪fderiv ℝ (ch ∘ P) p (1, 0), u₀⟫) O_ch :=
    ((ContinuousLinearMap.apply ℝ Euc4 ((1 : ℝ), (0 : Euc4))).continuous.comp_continuousOn
      (hcomp_cd.fderiv_of_isOpen hOch_open (m := 0) (by simp)).continuousOn).inner (𝕜 := ℝ) continuousOn_const
  let O_pos : Set (ℝ × Euc4) := {p ∈ O_ch | 0 < ⟪fderiv ℝ (ch ∘ P) p (1, 0), u₀⟫}
  have hOpos_open : IsOpen O_pos := hsc_cont.isOpen_inter_preimage hOch_open isOpen_Ioi
  obtain ⟨U_s, V_v, hUs_open, hVv_open, hs₀U, h0V, hprod⟩ :=
    isOpen_prod_iff.mp hOpos_open s₀ 0 ⟨hs₀0_O, hpos₀⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hUs_open s₀ hs₀U
  have hEvS : ∀ᶠ n in atTop, sSeq (ψ n) ∈ Metric.ball s₀ η :=
    hs_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))
  have hEvT : ∀ᶠ n in atTop, tSeq (ψ n) ∈ Metric.ball s₀ η :=
    ht_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))
  have hEvV : ∀ᶠ n in atTop, vSeq (ψ n) ∈ V_v := hv_lim.eventually (hVv_open.mem_nhds h0V)
  obtain ⟨n, hsn, htn, hvn⟩ := (hEvS.and (hEvT.and hEvV)).exists
  let s1 := min (sSeq (ψ n)) (tSeq (ψ n))
  let t1 := max (sSeq (ψ n)) (tSeq (ψ n))
  have hlt : s1 < t1 := by
    rcases lt_or_gt_of_ne (hst_ne (ψ n)) with h | h
    · dsimp only [s1, t1]; rwa [min_eq_left h.le, max_eq_right h.le]
    · dsimp only [s1, t1]; rwa [min_eq_right h.le, max_eq_left h.le]
  let g : ℝ → ℝ := fun r => ⟪ch (P (r, vSeq (ψ n))), u₀⟫
  have hIcc_ball : Set.Icc s1 t1 ⊆ Metric.ball s₀ η := fun r hr => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hsn htn ⊢
    dsimp only [s1, t1] at hr
    have hmin : s₀ - η < min (sSeq (ψ n)) (tSeq (ψ n)) := lt_min (by linarith [hsn.1]) (by linarith [htn.1])
    have hmax : max (sSeq (ψ n)) (tSeq (ψ n)) < s₀ + η := max_lt (by linarith [hsn.2]) (by linarith [htn.2])
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hg_cont : ContinuousOn g (Set.Icc s1 t1) := by
    refine ContinuousOn.inner (𝕜 := ℝ) ?_ continuousOn_const
    exact hcomp_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => (hprod (Set.mk_mem_prod (hη_sub (hIcc_ball hr)) hvn)).1
  have hg_eq : g s1 = g t1 := by
    dsimp only [g, s1, t1]
    rcases le_total (sSeq (ψ n)) (tSeq (ψ n)) with h | h
    · rw [min_eq_left h, max_eq_right h, hst_Eq (ψ n)]
    · rw [min_eq_right h, max_eq_left h, hst_Eq (ψ n)]
  obtain ⟨ξ, hξ_Ioo, hξ_zero⟩ := exists_deriv_eq_zero hlt hg_cont hg_eq
  have hξ_O : (ξ, vSeq (ψ n)) ∈ O_pos :=
    hprod (Set.mk_mem_prod (hη_sub (hIcc_ball ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩)) hvn)
  have hξ_vlt : ‖vSeq (ψ n)‖ < ε₀ := by
    have h := hξ_O.1.1.2; rwa [Metric.mem_ball, dist_zero_right] at h
  have hg_deriv : deriv g ξ = ⟪fderiv ℝ (ch ∘ P) (ξ, vSeq (ψ n)) (1, 0), u₀⟫ := by
    have h1 : HasDerivAt (ch ∘ pertCurve4D e γ φ r₁ r₂ (vSeq (ψ n)))
        (deriv (ch ∘ pertCurve4D e γ φ r₁ r₂ (vSeq (ψ n))) ξ) ξ := by
      have hcd : ContDiffAt ℝ ∞ ((ch ∘ P) ∘ fun s : ℝ => (s, vSeq (ψ n))) ξ :=
        (hcomp_cd.contDiffAt (hOch_open.mem_nhds hξ_O.1)).comp ξ (contDiffAt_id.prodMk contDiffAt_const)
      exact (hcd.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun r => ⟪u₀, (ch ∘ pertCurve4D e γ φ r₁ r₂ (vSeq (ψ n))) r⟫)
        ⟪u₀, deriv (ch ∘ pertCurve4D e γ φ r₁ r₂ (vSeq (ψ n))) ξ⟫ ξ :=
      (innerSL ℝ u₀).hasFDerivAt.comp_hasDerivAt ξ h1
    have hg_eq_fn : g = fun r => ⟪u₀, (ch ∘ pertCurve4D e γ φ r₁ r₂ (vSeq (ψ n))) r⟫ :=
      funext fun r => real_inner_comm _ _
    rw [hg_eq_fn, h2.deriv, real_inner_comm]
    have hd_eq := hderiv_eq (vSeq (ψ n)) hξ_vlt ξ hξ_O.1.1.1 ch hch_max hξ_O.1.2
    exact congrArg (fun y => ⟪y, u₀⟫) hd_eq
  have hpos_ξ : 0 < ⟪fderiv ℝ (ch ∘ P) (ξ, vSeq (ψ n)) (1, 0), u₀⟫ := hξ_O.2
  rw [hg_deriv] at hξ_zero; linarith

/-- **Step 2A — Initial `C^∞` Curve From Any Continuous Path `α : Path p q` Inside Open `U ⊆ M⁴`**:
Uses `Smooth4DApproximation.exists_rel_smooth_approx_manifold` on a clamped constant-near-endpoints
reparameterization of `α`! -/
private lemma exists_smooth_curve_of_path_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set M} (hU : IsOpen U) {p q : M}
    (α : Path p q) (hα_U : ∀ t : unitInterval, α t ∈ U) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      ∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ), γ t ∈ U := by
  let e1 : ℝ ≃L[ℝ] Euc 1 :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
  let f : Euc 1 → M := fun x => α (Set.projIcc (0 : ℝ) 1 zero_le_one (3 * x 0 - 1))
  have hf_cont : Continuous f :=
    α.continuous.comp (continuous_projIcc.comp
      ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous).sub continuous_const))
  let C : Set (Euc 1) := e1 '' Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ)
  have hC_cpt : IsCompact C := isCompact_Icc.image e1.continuous
  let A : Set (Euc 1) := {e1 0, e1 1}
  have hA_closed : IsClosed A := (isClosed_singleton).union isClosed_singleton
  let V₀ : Set (Euc 1) := {x : Euc 1 | x 0 < 1 / 3 ∨ 2 / 3 < x 0}
  have hV₀_open : IsOpen V₀ :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const).union
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous)
  have hAV₀ : A ⊆ V₀ := by
    rintro x (rfl | rfl)
    · left; change (0 : ℝ) < 1 / 3; norm_num
    · right; change (2 / 3 : ℝ) < 1; norm_num
  have hf_V₀ : ContMDiffOn (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ f V₀ := by
    intro x hx
    rcases hx with hlt | hgt
    · have hO : IsOpen {y : Euc 1 | y 0 < 1 / 3} :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous continuous_const
      have hev : f =ᶠ[𝓝 x] fun _ => p := by
        filter_upwards [hO.mem_nhds hlt] with y hy
        have hle : 3 * y 0 - 1 ≤ 0 := by linarith [show y 0 < 1 / 3 from hy]
        have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * y 0 - 1) = 0 :=
          Set.projIcc_of_le_left zero_le_one hle
        dsimp only [f]; rw [hp]; exact α.source
      exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hO : IsOpen {y : Euc 1 | 2 / 3 < y 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      have hev : f =ᶠ[𝓝 x] fun _ => q := by
        filter_upwards [hO.mem_nhds hgt] with y hy
        have hge : 1 ≤ 3 * y 0 - 1 := by linarith [show 2 / 3 < y 0 from hy]
        have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * y 0 - 1) = 1 :=
          Set.projIcc_of_right_le zero_le_one hge
        dsimp only [f]; rw [hp]; exact α.target
      exact (contMDiffAt_const.congr_of_eventuallyEq hev).contMDiffWithinAt
  obtain ⟨g, V, _, hCV, _, _, hg_sm, hg_A, hg_U, _⟩ :=
    exists_rel_smooth_approx_manifold hf_cont hC_cpt hU (by rintro _ ⟨x, _, rfl⟩; exact hα_U _)
      hA_closed hV₀_open hAV₀ hf_V₀ zero_lt_one
  refine ⟨g ∘ e1, ?_, ?_, ?_, fun t ht => hg_U (e1 t) ⟨t, ht, rfl⟩⟩
  · exact hg_sm.comp e1.contDiff.contMDiff.contMDiffOn fun t ht => hCV ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  · change g (e1 0) = p
    rw [hg_A (e1 0) (Or.inl rfl)]
    have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (0 : ℝ) - 1) = 0 :=
      Set.projIcc_of_le_left zero_le_one (by norm_num)
    dsimp only [f]; change α (Set.projIcc 0 1 zero_le_one (3 * (0 : ℝ) - 1)) = p
    rw [hp]; exact α.source
  · change g (e1 1) = q
    rw [hg_A (e1 1) (Or.inr rfl)]
    have hp : Set.projIcc (0 : ℝ) 1 zero_le_one (3 * (1 : ℝ) - 1) = 1 :=
      Set.projIcc_of_right_le zero_le_one (by norm_num)
    dsimp only [f]; change α (Set.projIcc 0 1 zero_le_one (3 * (1 : ℝ) - 1)) = q
    rw [hp]; exact α.target

/-- Transfer non-vanishing derivative of a `C^∞` curve from one maximal-atlas chart to another. -/
private lemma deriv_ne_zero_of_chart_deriv_ne_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {γ : ℝ → M} {t : ℝ}
    (hγ_at : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ t)
    {e ch : OpenPartialHomeomorph M Euc4}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hch_max : ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (he_src : γ t ∈ e.source) (hch_src : γ t ∈ ch.source)
    (hne : deriv (e ∘ γ) t ≠ 0) :
    deriv (ch ∘ γ) t ≠ 0 := by
  have hev : (e ∘ γ) =ᶠ[𝓝 t] (e ∘ ch.symm) ∘ (ch ∘ γ) := by
    filter_upwards [hγ_at.continuousAt.preimage_mem_nhds (ch.open_source.mem_nhds hch_src)] with s hs
    change e (γ s) = e (ch.symm (ch (γ s))); rw [ch.left_inv hs]
  have htr_cd : ContDiffAt ℝ ∞ (e ∘ ch.symm) (ch (γ t)) :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
        (by rw [ch.left_inv hch_src]; exact e.open_source.mem_nhds he_src)).comp (ch (γ t))
        ((contMDiffOn_symm_of_mem_maximalAtlas hch_max).contMDiffAt
          (ch.open_target.mem_nhds (ch.map_source hch_src)))
  have hch_cd : ContDiffAt ℝ ∞ (ch ∘ γ) t :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas hch_max).contMDiffAt (ch.open_source.mem_nhds hch_src)).comp t hγ_at
  have hfd : deriv (e ∘ γ) t = fderiv ℝ (e ∘ ch.symm) (ch (γ t)) (deriv (ch ∘ γ) t) := by
    rw [hev.deriv_eq]
    exact ((htr_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hch_cd.differentiableAt (by simp)).hasDerivAt).deriv
  intro hzero
  rw [hzero, map_zero] at hfd
  exact hne hfd

/-- `pertCurve4D` leaves `γ t` unchanged wherever `φ t = 0`. -/
private lemma pertCurve4D_eq_of_phi_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    (e : OpenPartialHomeomorph M Euc4) (γ : ℝ → M) (φ : ℝ → ℝ) (r₁ r₂ : ℝ)
    (v : Euc4) {t : ℝ} (hsrc : t ∈ Set.Ioo r₁ r₂ → γ t ∈ e.source) (hφ0 : φ t = 0) :
    pertCurve4D e γ φ r₁ r₂ v t = γ t := by
  dsimp only [pertCurve4D]; split_ifs with h
  · rw [hφ0, zero_smul, add_zero, e.left_inv (hsrc h)]
  · rfl

/-- Tube lemma for preserving a finite family of compact-in-open conditions under `pertCurve4D`. -/
private lemma pertCurve4D_preserves_finite_open_conds
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b r₁ r₁' r₂' r₂ : ℝ}
    (hr1 : a < r₁) (hr1' : r₁ < r₁') (hr12 : r₁' < r₂') (hr2' : r₂' < r₂) (hr2 : r₂ < b)
    {γ : ℝ → M} (hγ_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo a b))
    {e : OpenPartialHomeomorph M Euc4}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0)
    {ι : Type*} [Fintype ι]
    (K : ι → Set ℝ) (hK_cpt : ∀ i, IsCompact (K i)) (hK_sub : ∀ i, K i ⊆ Set.Ioo a b)
    (W : ι → Set M) (hW_open : ∀ i, IsOpen (W i)) (hγ_W : ∀ i, γ '' K i ⊆ W i) :
    ∃ ε > 0, ∀ v : Euc4, ‖v‖ < ε → ∀ i : ι, ∀ t ∈ K i, pertCurve4D e γ φ r₁ r₂ v t ∈ W i := by
  classical
  have hsingle : ∀ i : ι, ∃ ε > 0, ∀ v : Euc4, ‖v‖ < ε → ∀ t ∈ K i,
      pertCurve4D e γ φ r₁ r₂ v t ∈ W i := fun i => by
    obtain ⟨ε, hε_pos, _, hW, _, _⟩ := pertCurve4D_stability_open_imm_emb hr1 hr1' hr12 hr2' hr2
      hγ_sm he_max hγ_esrc hφ_cd hφ_supp (hK_cpt i) (hK_sub i) (hW_open i) (hγ_W i)
      isCompact_empty (Set.empty_subset _) (fun _ h => False.elim h)
    exact ⟨ε, hε_pos, hW⟩
  choose εi hεi_pos hεi_prop using hsingle
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨(Finset.univ : Finset ι).inf' hne εi,
      (Finset.lt_inf'_iff hne).mpr (fun i _ => hεi_pos i), fun v hv i t ht => ?_⟩
    exact hεi_prop i v (lt_of_lt_of_le hv (Finset.inf'_le εi (Finset.mem_univ i))) t ht
  · refine ⟨1, zero_lt_one, fun _ _ i => False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩

/-- Tube lemma for preserving disjointness of images of two compact intervals under `pertCurve4D`. -/
private lemma pertCurve4D_preserves_disjoint_images
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b r₁ r₁' r₂' r₂ : ℝ}
    (hr1 : a < r₁) (hr1' : r₁ < r₁') (hr12 : r₁' < r₂') (hr2' : r₂' < r₂) (hr2 : r₂ < b)
    {γ : ℝ → M} (hγ_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo a b))
    {e : OpenPartialHomeomorph M Euc4}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0)
    {K₁ K₂ : Set ℝ} (hK1_cpt : IsCompact K₁) (hK1_sub : K₁ ⊆ Set.Ioo a b)
    (hK2_cpt : IsCompact K₂) (hK2_sub : K₂ ⊆ Set.Ioo a b)
    (hdisj : Disjoint (γ '' K₁) (γ '' K₂)) :
    ∃ ε > 0, ∀ v : Euc4, ‖v‖ < ε →
      Disjoint (pertCurve4D e γ φ r₁ r₂ v '' K₁) (pertCurve4D e γ φ r₁ r₂ v '' K₂) := by
  obtain ⟨ε₀, hε₀_pos, _, _, _, _, hjoint_sm, _⟩ :=
    pertCurve4D_regularity_and_stability hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hφ_cd hφ_supp
  let P : ℝ × Euc4 → M := fun p => pertCurve4D e γ φ r₁ r₂ p.2 p.1
  have hP0 : ∀ t ∈ Set.Ioo a b, P (t, 0) = γ t := fun t _ => by
    dsimp only [P, pertCurve4D]; split_ifs with h
    · rw [smul_zero, add_zero, e.left_inv (hγ_esrc t ⟨h.1.le, h.2.le⟩)]
    · rfl
  let Qmap : (ℝ × ℝ) × Euc4 → M × M := fun q => (P (q.1.1, q.2), P (q.1.2, q.2))
  let D : Set ((ℝ × ℝ) × Euc4) := (Set.Ioo a b ×ˢ Set.Ioo a b) ×ˢ Metric.ball (0 : Euc4) ε₀
  have hD_open : IsOpen D := (isOpen_Ioo.prod isOpen_Ioo).prod Metric.isOpen_ball
  have hQ_cont : ContinuousOn Qmap D := by
    have h1 : ContinuousOn (fun q : (ℝ × ℝ) × Euc4 => P (q.1.1, q.2)) D :=
      hjoint_sm.continuousOn.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => ⟨hq.1.1, hq.2⟩
    have h2 : ContinuousOn (fun q : (ℝ × ℝ) × Euc4 => P (q.1.2, q.2)) D :=
      hjoint_sm.continuousOn.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => ⟨hq.1.2, hq.2⟩
    exact h1.prodMk h2
  have hne_open : IsOpen {xy : M × M | xy.1 ≠ xy.2} := isOpen_ne_fun continuous_fst continuous_snd
  let O_disj : Set ((ℝ × ℝ) × Euc4) := D ∩ Qmap ⁻¹' {xy : M × M | xy.1 ≠ xy.2}
  have hO_open : IsOpen O_disj := hQ_cont.isOpen_inter_preimage hD_open hne_open
  have hsub : (K₁ ×ˢ K₂) ×ˢ ({(0 : Euc4)} : Set Euc4) ⊆ O_disj := by
    rintro ⟨⟨s, t⟩, v⟩ ⟨⟨hs, ht⟩, hv⟩
    rw [Set.mem_singleton_iff] at hv; subst hv
    refine ⟨⟨⟨hK1_sub hs, hK2_sub ht⟩, Metric.mem_ball_self hε₀_pos⟩, ?_⟩
    change P (s, 0) ≠ P (t, 0)
    rw [hP0 s (hK1_sub hs), hP0 t (hK2_sub ht)]
    intro hEq
    exact Set.disjoint_left.mp hdisj ⟨s, hs, rfl⟩ ⟨t, ht, hEq.symm⟩
  obtain ⟨U₁, U₂, _, hU₂_open, hKU₁, h0U₂, hprod⟩ :=
    generalized_tube_lemma (hK1_cpt.prod hK2_cpt) isCompact_singleton hO_open hsub
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU₂_open 0 (h0U₂ rfl)
  refine ⟨min ε₀ ρ, lt_min hε₀_pos hρ_pos, fun v hv => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
  have hv_ball : v ∈ Metric.ball (0 : Euc4) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hv (min_le_right _ _)
  have hmem : ((s, t), v) ∈ O_disj :=
    hprod (Set.mk_mem_prod (hKU₁ (Set.mk_mem_prod hs ht)) (hρ_sub hv_ball))
  exact hmem.2 hEq.symm

/-- Uniform grid Lebesgue-number lemma on a compact interval `Icc a₁ b₁`:
if a downward-closed property `H : Set ℝ → Prop` holds on some open ball around every point of
`Icc a₁ b₁`, then there exists `N ≥ 16` such that `H` holds on every single AND every adjacent
double grid subinterval! -/
private lemma exists_uniform_grid_of_lebesgue_4d {a₁ b₁ : ℝ} (hab : a₁ < b₁)
    {H : Set ℝ → Prop} (hH_mono : ∀ {S T : Set ℝ}, S ⊆ T → H T → H S)
    (hH_loc : ∀ t ∈ Set.Icc a₁ b₁, ∃ ρ > 0, H (Metric.ball t ρ)) :
    ∃ N : ℕ, 16 ≤ N ∧
      (∀ k : Fin N,
        H (Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N)) (a₁ + ((k : ℝ) + 1) * ((b₁ - a₁) / N)))) ∧
      (∀ k : Fin N, (k : ℕ) + 1 < N →
        H (Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N)) (a₁ + ((k : ℝ) + 2) * ((b₁ - a₁) / N)))) := by
  classical
  have hcov : ∀ t : ℝ, ∃ ρ > 0, t ∈ Set.Icc a₁ b₁ → H (Metric.ball t ρ) := fun t => by
    by_cases ht : t ∈ Set.Icc a₁ b₁
    · obtain ⟨ρ, hρ, hH⟩ := hH_loc t ht; exact ⟨ρ, hρ, fun _ => hH⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (ht h)⟩
  choose ρ hρ_pos hρ_H using hcov
  obtain ⟨F, hFK, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball)
    (fun t ht => mem_iUnion₂.mpr ⟨t, ht, Metric.mem_ball_self (half_pos (hρ_pos t))⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨w, hwF, _⟩ := mem_iUnion₂.mp (hF_cov (show a₁ ∈ Set.Icc a₁ b₁ from ⟨le_rfl, hab.le⟩))
    exact ⟨w, hwF⟩
  let Ffin := hF_fin.toFinset
  have hFfin_ne : Ffin.Nonempty := by simpa [Ffin] using hF_ne
  let δ : ℝ := Ffin.inf' hFfin_ne fun t => ρ t / 2
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hFfin_ne).mpr fun t _ => half_pos (hρ_pos t)
  have hδ_H : ∀ t ∈ Set.Icc a₁ b₁, H (Metric.ball t δ) := fun t ht => by
    obtain ⟨w, hwF, htw⟩ := mem_iUnion₂.mp (hF_cov ht)
    have hδ_le : δ ≤ ρ w / 2 := Finset.inf'_le (f := fun t => ρ t / 2) ((Set.Finite.mem_toFinset _).mpr hwF)
    refine hH_mono (fun x hx => ?_) (hρ_H w (hFK hwF))
    rw [Metric.mem_ball] at htw hx ⊢
    linarith [dist_triangle x t w]
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (16 : ℝ) (3 * (b₁ - a₁) / δ))
  have hN0_ge16 : 16 ≤ N0 := by
    have h1 : (16 : ℝ) < (N0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN0
    exact_mod_cast h1.le
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by positivity
  let h : ℝ := (b₁ - a₁) / (N0 : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN0_pos
  have h3h_lt : 3 * h < δ := by
    have h1 : 3 * (b₁ - a₁) / δ < (N0 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN0
    have h2 : 3 * (b₁ - a₁) < (N0 : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
    dsimp only [h]
    rw [mul_div_assoc', div_lt_iff₀ hN0_pos]; linarith
  refine ⟨N0, hN0_ge16, ?_, ?_⟩
  · intro k
    have htk_mem : a₁ + (k : ℝ) * h ∈ Set.Icc a₁ b₁ := by
      have hk_le : ((k : ℕ) : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast k.isLt.le
      constructor
      · nlinarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
      · have : (k : ℝ) * h ≤ (N0 : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
        have hNh : (N0 : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hN0_pos.ne'
        linarith
    refine hH_mono (fun x hx => ?_) (hδ_H (a₁ + (k : ℝ) * h) htk_mem)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  · intro k _
    have htk_mem : a₁ + (k : ℝ) * h ∈ Set.Icc a₁ b₁ := by
      have hk_le : ((k : ℕ) : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast k.isLt.le
      constructor
      · nlinarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
      · have : (k : ℝ) * h ≤ (N0 : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
        have hNh : (N0 : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hN0_pos.ne'
        linarith
    refine hH_mono (fun x hx => ?_) (hδ_H (a₁ + (k : ℝ) * h) htk_mem)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]

/-- Every point of `Icc a₁ b₁` lies in at least one uniform grid subinterval of `N ≥ 1` steps. -/
private lemma mem_uniform_grid_interval {a₁ b₁ : ℝ} (hab : a₁ < b₁) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Set.Icc a₁ b₁) :
    ∃ k : Fin N, t ∈ Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N)) (a₁ + ((k : ℝ) + 1) * ((b₁ - a₁) / N)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h : ℝ := (b₁ - a₁) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hNpos
  by_cases ht_top : t = b₁
  · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_⟩
    rw [ht_top]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    have hNh : (N : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hNpos.ne'
    constructor <;> simp only [hcast] <;> linarith
  · have ht_lt : t < b₁ := lt_of_le_of_ne ht.2 ht_top
    let u : ℝ := (t - a₁) / h
    have hu_nn : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
    have hu_lt : u < (N : ℝ) := by
      dsimp only [u, h]
      rw [div_lt_iff₀ hh_pos]
      have hNh : (N : ℝ) * ((b₁ - a₁) / (N : ℝ)) = b₁ - a₁ := mul_div_cancel₀ _ hNpos.ne'
      linarith
    let kNat : ℕ := Nat.floor u
    have hk_lt : kNat < N := by
      have h1 : (kNat : ℝ) ≤ u := Nat.floor_le hu_nn
      exact_mod_cast lt_of_le_of_lt h1 hu_lt
    refine ⟨⟨kNat, hk_lt⟩, ?_⟩
    have h1 : (kNat : ℝ) ≤ u := Nat.floor_le hu_nn
    have h2 : u < (kNat : ℝ) + 1 := Nat.lt_floor_add_one u
    have h1' : (kNat : ℝ) * h ≤ t - a₁ := (le_div_iff₀ hh_pos).mp h1
    have h2' : t - a₁ < ((kNat : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp h2
    exact ⟨by linarith, by linarith⟩

/-- Open padding inside `O_open` around a compact interval `Icc s₁ s₂ ⊆ O_open`. -/
private lemma exists_interval_pad_in_open {s₁ s₂ : ℝ} (hs12 : s₁ ≤ s₂)
    {O : Set ℝ} (hO_open : IsOpen O) (hsub : Set.Icc s₁ s₂ ⊆ O) {δmax : ℝ} (hδmax : 0 < δmax) :
    ∃ δ > 0, δ < δmax ∧ Set.Icc (s₁ - δ) (s₂ + δ) ⊆ O := by
  have hcov : ∀ t : ℝ, ∃ ρ > 0, t ∈ Set.Icc s₁ s₂ → Metric.ball t ρ ⊆ O := fun t => by
    by_cases ht : t ∈ Set.Icc s₁ s₂
    · obtain ⟨ρ, hρ, hsub_t⟩ := Metric.isOpen_iff.mp hO_open t (hsub ht)
      exact ⟨ρ, hρ, fun _ => hsub_t⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (ht h)⟩
  choose ρ hρ_pos hρ_sub using hcov
  obtain ⟨F, hFK, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball)
    (fun t ht => mem_iUnion₂.mpr ⟨t, ht, Metric.mem_ball_self (half_pos (hρ_pos t))⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨w, hwF, _⟩ := mem_iUnion₂.mp (hF_cov (show s₁ ∈ Set.Icc s₁ s₂ from ⟨le_rfl, hs12⟩))
    exact ⟨w, hwF⟩
  let Ffin := hF_fin.toFinset
  have hFfin_ne : Ffin.Nonempty := by simpa [Ffin] using hF_ne
  let δ₀ : ℝ := Ffin.inf' hFfin_ne fun t => ρ t / 2
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hFfin_ne).mpr fun t _ => half_pos (hρ_pos t)
  have hδ₀_sub : ∀ t ∈ Set.Icc s₁ s₂, Metric.ball t δ₀ ⊆ O := fun t ht x hx => by
    obtain ⟨w, hwF, htw⟩ := mem_iUnion₂.mp (hF_cov ht)
    have hδ_le : δ₀ ≤ ρ w / 2 := Finset.inf'_le (f := fun t => ρ t / 2) ((Set.Finite.mem_toFinset _).mpr hwF)
    rw [Metric.mem_ball] at htw hx
    exact hρ_sub w (hFK hwF) (Metric.mem_ball.mpr (by linarith [dist_triangle x t w]))
  refine ⟨min (δmax / 2) (δ₀ / 2), lt_min (half_pos hδmax) (half_pos hδ₀_pos),
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδmax), fun t ht => ?_⟩
  by_cases h1 : t < s₁
  · exact hδ₀_sub s₁ ⟨le_rfl, hs12⟩ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith [ht.1, min_le_right (δmax / 2) (δ₀ / 2)])
  · by_cases h2 : s₂ < t
    · exact hδ₀_sub s₂ ⟨hs12, le_rfl⟩ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [ht.2, min_le_right (δmax / 2) (δ₀ / 2)])
    · exact hδ₀_sub t ⟨le_of_not_gt h1, le_of_not_gt h2⟩ (Metric.mem_ball_self hδ₀_pos)

/-- **Step 2B — Upgrade Any Smooth Curve to a Smooth Immersion (`1 < 4` Sard Perturbation)**:
Perturbs `γ₀` on a finite uniform grid covering `Icc (-1/8) (9/8)` (fixing `0` and `1`) so that
`deriv (ch ∘ γ) t ≠ 0` everywhere on `Icc (-1/8) (9/8)`! -/
private lemma exists_smooth_immersion_of_curve_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set M} (hU : IsOpen U) {p q : M}
    {γ₀ : ℝ → M}
    (hγ₀_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ₀ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)))
    (hγ₀_0 : γ₀ 0 = p) (hγ₀_1 : γ₀ 1 = q)
    (hγ₀_U : ∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ), γ₀ t ∈ U) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(3 / 16 : ℝ)) (19 / 16 : ℝ), γ t ∈ U) ∧
      (∀ t ∈ Set.Icc (-(1 / 8 : ℝ)) (9 / 8 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) := by
  classical
  -- Step 1: Choose a uniform grid `N ≥ 16` on `Icc (-1/8) (9/8)` where each grid interval maps into a chart!
  let a₁ : ℝ := -(1 / 8 : ℝ)
  let b₁ : ℝ := 9 / 8
  have hab₁ : a₁ < b₁ := by dsimp only [a₁, b₁]; norm_num
  have hH_loc : ∀ t ∈ Set.Icc a₁ b₁, ∃ ρ > 0,
      ∃ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M,
        ∀ s ∈ Metric.ball t ρ, s ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∧ γ₀ s ∈ e.source := by
    intro t ht
    let e := chartAt Euc4 (γ₀ t)
    have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (γ₀ t)
    have hO : IsOpen (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ₀ ⁻¹' e.source) :=
      hγ₀_sm.continuousOn.isOpen_inter_preimage isOpen_Ioo e.open_source
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hO t
      ⟨⟨by dsimp only [a₁] at ht; linarith [ht.1], by dsimp only [b₁] at ht; linarith [ht.2]⟩,
       mem_chart_source Euc4 (γ₀ t)⟩
    exact ⟨ρ, hρ, e, he_max, fun s hs => hsub hs⟩
  obtain ⟨N, hN16, hgrid, _⟩ := exists_uniform_grid_of_lebesgue_4d hab₁
    (H := fun S => ∃ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M,
      ∀ s ∈ S, s ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∧ γ₀ s ∈ e.source)
    (fun hST ⟨e, he_max, hT⟩ => ⟨e, he_max, fun s hs => hT s (hST hs)⟩) hH_loc
  choose eG heG_max heG_src using hgrid
  let h : ℝ := (b₁ - a₁) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab₁) hN_pos
  have hh_lt : h < 1 / 4 := by
    dsimp only [h, a₁, b₁]
    rw [div_lt_iff₀ hN_pos]
    have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  let tG : ℕ → ℝ := fun k => a₁ + (k : ℝ) * h
  let IG : Fin N → Set ℝ := fun k => Set.Icc (tG k.1) (tG (k.1 + 1))
  have hIG_eq : ∀ k : Fin N, IG k = Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N))
      (a₁ + ((k : ℝ) + 1) * ((b₁ - a₁) / N)) := fun k => by
    simp only [IG, tG, h, Nat.cast_add, Nat.cast_one]
  have hIG_sub : ∀ k : Fin N, IG k ⊆ Set.Icc a₁ b₁ := fun k t ht => by
    have hk1_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt
    have hNh : (N : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hN_pos.ne'
    dsimp only [IG, tG] at ht
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) k.1, ht.1]
    · have : ((k.1 + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hk1_le hh_pos.le
      linarith [ht.2]
  have hIG_cpt : ∀ k : Fin N, IsCompact (IG k) := fun _ => isCompact_Icc
  -- Step 2: Induct over `S : Finset (Fin N)` making `γ` an immersion on `⋃ i ∈ S, IG i`!
  have hInd : ∀ S : Finset (Fin N), ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(3 / 16 : ℝ)) (19 / 16 : ℝ), γ t ∈ U) ∧
      (∀ k : Fin N, ∀ t ∈ IG k, γ t ∈ (eG k).source) ∧
      (∀ t ∈ (⋃ i ∈ S, IG i), ∀ (ch : OpenPartialHomeomorph M Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨γ₀, hγ₀_sm, hγ₀_0, hγ₀_1,
        fun t ht => hγ₀_U t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        fun k t ht => (heG_src k t (by rwa [← hIG_eq k])).2,
        fun _ ht => by simp at ht⟩
    | @insert j S hjS ih =>
      obtain ⟨γ, hγ_sm, hγ0, hγ1, hγU, hγ_eG, hγ_imm⟩ := ih
      let s₁ : ℝ := tG j.1
      let s₂ : ℝ := tG (j.1 + 1)
      have hs12 : s₁ < s₂ := by
        dsimp only [s₁, s₂, tG]; push_cast; linarith
      have hs1_ge : -(1 / 8 : ℝ) ≤ s₁ := (hIG_sub j ⟨le_rfl, hs12.le⟩).1
      have hs2_le : s₂ ≤ 9 / 8 := (hIG_sub j ⟨hs12.le, le_rfl⟩).2
      have hlen : s₂ - s₁ < 1 / 4 := by
        have hEq : s₂ - s₁ = h := by dsimp only [s₁, s₂, tG]; push_cast; ring
        linarith
      let e := eG j
      have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := heG_max j
      have hO_esrc : IsOpen (Set.Ioo (-(3 / 16 : ℝ)) (19 / 16 : ℝ) ∩ γ ⁻¹' e.source) :=
        (hγ_sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
          isOpen_Ioo e.open_source
      obtain ⟨δ_pad, hδpad_pos, hδpad_lt, hδpad_sub⟩ := exists_interval_pad_in_open hs12.le hO_esrc
        (fun t ht => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hγ_eG j t ht⟩)
        (show (0 : ℝ) < 1 / 16 by norm_num)
      let r₁ : ℝ := s₁ - δ_pad
      let r₁' : ℝ := s₁ - δ_pad / 2
      let r₂' : ℝ := s₂ + δ_pad / 2
      let r₂ : ℝ := s₂ + δ_pad
      have hr1 : -(1 / 4 : ℝ) < r₁ := by dsimp only [r₁]; linarith
      have hr1' : r₁ < r₁' := by dsimp only [r₁, r₁']; linarith
      have hr12 : r₁' < r₂' := by dsimp only [r₁', r₂']; linarith
      have hr2' : r₂' < r₂ := by dsimp only [r₂', r₂]; linarith
      have hr2 : r₂ < 5 / 4 := by dsimp only [r₂]; linarith
      have hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source := fun t ht => (hδpad_sub ht).2
      -- Bump `χ = 1` on `Icc (s₁ - δ_pad / 4) (s₂ + δ_pad / 4)` and `0` outside `Ioo r₁' r₂'`!
      obtain ⟨χ, hχ_cd, _, hχ_one, hχ_zero⟩ := exists_smooth_bump_1d
        (show r₁' < s₁ - δ_pad / 4 by dsimp only [r₁']; linarith)
        (show s₁ - δ_pad / 4 ≤ s₂ + δ_pad / 4 by linarith)
        (show s₂ + δ_pad / 4 < r₂' by dsimp only [r₂']; linarith)
      let c : ℝ := if s₁ - δ_pad < 0 ∧ 0 < s₂ + δ_pad then 0 else 1
      let φ : ℝ → ℝ := fun t => (t - c) * χ t
      have hφ_cd : ContDiff ℝ ∞ φ := (contDiff_id.sub contDiff_const).mul hχ_cd
      have hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0 := fun t ht => by
        dsimp only [φ]; rw [hχ_zero t ht, mul_zero]
      have hφ0 : φ 0 = 0 := by
        dsimp only [φ, c]; split_ifs with h0
        · ring
        · have hnot : (0 : ℝ) ∉ Set.Ioo r₁' r₂' := fun hm =>
            h0 ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩
          rw [hχ_zero 0 hnot, mul_zero]
      have hφ1 : φ 1 = 0 := by
        dsimp only [φ, c]; split_ifs with h0
        · have hnot : (1 : ℝ) ∉ Set.Ioo r₁' r₂' := fun hm => by
            dsimp only [r₂'] at hm; linarith [hm.2, h0.1, hlen, hδpad_lt]
          rw [hχ_zero 1 hnot, mul_zero]
        · ring
      have hφ_deriv_one : ∀ t ∈ Set.Icc s₁ s₂, deriv φ t = 1 := fun t ht => by
        have hev : φ =ᶠ[𝓝 t] fun s => s - c := by
          filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo (s₁ - δ_pad / 4) (s₂ + δ_pad / 4) from
            ⟨by linarith [ht.1], by linarith [ht.2]⟩)] with s hs
          dsimp only [φ]; rw [hχ_one s ⟨hs.1.le, hs.2.le⟩, mul_one]
        rw [hev.deriv_eq]
        exact ((hasDerivAt_id t).sub (hasDerivAt_const t c)).deriv.trans (sub_zero 1)
      -- Collect all stability tolerances!
      obtain ⟨ε_reg, hεreg_pos, hmaps_tgt, hpert_sm, hpert_e_deriv, _, _, _⟩ :=
        pertCurve4D_regularity_and_stability hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hφ_cd hφ_supp
      let K_done : Set ℝ := ⋃ i ∈ S, IG i
      have hKd_cpt : IsCompact K_done := S.isCompact_biUnion fun i _ => hIG_cpt i
      have hKd_sub : K_done ⊆ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) := fun t ht => by
        obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp ht
        have h1 := hIG_sub i hi; dsimp only [a₁, b₁] at h1
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      obtain ⟨ε_st, hεst_pos, _, hpert_U, hpert_imm, _⟩ :=
        pertCurve4D_stability_open_imm_emb hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hφ_cd hφ_supp
          (isCompact_Icc (a := -(3 / 16 : ℝ)) (b := 19 / 16))
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          hU (by rintro _ ⟨t, ht, rfl⟩; exact hγU t ht)
          hKd_cpt hKd_sub hγ_imm
      obtain ⟨ε_eG, hεeG_pos, hpert_eG⟩ :=
        pertCurve4D_preserves_finite_open_conds hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hφ_cd hφ_supp
          IG hIG_cpt (fun k t ht => by
            have h1 := hIG_sub k ht; dsimp only [a₁, b₁] at h1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
          (fun k => (eG k).source) (fun k => (eG k).open_source)
          (fun k => by rintro _ ⟨t, ht, rfl⟩; exact hγ_eG k t ht)
      let ε : ℝ := min ε_reg (min ε_st ε_eG)
      have hε_pos : 0 < ε := lt_min hεreg_pos (lt_min hεst_pos hεeG_pos)
      -- Sard `1 < 4`: avoid `-deriv (e ∘ γ) '' Icc s₁ s₂`!
      let e1 : ℝ ≃L[ℝ] Euc 1 :=
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
          (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
      let F : Euc 1 → Euc4 := fun x => -(deriv (e ∘ γ) (e1.symm x))
      have heγ_cd : ContDiffOn ℝ ∞ (e ∘ γ) (Set.Ioo r₁ r₂) :=
        contMDiffOn_iff_contDiffOn.mp <|
          (contMDiffOn_of_mem_maximalAtlas he_max).comp
            (hγ_sm.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
            fun t ht => hγ_esrc t ⟨ht.1.le, ht.2.le⟩
      have hderiv_cd : ContDiffOn ℝ ∞ (deriv (e ∘ γ)) (Set.Ioo r₁ r₂) :=
        heγ_cd.deriv_of_isOpen isOpen_Ioo (by simp)
      have hF_diff : DifferentiableOn ℝ F (e1 '' Set.Icc s₁ s₂) := by
        intro x hx
        rcases hx with ⟨t, ht, rfl⟩
        have ht_Ioo : t ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [ht.1], by dsimp only [r₂]; linarith [ht.2]⟩
        have hd_at : DifferentiableAt ℝ (deriv (e ∘ γ)) t :=
          (hderiv_cd.contDiffAt (isOpen_Ioo.mem_nhds ht_Ioo)).differentiableAt (by simp)
        have hcomp : DifferentiableAt ℝ F (e1 t) :=
          (hd_at.comp (e1 t) (by simpa using e1.symm.differentiableAt)).neg
        exact hcomp.differentiableWithinAt
      obtain ⟨v, hv_lt, hv_not⟩ := exists_small_avoiding_image_of_lt (by norm_num : 1 < 4) hF_diff hε_pos
      have hv_reg : ‖v‖ < ε_reg := lt_of_lt_of_le hv_lt (min_le_left _ _)
      have hv_st : ‖v‖ < ε_st := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans (min_le_left _ _))
      have hv_eG : ‖v‖ < ε_eG := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨pertCurve4D e γ φ r₁ r₂ v, hpert_sm v hv_reg, ?_, ?_, hpert_U v hv_st,
        fun k t ht => hpert_eG v hv_eG k t ht, ?_⟩
      · rw [pertCurve4D_eq_of_phi_zero e γ φ r₁ r₂ v (fun h0 => hγ_esrc 0 ⟨h0.1.le, h0.2.le⟩) hφ0, hγ0]
      · rw [pertCurve4D_eq_of_phi_zero e γ φ r₁ r₂ v (fun h1 => hγ_esrc 1 ⟨h1.1.le, h1.2.le⟩) hφ1, hγ1]
      · intro t ht ch hch_max hch_src
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Set.mem_union] at ht
        rcases ht with ht_j | ht_S
        · have ht_Ioo : t ∈ Set.Ioo r₁ r₂ :=
            ⟨by dsimp only [r₁]; linarith [ht_j.1], by dsimp only [r₂]; linarith [ht_j.2]⟩
          have hde_ne : deriv (e ∘ pertCurve4D e γ φ r₁ r₂ v) t ≠ 0 := by
            rw [(hpert_e_deriv v hv_reg t ht_Ioo).2, hφ_deriv_one t ht_j, one_smul]
            intro hzero
            have hv_eq : v = -(deriv (e ∘ γ) t) := eq_neg_of_add_eq_zero_right hzero
            exact hv_not ⟨e1 t, ⟨t, ht_j, rfl⟩, by simp [F, hv_eq]⟩
          have hmem_e : pertCurve4D e γ φ r₁ r₂ v t ∈ e.source := by
            dsimp only [pertCurve4D]; simp only [ht_Ioo, ↓reduceIte]
            exact e.map_target (hmaps_tgt v hv_reg t ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩)
          exact deriv_ne_zero_of_chart_deriv_ne_zero
            ((hpert_sm v hv_reg).contMDiffAt (isOpen_Ioo.mem_nhds
              ⟨by linarith [ht_j.1], by linarith [ht_j.2]⟩))
            he_max hch_max hmem_e hch_src hde_ne
        · exact hpert_imm v hv_st t ht_S ch hch_max hch_src
  obtain ⟨γ, hγ_sm, hγ0, hγ1, hγU, _, hγ_imm⟩ := hInd Finset.univ
  refine ⟨γ, hγ_sm, hγ0, hγ1, hγU, fun t ht ch hch_max hch_src => ?_⟩
  obtain ⟨k, hk⟩ := mem_uniform_grid_interval hab₁ (by omega : 0 < N) ht
  refine hγ_imm t ?_ ch hch_max hch_src
  exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, by rwa [hIG_eq k]⟩

/-- Invariant bundle for the uniform-grid non-adjacent-pair separation loop in Step 2C. -/
private structure EmbedGridInv4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (U : Set M) (p q : M) {N : ℕ}
    (eG : Fin N → OpenPartialHomeomorph M Euc4)
    (IG DG : Fin N → Set ℝ)
    (S : Finset (Fin N × Fin N)) (γ : ℝ → M) : Prop where
  sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ))
  at0 : γ 0 = p
  at1 : γ 1 = q
  inU : ∀ t ∈ Set.Icc (-(3 / 16 : ℝ)) (19 / 16 : ℝ), γ t ∈ U
  inCharts : ∀ k : Fin N, ∀ t ∈ IG k, γ t ∈ (eG k).source
  imm : ∀ t ∈ Set.Icc (-(1 / 8 : ℝ)) (9 / 8 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc4),
    ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0
  injI : ∀ k : Fin N, Set.InjOn γ (IG k)
  injD : ∀ k : Fin N, Set.InjOn γ (DG k)
  disj : ∀ pr ∈ S, Disjoint (γ '' IG pr.1) (γ '' IG pr.2)

/-- Openness of `EmbedGridInv4D` under small `pertCurve4D` perturbations fixing `0` and `1`. -/
private lemma embedGridInv4D_stab
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set M} (hU : IsOpen U) {p q : M} {N : ℕ} (hN_pos : 0 < N)
    {eG : Fin N → OpenPartialHomeomorph M Euc4}
    {tG : ℕ → ℝ}
    {IG DG : Fin N → Set ℝ}
    (hIG_def : ∀ k : Fin N, IG k = Set.Icc (tG k.1) (tG (k.1 + 1)))
    (hDG_def : ∀ k : Fin N, DG k = if k.1 + 1 < N then Set.Icc (tG k.1) (tG (k.1 + 2)) else IG k)
    (hIG_sub : ∀ k : Fin N, IG k ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ))
    (hDG_sub : ∀ k : Fin N, DG k ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ))
    {S : Finset (Fin N × Fin N)} {γ : ℝ → M} (hInv : EmbedGridInv4D U p q eG IG DG S γ)
    {e : OpenPartialHomeomorph M Euc4}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {r₁ r₁' r₂' r₂ : ℝ}
    (hr1 : -(1 / 4 : ℝ) < r₁) (hr1' : r₁ < r₁') (hr12 : r₁' < r₂') (hr2' : r₂' < r₂) (hr2 : r₂ < 5 / 4)
    (hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) :
    ∃ ε > 0, ∀ v : Euc4, ‖v‖ < ε →
      EmbedGridInv4D U p q eG IG DG S (pertCurve4D e γ φ r₁ r₂ v) ∧
      (∀ t ∈ Set.Ioo r₁ r₂, pertCurve4D e γ φ r₁ r₂ v t ∈ e.source ∧
        e (pertCurve4D e γ φ r₁ r₂ v t) = e (γ t) + φ t • v) := by
  classical
  obtain ⟨ε_reg, hεreg_pos, hmaps_tgt, hpert_sm, hpert_e_deriv, _, _, _⟩ :=
    pertCurve4D_regularity_and_stability hr1 hr1' hr12 hr2' hr2 hInv.sm he_max hγ_esrc hφ_cd hφ_supp
  obtain ⟨ε_st, hεst_pos, _, hpert_U, hpert_imm, hpert_emb⟩ :=
    pertCurve4D_stability_open_imm_emb hr1 hr1' hr12 hr2' hr2 hInv.sm he_max hγ_esrc hφ_cd hφ_supp
      (isCompact_Icc (a := -(3 / 16 : ℝ)) (b := 19 / 16))
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hU (by rintro _ ⟨t, ht, rfl⟩; exact hInv.inU t ht)
      (isCompact_Icc (a := -(1 / 8 : ℝ)) (b := 9 / 8))
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hInv.imm
  have hIG_cpt : ∀ k : Fin N, IsCompact (IG k) := fun k => by rw [hIG_def k]; exact isCompact_Icc
  obtain ⟨ε_eG, hεeG_pos, hpert_eG⟩ :=
    pertCurve4D_preserves_finite_open_conds hr1 hr1' hr12 hr2' hr2 hInv.sm he_max hγ_esrc hφ_cd hφ_supp
      IG hIG_cpt
      (fun k t ht => by have h1 := hIG_sub k ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (fun k => (eG k).source) (fun k => (eG k).open_source)
      (fun k => by rintro _ ⟨t, ht, rfl⟩; exact hInv.inCharts k t ht)
  have hεI_ex : ∀ k : Fin N, ∃ ε > 0, ∀ v : Euc4, ‖v‖ < ε → Set.InjOn (pertCurve4D e γ φ r₁ r₂ v) (IG k) := fun k => by
    rw [hIG_def k]
    obtain ⟨εk, hεk_pos, _, hk_inj⟩ := hpert_emb (tG k.1) (tG (k.1 + 1))
      (fun t ht => by have h1 := hIG_sub k (by rwa [hIG_def k]); exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (by have := hInv.injI k; rwa [hIG_def k] at this)
    exact ⟨εk, hεk_pos, hk_inj⟩
  choose εI hεI_pos hεI_prop using hεI_ex
  have hεD_ex : ∀ k : Fin N, ∃ ε > 0, ∀ v : Euc4, ‖v‖ < ε → Set.InjOn (pertCurve4D e γ φ r₁ r₂ v) (DG k) := fun k => by
    rw [hDG_def k]; split_ifs with hk2
    · obtain ⟨εk, hεk_pos, _, hk_inj⟩ := hpert_emb (tG k.1) (tG (k.1 + 2))
        (fun t ht => by
          have h1 := hDG_sub k (by rw [hDG_def k]; simp only [hk2, ↓reduceIte]; exact ht)
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
        (by have := hInv.injD k; rw [hDG_def k] at this; simpa only [hk2, ↓reduceIte] using this)
      exact ⟨εk, hεk_pos, hk_inj⟩
    · exact ⟨εI k, hεI_pos k, hεI_prop k⟩
  choose εD hεD_pos hεD_prop using hεD_ex
  have hεS_ex : ∀ pr : {x // x ∈ S}, ∃ ε > 0, ∀ v : Euc4, ‖v‖ < ε →
      Disjoint (pertCurve4D e γ φ r₁ r₂ v '' IG pr.1.1) (pertCurve4D e γ φ r₁ r₂ v '' IG pr.1.2) := fun pr =>
    pertCurve4D_preserves_disjoint_images hr1 hr1' hr12 hr2' hr2 hInv.sm he_max hγ_esrc hφ_cd hφ_supp
      (hIG_cpt pr.1.1) (fun t ht => by have h1 := hIG_sub pr.1.1 ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (hIG_cpt pr.1.2) (fun t ht => by have h1 := hIG_sub pr.1.2 ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (hInv.disj pr.1 pr.2)
  choose εS hεS_pos hεS_prop using hεS_ex
  have hFinN_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  let ε_Iall := (Finset.univ : Finset (Fin N)).inf' hFinN_ne εI
  let ε_Dall := (Finset.univ : Finset (Fin N)).inf' hFinN_ne εD
  have hεIall_pos : 0 < ε_Iall := (Finset.lt_inf'_iff hFinN_ne).mpr fun k _ => hεI_pos k
  have hεDall_pos : 0 < ε_Dall := (Finset.lt_inf'_iff hFinN_ne).mpr fun k _ => hεD_pos k
  obtain ⟨ε_Sall, hεSall_pos, hεSall_prop⟩ : ∃ ε > 0, ∀ v : Euc4, ‖v‖ < ε →
      ∀ pr ∈ S, Disjoint (pertCurve4D e γ φ r₁ r₂ v '' IG pr.1) (pertCurve4D e γ φ r₁ r₂ v '' IG pr.2) := by
    by_cases hSne : (Finset.univ : Finset {x // x ∈ S}).Nonempty
    · refine ⟨(Finset.univ : Finset {x // x ∈ S}).inf' hSne εS,
        (Finset.lt_inf'_iff hSne).mpr fun pr _ => hεS_pos pr, fun v hv pr hpr => ?_⟩
      exact hεS_prop ⟨pr, hpr⟩ v (lt_of_lt_of_le hv (Finset.inf'_le εS (Finset.mem_univ ⟨pr, hpr⟩)))
    · refine ⟨1, zero_lt_one, fun _ _ pr hpr => False.elim (hSne ⟨⟨pr, hpr⟩, Finset.mem_univ _⟩)⟩
  let ε : ℝ := min ε_reg (min ε_st (min ε_eG (min ε_Iall (min ε_Dall ε_Sall))))
  have hε_pos : 0 < ε := lt_min hεreg_pos (lt_min hεst_pos (lt_min hεeG_pos (lt_min hεIall_pos (lt_min hεDall_pos hεSall_pos))))
  refine ⟨ε, hε_pos, fun v hv => ?_⟩
  have hv_reg : ‖v‖ < ε_reg := lt_of_lt_of_le hv (min_le_left _ _)
  have hv_st : ‖v‖ < ε_st := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
  have hv_eG : ‖v‖ < ε_eG := lt_of_lt_of_le hv ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hv_I : ‖v‖ < ε_Iall := lt_of_lt_of_le hv ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hv_D : ‖v‖ < ε_Dall := lt_of_lt_of_le hv ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hv_S : ‖v‖ < ε_Sall := lt_of_lt_of_le hv ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  refine ⟨⟨hpert_sm v hv_reg,
    by rw [pertCurve4D_eq_of_phi_zero e γ φ r₁ r₂ v (fun h0 => hγ_esrc 0 ⟨h0.1.le, h0.2.le⟩) hφ0, hInv.at0],
    by rw [pertCurve4D_eq_of_phi_zero e γ φ r₁ r₂ v (fun h1 => hγ_esrc 1 ⟨h1.1.le, h1.2.le⟩) hφ1, hInv.at1],
    hpert_U v hv_st,
    fun k t ht => hpert_eG v hv_eG k t ht,
    hpert_imm v hv_st,
    fun k => hεI_prop k v (lt_of_lt_of_le hv_I (Finset.inf'_le εI (Finset.mem_univ k))),
    fun k => hεD_prop k v (lt_of_lt_of_le hv_D (Finset.inf'_le εD (Finset.mem_univ k))),
    hεSall_prop v hv_S⟩,
    fun t ht => ⟨by
      dsimp only [pertCurve4D]; simp only [ht, ↓reduceIte]
      exact e.map_target (hmaps_tgt v hv_reg t ⟨ht.1.le, ht.2.le⟩),
      (hpert_e_deriv v hv_reg t ht).1⟩⟩

/-- **Step 2C — Upgrade Any Smooth Immersion With `p ≠ q` to a Smooth Embedding (`2 < 4` + `1 < 4` Sard)**:
Uses a uniform Lebesgue grid where every single and adjacent double interval is already injective,
then separates all non-adjacent interval pairs `(I_j, I_k)` (`j + 2 ≤ k`) while fixing `0` and `1`! -/
private lemma exists_smooth_embedding_of_immersion_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set M} (hU : IsOpen U) {p q : M} (hpq : p ≠ q)
    {γ₀ : ℝ → M}
    (hγ₀_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ₀ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)))
    (hγ₀_0 : γ₀ 0 = p) (hγ₀_1 : γ₀ 1 = q)
    (hγ₀_U : ∀ t ∈ Set.Icc (-(3 / 16 : ℝ)) (19 / 16 : ℝ), γ₀ t ∈ U)
    (hγ₀_imm : ∀ t ∈ Set.Icc (-(1 / 8 : ℝ)) (9 / 8 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc4),
      ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ₀ t ∈ ch.source → deriv (ch ∘ γ₀) t ≠ 0) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(3 / 16 : ℝ)) (19 / 16 : ℝ), γ t ∈ U) ∧
      (∀ t ∈ Set.Icc (-(1 / 8 : ℝ)) (9 / 8 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) ∧
      Set.InjOn γ (Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ)) := by
  classical
  let a₁ : ℝ := -(1 / 16 : ℝ)
  let b₁ : ℝ := 17 / 16
  have hab₁ : a₁ < b₁ := by dsimp only [a₁, b₁]; norm_num
  have hH_loc : ∀ t ∈ Set.Icc a₁ b₁, ∃ ρ > 0,
      Set.InjOn γ₀ (Metric.ball t ρ) ∧
      ∃ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M,
        ∀ s ∈ Metric.ball t ρ, s ∈ Set.Ioo (-(1 / 8 : ℝ)) (9 / 8 : ℝ) ∧ γ₀ s ∈ e.source := by
    intro t ht
    let ch := chartAt Euc4 (γ₀ t)
    have hch_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (γ₀ t)
    have hsrc : γ₀ t ∈ ch.source := mem_chart_source Euc4 (γ₀ t)
    let O : Set ℝ := Set.Ioo (-(1 / 8 : ℝ)) (9 / 8 : ℝ) ∩ γ₀ ⁻¹' ch.source
    have hO_open : IsOpen O :=
      (hγ₀_sm.continuousOn.mono (by exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)).isOpen_inter_preimage
        isOpen_Ioo ch.open_source
    have ht_O : t ∈ O := ⟨⟨by dsimp only [a₁] at ht; linarith [ht.1], by dsimp only [b₁] at ht; linarith [ht.2]⟩, hsrc⟩
    have hcd : ContDiffOn ℝ ∞ (ch ∘ γ₀) O :=
      contMDiffOn_iff_contDiffOn.mp <|
        (contMDiffOn_of_mem_maximalAtlas hch_max).comp
          (hγ₀_sm.mono (by exact fun s hs => ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩)) Set.inter_subset_right
    let u₀ : Euc4 := deriv (ch ∘ γ₀) t
    have hu₀_ne : u₀ ≠ 0 := hγ₀_imm t ⟨by dsimp only [a₁] at ht; linarith [ht.1],
      by dsimp only [b₁] at ht; linarith [ht.2]⟩ ch hch_max hsrc
    have hsc_cont : ContinuousOn (fun s => ⟪deriv (ch ∘ γ₀) s, u₀⟫) O :=
      (hcd.deriv_of_isOpen hO_open (m := 0) (by simp)).continuousOn.inner (𝕜 := ℝ) continuousOn_const
    let O_pos : Set ℝ := {s ∈ O | 0 < ⟪deriv (ch ∘ γ₀) s, u₀⟫}
    have hOpos_open : IsOpen O_pos := hsc_cont.isOpen_inter_preimage hO_open isOpen_Ioi
    have ht_Opos : t ∈ O_pos := ⟨ht_O, by
      dsimp only [u₀]; rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hOpos_open t ht_Opos
    refine ⟨ρ, hρ_pos, ?_, ch, hch_max, fun s hs => (hρ_sub hs).1⟩
    intro s₁ hs₁ s₂ hs₂ hEq
    by_contra hne
    let m1 := min s₁ s₂; let m2 := max s₁ s₂
    have hlt : m1 < m2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · dsimp only [m1, m2]; rwa [min_eq_left h.le, max_eq_right h.le]
      · dsimp only [m1, m2]; rwa [min_eq_right h.le, max_eq_left h.le]
    have hIcc_ball : Set.Icc m1 m2 ⊆ Metric.ball t ρ := fun r hr => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs₁ hs₂ ⊢
      dsimp only [m1, m2] at hr
      have hmin : t - ρ < min s₁ s₂ := lt_min (by linarith [hs₁.1]) (by linarith [hs₂.1])
      have hmax : max s₁ s₂ < t + ρ := max_lt (by linarith [hs₁.2]) (by linarith [hs₂.2])
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    let g : ℝ → ℝ := fun r => ⟪ch (γ₀ r), u₀⟫
    have hg_cont : ContinuousOn g (Set.Icc m1 m2) :=
      (hcd.continuousOn.mono fun r hr => (hρ_sub (hIcc_ball hr)).1).inner (𝕜 := ℝ) continuousOn_const
    have hg_eq : g m1 = g m2 := by
      dsimp only [g, m1, m2]
      rcases le_total s₁ s₂ with h | h
      · rw [min_eq_left h, max_eq_right h, hEq]
      · rw [min_eq_right h, max_eq_left h, hEq]
    obtain ⟨ξ, hξ_Ioo, hξ_zero⟩ := exists_deriv_eq_zero hlt hg_cont hg_eq
    have hξ_pos : 0 < ⟪deriv (ch ∘ γ₀) ξ, u₀⟫ := (hρ_sub (hIcc_ball ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩)).2
    have hξ_deriv : deriv g ξ = ⟪deriv (ch ∘ γ₀) ξ, u₀⟫ := by
      have h1 : HasDerivAt (ch ∘ γ₀) (deriv (ch ∘ γ₀) ξ) ξ :=
        ((hcd.contDiffAt (hO_open.mem_nhds (hρ_sub (hIcc_ball ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩)).1)).differentiableAt
          (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun r => ⟪u₀, (ch ∘ γ₀) r⟫) ⟪u₀, deriv (ch ∘ γ₀) ξ⟫ ξ :=
        (innerSL ℝ u₀).hasFDerivAt.comp_hasDerivAt ξ h1
      have hg_eq_fn : g = fun r => ⟪u₀, (ch ∘ γ₀) r⟫ := funext fun r => real_inner_comm _ _
      rw [hg_eq_fn, h2.deriv, real_inner_comm]
    rw [hξ_deriv] at hξ_zero; linarith
  obtain ⟨N, hN16, hgrid1, hgrid2⟩ := exists_uniform_grid_of_lebesgue_4d hab₁
    (H := fun S => Set.InjOn γ₀ S ∧ ∃ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M,
      ∀ s ∈ S, s ∈ Set.Ioo (-(1 / 8 : ℝ)) (9 / 8 : ℝ) ∧ γ₀ s ∈ e.source)
    (fun hST ⟨hI, e, he, hT⟩ => ⟨hI.mono hST, e, he, fun s hs => hT s (hST hs)⟩) hH_loc
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let h : ℝ := (b₁ - a₁) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab₁) hN_pos
  let tG : ℕ → ℝ := fun k => a₁ + (k : ℝ) * h
  let IG : Fin N → Set ℝ := fun k => Set.Icc (tG k.1) (tG (k.1 + 1))
  let DG : Fin N → Set ℝ := fun k => if k.1 + 1 < N then Set.Icc (tG k.1) (tG (k.1 + 2)) else IG k
  have hIG_eq : ∀ k : Fin N, IG k = Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N))
      (a₁ + ((k : ℝ) + 1) * ((b₁ - a₁) / N)) := fun k => by
    simp only [IG, tG, h, Nat.cast_add, Nat.cast_one]
  have hIG_sub : ∀ k : Fin N, IG k ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ) := fun k t ht => by
    have hk1_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt
    have hNh : (N : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hN_pos.ne'
    dsimp only [IG, tG, a₁, b₁] at ht hNh ⊢
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k.1, ht.1],
      by have := mul_le_mul_of_nonneg_right hk1_le hh_pos.le; linarith [ht.2]⟩
  have hDG_sub : ∀ k : Fin N, DG k ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ) := fun k t ht => by
    dsimp only [DG] at ht; split_ifs at ht with hk2
    · have hk2_le : ((k.1 + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k.1 + 2 ≤ N)
      have hNh : (N : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hN_pos.ne'
      dsimp only [tG, a₁, b₁] at ht hNh ⊢
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k.1, ht.1],
        by have := mul_le_mul_of_nonneg_right hk2_le hh_pos.le; linarith [ht.2]⟩
    · exact hIG_sub k ht
  have hIG_inj0 : ∀ k : Fin N, Set.InjOn γ₀ (IG k) := fun k => by rw [hIG_eq k]; exact (hgrid1 k).1
  have hDG_inj0 : ∀ k : Fin N, Set.InjOn γ₀ (DG k) := fun k => by
    dsimp only [DG]; split_ifs with hk2
    · have hEq : Set.Icc (tG k.1) (tG (k.1 + 2)) =
          Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N)) (a₁ + ((k : ℝ) + 2) * ((b₁ - a₁) / N)) := by
        simp only [tG, h, Nat.cast_add, Nat.cast_ofNat]
      rw [hEq]; exact (hgrid2 k hk2).1
    · exact hIG_inj0 k
  choose eG heG_max heG_src using fun k => (hgrid1 k).2
  -- Free-interval separation helper (`0, 1 ∉ IG i_m`, `2 < 4` Sard):
  have hSep_free : ∀ (S : Finset (Fin N × Fin N)) (γ : ℝ → M) (i_m i_f : Fin N),
      EmbedGridInv4D U p q eG IG DG S γ → (i_m.1 + 2 ≤ i_f.1 ∨ i_f.1 + 2 ≤ i_m.1) →
      (0 : ℝ) ∉ IG i_m → (1 : ℝ) ∉ IG i_m →
      ∃ γ' : ℝ → M, EmbedGridInv4D U p q eG IG DG S γ' ∧ Disjoint (γ' '' IG i_m) (γ' '' IG i_f) := by
    intro S γ i_m i_f hInv hsep h0not h1not
    let s₁ := tG i_m.1; let s₂ := tG (i_m.1 + 1)
    have hs12 : s₁ < s₂ := by dsimp only [s₁, s₂, tG]; push_cast; linarith
    have hs1_ge : -(1 / 16 : ℝ) ≤ s₁ := (hIG_sub i_m ⟨le_rfl, hs12.le⟩).1
    have hs2_le : s₂ ≤ 17 / 16 := (hIG_sub i_m ⟨hs12.le, le_rfl⟩).2
    let e := eG i_m
    have hO_open : IsOpen ((Set.Ioo (-(3 / 16 : ℝ)) (19 / 16 : ℝ) ∩ γ ⁻¹' e.source) ∩
        ({(0 : ℝ), 1} ∪ IG i_f)ᶜ) :=
      ((hInv.sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
        isOpen_Ioo e.open_source).inter ((isClosed_singleton.union isClosed_singleton).union isClosed_Icc).isOpen_compl
    have hIG_disj_f : Disjoint (IG i_m) (IG i_f) := by
      rw [Set.disjoint_left]; intro t htm htf
      dsimp only [IG, tG] at htm htf
      rcases hsep with hlt | hlt
      · have hle : ((i_m.1 + 1 : ℕ) : ℝ) < (i_f.1 : ℝ) := by exact_mod_cast (by omega : i_m.1 + 1 < i_f.1)
        nlinarith [htm.2, htf.1]
      · have hle : ((i_f.1 + 1 : ℕ) : ℝ) < (i_m.1 : ℝ) := by exact_mod_cast (by omega : i_f.1 + 1 < i_m.1)
        nlinarith [htm.1, htf.2]
    have hsub_O : IG i_m ⊆ (Set.Ioo (-(3 / 16 : ℝ)) (19 / 16 : ℝ) ∩ γ ⁻¹' e.source) ∩
        ({(0 : ℝ), 1} ∪ IG i_f)ᶜ := fun t ht => by
      have h1 := hIG_sub i_m ht
      refine ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hInv.inCharts i_m t ht⟩, ?_⟩
      rintro ((rfl | rfl) | htf)
      · exact h0not ht
      · exact h1not ht
      · exact Set.disjoint_left.mp hIG_disj_f ht htf
    obtain ⟨δ_pad, hδpad_pos, hδpad_lt, hδpad_sub⟩ :=
      exists_interval_pad_in_open hs12.le hO_open hsub_O (show (0 : ℝ) < 1 / 32 by norm_num)
    let r₁ := s₁ - δ_pad; let r₁' := s₁ - δ_pad / 2; let r₂' := s₂ + δ_pad / 2; let r₂ := s₂ + δ_pad
    obtain ⟨χ, hχ_cd, _, hχ_one, hχ_zero⟩ := exists_smooth_bump_1d
      (show r₁' < s₁ by dsimp only [r₁']; linarith) hs12.le (show s₂ < r₂' by dsimp only [r₂']; linarith)
    have hnot_r : ∀ t ∈ ({(0 : ℝ), 1} ∪ IG i_f), t ∉ Set.Ioo r₁' r₂' := fun t ht hm =>
      (hδpad_sub ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩).2 ht
    have hχ0 : χ 0 = 0 := hχ_zero 0 (hnot_r 0 (Or.inl (Or.inl rfl)))
    have hχ1 : χ 1 = 0 := hχ_zero 1 (hnot_r 1 (Or.inl (Or.inr rfl)))
    obtain ⟨ε, hε_pos, hε_prop⟩ := embedGridInv4D_stab hU (by omega : 0 < N)
      (fun _ => rfl) (fun _ => rfl) hIG_sub hDG_sub hInv (heG_max i_m)
      (r₁ := r₁) (r₁' := r₁') (r₂' := r₂') (r₂ := r₂)
      (by dsimp only [r₁]; linarith) (by dsimp only [r₁, r₁']; linarith)
      (by dsimp only [r₁', r₂']; linarith) (by dsimp only [r₂', r₂]; linarith) (by dsimp only [r₂]; linarith)
      (fun t ht => (hδpad_sub ht).1.2) hχ_cd hχ_zero hχ0 hχ1
    let eγ : ℝ → Euc4 := e ∘ γ
    let S_bad : Set (Euc 2) := {w : Euc 2 | w 0 ∈ IG i_m ∧ w 1 ∈ IG i_f ∧ γ (w 1) ∈ e.source}
    let F : Euc 2 → Euc4 := fun w => eγ (w 1) - eγ (w 0)
    have hF_diff : DifferentiableOn ℝ F S_bad := fun w hw => by
      have hO_es : IsOpen (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ ⁻¹' e.source) :=
        hInv.sm.continuousOn.isOpen_inter_preimage isOpen_Ioo e.open_source
      have hcd_eγ : ContDiffOn ℝ ∞ eγ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ ⁻¹' e.source) :=
        contMDiffOn_iff_contDiffOn.mp <|
          (contMDiffOn_of_mem_maximalAtlas (heG_max i_m)).comp (hInv.sm.mono Set.inter_subset_left) Set.inter_subset_right
      have hw0_O : w 0 ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ ⁻¹' e.source := by
        have h1 := hIG_sub i_m hw.1
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hInv.inCharts i_m (w 0) hw.1⟩
      have hw1_O : w 1 ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ ⁻¹' e.source := by
        have h1 := hIG_sub i_f hw.2.1
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hw.2.2⟩
      have hd0 : DifferentiableAt ℝ (fun z : Euc 2 => eγ (z 0)) w :=
        ((hcd_eγ.contDiffAt (hO_es.mem_nhds hw0_O)).differentiableAt (by simp)).comp (f := fun z : Euc 2 => z 0) w
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
      have hd1 : DifferentiableAt ℝ (fun z : Euc 2 => eγ (z 1)) w :=
        ((hcd_eγ.contDiffAt (hO_es.mem_nhds hw1_O)).differentiableAt (by simp)).comp (f := fun z : Euc 2 => z 1) w
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
      exact (hd1.sub hd0).differentiableWithinAt
    obtain ⟨v, hv_lt, hv_not⟩ := exists_small_avoiding_image_of_lt (by norm_num : 2 < 4) hF_diff hε_pos
    obtain ⟨hInv', hpert_e⟩ := hε_prop v hv_lt
    refine ⟨pertCurve4D e γ χ r₁ r₂ v, hInv', ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
    have hs_Ioo : s ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [hs.1], by dsimp only [r₂]; linarith [hs.2]⟩
    have hpt_eq : pertCurve4D e γ χ r₁ r₂ v t = γ t :=
      pertCurve4D_eq_of_phi_zero e γ χ r₁ r₂ v (fun htr => (hδpad_sub ⟨htr.1.le, htr.2.le⟩).1.2)
        (hχ_zero t (hnot_r t (Or.inr ht)))
    rw [hpt_eq] at hEq
    obtain ⟨hs_esrc, hs_eEq⟩ := hpert_e s hs_Ioo
    have ht_esrc : γ t ∈ e.source := by rwa [hEq]
    have hEq_e : e (γ t) = e (γ s) + v := by rw [hEq, hs_eEq, hχ_one s hs, one_smul]
    have hv_eq : v = eγ t - eγ s := by dsimp only [eγ]; rw [Function.comp_apply, Function.comp_apply, hEq_e]; abel
    let w : Euc 2 := WithLp.toLp 2 ![s, t]
    exact hv_not ⟨w, ⟨by simpa [w] using hs, by simpa [w] using ht, by simpa [w] using ht_esrc⟩,
      by simp [F, w, hv_eq]⟩
  -- Induct over `S ⊆ {(j, k) | j + 2 ≤ k}`!
  let allPairs : Finset (Fin N × Fin N) := Finset.univ.filter fun pr => pr.1.1 + 2 ≤ pr.2.1
  have hInd : ∀ S : Finset (Fin N × Fin N), S ⊆ allPairs → ∃ γ : ℝ → M, EmbedGridInv4D U p q eG IG DG S γ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨γ₀, hγ₀_sm, hγ₀_0, hγ₀_1, hγ₀_U,
        fun k t ht => (heG_src k t (by rwa [← hIG_eq k])).2, hγ₀_imm, hIG_inj0, hDG_inj0,
        fun _ h => by simp at h⟩
    | @insert pr S hprS ih =>
      intro hSub
      have hpr_all : pr ∈ allPairs := hSub (Finset.mem_insert_self pr S)
      have hS_all : S ⊆ allPairs := fun x hx => hSub (Finset.mem_insert_of_mem hx)
      obtain ⟨γ, hInv⟩ := ih hS_all
      rcases pr with ⟨j, k⟩
      have hjk : j.1 + 2 ≤ k.1 := (Finset.mem_filter.mp hpr_all).2
      have hInv_add : ∀ γ' : ℝ → M, EmbedGridInv4D U p q eG IG DG S γ' → Disjoint (γ' '' IG j) (γ' '' IG k) →
          EmbedGridInv4D U p q eG IG DG (insert (j, k) S) γ' := fun γ' hI' hD' =>
        ⟨hI'.sm, hI'.at0, hI'.at1, hI'.inU, hI'.inCharts, hI'.imm, hI'.injI, hI'.injD, fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hqS
          · exact hD'
          · exact hI'.disj q hqS⟩
      by_cases hj_free : (0 : ℝ) ∉ IG j ∧ (1 : ℝ) ∉ IG j
      · obtain ⟨γ', hI', hD'⟩ := hSep_free S γ j k hInv (Or.inl hjk) hj_free.1 hj_free.2
        exact ⟨γ', hInv_add γ' hI' hD'⟩
      · by_cases hk_free : (0 : ℝ) ∉ IG k ∧ (1 : ℝ) ∉ IG k
        · obtain ⟨γ', hI', hD'⟩ := hSep_free S γ k j hInv (Or.inr hjk) hk_free.1 hk_free.2
          exact ⟨γ', hInv_add γ' hI' hD'.symm⟩
        · have hj_lt_k : ∀ s ∈ IG j, ∀ t ∈ IG k, s < t := fun s hs t ht => by
            dsimp only [IG, tG] at hs ht
            have hle : ((j.1 + 1 : ℕ) : ℝ) < (k.1 : ℝ) := by exact_mod_cast (by omega : j.1 + 1 < k.1)
            nlinarith [hs.2, ht.1]
          have h0j : (0 : ℝ) ∈ IG j := by
            by_contra h0not
            have h1j : (1 : ℝ) ∈ IG j := by tauto
            have h01k : (0 : ℝ) ∈ IG k ∨ (1 : ℝ) ∈ IG k := by tauto
            rcases h01k with h0k | h1k
            · linarith [hj_lt_k 1 h1j 0 h0k]
            · linarith [hj_lt_k 1 h1j 1 h1k]
          have h1k : (1 : ℝ) ∈ IG k := by
            by_contra h1not
            have h0k : (0 : ℝ) ∈ IG k := by tauto
            linarith [hj_lt_k 0 h0j 0 h0k]
          have h0_not_k : (0 : ℝ) ∉ IG k := fun h0k => by linarith [hj_lt_k 0 h0j 0 h0k]
          have h1_not_j : (1 : ℝ) ∉ IG j := fun h1j => by linarith [hj_lt_k 1 h1j 1 h1k]
          -- Substep 3a: Move `IG k` with `φ_k(t) = (t - 1) * χ_k(t)` (`1 < 4` Sard) so `p ∉ γ₁ '' IG k`!
          obtain ⟨γ₁, hInv₁, hp_not_k⟩ : ∃ γ₁ : ℝ → M, EmbedGridInv4D U p q eG IG DG S γ₁ ∧ p ∉ γ₁ '' IG k := by
            let u₁ := tG k.1; let u₂ := tG (k.1 + 1)
            have hu12 : u₁ < u₂ := by dsimp only [u₁, u₂, tG]; push_cast; linarith
            have hu1_ge : -(1 / 16 : ℝ) ≤ u₁ := (hIG_sub k ⟨le_rfl, hu12.le⟩).1
            have hu2_le : u₂ ≤ 17 / 16 := (hIG_sub k ⟨hu12.le, le_rfl⟩).2
            let ek := eG k
            have hOk : IsOpen ((Set.Ioo (-(3 / 16 : ℝ)) (19 / 16 : ℝ) ∩ γ ⁻¹' ek.source) ∩ ({(0 : ℝ)} : Set ℝ)ᶜ) :=
              ((hInv.sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
                isOpen_Ioo ek.open_source).inter isClosed_singleton.isOpen_compl
            obtain ⟨δk, hδk_pos, hδk_lt, hδk_sub⟩ := exists_interval_pad_in_open hu12.le hOk
              (fun t ht => by
                have h1 := hIG_sub k ht
                exact ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hInv.inCharts k t ht⟩,
                  fun h0 => h0_not_k (by rwa [← Set.mem_singleton_iff.mp h0])⟩)
              (show (0 : ℝ) < 1 / 32 by norm_num)
            let r₁ := u₁ - δk; let r₁' := u₁ - δk / 2; let r₂' := u₂ + δk / 2; let r₂ := u₂ + δk
            obtain ⟨χk, hχk_cd, _, hχk_one, hχk_zero⟩ := exists_smooth_bump_1d
              (show r₁' < u₁ by dsimp only [r₁']; linarith) hu12.le (show u₂ < r₂' by dsimp only [r₂']; linarith)
            let φk : ℝ → ℝ := fun t => (t - 1) * χk t
            have hφk_cd : ContDiff ℝ ∞ φk := (contDiff_id.sub contDiff_const).mul hχk_cd
            have hφk_supp : ∀ t ∉ Set.Ioo r₁' r₂', φk t = 0 := fun t ht => by dsimp only [φk]; rw [hχk_zero t ht, mul_zero]
            have hφk0 : φk 0 = 0 := hφk_supp 0 (fun hm =>
              (hδk_sub ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩).2 rfl)
            have hφk1 : φk 1 = 0 := by dsimp only [φk]; ring
            obtain ⟨ε, hε_pos, hε_prop⟩ := embedGridInv4D_stab hU (by omega : 0 < N)
              (fun _ => rfl) (fun _ => rfl) hIG_sub hDG_sub hInv (heG_max k)
              (r₁ := r₁) (r₁' := r₁') (r₂' := r₂') (r₂ := r₂)
              (by dsimp only [r₁]; linarith) (by dsimp only [r₁, r₁']; linarith)
              (by dsimp only [r₁', r₂']; linarith) (by dsimp only [r₂', r₂]; linarith) (by dsimp only [r₂]; linarith)
              (fun t ht => (hδk_sub ht).1.2) hφk_cd hφk_supp hφk0 hφk1
            let e1 : ℝ ≃L[ℝ] Euc 1 :=
              (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
                (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
            let ekγ : ℝ → Euc4 := ek ∘ γ
            let F1 : Euc 1 → Euc4 := fun x => (e1.symm x - 1)⁻¹ • (ek p - ekγ (e1.symm x))
            have hF1_diff : DifferentiableOn ℝ F1 (e1 '' (IG k \ {1})) := by
              rintro x ⟨t, ⟨ht_k, ht_ne1⟩, rfl⟩
              have ht_Ioo : t ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [ht_k.1], by dsimp only [r₂]; linarith [ht_k.2]⟩
              have hcd_ekγ : ContDiffOn ℝ ∞ ekγ (Set.Ioo r₁ r₂) :=
                contMDiffOn_iff_contDiffOn.mp <|
                  (contMDiffOn_of_mem_maximalAtlas (heG_max k)).comp
                    (hInv.sm.mono fun s hs => ⟨by dsimp only [r₁] at hs; linarith [hs.1], by dsimp only [r₂] at hs; linarith [hs.2]⟩)
                    fun s hs => (hδk_sub ⟨hs.1.le, hs.2.le⟩).1.2
              have hsub_ne : e1.symm (e1 t) - 1 ≠ 0 := by simpa [sub_eq_zero] using ht_ne1
              have hd_inv : DifferentiableAt ℝ (fun y : Euc 1 => (e1.symm y - 1)⁻¹) (e1 t) :=
                ((e1.symm.differentiableAt.sub (differentiableAt_const 1)).inv hsub_ne)
              have hd_comp : DifferentiableAt ℝ (fun y : Euc 1 => ekγ (e1.symm y)) (e1 t) :=
                (by simpa using (hcd_ekγ.contDiffAt (isOpen_Ioo.mem_nhds ht_Ioo)).differentiableAt (by simp) :
                  DifferentiableAt ℝ ekγ (e1.symm (e1 t))).comp (f := fun y : Euc 1 => e1.symm y) (e1 t)
                  e1.symm.differentiableAt
              exact (hd_inv.smul ((differentiableAt_const _).sub hd_comp)).differentiableWithinAt
            obtain ⟨v, hv_lt, hv_not⟩ := exists_small_avoiding_image_of_lt (by norm_num : 1 < 4) hF1_diff hε_pos
            obtain ⟨hInv₁, hpert_ek⟩ := hε_prop v hv_lt
            refine ⟨pertCurve4D ek γ φk r₁ r₂ v, hInv₁, ?_⟩
            rintro ⟨t, ht_k, hpt_eq⟩
            by_cases ht1 : t = 1
            · subst ht1; exact hpq (hpt_eq.symm.trans hInv₁.at1)
            · have ht_Ioo : t ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [ht_k.1], by dsimp only [r₂]; linarith [ht_k.2]⟩
              obtain ⟨_, hEq_ek⟩ := hpert_ek t ht_Ioo
              rw [hpt_eq] at hEq_ek
              have hφk_t : φk t = t - 1 := by dsimp only [φk]; rw [hχk_one t ht_k, mul_one]
              rw [hφk_t] at hEq_ek
              have ht1_ne : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
              have hv_eq : v = (t - 1)⁻¹ • (ek p - ekγ t) := by
                have hsm : (t - 1) • v = ek p - ekγ t := by dsimp only [ekγ]; rw [Function.comp_apply, hEq_ek]; abel
                rw [← hsm, inv_smul_smul₀ ht1_ne]
              exact hv_not ⟨e1 t, ⟨t, ⟨ht_k, ht1⟩, rfl⟩, by simp [F1, hv_eq]⟩
          -- Substep 3b: Move `IG j` with `φ_j(s) = s * χ_j(s)` (`2 < 4` Sard on `(IG j \ {0}) × IG k`)!
          let s₁ := tG j.1; let s₂ := tG (j.1 + 1)
          have hs12 : s₁ < s₂ := by dsimp only [s₁, s₂, tG]; push_cast; linarith
          have hs1_ge : -(1 / 16 : ℝ) ≤ s₁ := (hIG_sub j ⟨le_rfl, hs12.le⟩).1
          have hs2_le : s₂ ≤ 17 / 16 := (hIG_sub j ⟨hs12.le, le_rfl⟩).2
          let ej := eG j
          have hOj : IsOpen ((Set.Ioo (-(3 / 16 : ℝ)) (19 / 16 : ℝ) ∩ γ₁ ⁻¹' ej.source) ∩
              ({(1 : ℝ)} ∪ IG k)ᶜ) :=
            ((hInv₁.sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
              isOpen_Ioo ej.open_source).inter (isClosed_singleton.union isClosed_Icc).isOpen_compl
          obtain ⟨δj, hδj_pos, hδj_lt, hδj_sub⟩ := exists_interval_pad_in_open hs12.le hOj
            (fun t ht => by
              have h1 := hIG_sub j ht
              refine ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hInv₁.inCharts j t ht⟩, ?_⟩
              rintro (h1t | htk)
              · exact h1_not_j (by rwa [← Set.mem_singleton_iff.mp h1t])
              · linarith [hj_lt_k t ht t htk])
            (show (0 : ℝ) < 1 / 32 by norm_num)
          let r₁ := s₁ - δj; let r₁' := s₁ - δj / 2; let r₂' := s₂ + δj / 2; let r₂ := s₂ + δj
          obtain ⟨χj, hχj_cd, _, hχj_one, hχj_zero⟩ := exists_smooth_bump_1d
            (show r₁' < s₁ by dsimp only [r₁']; linarith) hs12.le (show s₂ < r₂' by dsimp only [r₂']; linarith)
          let φj : ℝ → ℝ := fun s => s * χj s
          have hφj_cd : ContDiff ℝ ∞ φj := contDiff_id.mul hχj_cd
          have hφj_supp : ∀ t ∉ Set.Ioo r₁' r₂', φj t = 0 := fun t ht => by dsimp only [φj]; rw [hχj_zero t ht, mul_zero]
          have hnot_rj : ∀ t ∈ ({(1 : ℝ)} ∪ IG k), t ∉ Set.Ioo r₁' r₂' := fun t ht hm =>
            (hδj_sub ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩).2 ht
          have hφj0 : φj 0 = 0 := by dsimp only [φj]; ring
          have hφj1 : φj 1 = 0 := hφj_supp 1 (hnot_rj 1 (Or.inl rfl))
          obtain ⟨ε, hε_pos, hε_prop⟩ := embedGridInv4D_stab hU (by omega : 0 < N)
            (fun _ => rfl) (fun _ => rfl) hIG_sub hDG_sub hInv₁ (heG_max j)
            (r₁ := r₁) (r₁' := r₁') (r₂' := r₂') (r₂ := r₂)
            (by dsimp only [r₁]; linarith) (by dsimp only [r₁, r₁']; linarith)
            (by dsimp only [r₁', r₂']; linarith) (by dsimp only [r₂', r₂]; linarith) (by dsimp only [r₂]; linarith)
            (fun t ht => (hδj_sub ht).1.2) hφj_cd hφj_supp hφj0 hφj1
          let ejγ₁ : ℝ → Euc4 := ej ∘ γ₁
          let S_bad : Set (Euc 2) := {w : Euc 2 | w 0 ∈ IG j ∧ w 0 ≠ 0 ∧ w 1 ∈ IG k ∧ γ₁ (w 1) ∈ ej.source}
          let F2 : Euc 2 → Euc4 := fun w => (w 0)⁻¹ • (ejγ₁ (w 1) - ejγ₁ (w 0))
          have hF2_diff : DifferentiableOn ℝ F2 S_bad := fun w hw => by
            have hO_es : IsOpen (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ₁ ⁻¹' ej.source) :=
              hInv₁.sm.continuousOn.isOpen_inter_preimage isOpen_Ioo ej.open_source
            have hcd_eγ : ContDiffOn ℝ ∞ ejγ₁ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ₁ ⁻¹' ej.source) :=
              contMDiffOn_iff_contDiffOn.mp <|
                (contMDiffOn_of_mem_maximalAtlas (heG_max j)).comp (hInv₁.sm.mono Set.inter_subset_left) Set.inter_subset_right
            have hw0_O : w 0 ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ₁ ⁻¹' ej.source := by
              have h1 := hIG_sub j hw.1
              exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hInv₁.inCharts j (w 0) hw.1⟩
            have hw1_O : w 1 ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ₁ ⁻¹' ej.source := by
              have h1 := hIG_sub k hw.2.2.1
              exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hw.2.2.2⟩
            have hd_inv : DifferentiableAt ℝ (fun z : Euc 2 => (z 0)⁻¹) w :=
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.inv hw.2.1
            have hd0 : DifferentiableAt ℝ (fun z : Euc 2 => ejγ₁ (z 0)) w :=
              ((hcd_eγ.contDiffAt (hO_es.mem_nhds hw0_O)).differentiableAt (by simp)).comp (f := fun z : Euc 2 => z 0) w
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
            have hd1 : DifferentiableAt ℝ (fun z : Euc 2 => ejγ₁ (z 1)) w :=
              ((hcd_eγ.contDiffAt (hO_es.mem_nhds hw1_O)).differentiableAt (by simp)).comp (f := fun z : Euc 2 => z 1) w
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
            exact (hd_inv.smul (hd1.sub hd0)).differentiableWithinAt
          obtain ⟨v, hv_lt, hv_not⟩ := exists_small_avoiding_image_of_lt (by norm_num : 2 < 4) hF2_diff hε_pos
          obtain ⟨hInv₂, hpert_ej⟩ := hε_prop v hv_lt
          refine ⟨pertCurve4D ej γ₁ φj r₁ r₂ v, hInv_add _ hInv₂ ?_⟩
          rw [Set.disjoint_left]
          rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
          have hpt_eq : pertCurve4D ej γ₁ φj r₁ r₂ v t = γ₁ t :=
            pertCurve4D_eq_of_phi_zero ej γ₁ φj r₁ r₂ v (fun htr => (hδj_sub ⟨htr.1.le, htr.2.le⟩).1.2)
              (hφj_supp t (hnot_rj t (Or.inr ht)))
          rw [hpt_eq] at hEq
          by_cases hs0 : s = 0
          · subst hs0
            have hp_eq : pertCurve4D ej γ₁ φj r₁ r₂ v 0 = p := hInv₂.at0
            rw [hp_eq] at hEq
            exact hp_not_k ⟨t, ht, hEq⟩
          · have hs_Ioo : s ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [hs.1], by dsimp only [r₂]; linarith [hs.2]⟩
            obtain ⟨hs_esrc, hs_eEq⟩ := hpert_ej s hs_Ioo
            have ht_esrc : γ₁ t ∈ ej.source := by rwa [hEq]
            have hφj_s : φj s = s := by dsimp only [φj]; rw [hχj_one s hs, mul_one]
            rw [hφj_s] at hs_eEq
            have hEq_e : ej (γ₁ t) = ej (γ₁ s) + s • v := by rw [hEq, hs_eEq]
            have hv_eq : v = s⁻¹ • (ejγ₁ t - ejγ₁ s) := by
              have hsm : s • v = ejγ₁ t - ejγ₁ s := by dsimp only [ejγ₁]; rw [Function.comp_apply, Function.comp_apply, hEq_e]; abel
              rw [← hsm, inv_smul_smul₀ hs0]
            let w : Euc 2 := WithLp.toLp 2 ![s, t]
            exact hv_not ⟨w, ⟨by simpa [w] using hs, by simpa [w] using hs0,
              by simpa [w] using ht, by simpa [w] using ht_esrc⟩, by simp [F2, w, hv_eq]⟩
  obtain ⟨γ, hInv⟩ := hInd allPairs Subset.rfl
  refine ⟨γ, hInv.sm, hInv.at0, hInv.at1, hInv.inU, hInv.imm, ?_⟩
  intro s hs t ht hEq
  obtain ⟨j, hj⟩ := mem_uniform_grid_interval hab₁ (by omega : 0 < N) hs
  obtain ⟨k, hk⟩ := mem_uniform_grid_interval hab₁ (by omega : 0 < N) ht
  rw [← hIG_eq j] at hj; rw [← hIG_eq k] at hk
  by_cases hjk : j.1 + 2 ≤ k.1
  · exfalso
    have hpr : (j, k) ∈ allPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
    exact Set.disjoint_left.mp (hInv.disj (j, k) hpr) ⟨s, hj, rfl⟩ ⟨t, hk, hEq.symm⟩
  · by_cases hkj : k.1 + 2 ≤ j.1
    · exfalso
      have hpr : (k, j) ∈ allPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩
      exact Set.disjoint_left.mp (hInv.disj (k, j) hpr) ⟨t, hk, rfl⟩ ⟨s, hj, hEq⟩
    · by_cases heq_jk : j.1 = k.1
      · have hjk_eq : j = k := Fin.ext heq_jk
        subst hjk_eq
        exact hInv.injI j hj hk hEq
      · by_cases hlt : j.1 < k.1
        · have hk_eq : k.1 = j.1 + 1 := by omega
          have hj2 : j.1 + 1 < N := by omega
          have hDj : DG j = Set.Icc (tG j.1) (tG (j.1 + 2)) := by
            dsimp only [DG]; simp only [hj2, ↓reduceIte]
          have hsD : s ∈ DG j := by
            rw [hDj]; exact ⟨hj.1, hj.2.trans (by dsimp only [tG]; push_cast; linarith)⟩
          have htD : t ∈ DG j := by
            rw [hDj]; dsimp only [IG] at hk; rw [hk_eq] at hk
            exact ⟨(by dsimp only [tG]; push_cast; linarith : tG j.1 ≤ tG (j.1 + 1)).trans hk.1, hk.2⟩
          exact hInv.injD j hsD htD hEq
        · have hj_eq : j.1 = k.1 + 1 := by omega
          have hk2 : k.1 + 1 < N := by omega
          have hDk : DG k = Set.Icc (tG k.1) (tG (k.1 + 2)) := by
            dsimp only [DG]; simp only [hk2, ↓reduceIte]
          have hsD : s ∈ DG k := by
            rw [hDk]; dsimp only [IG] at hj; rw [hj_eq] at hj
            exact ⟨(by dsimp only [tG]; push_cast; linarith : tG k.1 ≤ tG (k.1 + 1)).trans hj.1, hj.2⟩
          have htD : t ∈ DG k := by
            rw [hDk]; exact ⟨hk.1, hk.2.trans (by dsimp only [tG]; push_cast; linarith)⟩
          exact hInv.injD k hsD htD hEq

/-- Helper for Step 2D: push a smooth embedded arc off a closed `IsSmooth2DTrace Z` on ONE compact
subinterval `Icc c₁ c₂ ⊆ Ioo (-1/16) (17/16)` avoiding `{0, 1}`, preserving `γ '' K_done ⊆ Zᶜ`,
`γ 0 = p`, `γ 1 = q`, `γ '' Icc (-1/16) (17/16) ⊆ U`, immersion, and `Set.InjOn γ (Icc (-1/16) (17/16))`! -/
private lemma avoid_2d_trace_on_subinterval_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U Z : Set M} (hU : IsOpen U) (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace Z)
    {p q : M} {γ₀ : ℝ → M}
    (hγ₀_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ₀ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)))
    (hγ₀_0 : γ₀ 0 = p) (hγ₀_1 : γ₀ 1 = q)
    (hγ₀_U : ∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), γ₀ t ∈ U)
    (hγ₀_imm : ∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc4),
      ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ₀ t ∈ ch.source → deriv (ch ∘ γ₀) t ≠ 0)
    (hγ₀_inj : Set.InjOn γ₀ (Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ)))
    {K_done : Set ℝ} (hKd_cpt : IsCompact K_done)
    (hKd_sub : K_done ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ))
    (hγ₀_Kd : γ₀ '' K_done ⊆ Zᶜ)
    {c₁ c₂ : ℝ} (hc1 : -(1 / 16 : ℝ) < c₁) (hc12 : c₁ < c₂) (hc2 : c₂ < 17 / 16)
    (h0_not : (0 : ℝ) ∉ Set.Icc c₁ c₂) (h1_not : (1 : ℝ) ∉ Set.Icc c₁ c₂) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), γ t ∈ U) ∧
      (∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) ∧
      Set.InjOn γ (Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ)) ∧
      γ '' (K_done ∪ Set.Icc c₁ c₂) ⊆ Zᶜ := by
  classical
  -- Step 1: Uniform grid `N ≥ 16` on `Icc c₁ c₂` where each interval maps into an ATLAS chart `chartAt`!
  have hH_loc : ∀ t ∈ Set.Icc c₁ c₂, ∃ ρ > 0,
      ∃ e ∈ atlas Euc4 M,
        ∀ s ∈ Metric.ball t ρ, s ∈ Set.Ioo (-(1 / 16 : ℝ)) (17 / 16 : ℝ) ∧ γ₀ s ∈ e.source := by
    intro t ht
    let e := chartAt Euc4 (γ₀ t)
    have hO : IsOpen (Set.Ioo (-(1 / 16 : ℝ)) (17 / 16 : ℝ) ∩ γ₀ ⁻¹' e.source) :=
      (hγ₀_sm.continuousOn.mono (by exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)).isOpen_inter_preimage
        isOpen_Ioo e.open_source
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hO t
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_chart_source Euc4 (γ₀ t)⟩
    exact ⟨ρ, hρ, e, chart_mem_atlas Euc4 (γ₀ t), fun s hs => hsub hs⟩
  obtain ⟨N, hN16, hgrid, _⟩ := exists_uniform_grid_of_lebesgue_4d hc12
    (H := fun S => ∃ e ∈ atlas Euc4 M,
      ∀ s ∈ S, s ∈ Set.Ioo (-(1 / 16 : ℝ)) (17 / 16 : ℝ) ∧ γ₀ s ∈ e.source)
    (fun hST ⟨e, he, hT⟩ => ⟨e, he, fun s hs => hT s (hST hs)⟩) hH_loc
  choose eG heG_atl heG_src using hgrid
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let h : ℝ := (c₂ - c₁) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hc12) hN_pos
  let tG : ℕ → ℝ := fun k => c₁ + (k : ℝ) * h
  let IG : Fin N → Set ℝ := fun k => Set.Icc (tG k.1) (tG (k.1 + 1))
  have hIG_eq : ∀ k : Fin N, IG k = Set.Icc (c₁ + (k : ℝ) * ((c₂ - c₁) / N))
      (c₁ + ((k : ℝ) + 1) * ((c₂ - c₁) / N)) := fun k => by
    simp only [IG, tG, h, Nat.cast_add, Nat.cast_one]
  have hIG_sub : ∀ k : Fin N, IG k ⊆ Set.Icc c₁ c₂ := fun k t ht => by
    have hk1_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt
    have hNh : (N : ℝ) * h = c₂ - c₁ := mul_div_cancel₀ _ hN_pos.ne'
    dsimp only [IG, tG] at ht
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k.1, ht.1],
      by have := mul_le_mul_of_nonneg_right hk1_le hh_pos.le; linarith [ht.2]⟩
  -- Step 2: Induct over `S : Finset (Fin N)` pushing `IG j` off `Z` by `3 < 4` Sard!
  have hInd : ∀ S : Finset (Fin N), ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), γ t ∈ U) ∧
      (∀ k : Fin N, ∀ t ∈ IG k, γ t ∈ (eG k).source) ∧
      (∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) ∧
      Set.InjOn γ (Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ)) ∧
      γ '' (K_done ∪ ⋃ i ∈ S, IG i) ⊆ Zᶜ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨γ₀, hγ₀_sm, hγ₀_0, hγ₀_1, hγ₀_U,
        fun k t ht => (heG_src k t (by rwa [← hIG_eq k])).2,
        hγ₀_imm, hγ₀_inj, by simpa using hγ₀_Kd⟩
    | @insert j S hjS ih =>
      obtain ⟨γ, hγ_sm, hγ0, hγ1, hγU, hγ_eG, hγ_imm, hγ_inj, hγ_Z⟩ := ih
      let s₁ := tG j.1; let s₂ := tG (j.1 + 1)
      have hs12 : s₁ < s₂ := by dsimp only [s₁, s₂, tG]; push_cast; linarith
      let e := eG j
      have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
        IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (heG_atl j)
      have hO : IsOpen ((Set.Ioo (-(1 / 16 : ℝ)) (17 / 16 : ℝ) ∩ γ ⁻¹' e.source) ∩ ({(0 : ℝ), 1} : Set ℝ)ᶜ) :=
        ((hγ_sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
          isOpen_Ioo e.open_source).inter (isClosed_singleton.union isClosed_singleton).isOpen_compl
      obtain ⟨δ_pad, hδpad_pos, _, hδpad_sub⟩ := exists_interval_pad_in_open hs12.le hO
        (fun t ht => by
          have h1 := hIG_sub j ht
          refine ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hγ_eG j t ht⟩, ?_⟩
          rintro (rfl | rfl)
          · exact h0_not h1
          · exact h1_not h1)
        (show (0 : ℝ) < 1 / 32 by norm_num)
      let r₁ := s₁ - δ_pad; let r₁' := s₁ - δ_pad / 2; let r₂' := s₂ + δ_pad / 2; let r₂ := s₂ + δ_pad
      have hr1_in := (hδpad_sub (show r₁ ∈ Set.Icc (s₁ - δ_pad) (s₂ + δ_pad) from
        ⟨le_rfl, by dsimp only [r₁]; linarith⟩)).1.1
      have hr2_in := (hδpad_sub (show r₂ ∈ Set.Icc (s₁ - δ_pad) (s₂ + δ_pad) from
        ⟨by dsimp only [r₂]; linarith, le_rfl⟩)).1.1
      have hr1 : -(1 / 4 : ℝ) < r₁ := by linarith [hr1_in.1]
      have hr1' : r₁ < r₁' := by dsimp only [r₁, r₁']; linarith
      have hr12 : r₁' < r₂' := by dsimp only [r₁', r₂']; linarith
      have hr2' : r₂' < r₂ := by dsimp only [r₂', r₂]; linarith
      have hr2 : r₂ < 5 / 4 := by linarith [hr2_in.2]
      have hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source := fun t ht => (hδpad_sub ht).1.2
      obtain ⟨χ, hχ_cd, _, hχ_one, hχ_zero⟩ := exists_smooth_bump_1d
        (show r₁' < s₁ by dsimp only [r₁']; linarith) hs12.le (show s₂ < r₂' by dsimp only [r₂']; linarith)
      have hχ0 : χ 0 = 0 := hχ_zero 0 (fun hm =>
        (hδpad_sub ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩).2 (Or.inl rfl))
      have hχ1 : χ 1 = 0 := hχ_zero 1 (fun hm =>
        (hδpad_sub ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩).2 (Or.inr rfl))
      -- Collect stability tolerances (U, eG, K_done ∪ S in Zᶜ, immersion, global InjOn, AND compact thickening in e.target)!
      obtain ⟨ε_reg, hεreg_pos, hmaps_tgt, hpert_sm, _, _, _, _⟩ :=
        pertCurve4D_regularity_and_stability hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hχ_cd hχ_zero
      obtain ⟨ε_st, hεst_pos, _, hpert_U, hpert_imm, hpert_emb⟩ :=
        pertCurve4D_stability_open_imm_emb hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hχ_cd hχ_zero
          (isCompact_Icc (a := -(1 / 16 : ℝ)) (b := 17 / 16))
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          hU (by rintro _ ⟨t, ht, rfl⟩; exact hγU t ht)
          (isCompact_Icc (a := -(1 / 16 : ℝ)) (b := 17 / 16))
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hγ_imm
      obtain ⟨ε_emb, hεemb_pos, _, hpert_inj⟩ := hpert_emb (-(1 / 16 : ℝ)) (17 / 16 : ℝ) Subset.rfl hγ_inj
      let K_cur : Set ℝ := K_done ∪ ⋃ i ∈ S, IG i
      have hKcur_cpt : IsCompact K_cur := hKd_cpt.union (S.isCompact_biUnion fun _ _ => isCompact_Icc)
      have hKcur_sub : K_cur ⊆ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) := by
        rintro t (ht | ht)
        · have h1 := hKd_sub ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        · obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp ht
          have h1 := hIG_sub i hi; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      obtain ⟨ε_Z, hεZ_pos, _, hpert_Zcur, _, _⟩ :=
        pertCurve4D_stability_open_imm_emb hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hχ_cd hχ_zero
          hKcur_cpt hKcur_sub hZ_closed.isOpen_compl hγ_Z
          isCompact_empty (Set.empty_subset _) (fun _ h => False.elim h)
      obtain ⟨ε_eG, hεeG_pos, hpert_eG⟩ :=
        pertCurve4D_preserves_finite_open_conds hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hχ_cd hχ_zero
          IG (fun _ => isCompact_Icc)
          (fun k t ht => by have h1 := hIG_sub k ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
          (fun k => (eG k).source) (fun k => (eG k).open_source)
          (fun k => by rintro _ ⟨t, ht, rfl⟩; exact hγ_eG k t ht)
      let ρ : ℝ := min (ε_reg / 2) (min ε_st (min ε_emb (min ε_Z ε_eG)))
      have hρ_pos : 0 < ρ := lt_min (half_pos hεreg_pos) (lt_min hεst_pos (lt_min hεemb_pos (lt_min hεZ_pos hεeG_pos)))
      have hρ_lt_reg : ρ < ε_reg := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεreg_pos)
      -- Compact box `K_M := e.symm '' { e (γ t) + w | t ∈ IG j, ‖w‖ ≤ ρ } ⊆ e.source`!
      let eγ : ℝ → Euc4 := e ∘ γ
      have heγ_cd : ContDiffOn ℝ ∞ eγ (Set.Ioo r₁ r₂) :=
        contMDiffOn_iff_contDiffOn.mp <|
          (contMDiffOn_of_mem_maximalAtlas he_max).comp
            (hγ_sm.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
            fun t ht => hγ_esrc t ⟨ht.1.le, ht.2.le⟩
      let addMap : ℝ × Euc4 → Euc4 := fun p => eγ p.1 + p.2
      let T_k : Set Euc4 := addMap '' (IG j ×ˢ Metric.closedBall (0 : Euc4) ρ)
      have hTk_cpt : IsCompact T_k :=
        (isCompact_Icc.prod (isCompact_closedBall 0 ρ)).image_of_continuousOn
          ((heγ_cd.continuousOn.comp continuousOn_fst fun p hp =>
              ⟨by dsimp only [r₁]; linarith [hp.1.1], by dsimp only [r₂]; linarith [hp.1.2]⟩).add continuousOn_snd)
      have hTk_tgt : T_k ⊆ e.target := by
        rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        have hw_reg : ‖w‖ < ε_reg := lt_of_le_of_lt hw hρ_lt_reg
        have ht_r : t ∈ Set.Icc r₁ r₂ := ⟨by dsimp only [r₁]; linarith [ht.1], by dsimp only [r₂]; linarith [ht.2]⟩
        have h1 := hmaps_tgt w hw_reg t ht_r
        rwa [hχ_one t ht, one_smul] at h1
      let K_M : Set M := e.symm '' T_k
      have hKM_cpt : IsCompact K_M := hTk_cpt.image_of_continuousOn (e.continuousOn_symm.mono hTk_tgt)
      have hKM_src : K_M ⊆ e.source := by rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hTk_tgt hy)
      -- Apply `IsSmooth2DTrace Z` on `(e, K_M)` and avoid its 3D shift union via `3 < 4` Sard!
      obtain ⟨m, u, f, hf_diff, hZ_cov⟩ := hZ_trace e (heG_atl j) K_M hKM_cpt hKM_src
      let π2 : Euc 3 →L[ℝ] Euc 2 := projEucOfLe (by omega : 2 ≤ 3)
      let S_bad : Fin m → Set (Euc 3) := fun l => {w : Euc 3 | w 2 ∈ IG j ∧ π2 w ∈ u l}
      let G : Fin m → Euc 3 → Euc4 := fun l w => f l (π2 w) - eγ (w 2)
      have hG_null : ∀ l : Fin m, volume (G l '' S_bad l) = 0 := fun l => by
        refine volume_image_eq_zero_of_lt (by norm_num : 3 < 4) ?_
        intro w hw
        have hd1 : DifferentiableWithinAt ℝ (fun z : Euc 3 => f l (π2 z)) (S_bad l) w :=
          (hf_diff l (π2 w) hw.2).comp w π2.differentiableAt.differentiableWithinAt (fun _ hz => hz.2)
        have hw2_Ioo : w 2 ∈ Set.Ioo r₁ r₂ :=
          ⟨by dsimp only [r₁]; linarith [hw.1.1], by dsimp only [r₂]; linarith [hw.1.2]⟩
        have hd2 : DifferentiableAt ℝ (fun z : Euc 3 => eγ (z 2)) w :=
          ((heγ_cd.contDiffAt (isOpen_Ioo.mem_nhds hw2_Ioo)).differentiableAt (by simp)).comp (f := fun z : Euc 3 => z 2) w
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
        exact hd1.sub hd2.differentiableWithinAt
      have hunion_null : volume (⋃ l : Fin m, G l '' S_bad l) = 0 := measure_iUnion_null hG_null
      have hball_ne : volume (Metric.ball (0 : Euc4) ρ) ≠ 0 :=
        Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hρ_pos)
      have hnot_sub : ¬ Metric.ball (0 : Euc4) ρ ⊆ ⋃ l : Fin m, G l '' S_bad l := fun hsub =>
        hball_ne (measure_mono_null hsub hunion_null)
      obtain ⟨v, hv_ball, hv_not⟩ := Set.not_subset.1 hnot_sub
      have hv_lt : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
      have hv_reg : ‖v‖ < ε_reg := lt_trans hv_lt hρ_lt_reg
      have hv_st : ‖v‖ < ε_st := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans (min_le_left _ _))
      have hv_emb : ‖v‖ < ε_emb := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hv_Z : ‖v‖ < ε_Z := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hv_eG : ‖v‖ < ε_eG := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      refine ⟨pertCurve4D e γ χ r₁ r₂ v, hpert_sm v hv_reg, ?_, ?_, hpert_U v hv_st,
        fun k t ht => hpert_eG v hv_eG k t ht, hpert_imm v hv_st, hpert_inj v hv_emb, ?_⟩
      · rw [pertCurve4D_eq_of_phi_zero e γ χ r₁ r₂ v (fun h0 => hγ_esrc 0 ⟨h0.1.le, h0.2.le⟩) hχ0, hγ0]
      · rw [pertCurve4D_eq_of_phi_zero e γ χ r₁ r₂ v (fun h1 => hγ_esrc 1 ⟨h1.1.le, h1.2.le⟩) hχ1, hγ1]
      · rintro _ ⟨t, ht, rfl⟩
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Set.mem_union] at ht
        rcases ht with ht_kd | ht_j | ht_S
        · exact hpert_Zcur v hv_Z t (Or.inl ht_kd)
        · -- Show `pertCurve4D e γ χ r₁ r₂ v t ∉ Z`!
          intro hz
          have ht_Ioo : t ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [ht_j.1], by dsimp only [r₂]; linarith [ht_j.2]⟩
          have hmem_KM : pertCurve4D e γ χ r₁ r₂ v t ∈ K_M := by
            refine ⟨eγ t + v, ⟨⟨t, v⟩, ⟨ht_j, by rw [Metric.mem_closedBall, dist_zero_right]; exact hv_lt.le⟩, rfl⟩, ?_⟩
            dsimp only [pertCurve4D, eγ]; simp only [ht_Ioo, ↓reduceIte, hχ_one t ht_j, one_smul, Function.comp_apply]
          have he_mem : e (pertCurve4D e γ χ r₁ r₂ v t) ∈ ⋃ l : Fin m, f l '' u l :=
            hZ_cov ⟨pertCurve4D e γ χ r₁ r₂ v t, ⟨hz, hmem_KM⟩, rfl⟩
          obtain ⟨l, x, hx_u, hfx_eq⟩ := Set.mem_iUnion.mp he_mem
          have he_val : e (pertCurve4D e γ χ r₁ r₂ v t) = eγ t + v := by
            dsimp only [pertCurve4D, eγ]; simp only [ht_Ioo, ↓reduceIte, hχ_one t ht_j, one_smul, Function.comp_apply]
            exact e.right_inv (hTk_tgt ⟨⟨t, v⟩, ⟨ht_j, by rw [Metric.mem_closedBall, dist_zero_right]; exact hv_lt.le⟩, rfl⟩)
          have hv_eq : v = f l x - eγ t := by rw [hfx_eq, he_val]; abel
          let w : Euc 3 := WithLp.toLp 2 ![x 0, x 1, t]
          have hπ2_w : π2 w = x := by
            ext i; fin_cases i <;> simp [π2, projEucOfLe, w]
          have hw_mem : w ∈ S_bad l := ⟨by simpa [w] using ht_j, by rwa [hπ2_w]⟩
          exact hv_not (Set.mem_iUnion.mpr ⟨l, w, hw_mem, by simp [G, hπ2_w, w, hv_eq]⟩)
        · exact hpert_Zcur v hv_Z t (Or.inr ht_S)
  obtain ⟨γ, hγ_sm, hγ0, hγ1, hγU, _, hγ_imm, hγ_inj, hγ_Z⟩ := hInd Finset.univ
  refine ⟨γ, hγ_sm, hγ0, hγ1, hγU, hγ_imm, hγ_inj, ?_⟩
  rintro _ ⟨t, ht | ht, rfl⟩
  · exact hγ_Z ⟨t, Or.inl ht, rfl⟩
  · obtain ⟨k, hk⟩ := mem_uniform_grid_interval hc12 (by omega : 0 < N) ht
    exact hγ_Z ⟨t, Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, by rwa [hIG_eq k]⟩), rfl⟩

/-- **Step 2D — Generic Smooth Embedded Arc in Any Open `U ⊆ M⁴` Avoiding Any Closed `IsSmooth2DTrace Z`**:
Upgrades any continuous path `α : Path p q` inside open `U` (`p ≠ q`, `p ∉ Z`, `q ∉ Z`) to a smooth
embedded arc `γ` on `Icc (-1/32) (33/32)` (`C^∞` on `Ioo (-1/4) (5/4)`) inside `U \ Z` with
`γ 0 = p` and `γ 1 = q`! -/
theorem exists_smooth_embedded_arc_avoiding_2d_trace_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U Z : Set M} (hU : IsOpen U) (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace Z)
    {p q : M} (hpq : p ≠ q) (hpZ : p ∉ Z) (hqZ : q ∉ Z)
    (α : Path p q) (hα_U : ∀ t : unitInterval, α t ∈ U) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(1 / 32 : ℝ)) (33 / 32 : ℝ), γ t ∈ U \ Z) ∧
      Set.InjOn γ (Set.Icc (-(1 / 32 : ℝ)) (33 / 32 : ℝ)) ∧
      (∀ t ∈ Set.Icc (-(1 / 32 : ℝ)) (33 / 32 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) := by
  obtain ⟨γ₁, hγ₁_sm, hγ₁_0, hγ₁_1, hγ₁_U⟩ := exists_smooth_curve_of_path_4d hU α hα_U
  obtain ⟨γ₂, hγ₂_sm, hγ₂_0, hγ₂_1, hγ₂_U, hγ₂_imm⟩ :=
    exists_smooth_immersion_of_curve_4d hU hγ₁_sm hγ₁_0 hγ₁_1 hγ₁_U
  obtain ⟨γ₃, hγ₃_sm, hγ₃_0, hγ₃_1, hγ₃_U, hγ₃_imm, hγ₃_inj⟩ :=
    exists_smooth_embedding_of_immersion_4d hU hpq hγ₂_sm hγ₂_0 hγ₂_1 hγ₂_U hγ₂_imm
  -- Small closed neighborhoods `Icc (-η) η` and `Icc (1 - η) (1 + η)` already map into `Zᶜ`!
  have hO_Zc : IsOpen (Set.Ioo (-(1 / 16 : ℝ)) (17 / 16 : ℝ) ∩ γ₃ ⁻¹' Zᶜ) :=
    (hγ₃_sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
      isOpen_Ioo hZ_closed.isOpen_compl
  obtain ⟨η0, hη0_pos, hη0_sub⟩ := Metric.isOpen_iff.mp hO_Zc 0
    ⟨⟨by norm_num, by norm_num⟩, by change γ₃ 0 ∈ Zᶜ; rwa [hγ₃_0]⟩
  obtain ⟨η1, hη1_pos, hη1_sub⟩ := Metric.isOpen_iff.mp hO_Zc 1
    ⟨⟨by norm_num, by norm_num⟩, by change γ₃ 1 ∈ Zᶜ; rwa [hγ₃_1]⟩
  let η : ℝ := min (1 / 64 : ℝ) (min (η0 / 2) (η1 / 2))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (half_pos hη0_pos) (half_pos hη1_pos))
  have hη_le64 : η ≤ 1 / 64 := min_le_left _ _
  let K0 : Set ℝ := Set.Icc (-η) η ∪ Set.Icc (1 - η) (1 + η)
  have hK0_cpt : IsCompact K0 := isCompact_Icc.union isCompact_Icc
  have hK0_sub : K0 ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ) := by
    rintro t (ht | ht) <;> constructor <;> linarith [ht.1, ht.2, hη_le64]
  have hγ₃_K0 : γ₃ '' K0 ⊆ Zᶜ := by
    rintro _ ⟨t, ht | ht, rfl⟩
    · refine (hη0_sub ?_).2
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hlt : η < η0 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hη0_pos)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · refine (hη1_sub ?_).2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hlt : η < η1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hη1_pos)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ₃_U' : ∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), γ₃ t ∈ U :=
    fun t ht => hγ₃_U t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ₃_imm' : ∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc4),
      ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M → γ₃ t ∈ ch.source → deriv (ch ∘ γ₃) t ≠ 0 :=
    fun t ht => hγ₃_imm t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Pass 1: avoid `Z` on `Icc (-1/32) (-η/2)`!
  obtain ⟨γ₄, hγ₄_sm, hγ₄_0, hγ₄_1, hγ₄_U, hγ₄_imm, hγ₄_inj, hγ₄_Z⟩ :=
    avoid_2d_trace_on_subinterval_4d hU hZ_closed hZ_trace hγ₃_sm hγ₃_0 hγ₃_1 hγ₃_U' hγ₃_imm' hγ₃_inj
      hK0_cpt hK0_sub hγ₃_K0
      (c₁ := -(1 / 32 : ℝ)) (c₂ := -(η / 2))
      (by norm_num) (by linarith) (by linarith)
      (fun h => by linarith [h.2]) (fun h => by linarith [h.2])
  -- Pass 2: avoid `Z` on `Icc (η/2) (1 - η/2)`!
  obtain ⟨γ₅, hγ₅_sm, hγ₅_0, hγ₅_1, hγ₅_U, hγ₅_imm, hγ₅_inj, hγ₅_Z⟩ :=
    avoid_2d_trace_on_subinterval_4d hU hZ_closed hZ_trace hγ₄_sm hγ₄_0 hγ₄_1 hγ₄_U hγ₄_imm hγ₄_inj
      (hK0_cpt.union isCompact_Icc)
      (Set.union_subset hK0_sub fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hγ₄_Z
      (c₁ := η / 2) (c₂ := 1 - η / 2)
      (by linarith) (by linarith) (by linarith)
      (fun h => by linarith [h.1]) (fun h => by linarith [h.2])
  -- Pass 3: avoid `Z` on `Icc (1 + η/2) (33/32)`!
  obtain ⟨γ₆, hγ₆_sm, hγ₆_0, hγ₆_1, hγ₆_U, hγ₆_imm, hγ₆_inj, hγ₆_Z⟩ :=
    avoid_2d_trace_on_subinterval_4d hU hZ_closed hZ_trace hγ₅_sm hγ₅_0 hγ₅_1 hγ₅_U hγ₅_imm hγ₅_inj
      ((hK0_cpt.union isCompact_Icc).union isCompact_Icc)
      (Set.union_subset (Set.union_subset hK0_sub fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hγ₅_Z
      (c₁ := 1 + η / 2) (c₂ := (33 / 32 : ℝ))
      (by linarith) (by linarith) (by norm_num)
      (fun h => by linarith [h.1]) (fun h => by linarith [h.1])
  have hIcc_sub : Set.Icc (-(1 / 32 : ℝ)) (33 / 32 : ℝ) ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨γ₆, hγ₆_sm, hγ₆_0, hγ₆_1, fun t ht => ⟨hγ₆_U t (hIcc_sub ht), ?_⟩,
    hγ₆_inj.mono hIcc_sub, fun t ht => hγ₆_imm t (hIcc_sub ht)⟩
  have ht_mem : t ∈ ((K0 ∪ Set.Icc (-(1 / 32 : ℝ)) (-(η / 2))) ∪
      Set.Icc (η / 2) (1 - η / 2)) ∪ Set.Icc (1 + η / 2) (33 / 32 : ℝ) := by
    by_cases h1 : t ≤ -(η / 2)
    · exact Or.inl (Or.inl (Or.inr ⟨ht.1, h1⟩))
    · by_cases h2 : t ≤ η / 2
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith⟩)))
      · by_cases h3 : t ≤ 1 - η / 2
        · exact Or.inl (Or.inr ⟨by linarith, h3⟩)
        · by_cases h4 : t ≤ 1 + η / 2
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith⟩)))
          · exact Or.inr ⟨by linarith, ht.2⟩
  exact hγ₆_Z ⟨t, ht_mem, rfl⟩

/-- **Step 2E — Global Smooth 4D Guiding-Arc Chart Avoiding Any Closed `IsSmooth2DTrace Z`**:
Given ANY open `U ⊆ M⁴`, closed `Z` with `IsSmooth2DTrace Z`, forbidden set `K` disjoint from `U \ Z`,
two distinct points `p ≠ q` in `U \ Z`, and ANY continuous path `α : Path p q` inside `U`, constructs
a single maximal-atlas **`SmoothChart4D M K`** whose closed ball image lies inside `U \ Z` and whose
inverse chart sends `[0, 1] × {0, 0, 0}` smoothly onto an embedded arc from `p` to `q`! -/
theorem exists_smoothChart4D_joining_points_avoiding_2d_trace_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K U Z : Set M} (hU : IsOpen U) (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace Z)
    (hUK : Disjoint (U \ Z) K)
    {p q : M} (hpq : p ≠ q) (hpZ : p ∉ Z) (hqZ : q ∉ Z)
    (α : Path p q) (hα_U : ∀ t : unitInterval, α t ∈ U) :
    ∃ (C : SmoothChart4D M K) (γ : ℝ → M),
      C.imgBall ⊆ U \ Z ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        WithLp.toLp 2 ![t, (0 : ℝ), 0, 0] ∈ Metric.closedBall C.center C.radius ∧
        C.e.symm (WithLp.toLp 2 ![t, (0 : ℝ), 0, 0]) = γ t) := by
  obtain ⟨γ, hγ_sm, hγ0, hγ1, hγ_UZ, hγ_inj, hγ_imm⟩ :=
    exists_smooth_embedded_arc_avoiding_2d_trace_4d hU hZ_closed hZ_trace hpq hpZ hqZ α hα_U
  obtain ⟨C, hC_UZ, hC_arc⟩ := exists_smoothChart4D_along_embedded_arc
    (U := U \ Z) (hU.sdiff hZ_closed) hUK
    (a := -(1 / 32 : ℝ)) (b := (33 / 32 : ℝ)) (by norm_num)
    (hγ_sm.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
    hγ_UZ hγ_inj (fun t ht => hγ_imm t ⟨ht.1.le, ht.2.le⟩)
    (a₀ := 0) (b₀ := 1) (by norm_num) zero_lt_one (by norm_num)
  exact ⟨C, γ, hC_UZ, hγ0, hγ1, hC_arc⟩

end SmoothEmbeddedArcAvoiding2DTrace4D

end Poincare4DModern.DiffTop

