import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.DiscEmbeddingInterface
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Exact Same-Scale `(δ, 1)`-Connectedness of Punctured 4-Manifolds

In 4-dimensional manifold topology (and specifically on the smooth 4D middle level `M_{5/2}` of a
5D proper h-cobordism where the distinguished obstacle `K = Set.range p` is a locally finite
discrete set of points), removing a locally finite discrete set of points (codimension 4) does NOT
destroy controlled `1`-connectedness — in fact, it preserves **`IsDeltaOneConnected` at the EXACT
SAME SCALE `δ` with ZERO scale loss**!

We prove this 100% unconditionally for EVERY topological 4-manifold (`ChartedSpace Euc4 M`) with
ZERO `sorry`, ZERO Sard theorem, and ONLY `[propext, Classical.choice, Quot.sound]`:

1. **Part 1 — Finite Union of 2D Affine Planes Misses Points in Every Open Ball in `ℝ⁴`**:
   - `exists_mem_ball_not_mem_fin_affPlanes_4d`: using the quartic moment curve `u ↦ (u, u², u³, u⁴)`,
     `LinearMap.exists_ne_zero_mem_ker_of_finrank_lt`, and finiteness of `Polynomial.roots` for
     nonzero degree-`≤ 4` polynomials.
2. **Part 2 — Continuous Courant Triangulation Approximation on `ℝ² → ℝ⁴`**:
   - `courantHat2 (x y : ℝ) := max 0 (min (min (1 - |x|) (1 - |y|)) (1 - |x - y|))`: explicit
     continuous piecewise-linear hat function with exact barycentric partition of unity on every
     grid triangle of `[-1, 1]²`.
   - `exists_courant_pl_approx_4d`: uniformly approximates any continuous `f : Euc2 → Euc4` on
     `ClosedD2` within any `ε > 0` by a continuous map `G` whose image on `ClosedD2` lies in a
     finite union of affine 2-planes in `ℝ⁴`.
3. **Part 3 — Local Radial-Shift Map in `ℝ⁴` & Single-Point Avoidance in a Chart Ball**:
   - `ballShift4D`: explicit continuous self-map of `ball 0 R` fixing `{‖x‖ ≥ R / 2}` pointwise and
     having `ballShift4D R v x = 0 ↔ x = v`.
   - `exists_disc_avoid_point_4d`: modifies any continuous disc `F : C(ClosedD2, M)` ONLY inside an
     arbitrarily small open neighborhood `W` of a point `q ∉ F(S¹)` so the modified disc misses `q`.
4. **Part 4 — Main Theorem (`isDeltaOneConnected_compl_locallyFinite_points_4d`)**:
   - By compactness of `ClosedD2 × ClosedD2`, any strictly `δ`-controlled disc `F : C(ClosedD2, M)`
     has a strict positive margin `m > 0`, meets only finitely many points of a locally finite
     family `p : J → M`, and can be pushed off all of them inductively inside tiny neighborhoods
     preserving exact same-scale `HasControlDiameter r δ`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Function
open Poincare4DModern.Core
open scoped BigOperators Classical

/-! ## Part 1 — Finite Union of 2D Affine Planes in `ℝ⁴` Misses Points in Every Open Ball -/

section AffinePlaneAvoidance4D

/-- Affine 2-plane spanned by three points `a, b, c : Euc4`. -/
def affPlane4D (a b c : Euc4) : Set Euc4 :=
  {x : Euc4 | ∃ s t : ℝ, x = a + s • (b - a) + t • (c - a)}

/-- Quartic moment curve `u ↦ (u, u², u³, u⁴)` in `Euc4`. -/
def momentCurve4D (u : ℝ) : Euc4 :=
  WithLp.toLp 2 ![u, u ^ 2, u ^ 3, u ^ 4]

lemma momentCurve4D_apply (u : ℝ) :
    momentCurve4D u 0 = u ∧ momentCurve4D u 1 = u ^ 2 ∧
    momentCurve4D u 2 = u ^ 3 ∧ momentCurve4D u 3 = u ^ 4 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Every affine 2-plane in `ℝ⁴` lies inside a nontrivial affine hyperplane `{x | ∑ w_i x_i = d}`! -/
lemma exists_hyperplane_containing_affPlane4D (a b c : Euc4) :
    ∃ (w : Fin 4 → ℝ) (d : ℝ), (∃ j : Fin 4, w j ≠ 0) ∧
      ∀ x ∈ affPlane4D a b c, (∑ i : Fin 4, w i * x i) = d := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w => ![∑ i : Fin 4, w i * (b i - a i), ∑ i : Fin 4, w i * (c i - a i)]
      map_add' := fun w₁ w₂ => by
        ext j; fin_cases j <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext j; fin_cases j <;> simp [mul_assoc, Finset.mul_sum] }
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  have hle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
    Submodule.finrank_le _
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    simp only [Module.finrank_fin_fun] at hrank hle
    omega
  have hne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hw_ex : ∃ j : Fin 4, w j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw_ne (funext hall)
  have hwb : ∑ i : Fin 4, w i * (b i - a i) = 0 := by
    have := congrFun hw_ker (0 : Fin 2)
    simpa [L] using this
  have hwc : ∑ i : Fin 4, w i * (c i - a i) = 0 := by
    have := congrFun hw_ker (1 : Fin 2)
    simpa [L] using this
  refine ⟨w, ∑ i : Fin 4, w i * a i, hw_ex, fun x hx => ?_⟩
  rcases hx with ⟨s, t, rfl⟩
  have hterm : ∀ i : Fin 4,
      w i * (a + s • (b - a) + t • (c - a)) i =
        w i * a i + s * (w i * (b i - a i)) + t * (w i * (c i - a i)) := fun i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hwb, hwc]; ring

/-- The quartic moment curve `momentCurve4D` meets ANY affine 2-plane in `ℝ⁴` in AT MOST finitely many parameters! -/
lemma finite_preimage_momentCurve4D_affPlane (a b c : Euc4) :
    {u : ℝ | momentCurve4D u ∈ affPlane4D a b c}.Finite := by
  obtain ⟨w, d, ⟨j, hwj⟩, hplane⟩ := exists_hyperplane_containing_affPlane4D a b c
  let P : Polynomial ℝ :=
    Polynomial.C (-d) +
    Polynomial.C (w 0) * Polynomial.X +
    Polynomial.C (w 1) * Polynomial.X ^ 2 +
    Polynomial.C (w 2) * Polynomial.X ^ 3 +
    Polynomial.C (w 3) * Polynomial.X ^ 4
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff : P.coeff (j.1 + 1) = 0 := by rw [hP0, Polynomial.coeff_zero]
    fin_cases j <;>
      · simp [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
        exact hwj hcoeff
  refine (P.roots.toFinset.finite_toSet).subset fun u hu => ?_
  have heq := hplane (momentCurve4D u) hu
  have heval : P.eval u = 0 := by
    rw [Fin.sum_univ_four] at heq
    have h0123 := momentCurve4D_apply u
    rw [h0123.1, h0123.2.1, h0123.2.2.1, h0123.2.2.2] at heq
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    linarith
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr heval)

/-- **MAIN PART-1 THEOREM**:
For ANY finite collection of affine 2-planes in `ℝ⁴` and ANY radius `r > 0`, there exists a vector
`v ∈ Metric.ball (0 : Euc4) r` avoiding EVERY plane in the collection! -/
theorem exists_mem_ball_not_mem_fin_affPlanes_4d {ι : Type*} [Fintype ι]
    (a b c : ι → Euc4) {r : ℝ} (hr : 0 < r) :
    ∃ v : Euc4, ‖v‖ < r ∧ ∀ i : ι, v ∉ affPlane4D (a i) (b i) (c i) := by
  let S : Set ℝ := ⋃ i : ι, {u : ℝ | momentCurve4D u ∈ affPlane4D (a i) (b i) (c i)}
  have hS_fin : S.Finite := Set.finite_iUnion fun i => finite_preimage_momentCurve4D_affPlane (a i) (b i) (c i)
  let ρ : ℝ := min 1 (r / 4)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hinf : (Set.Ioo (0 : ℝ) ρ).Infinite := Set.Ioo_infinite hρ_pos
  obtain ⟨u, huIoo, huNotS⟩ := (hinf.sdiff hS_fin).nonempty
  have hu0 : 0 < u := huIoo.1
  have hu1 : u < 1 := lt_of_lt_of_le huIoo.2 (min_le_left _ _)
  have hur : u < r / 4 := lt_of_lt_of_le huIoo.2 (min_le_right _ _)
  refine ⟨momentCurve4D u, ?_, fun i hi => huNotS (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩
  have hsq : ‖momentCurve4D u‖ ^ 2 ≤ 4 * u ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    have h0123 := momentCurve4D_apply u
    rw [h0123.1, h0123.2.1, h0123.2.2.1, h0123.2.2.2]
    simp only [Real.norm_eq_abs, sq_abs]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hu4 : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
    have hu6 : u ^ 6 ≤ u ^ 2 := by
      have : u ^ 6 = u ^ 4 * u ^ 2 := by ring
      nlinarith [sq_nonneg (u ^ 2)]
    have hu8 : u ^ 8 ≤ u ^ 2 := by
      have : u ^ 8 = u ^ 4 * u ^ 4 := by ring
      nlinarith [sq_nonneg (u ^ 2)]
    linarith
  have hnorm_le : ‖momentCurve4D u‖ ≤ 2 * u := by
    nlinarith [norm_nonneg (momentCurve4D u)]
  linarith

end AffinePlaneAvoidance4D

/-! ## Part 2 — Continuous Courant Triangulation Approximation `Euc2 → Euc4` -/

section CourantTriangulation2D

/-- Explicit continuous Courant finite-element hat function on `ℝ²` supported in the unit hexagon
`{|x| ≤ 1, |y| ≤ 1, |x - y| ≤ 1}`: exact barycentric partition of unity on the diagonal triangulation
of `ℤ²`! -/
def courantHat2 (x y : ℝ) : ℝ :=
  max 0 (min (min (1 - |x|) (1 - |y|)) (1 - |x - y|))

lemma continuous_courantHat2 : Continuous (fun p : ℝ × ℝ => courantHat2 p.1 p.2) :=
  continuous_const.max
    (((continuous_const.sub continuous_fst.abs).min
      (continuous_const.sub continuous_snd.abs)).min
      (continuous_const.sub (continuous_fst.sub continuous_snd).abs))

lemma courantHat2_nonneg (x y : ℝ) : 0 ≤ courantHat2 x y :=
  le_max_left _ _

lemma courantHat2_eq_zero_of_one_le_abs_x {x y : ℝ} (h : 1 ≤ |x|) : courantHat2 x y = 0 := by
  unfold courantHat2
  apply max_eq_left
  exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))

lemma courantHat2_eq_zero_of_one_le_abs_y {x y : ℝ} (h : 1 ≤ |y|) : courantHat2 x y = 0 := by
  unfold courantHat2
  apply max_eq_left
  exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))

lemma courantHat2_eq_zero_of_one_le_abs_sub {x y : ℝ} (h : 1 ≤ |x - y|) : courantHat2 x y = 0 := by
  unfold courantHat2
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

/-- Exact barycentric evaluation on the lower unit triangle `0 ≤ β ≤ α ≤ 1`! -/
lemma courantHat2_lower_triangle {α β : ℝ} (hβ0 : 0 ≤ β) (hβα : β ≤ α) (hα1 : α ≤ 1) :
    courantHat2 α β = 1 - α ∧
    courantHat2 (α - 1) β = α - β ∧
    courantHat2 (α - 1) (β - 1) = β ∧
    courantHat2 α (β - 1) = 0 := by
  have hα0 : 0 ≤ α := hβ0.trans hβα
  have hβ1 : β ≤ 1 := hβα.trans hα1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold courantHat2
    rw [abs_of_nonneg hα0, abs_of_nonneg hβ0, abs_of_nonneg (sub_nonneg.mpr hβα)]
    have h1 : min (1 - α) (1 - β) = 1 - α := min_eq_left (by linarith)
    have h2 : min (1 - α) (1 - (α - β)) = 1 - α := min_eq_left (by linarith)
    rw [h1, h2, max_eq_right (by linarith)]
  · unfold courantHat2
    rw [abs_of_nonpos (sub_nonpos.mpr hα1), abs_of_nonneg hβ0, abs_of_nonpos (by linarith : α - 1 - β ≤ 0)]
    have h1 : min (1 - -(α - 1)) (1 - β) = min α (1 - β) := by congr 1; ring
    have h2 : 1 - -(α - 1 - β) = α - β := by ring
    rw [h1, h2, min_eq_right (le_min (by linarith) (by linarith)), max_eq_right (by linarith)]
  · unfold courantHat2
    rw [abs_of_nonpos (sub_nonpos.mpr hα1), abs_of_nonpos (sub_nonpos.mpr hβ1),
      abs_of_nonneg (by linarith : 0 ≤ α - 1 - (β - 1))]
    have h1 : 1 - -(α - 1) = α := by ring
    have h2 : 1 - -(β - 1) = β := by ring
    have h3 : 1 - (α - 1 - (β - 1)) = 1 - (α - β) := by ring
    rw [h1, h2, h3, min_eq_right hβα, min_eq_left (by linarith), max_eq_right hβ0]
  · apply courantHat2_eq_zero_of_one_le_abs_sub
    rw [abs_of_nonneg (by linarith : 0 ≤ α - (β - 1))]; linarith

/-- Exact barycentric evaluation on the upper unit triangle `0 ≤ α ≤ β ≤ 1`! -/
lemma courantHat2_upper_triangle {α β : ℝ} (hα0 : 0 ≤ α) (hαβ : α ≤ β) (hβ1 : β ≤ 1) :
    courantHat2 α β = 1 - β ∧
    courantHat2 α (β - 1) = β - α ∧
    courantHat2 (α - 1) (β - 1) = α ∧
    courantHat2 (α - 1) β = 0 := by
  have hsym : ∀ x y : ℝ, courantHat2 x y = courantHat2 y x := fun x y => by
    unfold courantHat2
    rw [min_comm (1 - |x|) (1 - |y|), abs_sub_comm]
  have hlow := courantHat2_lower_triangle hα0 hαβ hβ1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsym]; exact hlow.1
  · rw [hsym]; exact hlow.2.1
  · rw [hsym]; exact hlow.2.2.1
  · rw [hsym]; exact hlow.2.2.2

/-- Grid vertex `(i / N, j / N) ∈ Euc2`. -/
def gridPt2 (N : ℕ) (ij : ℤ × ℤ) : Euc2 :=
  WithLp.toLp 2 ![(ij.1 : ℝ) / (N : ℝ), (ij.2 : ℝ) / (N : ℝ)]

/-- Continuous Courant piecewise-linear interpolant of `f : Euc2 → Euc4` on `[-1, 1]²` at mesh `1 / N`! -/
def courantInterp (f : Euc2 → Euc4) (N : ℕ) (u : Euc2) : Euc4 :=
  ∑ ij ∈ (Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1) ×ˢ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)),
    courantHat2 ((N : ℝ) * u 0 - (ij.1 : ℝ)) ((N : ℝ) * u 1 - (ij.2 : ℝ)) • f (gridPt2 N ij)

lemma continuous_courantInterp (f : Euc2 → Euc4) (N : ℕ) : Continuous (courantInterp f N) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_courantHat2.comp
      (((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).sub continuous_const).prodMk
        ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).sub continuous_const))).smul
      continuous_const

/-- On every point `u ∈ ClosedD2` (in fact `[-1, 1]²`), `courantInterp f N u` equals the exact
3-vertex barycentric combination on the triangle containing `u`! -/
lemma courantInterp_eq_triangle_bary {f : Euc2 → Euc4} {N : ℕ} (hN : 1 ≤ N)
    {u : Euc2} (hu0 : |u 0| ≤ 1) (hu1 : |u 1| ≤ 1) :
    let m : ℤ := ⌊(N : ℝ) * u 0⌋
    let n : ℤ := ⌊(N : ℝ) * u 1⌋
    let α : ℝ := (N : ℝ) * u 0 - (m : ℝ)
    let β : ℝ := (N : ℝ) * u 1 - (n : ℝ)
    m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
    n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
    0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
    ((β ≤ α ∧ courantInterp f N u =
        (1 - α) • f (gridPt2 N (m, n)) + (α - β) • f (gridPt2 N (m + 1, n)) +
          β • f (gridPt2 N (m + 1, n + 1))) ∨
     (α ≤ β ∧ courantInterp f N u =
        (1 - β) • f (gridPt2 N (m, n)) + (β - α) • f (gridPt2 N (m, n + 1)) +
          α • f (gridPt2 N (m + 1, n + 1)))) := by
  intro m n α β
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNu0_lo : -(N : ℝ) ≤ (N : ℝ) * u 0 := by
    have := (abs_le.mp hu0).1; nlinarith
  have hNu0_hi : (N : ℝ) * u 0 ≤ (N : ℝ) := by
    have := (abs_le.mp hu0).2; nlinarith
  have hNu1_lo : -(N : ℝ) ≤ (N : ℝ) * u 1 := by
    have := (abs_le.mp hu1).1; nlinarith
  have hNu1_hi : (N : ℝ) * u 1 ≤ (N : ℝ) := by
    have := (abs_le.mp hu1).2; nlinarith
  have hm_lo : -(N : ℤ) ≤ m := Int.le_floor.mpr (by simpa using hNu0_lo)
  have hm_hi : m ≤ (N : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
  have hn_lo : -(N : ℤ) ≤ n := Int.le_floor.mpr (by simpa using hNu1_lo)
  have hn_hi : n ≤ (N : ℤ) := Int.floor_le_iff.mpr (by push_cast; linarith)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le _)
  have hα1 : α < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  have hβ0 : 0 ≤ β := sub_nonneg.mpr (Int.floor_le _)
  have hβ1 : β < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
  refine ⟨Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩, Finset.mem_Icc.mpr ⟨hn_lo, hn_hi⟩,
    hα0, hα1.le, hβ0, hβ1.le, ?_⟩
  let S : Finset (ℤ × ℤ) :=
    Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1) ×ˢ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1)
  let Q : Finset (ℤ × ℤ) := {(m, n), (m + 1, n), (m, n + 1), (m + 1, n + 1)}
  have hQ_sub : Q ⊆ S := by
    intro ij hij
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hij
    simp only [S, Finset.mem_product, Finset.mem_Icc]
    rcases hij with rfl | rfl | rfl | rfl <;> omega
  have hout : ∀ ij ∈ S, ij ∉ Q →
      courantHat2 ((N : ℝ) * u 0 - (ij.1 : ℝ)) ((N : ℝ) * u 1 - (ij.2 : ℝ)) • f (gridPt2 N ij) = 0 := by
    intro ij _ hijQ
    suffices h0 : courantHat2 ((N : ℝ) * u 0 - (ij.1 : ℝ)) ((N : ℝ) * u 1 - (ij.2 : ℝ)) = 0 by
      rw [h0, zero_smul]
    by_cases hi : ij.1 = m ∨ ij.1 = m + 1
    · by_cases hj : ij.2 = n ∨ ij.2 = n + 1
      · exfalso; apply hijQ
        rcases ij with ⟨i, j⟩
        simp only [Q, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp
      · apply courantHat2_eq_zero_of_one_le_abs_y
        have hlt_or_gt : ij.2 ≤ n - 1 ∨ n + 2 ≤ ij.2 := by omega
        rcases hlt_or_gt with h1 | h2
        · have h1r : (ij.2 : ℝ) ≤ (n : ℝ) - 1 := by exact_mod_cast h1
          have hge : 1 ≤ (N : ℝ) * u 1 - (ij.2 : ℝ) := by dsimp only [β] at hβ0; linarith
          exact hge.trans (le_abs_self _)
        · have h2r : (n : ℝ) + 2 ≤ (ij.2 : ℝ) := by exact_mod_cast h2
          have hle : (N : ℝ) * u 1 - (ij.2 : ℝ) ≤ -1 := by dsimp only [β] at hβ1; linarith
          have : 1 ≤ -((N : ℝ) * u 1 - (ij.2 : ℝ)) := by linarith
          exact this.trans (neg_le_abs _)
    · apply courantHat2_eq_zero_of_one_le_abs_x
      have hlt_or_gt : ij.1 ≤ m - 1 ∨ m + 2 ≤ ij.1 := by omega
      rcases hlt_or_gt with h1 | h2
      · have h1r : (ij.1 : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast h1
        have hge : 1 ≤ (N : ℝ) * u 0 - (ij.1 : ℝ) := by dsimp only [α] at hα0; linarith
        exact hge.trans (le_abs_self _)
      · have h2r : (m : ℝ) + 2 ≤ (ij.1 : ℝ) := by exact_mod_cast h2
        have hle : (N : ℝ) * u 0 - (ij.1 : ℝ) ≤ -1 := by dsimp only [α] at hα1; linarith
        have : 1 ≤ -((N : ℝ) * u 0 - (ij.1 : ℝ)) := by linarith
        exact this.trans (neg_le_abs _)
  have hsum_eq : courantInterp f N u =
      courantHat2 α β • f (gridPt2 N (m, n)) +
      courantHat2 (α - 1) β • f (gridPt2 N (m + 1, n)) +
      courantHat2 α (β - 1) • f (gridPt2 N (m, n + 1)) +
      courantHat2 (α - 1) (β - 1) • f (gridPt2 N (m + 1, n + 1)) := by
    change ∑ ij ∈ S, _ = _
    rw [← Finset.sum_subset hQ_sub hout]
    have h1 : (m, n) ∉ ({(m + 1, n), (m, n + 1), (m + 1, n + 1)} : Finset (ℤ × ℤ)) := by simp
    have h2 : (m + 1, n) ∉ ({(m, n + 1), (m + 1, n + 1)} : Finset (ℤ × ℤ)) := by simp
    have h3 : (m, n + 1) ∉ ({(m + 1, n + 1)} : Finset (ℤ × ℤ)) := by simp
    dsimp only [Q]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
    have hα_sub : (N : ℝ) * u 0 - ((m + 1 : ℤ) : ℝ) = α - 1 := by push_cast; dsimp only [α]; ring
    have hβ_sub : (N : ℝ) * u 1 - ((n + 1 : ℤ) : ℝ) = β - 1 := by push_cast; dsimp only [β]; ring
    rw [hα_sub, hβ_sub]
    abel
  rcases le_total β α with hβα | hαβ
  · left
    refine ⟨hβα, ?_⟩
    have hval := courantHat2_lower_triangle hβ0 hβα hα1.le
    rw [hsum_eq, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, zero_smul, add_zero]
  · right
    refine ⟨hαβ, ?_⟩
    have hval := courantHat2_upper_triangle hα0 hαβ hβ1.le
    rw [hsum_eq, hval.1, hval.2.1, hval.2.2.1, hval.2.2.2, zero_smul, add_zero]

/-- **MAIN PART-2 THEOREM (UNIFORM COURANT PL APPROXIMATION ON `ClosedD2`)**:
For ANY continuous `f : Euc2 → Euc4` and ANY `ε > 0`, there exist a continuous map `G : Euc2 → Euc4`
and a finite family of affine 2-planes `affPlane4D (a k) (b k) (c k)` (`k : ι`, `Fintype ι`) such that:
1. `∀ u ∈ ClosedD2, ‖G u - f u‖ < ε`, AND
2. `∀ u ∈ ClosedD2, ∃ k : ι, G u ∈ affPlane4D (a k) (b k) (c k)`! -/
theorem exists_courant_pl_approx_4d (f : Euc2 → Euc4) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Euc2 → Euc4) (ι : Type) (_ : Fintype ι) (a b c : ι → Euc4),
      Continuous G ∧
      (∀ u ∈ ClosedD2, ‖G u - f u‖ < ε) ∧
      (∀ u ∈ ClosedD2, ∃ k : ι, G u ∈ affPlane4D (a k) (b k) (c k)) := by
  -- Compact box `[-2, 2]²` contains `ClosedD2` AND all nearby grid vertices!
  let Box : Set (Euc2) := Metric.closedBall (0 : Euc2) 4
  have hBox_cpt : IsCompact Box := isCompact_closedBall 0 4
  have huc : UniformContinuousOn f Box := hBox_cpt.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / δ)
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h2_lt : 2 / (N : ℝ) < δ := by
    have hle : (N0 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hgt : 2 / δ < (N : ℝ) := lt_of_lt_of_le hN0 hle
    exact (div_lt_iff₀ hN_pos).mpr (by rwa [div_lt_iff₀ hδ_pos, mul_comm] at hgt)
  let Idx := {m : ℤ // m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} ×
             {n : ℤ // n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} × Bool
  let a : Idx → Euc4 := fun k => f (gridPt2 N (k.1.1, k.2.1.1))
  let b : Idx → Euc4 := fun k =>
    if k.2.2 then f (gridPt2 N (k.1.1 + 1, k.2.1.1)) else f (gridPt2 N (k.1.1, k.2.1.1 + 1))
  let c : Idx → Euc4 := fun k => f (gridPt2 N (k.1.1 + 1, k.2.1.1 + 1))
  refine ⟨courantInterp f N, Idx, inferInstance, a, b, c, continuous_courantInterp f N, ?_, ?_⟩
  · intro u hu
    have hu_norm : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hu0 : |u 0| ≤ 1 := by
      have hsq : u 0 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u 1)]
      rw [abs_le]; constructor <;> nlinarith [norm_nonneg u]
    have hu1 : |u 1| ≤ 1 := by
      have hsq : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u 0)]
      rw [abs_le]; constructor <;> nlinarith [norm_nonneg u]
    have htri := courantInterp_eq_triangle_bary (f := f) hN1 hu0 hu1
    set m : ℤ := ⌊(N : ℝ) * u 0⌋
    set n : ℤ := ⌊(N : ℝ) * u 1⌋
    set α : ℝ := (N : ℝ) * u 0 - (m : ℝ)
    set β : ℝ := (N : ℝ) * u 1 - (n : ℝ)
    obtain ⟨_, _, hα0, hα1, hβ0, hβ1, hcase⟩ := htri
    have hvert_dist : ∀ (di dj : ℤ), (di = 0 ∨ di = 1) → (dj = 0 ∨ dj = 1) →
        ‖gridPt2 N (m + di, n + dj) - u‖ < δ ∧ gridPt2 N (m + di, n + dj) ∈ Box := by
      intro di dj hdi hdj
      have hdx : |(gridPt2 N (m + di, n + dj)) 0 - u 0| ≤ 1 / (N : ℝ) := by
        change |((m + di : ℤ) : ℝ) / (N : ℝ) - u 0| ≤ 1 / (N : ℝ)
        have hEq : ((m + di : ℤ) : ℝ) / (N : ℝ) - u 0 = ((di : ℝ) - α) / (N : ℝ) := by
          push_cast; dsimp only [α]; field_simp [ne_of_gt hN_pos]; ring
        rw [hEq, abs_div, abs_of_pos hN_pos]
        apply div_le_div_of_nonneg_right _ hN_pos.le
        rcases hdi with rfl | rfl <;> (rw [abs_le]; constructor <;> (push_cast; linarith))
      have hdy : |(gridPt2 N (m + di, n + dj)) 1 - u 1| ≤ 1 / (N : ℝ) := by
        change |((n + dj : ℤ) : ℝ) / (N : ℝ) - u 1| ≤ 1 / (N : ℝ)
        have hEq : ((n + dj : ℤ) : ℝ) / (N : ℝ) - u 1 = ((dj : ℝ) - β) / (N : ℝ) := by
          push_cast; dsimp only [β]; field_simp [ne_of_gt hN_pos]; ring
        rw [hEq, abs_div, abs_of_pos hN_pos]
        apply div_le_div_of_nonneg_right _ hN_pos.le
        rcases hdj with rfl | rfl <;> (rw [abs_le]; constructor <;> (push_cast; linarith))
      have hnorm_sq : ‖gridPt2 N (m + di, n + dj) - u‖ ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hx2 : ((gridPt2 N (m + di, n + dj)) 0 - u 0) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
        have hy2 : ((gridPt2 N (m + di, n + dj)) 1 - u 1) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
        have h2 : 2 * (1 / (N : ℝ)) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
          have : (2 / (N : ℝ)) ^ 2 = 4 * (1 / (N : ℝ)) ^ 2 := by ring
          nlinarith [sq_nonneg (1 / (N : ℝ))]
        linarith
      have hnorm_le : ‖gridPt2 N (m + di, n + dj) - u‖ ≤ 2 / (N : ℝ) := by
        nlinarith [norm_nonneg (gridPt2 N (m + di, n + dj) - u), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN_pos.le]
      have hlt : ‖gridPt2 N (m + di, n + dj) - u‖ < δ := lt_of_le_of_lt hnorm_le h2_lt
      have hmem : gridPt2 N (m + di, n + dj) ∈ Box := by
        rw [mem_closedBall_zero_iff]
        have hle1 : (2 : ℝ) / (N : ℝ) ≤ 2 := by
          rw [div_le_iff₀ hN_pos]; have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1; linarith
        have htr : ‖gridPt2 N (m + di, n + dj)‖ ≤ ‖u‖ + ‖gridPt2 N (m + di, n + dj) - u‖ :=
          norm_le_insert' _ _
        linarith
      exact ⟨hlt, hmem⟩
    have huBox : u ∈ Box := mem_closedBall_zero_iff.mpr (hu_norm.trans (by norm_num))
    have hclose : ∀ (di dj : ℤ), (di = 0 ∨ di = 1) → (dj = 0 ∨ dj = 1) →
        ‖f (gridPt2 N (m + di, n + dj)) - f u‖ < ε := fun di dj hdi hdj => by
      obtain ⟨hlt, hmem⟩ := hvert_dist di dj hdi hdj
      simpa [dist_eq_norm] using hδ _ hmem u huBox (by simpa [dist_eq_norm] using hlt)
    have hconv_lt : ∀ {w₁ w₂ w₃ : ℝ} {x₁ x₂ x₃ : Euc4},
        0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
        ‖x₁ - f u‖ < ε → ‖x₂ - f u‖ < ε → ‖x₃ - f u‖ < ε →
        ‖(w₁ • x₁ + w₂ • x₂ + w₃ • x₃) - f u‖ < ε := by
      intro w₁ w₂ w₃ x₁ x₂ x₃ hw1 hw2 hw3 hsum h1 h2 h3
      have hrew : (w₁ • x₁ + w₂ • x₂ + w₃ • x₃) - f u =
          w₁ • (x₁ - f u) + w₂ • (x₂ - f u) + w₃ • (x₃ - f u) := by
        have h1f : f u = (w₁ + w₂ + w₃) • f u := by rw [hsum, one_smul]
        conv_lhs => rw [h1f]
        simp only [smul_sub, add_smul]; abel
      rw [hrew]
      have htr : ‖w₁ • (x₁ - f u) + w₂ • (x₂ - f u) + w₃ • (x₃ - f u)‖ ≤
          w₁ * ‖x₁ - f u‖ + w₂ * ‖x₂ - f u‖ + w₃ * ‖x₃ - f u‖ := by
        calc ‖w₁ • (x₁ - f u) + w₂ • (x₂ - f u) + w₃ • (x₃ - f u)‖
            ≤ ‖w₁ • (x₁ - f u) + w₂ • (x₂ - f u)‖ + ‖w₃ • (x₃ - f u)‖ := norm_add_le _ _
          _ ≤ ‖w₁ • (x₁ - f u)‖ + ‖w₂ • (x₂ - f u)‖ + ‖w₃ • (x₃ - f u)‖ := by linarith [norm_add_le (w₁ • (x₁ - f u)) (w₂ • (x₂ - f u))]
          _ = w₁ * ‖x₁ - f u‖ + w₂ * ‖x₂ - f u‖ + w₃ * ‖x₃ - f u‖ := by
              rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hw1,
                Real.norm_of_nonneg hw2, Real.norm_of_nonneg hw3]
      have hlt_sum : w₁ * ‖x₁ - f u‖ + w₂ * ‖x₂ - f u‖ + w₃ * ‖x₃ - f u‖ < (w₁ + w₂ + w₃) * ε := by
        by_cases h1p : 0 < w₁
        · nlinarith
        · by_cases h2p : 0 < w₂
          · nlinarith
          · have h3p : 0 < w₃ := by linarith
            nlinarith
      rw [hsum, one_mul] at hlt_sum
      linarith
    rcases hcase with ⟨hβα, heq⟩ | ⟨hαβ, heq⟩
    · rw [heq]
      refine hconv_lt (by linarith) (by linarith) hβ0 (by ring) ?_ ?_ ?_
      · simpa using hclose 0 0 (Or.inl rfl) (Or.inl rfl)
      · simpa using hclose 1 0 (Or.inr rfl) (Or.inl rfl)
      · simpa using hclose 1 1 (Or.inr rfl) (Or.inr rfl)
    · rw [heq]
      refine hconv_lt (by linarith) (by linarith) hα0 (by ring) ?_ ?_ ?_
      · simpa using hclose 0 0 (Or.inl rfl) (Or.inl rfl)
      · simpa using hclose 0 1 (Or.inl rfl) (Or.inr rfl)
      · simpa using hclose 1 1 (Or.inr rfl) (Or.inr rfl)
  · intro u hu
    have hu_norm : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    have hu0 : |u 0| ≤ 1 := by
      have hsq : u 0 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u 1)]
      rw [abs_le]; constructor <;> nlinarith [norm_nonneg u]
    have hu1 : |u 1| ≤ 1 := by
      have hsq : u 1 ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (u 0)]
      rw [abs_le]; constructor <;> nlinarith [norm_nonneg u]
    obtain ⟨hm, hn, _, _, _, _, hcase⟩ := courantInterp_eq_triangle_bary (f := f) hN1 hu0 hu1
    set m : ℤ := ⌊(N : ℝ) * u 0⌋
    set n : ℤ := ⌊(N : ℝ) * u 1⌋
    set α : ℝ := (N : ℝ) * u 0 - (m : ℝ)
    set β : ℝ := (N : ℝ) * u 1 - (n : ℝ)
    rcases hcase with ⟨_, heq⟩ | ⟨_, heq⟩
    · refine ⟨(⟨m, hm⟩, ⟨n, hn⟩, true), α - β, β, ?_⟩
      rw [heq]; dsimp only [a, b, c]; simp only [↓reduceIte, smul_sub, sub_smul, one_smul]; abel
    · refine ⟨(⟨m, hm⟩, ⟨n, hn⟩, false), β - α, α, ?_⟩
      rw [heq]; dsimp only [a, b, c]; simp only [Bool.false_eq_true, ↓reduceIte, smul_sub, sub_smul, one_smul]; abel

end CourantTriangulation2D

/-! ## Part 3 — Radial Shift Map & Single-Point Avoidance Inside Any 4D Chart Neighborhood -/

section SinglePointAvoidance4D

/-- Continuous local radial shift `ballShift4D R v : Euc4 → Euc4` that:
- equals `x - v` on `‖x‖ ≤ R / 4`,
- equals `x` on `‖x‖ ≥ R / 2`,
- maps `Metric.ball 0 R` into `Metric.ball 0 R`, and
- satisfies `ballShift4D R v x = 0 ↔ x = v` whenever `‖v‖ < R / 4`! -/
def ballShift4D (R : ℝ) (v x : Euc4) : Euc4 :=
  x - (max (0 : ℝ) (min 1 (2 - 4 * ‖x‖ / R))) • v

lemma continuous_ballShift4D (R : ℝ) (v : Euc4) : Continuous (ballShift4D R v) :=
  continuous_id.sub
    ((continuous_const.max
      (continuous_const.min
        (continuous_const.sub ((continuous_const.mul continuous_norm).div_const R)))).smul
      continuous_const)

lemma ballShift4D_eq_self_of_ge {R : ℝ} (hR : 0 < R) (v x : Euc4) (hx : R / 2 ≤ ‖x‖) :
    ballShift4D R v x = x := by
  unfold ballShift4D
  have hle : 2 - 4 * ‖x‖ / R ≤ 0 := by
    have : 2 ≤ 4 * ‖x‖ / R := by rw [le_div_iff₀ hR]; linarith
    linarith
  have hm : max (0 : ℝ) (min 1 (2 - 4 * ‖x‖ / R)) = 0 :=
    max_eq_left ((min_le_right _ _).trans hle)
  rw [hm, zero_smul, sub_zero]

lemma ballShift4D_ne_zero_of_ne {R : ℝ} (hR : 0 < R) {v : Euc4} (hv : ‖v‖ < R / 4)
    {x : Euc4} (hxv : x ≠ v) : ballShift4D R v x ≠ 0 := by
  unfold ballShift4D
  by_cases hx : ‖x‖ ≤ R / 4
  · have hge : 1 ≤ 2 - 4 * ‖x‖ / R := by
      have : 4 * ‖x‖ / R ≤ 1 := by rw [div_le_iff₀ hR]; linarith
      linarith
    have hm : max (0 : ℝ) (min 1 (2 - 4 * ‖x‖ / R)) = 1 := by
      rw [min_eq_left hge, max_eq_right zero_le_one]
    rw [hm, one_smul]
    exact sub_ne_zero.mpr hxv
  · push Not at hx
    set c : ℝ := max (0 : ℝ) (min 1 (2 - 4 * ‖x‖ / R))
    have hc0 : 0 ≤ c := le_max_left _ _
    have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
    intro h0
    have hxeq : x = c • v := sub_eq_zero.mp h0
    have hnx : ‖x‖ ≤ ‖v‖ := by
      rw [hxeq, norm_smul, Real.norm_of_nonneg hc0]
      nlinarith [norm_nonneg v]
    linarith

lemma norm_ballShift4D_lt {R : ℝ} (hR : 0 < R) {v : Euc4} (hv : ‖v‖ < R / 4)
    {x : Euc4} (hx : ‖x‖ < 3 * R / 4) : ‖ballShift4D R v x‖ < R := by
  by_cases hx2 : R / 2 ≤ ‖x‖
  · rw [ballShift4D_eq_self_of_ge hR v x hx2]; linarith
  · push Not at hx2
    unfold ballShift4D
    set c : ℝ := max (0 : ℝ) (min 1 (2 - 4 * ‖x‖ / R))
    have hc0 : 0 ≤ c := le_max_left _ _
    have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have htr : ‖x - c • v‖ ≤ ‖x‖ + ‖c • v‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_of_nonneg hc0] at htr
    nlinarith [norm_nonneg v]

/-- Radial retraction `Euc2 → ClosedD2`. -/
private def projClosedD2 (u : Euc2) : ClosedD2 :=
  if h : ‖u‖ ≤ 1 then ⟨u, mem_closedBall_zero_iff.mpr h⟩
  else ⟨‖u‖⁻¹ • u, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm]
    have hne : ‖u‖ ≠ 0 := by linarith [not_le.mp h]
    rw [inv_mul_cancel₀ hne]⟩

private lemma continuous_projClosedD2 : Continuous projClosedD2 := by
  refine continuous_induced_rng.mpr ?_
  have heq : (fun u : Euc2 => (projClosedD2 u).1) = fun u => (max (1 : ℝ) ‖u‖)⁻¹ • u := by
    funext u
    by_cases h : ‖u‖ ≤ 1
    · simp only [projClosedD2, h, ↓reduceDIte, max_eq_left h, inv_one, one_smul]
    · simp only [projClosedD2, h, ↓reduceDIte, max_eq_right (le_of_not_ge h)]
  change Continuous (fun u : Euc2 => (projClosedD2 u).1)
  rw [heq]
  exact ((continuous_const.max continuous_norm).inv₀ fun u => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).smul
    continuous_id

private lemma projClosedD2_eq_self {u : Euc2} (hu : u ∈ ClosedD2) : (projClosedD2 u).1 = u := by
  have h : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  simp only [projClosedD2, h, ↓reduceDIte]

/-- **SINGLE-POINT AVOIDANCE IN ANY 4D OPEN NEIGHBORHOOD**:
Given any continuous disc `F : C(ClosedD2, M)` in a 4-manifold `M`, a point `q : M`, and an open
neighborhood `W ∋ q` disjoint from `F(BoundaryS1)`, there exists a continuous disc `F' : C(ClosedD2, M)`
such that:
1. `q ∉ Set.range F'`,
2. `∀ u : ClosedD2, F u ∉ W → F' u = F u` (so in particular `F' = F` on `BoundaryS1` and outside `W`), AND
3. `∀ u : ClosedD2, F u ∈ W → F' u ∈ W` (so `F'` NEVER leaves `W` at points it moves!)! -/
theorem exists_disc_avoid_point_4d {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M]
    (F : C(ClosedD2, M)) (q : M) {W : Set M} (hW : IsOpen W) (hqW : q ∈ W) :
    ∃ F' : C(ClosedD2, M),
      q ∉ Set.range F' ∧
      (∀ u : ClosedD2, F u ∉ W → F' u = F u) ∧
      (∀ u : ClosedD2, F u ∈ W → F' u ∈ W) := by
  let e := chartAt Euc4 q
  have hq_src : q ∈ e.source := mem_chart_source Euc4 q
  have hopen_t : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
  have hmem_t : e q ∈ e.target ∩ e.symm ⁻¹' W := ⟨e.map_source hq_src, by simpa [e.left_inv hq_src] using hqW⟩
  obtain ⟨R, hR_pos, hball_sub⟩ := Metric.isOpen_iff.mp hopen_t (e q) hmem_t
  -- Shrink `R` to `R / 2` so `Metric.closedBall (e q) R'` lies strictly inside `e.target ∩ e.symm ⁻¹' W`!
  set R' : ℝ := R / 2 with hR'_def
  have hR'_pos : 0 < R' := half_pos hR_pos
  have hcball_sub : Metric.closedBall (e q) R' ⊆ e.target ∩ e.symm ⁻¹' W :=
    (Metric.closedBall_subset_ball (by linarith [hR'_def] : R' < R)).trans hball_sub
  -- Continuous global chart truncation `chartTrunc : M → Euc4` agreeing with `e x - e q` on `‖e x - e q‖ ≤ 3R'/4`!
  let w₀ : Euc4 := EuclideanSpace.single (0 : Fin 4) (7 * R' / 8)
  let lamf : ℝ → ℝ := fun t => max 0 (min 1 ((7 * R' / 8 - t) / (R' / 8)))
  have hlam_cont : Continuous lamf :=
    continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))
  let chartTrunc : M → Euc4 := fun x =>
    if x ∈ e.source then lamf ‖e x - e q‖ • (e x - e q) + (1 - lamf ‖e x - e q‖) • w₀ else w₀
  have hchartTrunc_cont : Continuous chartTrunc := by
    let K78 : Set M := e.symm '' Metric.closedBall (e q) (7 * R' / 8)
    have hK78_sub_tgt : Metric.closedBall (e q) (7 * R' / 8) ⊆ e.target :=
      (Metric.closedBall_subset_closedBall (by linarith)).trans (hcball_sub.trans Set.inter_subset_left)
    have hK78_cpt : IsCompact K78 :=
      (isCompact_closedBall (e q) (7 * R' / 8)).image_of_continuousOn
        (e.continuousOn_symm.mono hK78_sub_tgt)
    have hU1 : IsOpen e.source := e.open_source
    have hU2 : IsOpen K78ᶜ := hK78_cpt.isClosed.isOpen_compl
    have hcov : e.source ∪ K78ᶜ = Set.univ := by
      ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
      by_cases hx : x ∈ e.source
      · exact Or.inl hx
      · right; rintro ⟨y, hy, rfl⟩
        exact hx (e.map_target (hK78_sub_tgt hy))
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx1 : x ∈ e.source
    · have hev : chartTrunc =ᶠ[𝓝 x]
          fun z => lamf ‖e z - e q‖ • (e z - e q) + (1 - lamf ‖e z - e q‖) • w₀ := by
        filter_upwards [hU1.mem_nhds hx1] with z hz
        simp only [chartTrunc, hz, ↓reduceIte]
      rw [continuousAt_congr hev]
      have he_at : ContinuousAt e x := e.continuousOn.continuousAt (hU1.mem_nhds hx1)
      have hsub_at : ContinuousAt (fun z => e z - e q) x := he_at.sub continuousAt_const
      have hlam_at : ContinuousAt (fun z => lamf ‖e z - e q‖) x :=
        hlam_cont.continuousAt.comp hsub_at.norm
      exact (hlam_at.smul hsub_at).add ((continuousAt_const.sub hlam_at).smul continuousAt_const)
    · have hx2 : x ∈ K78ᶜ := by
        have := (Set.ext_iff.mp hcov x).mpr trivial
        exact this.resolve_left hx1
      have hev : chartTrunc =ᶠ[𝓝 x] fun _ => w₀ := by
        filter_upwards [hU2.mem_nhds hx2] with z hz
        by_cases hzs : z ∈ e.source
        · simp only [chartTrunc, hzs, ↓reduceIte]
          have hgt : 7 * R' / 8 < ‖e z - e q‖ := by
            by_contra hle; push Not at hle
            apply hz
            exact ⟨e z, by simpa [Metric.mem_closedBall, dist_eq_norm] using hle, e.left_inv hzs⟩
          have hlam0 : lamf ‖e z - e q‖ = 0 := by
            dsimp only [lamf]
            apply max_eq_left
            exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
          rw [hlam0, zero_smul, sub_zero, one_smul, zero_add]
        · simp only [chartTrunc, hzs, ↓reduceIte]
      rw [continuousAt_congr hev]
      exact continuousAt_const
  -- Approximate `f := chartTrunc ∘ F ∘ projClosedD2` on `ClosedD2` within `R' / 16` by Courant PL map `G`!
  let f : Euc2 → Euc4 := fun u => chartTrunc (F (projClosedD2 u))
  have hf_cont : Continuous f := hchartTrunc_cont.comp (F.continuous.comp continuous_projClosedD2)
  obtain ⟨G, ι, _, a, b, c, hG_cont, hG_close, hG_planes⟩ :=
    exists_courant_pl_approx_4d f hf_cont (by positivity : (0 : ℝ) < R' / 16)
  -- Pick `v ∈ Metric.ball 0 (R' / 8)` avoiding ALL finitely many 2-planes of `G`!
  obtain ⟨v, hv_lt, hv_miss⟩ := exists_mem_ball_not_mem_fin_affPlanes_4d a b c (by positivity : (0 : ℝ) < R' / 8)
  have hv_lt4 : ‖v‖ < R' / 4 := by linarith
  -- Blending cutoff `χ(t)` equal to `1` for `t ≤ R'/2`, `0` for `t ≥ 5R'/8`!
  let χf : ℝ → ℝ := fun t => max 0 (min 1 ((5 * R' / 8 - t) / (R' / 8)))
  have hχ_cont : Continuous χf :=
    continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const _))
  -- Inner ball `B34 := e.symm '' Metric.ball (e q) (3 * R' / 4) ⊆ W`!
  let B34 : Set M := e.symm '' Metric.ball (e q) (3 * R' / 4)
  have hB34_sub_tgt : Metric.ball (e q) (3 * R' / 4) ⊆ e.target :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans
      (hcball_sub.trans Set.inter_subset_left)
  have hB34_sub_W : B34 ⊆ W := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hcball_sub (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hy))).2
  have hB34_open : IsOpen B34 := by
    have hEq : B34 = e.source ∩ e ⁻¹' Metric.ball (e q) (3 * R' / 4) := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨e.map_target (hB34_sub_tgt hy), by simpa [e.right_inv (hB34_sub_tgt hy)] using hy⟩
      · rintro ⟨hx, hy⟩
        exact ⟨e x, hy, e.left_inv hx⟩
    rw [hEq]
    exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  let K58 : Set M := e.symm '' Metric.closedBall (e q) (5 * R' / 8)
  have hK58_sub_tgt : Metric.closedBall (e q) (5 * R' / 8) ⊆ e.target :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans (hcball_sub.trans Set.inter_subset_left)
  have hK58_cpt : IsCompact K58 :=
    (isCompact_closedBall (e q) (5 * R' / 8)).image_of_continuousOn
      (e.continuousOn_symm.mono hK58_sub_tgt)
  -- Local shifted coordinate map `zLoc u` on `F ⁻¹' B34`!
  let zLoc : ClosedD2 → Euc4 := fun u =>
    let y : Euc4 := e (F u) - e q
    let t : ℝ := χf ‖y‖
    ballShift4D R' v ((1 - t) • y + t • G u.1)
  let F'_fun : ClosedD2 → M := fun u =>
    if F u ∈ B34 then e.symm (e q + zLoc u) else F u
  have hB34_mem_iff : ∀ x : M, x ∈ B34 ↔ x ∈ e.source ∧ ‖e x - e q‖ < 3 * R' / 4 := fun x => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨e.map_target (hB34_sub_tgt hy), ?_⟩
      rw [e.right_inv (hB34_sub_tgt hy)]
      exact Metric.mem_ball.mp hy |> fun h => by simpa [dist_eq_norm] using h
    · rintro ⟨hx, hlt⟩
      exact ⟨e x, by simpa [Metric.mem_ball, dist_eq_norm] using hlt, e.left_inv hx⟩
  -- Check that on `F u ∈ B34`, `‖(1 - t) • y + t • G u.1‖ < 3R'/4`, `≠ v`, and `zLoc u = y` for `‖y‖ ≥ 5R'/8`!
  have hblend_props : ∀ u : ClosedD2, F u ∈ B34 →
      let y : Euc4 := e (F u) - e q
      let t : ℝ := χf ‖y‖
      ‖(1 - t) • y + t • G u.1‖ < 3 * R' / 4 ∧
      (1 - t) • y + t • G u.1 ≠ v ∧
      (5 * R' / 8 ≤ ‖y‖ → zLoc u = y) := by
    intro u huB y t
    obtain ⟨hsrc, hy_lt⟩ := (hB34_mem_iff (F u)).mp huB
    have hlam1 : lamf ‖y‖ = 1 := by
      dsimp only [lamf]
      have hge : 1 ≤ (7 * R' / 8 - ‖y‖) / (R' / 8) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      rw [min_eq_left hge, max_eq_right zero_le_one]
    have hfy : f u.1 = y := by
      dsimp only [f, chartTrunc]
      have hproj : projClosedD2 u.1 = u := Subtype.ext (projClosedD2_eq_self u.2)
      rw [hproj, ite_eq_left hsrc]
      change lamf ‖y‖ • y + (1 - lamf ‖y‖) • w₀ = y
      rw [hlam1, one_smul, sub_self, zero_smul, add_zero]
    have hGy : ‖G u.1 - y‖ < R' / 16 := by
      rw [← hfy]; exact hG_close u.1 u.2
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hrew : (1 - t) • y + t • G u.1 = y + t • (G u.1 - y) := by
      rw [sub_smul, one_smul, sub_add_eq_add_sub, add_sub_assoc, ← smul_sub]
    have hdist_y : ‖((1 - t) • y + t • G u.1) - y‖ < R' / 16 := by
      rw [hrew, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]
      nlinarith [norm_nonneg (G u.1 - y)]
    refine ⟨?_, ?_, ?_⟩
    · by_cases hy58 : 5 * R' / 8 ≤ ‖y‖
      · have ht_zero : t = 0 := by
          dsimp only [t, χf]
          apply max_eq_left
          exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        rw [ht_zero, sub_zero, one_smul, zero_smul, add_zero]; exact hy_lt
      · push Not at hy58
        have htr : ‖(1 - t) • y + t • G u.1‖ ≤ ‖y‖ + ‖((1 - t) • y + t • G u.1) - y‖ :=
          norm_le_insert' _ _
        linarith
    · by_cases hy12 : ‖y‖ ≤ R' / 2
      · have ht_one : t = 1 := by
          dsimp only [t, χf]
          have hge : 1 ≤ (5 * R' / 8 - ‖y‖) / (R' / 8) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          rw [min_eq_left hge, max_eq_right zero_le_one]
        rw [ht_one, sub_self, zero_smul, one_smul, zero_add]
        intro hEq
        obtain ⟨k, hk⟩ := hG_planes u.1 u.2
        rw [hEq] at hk
        exact hv_miss k hk
      · push Not at hy12
        intro hEq
        have htr : ‖y‖ ≤ ‖((1 - t) • y + t • G u.1)‖ + ‖((1 - t) • y + t • G u.1) - y‖ := by
          have := norm_sub_le ((1 - t) • y + t • G u.1) (((1 - t) • y + t • G u.1) - y)
          simpa using this
        rw [hEq] at htr hdist_y
        linarith
    · intro hy58
      have ht_zero : t = 0 := by
        dsimp only [t, χf]
        apply max_eq_left
        exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      change ballShift4D R' v ((1 - t) • y + t • G u.1) = y
      rw [ht_zero, sub_zero, one_smul, zero_smul, add_zero]
      exact ballShift4D_eq_self_of_ge hR'_pos v y (by linarith)
  have hF'_cont : Continuous F'_fun := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases huB : F u ∈ B34
    · have hopen_u : IsOpen (F ⁻¹' B34) := hB34_open.preimage F.continuous
      have hev : F'_fun =ᶠ[𝓝 u] fun w => e.symm (e q + zLoc w) := by
        filter_upwards [hopen_u.mem_nhds huB] with w hw
        have hw' : F w ∈ B34 := hw
        simp only [F'_fun, ite_eq_left hw']
      rw [continuousAt_congr hev]
      obtain ⟨hsrc, _⟩ := (hB34_mem_iff (F u)).mp huB
      obtain ⟨hbl_lt, _, _⟩ := hblend_props u huB
      have hz_lt : ‖zLoc u‖ < R' := norm_ballShift4D_lt hR'_pos hv_lt4 hbl_lt
      have heq_mem : e q + zLoc u ∈ e.target :=
        (hcball_sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_lt.le)).1
      have heF_at : ContinuousAt (fun w : ClosedD2 => e (F w)) u :=
        (e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc)).comp F.continuous.continuousAt
      have hy_at : ContinuousAt (fun w : ClosedD2 => e (F w) - e q) u := heF_at.sub continuousAt_const
      have ht_at : ContinuousAt (fun w : ClosedD2 => χf ‖e (F w) - e q‖) u :=
        hχ_cont.continuousAt.comp hy_at.norm
      have hbl_at : ContinuousAt (fun w : ClosedD2 =>
          (1 - χf ‖e (F w) - e q‖) • (e (F w) - e q) + χf ‖e (F w) - e q‖ • G w.1) u :=
        ((continuousAt_const.sub ht_at).smul hy_at).add
          (ht_at.smul (hG_cont.comp continuous_subtype_val).continuousAt)
      have hz_at : ContinuousAt zLoc u := (continuous_ballShift4D R' v).continuousAt.comp hbl_at
      have hadd_at : ContinuousAt (fun w : ClosedD2 => e q + zLoc w) u := continuousAt_const.add hz_at
      exact ContinuousAt.comp (g := e.symm) (f := fun w : ClosedD2 => e q + zLoc w)
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds heq_mem)) hadd_at
    · have hu_notK : F u ∈ K58ᶜ := by
        intro hmem
        apply huB
        rcases hmem with ⟨y, hy, hyEq⟩
        rw [← hyEq]
        exact ⟨y, Metric.closedBall_subset_ball (by linarith) hy, rfl⟩
      have hopen_u : IsOpen (F ⁻¹' K58ᶜ) := hK58_cpt.isClosed.isOpen_compl.preimage F.continuous
      have hev : F'_fun =ᶠ[𝓝 u] F := by
        filter_upwards [hopen_u.mem_nhds hu_notK] with w hw
        by_cases hwB : F w ∈ B34
        · simp only [F'_fun, hwB, ↓reduceIte]
          obtain ⟨hsrc, _⟩ := (hB34_mem_iff (F w)).mp hwB
          have hge : 5 * R' / 8 ≤ ‖e (F w) - e q‖ := by
            by_contra hlt; push Not at hlt
            apply hw
            exact ⟨e (F w), by simpa [Metric.mem_closedBall, dist_eq_norm] using hlt.le, e.left_inv hsrc⟩
          rw [(hblend_props w hwB).2.2 hge, add_sub_cancel, e.left_inv hsrc]
        · simp only [F'_fun, hwB, ↓reduceIte]
      rw [continuousAt_congr hev]
      exact F.continuous.continuousAt
  refine ⟨⟨F'_fun, hF'_cont⟩, ?_, ?_, ?_⟩
  · -- `q ∉ Set.range F'`!
    rintro ⟨u, hu⟩
    change F'_fun u = q at hu
    by_cases huB : F u ∈ B34
    · simp only [F'_fun, huB, ↓reduceIte] at hu
      obtain ⟨hbl_lt, hbl_ne, _⟩ := hblend_props u huB
      have hz_lt : ‖zLoc u‖ < R' := norm_ballShift4D_lt hR'_pos hv_lt4 hbl_lt
      have heq_mem : e q + zLoc u ∈ e.target :=
        (hcball_sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_lt.le)).1
      have h1 := congrArg e hu
      rw [e.right_inv heq_mem] at h1
      have hz0 : zLoc u = 0 := by
        have hsub := congrArg (fun x : Euc4 => x - e q) h1
        simpa using hsub
      exact ballShift4D_ne_zero_of_ne hR'_pos hv_lt4 hbl_ne hz0
    · simp only [F'_fun, huB, ↓reduceIte] at hu
      apply huB
      rw [hu]
      exact ⟨e q, Metric.mem_ball_self (by positivity), e.left_inv hq_src⟩
  · -- `F u ∉ W → F' u = F u`!
    intro u huW
    have hu_notB : F u ∉ B34 := fun h => huW (hB34_sub_W h)
    change F'_fun u = F u
    simp only [F'_fun, hu_notB, ↓reduceIte]
  · -- `F u ∈ W → F' u ∈ W`!
    intro u huW
    change F'_fun u ∈ W
    by_cases huB : F u ∈ B34
    · simp only [F'_fun, huB, ↓reduceIte]
      obtain ⟨hbl_lt, _, _⟩ := hblend_props u huB
      have hz_lt : ‖zLoc u‖ < R' := norm_ballShift4D_lt hR'_pos hv_lt4 hbl_lt
      exact (hcball_sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz_lt.le)).2
    · simp only [F'_fun, huB, ↓reduceIte]; exact huW

end SinglePointAvoidance4D

/-! ## Part 4 — Exact Same-Scale `IsDeltaOneConnected` on Punctured 4-Manifolds -/

section PuncturedOneConnected4D

/-- **MASTER THEOREM (EXACT SAME-SCALE `(δ, 1)`-CONNECTEDNESS OF PUNCTURED 4-MANIFOLDS)**:
Let `M` be ANY topological 4-manifold (`ChartedSpace Euc4 M`), `r : M → HalfLine` continuous,
`δ : ControlRadius`, and `p : J → M` ANY locally finite family of points (`LocallyFinite (fun j => {p j})`).
If `M` is `(δ, 1)`-connected (`IsDeltaOneConnected r δ`), then the complement `M \ Set.range p` is
**`(δ, 1)`-connected AT THE EXACT SAME SCALE `δ`** (with ZERO scale loss!!)!

In particular, on the smooth 4D middle level `M_{5/2}` with distinguished obstacle
`K = middleLevelDistinguishedObstacle S p = Set.range p`, `IsDeltaOneConnected r δ` on `M_{5/2}`
**AUTOMATICALLY** gives `IsDeltaOneConnected (M_{5/2} \ K) δ`! -/
theorem isDeltaOneConnected_compl_locallyFinite_points_4d
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    (h1c : IsDeltaOneConnected r δ)
    {J : Type*} (p : J → M) (hlf : LocallyFinite (fun j => ({p j} : Set M))) :
    IsDeltaOneConnected (fun x : ((Set.range p)ᶜ : Set M) => r x.1) δ := by
  intro γ hγ_diam
  -- Step 1: Lift `γ` to `M` and fill it with a `δ`-controlled disc `F₀ : C(ClosedD2, M)`!
  let γM : C(BoundaryS1, M) := ⟨fun z => (γ z).1, continuous_subtype_val.comp γ.continuous⟩
  have hγM_diam : HasControlDiameter r δ (Set.range γM) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    exact hγ_diam (γ z₁) ⟨z₁, rfl⟩ (γ z₂) ⟨z₂, rfl⟩
  obtain ⟨F₀, hF₀_bdy, hF₀_diam⟩ := h1c γM hγM_diam
  -- Step 2: By compactness of `ClosedD2 × ClosedD2`, extract a strict positive control margin `m > 0`!
  let φ : ClosedD2 × ClosedD2 → ℝ := fun uv => δ (r (F₀ uv.1)) - dist (r (F₀ uv.1)) (r (F₀ uv.2))
  have hφ_cont : Continuous φ :=
    (δ.continuous_toFun.comp (hr.comp (F₀.continuous.comp continuous_fst))).sub
      ((hr.comp (F₀.continuous.comp continuous_fst)).dist (hr.comp (F₀.continuous.comp continuous_snd)))
  have hne_D2 : (Set.univ : Set (ClosedD2 × ClosedD2)).Nonempty :=
    ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial⟩
  obtain ⟨uv₀, _, huv₀_min⟩ := isCompact_univ.exists_isMinOn hne_D2 hφ_cont.continuousOn
  set m : ℝ := φ uv₀
  have hm_pos : 0 < m := sub_pos.mpr (hF₀_diam (F₀ uv₀.1) ⟨uv₀.1, rfl⟩ (F₀ uv₀.2) ⟨uv₀.2, rfl⟩)
  have hm_le : ∀ u v : ClosedD2, dist (r (F₀ u)) (r (F₀ v)) + m ≤ δ (r (F₀ u)) := fun u v => by
    have hle : m ≤ φ (u, v) := huv₀_min trivial
    dsimp only [φ] at hle; linarith
  -- Step 3: `Set.range F₀ ∩ Set.range p` is FINITE (compact meets locally finite family of singletons)!
  have hF₀_cpt : IsCompact (Set.range F₀) := isCompact_range F₀.continuous
  have hJ_fin : {j : J | p j ∈ Set.range F₀}.Finite := by
    choose U hUx hUfin using hlf
    obtain ⟨S, _, hS_sub⟩ := hF₀_cpt.elim_nhds_subcover U (fun x _ => hUx x)
    have hsub : {j : J | p j ∈ Set.range F₀} ⊆
        ⋃ x ∈ S, {j : J | (({p j} : Set M) ∩ U x).Nonempty} := by
      intro j hj
      obtain ⟨x, hxS, hmem⟩ := Set.mem_iUnion₂.mp (hS_sub hj)
      exact Set.mem_iUnion₂.mpr ⟨x, hxS, p j, rfl, hmem⟩
    exact (S.finite_toSet.biUnion fun x _ => hUfin x).subset hsub
  let Pts : Finset M := hJ_fin.toFinset.image p
  have hPts_eq : ∀ q : M, q ∈ Pts ↔ q ∈ Set.range F₀ ∧ q ∈ Set.range p := fun q => by
    simp only [Pts, Finset.mem_image, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j, rfl⟩
    · rintro ⟨hqF, j, rfl⟩; exact ⟨j, hqF, rfl⟩
  -- Step 4: Construct a tiny open neighborhood `W q` around each `q ∈ Pts` avoiding `F₀(BoundaryS1)`
  -- and keeping `r` and `δ ∘ r` within `m / 6` of their values at `q`!
  have hBdy_closed : IsClosed (Set.range γM) := (isCompact_range γM.continuous).isClosed
  have hq_notBdy : ∀ q ∈ Pts, q ∉ Set.range γM := by
    intro q hq ⟨z, hz⟩
    have hqp : q ∈ Set.range p := ((hPts_eq q).mp hq).2
    have hqz : γM z ∉ Set.range p := (γ z).2
    exact hqz (hz.symm ▸ hqp)
  -- For each `q ∈ Pts`, `W q` is an open ball of `r`-variation `< m/6`, `δ∘r`-variation `< m/6`, disjoint from `Set.range γM`
  -- AND disjoint from `Pts \ {q}` (so clearing `q` inside `W q` never re-introduces any other point of `Pts`, nor any point of `Set.range p \ Pts`)!
  have hK_closed : IsClosed (Set.range p) := by
    have hEq : Set.range p = ⋃ j : J, ({p j} : Set M) := by ext x; simp [eq_comm]
    rw [hEq]
    exact hlf.isClosed_iUnion fun _ => isClosed_singleton
  have hexists_W : ∀ q ∈ Pts, ∃ W : Set M,
      IsOpen W ∧ q ∈ W ∧
      Disjoint W (Set.range γM) ∧
      Disjoint W (Set.range p \ {q}) ∧
      (∀ x ∈ W, dist (r x) (r q) < m / 6 ∧ |δ (r x) - δ (r q)| < m / 6) := by
    intro q hq
    have hother_closed : IsClosed (Set.range p \ {q}) := by
      have hEq : Set.range p \ {q} = ⋃ j : {j : J // p j ≠ q}, ({p j.1} : Set M) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_range, Set.mem_singleton_iff, Set.mem_iUnion, Subtype.exists]
        constructor
        · rintro ⟨⟨j, rfl⟩, hne⟩; exact ⟨j, hne, rfl⟩
        · rintro ⟨j, hne, rfl⟩; exact ⟨⟨j, rfl⟩, hne⟩
      rw [hEq]
      have hlf_sub : LocallyFinite (fun j : {j : J // p j ≠ q} => ({p j.1} : Set M)) := by
        intro x
        obtain ⟨U, hUx, hUfin⟩ := hlf x
        refine ⟨U, hUx, ?_⟩
        exact (hUfin.preimage (Subtype.val_injective.injOn)).subset fun j hj => hj
      exact hlf_sub.isClosed_iUnion fun _ => isClosed_singleton
    let W : Set M :=
      (Set.range γM)ᶜ ∩
      (Set.range p \ {q})ᶜ ∩
      (r ⁻¹' Metric.ball (r q) (m / 6)) ∩
      ((fun x => δ (r x)) ⁻¹' Metric.ball (δ (r q)) (m / 6))
    have hW_open : IsOpen W :=
      ((hBdy_closed.isOpen_compl.inter hother_closed.isOpen_compl).inter
        (Metric.isOpen_ball.preimage hr)).inter
        (Metric.isOpen_ball.preimage (δ.continuous_toFun.comp hr))
    have hqW : q ∈ W :=
      ⟨⟨⟨hq_notBdy q hq, fun h => h.2 rfl⟩, Metric.mem_ball_self (by positivity)⟩,
        Metric.mem_ball_self (by positivity)⟩
    refine ⟨W, hW_open, hqW, Set.disjoint_left.mpr fun x hx => hx.1.1.1,
      Set.disjoint_left.mpr fun x hx => hx.1.1.2, fun x hx =>
        ⟨Metric.mem_ball.mp hx.1.2, by simpa [Real.dist_eq] using Metric.mem_ball.mp hx.2⟩⟩
  -- Step 5: Refine `W q` to be PAIRWISE DISJOINT across `q ∈ Pts` via `t2_separation`!
  choose W₀ hW₀_open hqW₀ hW₀_bdy hW₀_other hW₀_ctrl using hexists_W
  let W : ∀ q, q ∈ Pts → Set M := fun q hq =>
    W₀ q hq ∩
      (⋂ q' ∈ Pts, if h : q ≠ q' then (t2_separation h).choose else Set.univ) ∩
      (⋂ q' ∈ Pts, if h : q' ≠ q then (t2_separation h).choose_spec.choose else Set.univ)
  have hW_sub : ∀ q (hq : q ∈ Pts), W q hq ⊆ W₀ q hq := fun _ _ _ hx => hx.1.1
  have hW_open : ∀ q (hq : q ∈ Pts), IsOpen (W q hq) := fun q hq => by
    refine ((hW₀_open q hq).inter ?_).inter ?_
    · refine isOpen_biInter_finset fun q' _ => ?_
      by_cases h : q ≠ q'
      · rw [dite_eq_left h]; exact (t2_separation h).choose_spec.choose_spec.1
      · rw [dite_eq_right h]; exact isOpen_univ
    · refine isOpen_biInter_finset fun q' _ => ?_
      by_cases h : q' ≠ q
      · rw [dite_eq_left h]; exact (t2_separation h).choose_spec.choose_spec.2.1
      · rw [dite_eq_right h]; exact isOpen_univ
  have hqW : ∀ q (hq : q ∈ Pts), q ∈ W q hq := fun q hq => by
    refine ⟨⟨hqW₀ q hq, Set.mem_iInter₂.mpr fun q' _ => ?_⟩, Set.mem_iInter₂.mpr fun q' _ => ?_⟩
    · by_cases h : q ≠ q'
      · rw [dite_eq_left h]; exact (t2_separation h).choose_spec.choose_spec.2.2.1
      · rw [dite_eq_right h]; trivial
    · by_cases h : q' ≠ q
      · rw [dite_eq_left h]; exact (t2_separation h).choose_spec.choose_spec.2.2.2.1
      · rw [dite_eq_right h]; trivial
  have hW_disj : ∀ q₁ (hq₁ : q₁ ∈ Pts) q₂ (hq₂ : q₂ ∈ Pts), q₁ ≠ q₂ → Disjoint (W q₁ hq₁) (W q₂ hq₂) :=
    fun q₁ hq₁ q₂ hq₂ hne => by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have h1 : x ∈ (t2_separation hne).choose := by
        have hmem := Set.mem_iInter₂.mp hx₁.1.2 q₂ hq₂
        rwa [dite_eq_left hne] at hmem
      have h2 : x ∈ (t2_separation hne).choose_spec.choose := by
        have hmem := Set.mem_iInter₂.mp hx₂.2 q₁ hq₁
        rwa [dite_eq_left hne] at hmem
      exact Set.disjoint_left.mp (t2_separation hne).choose_spec.choose_spec.2.2.2.2 h1 h2
  have hW_bdy : ∀ q (hq : q ∈ Pts), Disjoint (W q hq) (Set.range γM) :=
    fun q hq => (hW₀_bdy q hq).mono_left (hW_sub q hq)
  have hW_other : ∀ q (hq : q ∈ Pts), Disjoint (W q hq) (Set.range p \ {q}) :=
    fun q hq => (hW₀_other q hq).mono_left (hW_sub q hq)
  have hW_ctrl : ∀ q (hq : q ∈ Pts), ∀ x ∈ W q hq,
      dist (r x) (r q) < m / 6 ∧ |δ (r x) - δ (r q)| < m / 6 :=
    fun q hq x hx => hW₀_ctrl q hq x (hW_sub q hq hx)
  -- Step 6: Inductively clear EVERY finite subset `S ⊆ Pts`, preserving:
  -- (a) `∀ u, F u = F₀ u ∨ ∃ q ∈ S, F₀ u ∈ W q ∧ F u ∈ W q`,
  -- (b) `∀ q ∈ S, q ∉ Set.range F`,
  -- (c) `∀ q ∈ Set.range p \ Pts, q ∉ Set.range F`!
  have hind : ∀ (S : Finset M) (hS : S ⊆ Pts),
      ∃ F : C(ClosedD2, M),
        (∀ u : ClosedD2, F u = F₀ u ∨ ∃ q ∈ S, ∃ hq : q ∈ Pts, F₀ u ∈ W q hq ∧ F u ∈ W q hq) ∧
        (∀ q ∈ S, q ∉ Set.range F) ∧
        (∀ q ∈ Set.range p, q ∉ Pts → q ∉ Set.range F) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _
      refine ⟨F₀, fun _ => Or.inl rfl, fun _ h => absurd h (Finset.notMem_empty _), fun q hqp hnot ⟨u, hu⟩ =>
        hnot ((hPts_eq q).mpr ⟨⟨u, hu⟩, hqp⟩)⟩
    | cons q T hqT ih =>
      intro hqTS
      have hqPts : q ∈ Pts := hqTS (Finset.mem_cons_self q T)
      have hTPts : T ⊆ Pts := fun x hx => hqTS (Finset.mem_cons_of_mem hx)
      obtain ⟨FT, hFT_move, hFT_clearT, hFT_clearOut⟩ := ih hTPts
      obtain ⟨F', hF'_noq, hF'_out, hF'_in⟩ :=
        exists_disc_avoid_point_4d FT q (hW_open q hqPts) (hqW q hqPts)
      refine ⟨F', ?_, ?_, ?_⟩
      · intro u
        by_cases huW : FT u ∈ W q hqPts
        · rcases hFT_move u with hEq | ⟨q', hq'T, hq'Pts, _, hTW'⟩
          · right; exact ⟨q, Finset.mem_cons_self q T, hqPts, hEq ▸ huW, hF'_in u huW⟩
          · exfalso
            have hne : q ≠ q' := fun h => hqT (h ▸ hq'T)
            exact Set.disjoint_left.mp (hW_disj q hqPts q' hq'Pts hne) huW hTW'
        · rw [hF'_out u huW]
          rcases hFT_move u with hEq | ⟨q', hq'T, hq'Pts, h0W', hTW'⟩
          · exact Or.inl hEq
          · exact Or.inr ⟨q', Finset.mem_cons_of_mem hq'T, hq'Pts, h0W', hTW'⟩
      · intro q' hq'
        rcases Finset.mem_cons.mp hq' with rfl | hq'T
        · exact hF'_noq
        · rintro ⟨u, hu⟩
          by_cases huW : FT u ∈ W q hqPts
          · have hq'_in : q' ∈ W q hqPts := hu ▸ hF'_in u huW
            have hq'_ne : q' ≠ q := fun h => hqT (h ▸ hq'T)
            exact Set.disjoint_left.mp (hW_other q hqPts) hq'_in ⟨((hPts_eq q').mp (hTPts hq'T)).2, hq'_ne⟩
          · rw [hF'_out u huW] at hu
            exact hFT_clearT q' hq'T ⟨u, hu⟩
      · intro q' hq'p hq'not ⟨u, hu⟩
        by_cases huW : FT u ∈ W q hqPts
        · have hq'_in : q' ∈ W q hqPts := hu ▸ hF'_in u huW
          have hq'_ne : q' ≠ q := fun h => hq'not (h ▸ hqPts)
          exact Set.disjoint_left.mp (hW_other q hqPts) hq'_in ⟨hq'p, hq'_ne⟩
        · rw [hF'_out u huW] at hu
          exact hFT_clearOut q' hq'p hq'not ⟨u, hu⟩
  -- Apply `hind Pts Subset.rfl`!
  obtain ⟨F_fin, hF_move, hF_clearPts, hF_clearOut⟩ := hind Pts Subset.rfl
  have hF_compl : ∀ u : ClosedD2, F_fin u ∈ ((Set.range p)ᶜ : Set M) := fun u hmem => by
    by_cases hpts : F_fin u ∈ Pts
    · exact hF_clearPts (F_fin u) hpts ⟨u, rfl⟩
    · exact hF_clearOut (F_fin u) hmem hpts ⟨u, rfl⟩
  let F_sub : C(ClosedD2, ((Set.range p)ᶜ : Set M)) :=
    ⟨fun u => ⟨F_fin u, hF_compl u⟩, Continuous.subtype_mk F_fin.continuous hF_compl⟩
  refine ⟨F_sub, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change F_fin (boundaryS1ToD2 z) = (γ z).1
    rcases hF_move (boundaryS1ToD2 z) with hEq | ⟨q, _, hqPts, h0W, _⟩
    · exact hEq.trans (hF₀_bdy z)
    · exfalso
      have hmem : F₀ (boundaryS1ToD2 z) ∈ Set.range γM := ⟨z, (hF₀_bdy z).symm⟩
      exact Set.disjoint_left.mp (hW_bdy q hqPts) h0W hmem
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    change dist (r (F_fin u)) (r (F_fin v)) < δ (r (F_fin u))
    have hmove_bound : ∀ w : ClosedD2,
        dist (r (F_fin w)) (r (F₀ w)) < m / 3 ∧ |δ (r (F_fin w)) - δ (r (F₀ w))| < m / 3 := fun w => by
      rcases hF_move w with hEq | ⟨q, _, hqPts, h0W, hFW⟩
      · rw [hEq, dist_self, sub_self, abs_zero]; exact ⟨by positivity, by positivity⟩
      · obtain ⟨hd0, hδ0⟩ := hW_ctrl q hqPts (F₀ w) h0W
        obtain ⟨hdF, hδF⟩ := hW_ctrl q hqPts (F_fin w) hFW
        refine ⟨?_, ?_⟩
        · have htr : dist (r (F_fin w)) (r (F₀ w)) ≤ dist (r (F_fin w)) (r q) + dist (r q) (r (F₀ w)) :=
            dist_triangle _ _ _
          rw [dist_comm (r q) (r (F₀ w))] at htr
          linarith
        · have htr : |δ (r (F_fin w)) - δ (r (F₀ w))| ≤
              |δ (r (F_fin w)) - δ (r q)| + |δ (r q) - δ (r (F₀ w))| := by
            have := abs_add_le (δ (r (F_fin w)) - δ (r q)) (δ (r q) - δ (r (F₀ w)))
            simpa [sub_add_sub_cancel] using this
          rw [abs_sub_comm (δ (r q)) (δ (r (F₀ w)))] at htr
          linarith
    obtain ⟨hdu, hδu⟩ := hmove_bound u
    obtain ⟨hdv, _⟩ := hmove_bound v
    have htr1 : dist (r (F_fin u)) (r (F_fin v)) ≤
        dist (r (F_fin u)) (r (F₀ u)) + dist (r (F₀ u)) (r (F₀ v)) + dist (r (F₀ v)) (r (F_fin v)) := by
      have h1 := dist_triangle (r (F_fin u)) (r (F₀ u)) (r (F_fin v))
      have h2 := dist_triangle (r (F₀ u)) (r (F₀ v)) (r (F_fin v))
      linarith
    rw [dist_comm (r (F₀ v)) (r (F_fin v))] at htr1
    have hδ_lo : δ (r (F₀ u)) - m / 3 < δ (r (F_fin u)) := by
      have := (abs_lt.mp hδu).1; linarith
    linarith [hm_le u v]

end PuncturedOneConnected4D

end Poincare4DModern.DiffTop
