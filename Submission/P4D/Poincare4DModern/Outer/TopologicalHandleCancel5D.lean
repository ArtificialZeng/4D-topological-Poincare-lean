import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelGeometricCancel5D
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleElimination5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Topological 5D 2/3-Handle Cancellation Across a Topological Middle-Level Whitney Isotopy
(Freedman–Quinn *Topology of 4-Manifolds*, Chapter 7.3.1, p. 108; Rourke–Sanderson Thm. 6.14)

In 5D topological h-cobordism theory, applying Freedman's Controlled Disc Embedding Theorem on the
smooth 4D middle level `M_{5/2}` yields a simultaneous Whitney move `F : GlobalIsotopy M_{5/2}`
which is a **TOPOLOGICAL** ambient isotopy (not smooth!). Consequently, the collar-twisted
cobordism `W' = W_- ∪_{F.homeo 1} W_+` does **not** carry an inherited smooth 5-manifold structure
compatible with both halves (indeed, smoothing `W'` would contradict Donaldson's theorem!).
Instead, cancelling 2-handles and 3-handles are eliminated **directly in the TOPOLOGICAL category**:

1. **Part 1 — Elementary Model 4-Ball & 5-Ball Topological Handle-Pair Cancellation**:
   - Radial sup-norm cube-to-ball homeomorphism `cubeHomeoDisk : unitCube k ≃ₜ unitDisk k`
     (exact radius preservation `‖cubeToDiskFun x‖ = supNorm x`).
   - Explicit Euclidean 4-ball decomposition `model4Ball_decomp_homeo`:
     `unitDisk 2 × unitDisk 2 = (D²_{1/2} × D²) ∪_{S¹ × D²} (S¹ × D³)`.
   - Explicit cube-model 5D handle pair `Q5 = ModelH2 ∪_{D² × D²} ModelH3`, where
     `ModelH2 ≃ₜ unitDisk 2 × unitDisk 3`, `ModelH3 ≃ₜ unitDisk 3 × unitDisk 2`, and the belt
     2-sphere of `ModelH2` meets the attaching 2-sphere of `ModelH3` in the exact singleton
     `{(0, 0, 1/3)}` (`modelCancel_belt_inter_attaching_singleton`).
   - Glued compact quotient space `ModelCancel23Pair5D` built from the lower collar
     `B⁴ × [0, 1/3]`, 2-handle `ModelH2`, 3-handle `ModelH3`, and upper collar `M_top × [0, 1]`,
     together with the explicit cancellation homeomorphisms
     **`modelCancel23Pair5D_homeo_prod : ModelCancel23Pair5D ≃ₜ Q4 × unitInterval`** and
     **`model23CancelBlock_homeo_prod : ModelCancel23Pair5D ≃ₜ eucB4 × unitInterval`**,
     both equal to the **IDENTITY** on the bottom face `B⁴ × {0}` and on the entire vertical side
     boundary `∂B⁴ × unitInterval`!

2. **Part 2 — Normal-Radius Shrinking & Abstract Topological 5D 2/3-Handle Cobordisms**:
   - Standalone piecewise-linear radial shrinking isotopy `diskRadialShrinkIsotopy` on
     `unitDisk 2` (fixing `unitSphere 2` and `0`) and its lift `shrink_attaching_tube_normal_radius`
     to `S² × D² ↪ M` fixing the attaching sphere `S² × {0}` and outside the tube.
   - Purely topological structures `Lower2HandleCobordism5D`, `Upper3HandleCobordism5D` (with
     bottom-gluing twist `Upper3HandleCobordism5D.twistBottom`), and
     `Topological23HandleCobordism5D` encoding locally finite pairwise disjoint 2-handles and
     topologically attached 3-handles satisfying the geometric cancellation condition.

3. **Part 3 — Main Topological 5D 2/3-Handle Cancellation Theorems**:
   - Local block assembly `blockHomeoModel : ModelCancel23Pair5D ≃ₜ Block i` composed with Part 1
     and pasted against the exterior product homeomorphism via
     `ParallelCancellation.paste_locallyFinite_block_homeomorph`.
   - **`topological_cancelling_2_3_handles_product_5d`**: constructs an explicit homeomorphism
     `W' ≃ₜ M₀ × unitInterval` fixing `M₀ × {0}` pointwise.
   - **`topological_product_of_collarTwist_23_handles_5d`**: chains with
     `MiddleLevelGeometricCancel5D.cobordism_homeo_twisted_of_isotopy` to deduce
     `Nonempty (W ≃ₜ M₀ × unitInterval)` from a purely **TOPOLOGICAL** Whitney isotopy
     `F : GlobalIsotopy M_mid`, with ZERO smooth structure on `W'`!

4. **Part 4 — Concrete Non-Vacuity Witness on `Euc 4`**:
   - **`nonvacuity_topological_cancel_23_handles_euc4`**: constructs a genuinely nontrivial
     1-pair (`Unit`-indexed, middle 4-manifold `M_mid ≅ ℝ⁴ # (S² × S²)`) cancelling 2/3-handle
     decomposition over `M₀ = Euc 4` with nonempty 2-handle and 3-handle, and executes
     `topological_cancelling_2_3_handles_product_5d` to obtain `W' ≃ₜ Euc 4 × unitInterval`
     fixing `M₀ × {0}`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function Filter unitInterval
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal BigOperators

/-! ## Part 1 — Elementary Model 4-Ball & 5-Ball Topological Handle-Pair Cancellation -/

section SupNormAndCubeToBall

/-- Coordinatewise `L∞` sup-norm on `Euc k = EuclideanSpace ℝ (Fin k)`. -/
def supNorm {k : ℕ} (x : Euc k) : ℝ :=
  ((Finset.univ.sup (fun i : Fin k => ‖x i‖₊) : ℝ≥0) : ℝ)

lemma supNorm_nonneg {k : ℕ} (x : Euc k) : 0 ≤ supNorm x :=
  NNReal.coe_nonneg _

lemma supNorm_zero {k : ℕ} : supNorm (0 : Euc k) = 0 := by
  simp [supNorm]

lemma abs_apply_le_supNorm {k : ℕ} (x : Euc k) (i : Fin k) : |x i| ≤ supNorm x := by
  have hle : ‖x i‖₊ ≤ Finset.univ.sup (fun j : Fin k => ‖x j‖₊) :=
    Finset.le_sup (f := fun j : Fin k => ‖x j‖₊) (Finset.mem_univ i)
  have hcoe : (‖x i‖₊ : ℝ) ≤ supNorm x := by exact_mod_cast hle
  simpa [Real.norm_eq_abs] using hcoe

lemma supNorm_le_iff {k : ℕ} {x : Euc k} {r : ℝ} (hr : 0 ≤ r) :
    supNorm x ≤ r ↔ ∀ i : Fin k, |x i| ≤ r := by
  constructor
  · intro h i
    exact (abs_apply_le_supNorm x i).trans h
  · intro h
    have hnn : Finset.univ.sup (fun i : Fin k => ‖x i‖₊) ≤ Real.toNNReal r :=
      Finset.sup_le fun i _ =>
        NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal r hr]; simpa [Real.norm_eq_abs] using h i)
    have hcoe : (supNorm x) ≤ (Real.toNNReal r : ℝ) := NNReal.coe_le_coe.mpr hnn
    rwa [Real.coe_toNNReal r hr] at hcoe

lemma supNorm_eq_zero {k : ℕ} {x : Euc k} : supNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : |x i| ≤ 0 := (supNorm_le_iff le_rfl).mp (le_of_eq h) i
    exact abs_nonpos_iff.mp hi
  · rintro rfl
    exact supNorm_zero

lemma supNorm_pos_of_ne_zero {k : ℕ} {x : Euc k} (hx : x ≠ 0) : 0 < supNorm x :=
  lt_of_le_of_ne (supNorm_nonneg x) (Ne.symm (mt supNorm_eq_zero.mp hx))

lemma supNorm_smul {k : ℕ} (c : ℝ) (x : Euc k) : supNorm (c • x) = |c| * supNorm x := by
  apply le_antisymm
  · rw [supNorm_le_iff (mul_nonneg (abs_nonneg c) (supNorm_nonneg x))]
    intro i
    change |c * x i| ≤ |c| * supNorm x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_apply_le_supNorm x i) (abs_nonneg c)
  · by_cases hc : c = 0
    · subst hc; simp [supNorm_zero]
    · have hca : 0 < |c| := abs_pos.mpr hc
      rw [← le_div_iff₀' hca]
      rw [supNorm_le_iff (div_nonneg (supNorm_nonneg _) (le_of_lt hca))]
      intro i
      rw [le_div_iff₀' hca]
      have h1 := abs_apply_le_supNorm (c • x) i
      change |c * x i| ≤ supNorm (c • x) at h1
      rwa [abs_mul] at h1

lemma supNorm_add_le {k : ℕ} (x y : Euc k) : supNorm (x + y) ≤ supNorm x + supNorm y := by
  rw [supNorm_le_iff (add_nonneg (supNorm_nonneg x) (supNorm_nonneg y))]
  intro i
  change |x i + y i| ≤ supNorm x + supNorm y
  exact (abs_add_le (x i) (y i)).trans
    (add_le_add (abs_apply_le_supNorm x i) (abs_apply_le_supNorm y i))

lemma supNorm_neg {k : ℕ} (x : Euc k) : supNorm (-x) = supNorm x := by
  have h := supNorm_smul (-1 : ℝ) x
  simpa using h

lemma supNorm_le_norm {k : ℕ} (x : Euc k) : supNorm x ≤ ‖x‖ := by
  rw [supNorm_le_iff (norm_nonneg x)]
  intro i
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

lemma norm_le_sqrt_mul_supNorm {k : ℕ} (x : Euc k) : ‖x‖ ≤ Real.sqrt k * supNorm x := by
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt k * supNorm x) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    calc ∑ i : Fin k, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin k, (supNorm x) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : ‖x i‖ ≤ supNorm x := by
            simpa [Real.norm_eq_abs] using abs_apply_le_supNorm x i
          nlinarith [norm_nonneg (x i), supNorm_nonneg x]
      _ = (k : ℝ) * (supNorm x) ^ 2 := by simp
  have hrhs : 0 ≤ Real.sqrt k * supNorm x :=
    mul_nonneg (Real.sqrt_nonneg _) (supNorm_nonneg x)
  nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - Real.sqrt k * supNorm x)]

lemma lipschitzWith_supNorm (k : ℕ) : LipschitzWith 1 (@supNorm k) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have h1 : supNorm x - supNorm y ≤ ‖x - y‖ := by
    have hxy : supNorm x = supNorm ((x - y) + y) := by rw [sub_add_cancel]
    have hle := supNorm_add_le (x - y) y
    linarith [supNorm_le_norm (x - y)]
  have h2 : supNorm y - supNorm x ≤ ‖x - y‖ := by
    have hyx : supNorm y = supNorm ((y - x) + x) := by rw [sub_add_cancel]
    have hle := supNorm_add_le (y - x) x
    have hnorm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
    linarith [supNorm_le_norm (y - x)]
  exact ⟨by linarith, h1⟩

lemma continuous_supNorm {k : ℕ} : Continuous (@supNorm k) :=
  (lipschitzWith_supNorm k).continuous

/-- Standard closed unit `k`-cube `[-1, 1]^k ⊆ Euc k`. -/
def unitCube (k : ℕ) : Set (Euc k) := {x : Euc k | supNorm x ≤ 1}

/-- Boundary of the unit `k`-cube `∂[-1, 1]^k ⊆ Euc k`. -/
def unitCubeBoundary (k : ℕ) : Set (Euc k) := {x : Euc k | supNorm x = 1}

/-- Open interior of the unit `k`-cube `(-1, 1)^k ⊆ Euc k`. -/
def unitCubeInterior (k : ℕ) : Set (Euc k) := {x : Euc k | supNorm x < 1}

lemma isClosed_unitCube (k : ℕ) : IsClosed (unitCube k) :=
  isClosed_le continuous_supNorm continuous_const

lemma isOpen_unitCubeInterior (k : ℕ) : IsOpen (unitCubeInterior k) :=
  isOpen_lt continuous_supNorm continuous_const

lemma isCompact_unitCube (k : ℕ) : IsCompact (unitCube k) := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Euc k) (Real.sqrt k))
    (isClosed_unitCube k) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  calc ‖x‖ ≤ Real.sqrt k * supNorm x := norm_le_sqrt_mul_supNorm x
    _ ≤ Real.sqrt k * 1 := mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
    _ = Real.sqrt k := mul_one _

/-- Radial map from `Euc k` with `L∞`-unit cube to `Euc k` with `L²`-unit ball, preserving radii
identically (`‖cubeToDiskFun x‖ = supNorm x`). -/
def cubeToDiskFun {k : ℕ} (x : Euc k) : Euc k :=
  if x = 0 then 0 else (supNorm x / ‖x‖) • x

/-- Inverse radial map (`supNorm (diskToCubeFun y) = ‖y‖`). -/
def diskToCubeFun {k : ℕ} (y : Euc k) : Euc k :=
  if y = 0 then 0 else (‖y‖ / supNorm y) • y

lemma norm_cubeToDiskFun {k : ℕ} (x : Euc k) : ‖cubeToDiskFun x‖ = supNorm x := by
  unfold cubeToDiskFun
  by_cases hx : x = 0
  · subst hx; simp [supNorm_zero]
  · rw [ite_eq_right hx, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (supNorm_nonneg x) (norm_nonneg x)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hx)]

lemma supNorm_diskToCubeFun {k : ℕ} (y : Euc k) : supNorm (diskToCubeFun y) = ‖y‖ := by
  unfold diskToCubeFun
  by_cases hy : y = 0
  · subst hy; simp [supNorm_zero]
  · rw [ite_eq_right hy, supNorm_smul,
      abs_of_nonneg (div_nonneg (norm_nonneg y) (supNorm_nonneg y)),
      div_mul_cancel₀ _ (ne_of_gt (supNorm_pos_of_ne_zero hy))]

lemma diskToCube_cubeToDisk {k : ℕ} (x : Euc k) : diskToCubeFun (cubeToDiskFun x) = x := by
  by_cases hx : x = 0
  · subst hx; simp [cubeToDiskFun, diskToCubeFun]
  · have hcx_ne : cubeToDiskFun x ≠ 0 := by
      intro h0
      have hn : ‖cubeToDiskFun x‖ = 0 := by rw [h0, norm_zero]
      rw [norm_cubeToDiskFun] at hn
      exact hx (supNorm_eq_zero.mp hn)
    have hsn_pos : 0 < supNorm x := supNorm_pos_of_ne_zero hx
    have hn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hratio_pos : 0 < supNorm x / ‖x‖ := div_pos hsn_pos hn_pos
    have hsn_c : supNorm (cubeToDiskFun x) = (supNorm x / ‖x‖) * supNorm x := by
      unfold cubeToDiskFun
      rw [ite_eq_right hx, supNorm_smul, abs_of_pos hratio_pos]
    unfold diskToCubeFun
    rw [ite_eq_right hcx_ne, norm_cubeToDiskFun, hsn_c]
    unfold cubeToDiskFun
    rw [ite_eq_right hx, smul_smul]
    have hmul : supNorm x / (supNorm x / ‖x‖ * supNorm x) * (supNorm x / ‖x‖) = 1 := by
      field_simp [ne_of_gt hsn_pos, ne_of_gt hn_pos]
    rw [hmul, one_smul]

lemma cubeToDisk_diskToCube {k : ℕ} (y : Euc k) : cubeToDiskFun (diskToCubeFun y) = y := by
  by_cases hy : y = 0
  · subst hy; simp [cubeToDiskFun, diskToCubeFun]
  · have hdy_ne : diskToCubeFun y ≠ 0 := by
      intro h0
      have hs : supNorm (diskToCubeFun y) = 0 := by rw [h0, supNorm_zero]
      rw [supNorm_diskToCubeFun] at hs
      exact hy (norm_eq_zero.mp hs)
    have hsn_pos : 0 < supNorm y := supNorm_pos_of_ne_zero hy
    have hn_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hratio_pos : 0 < ‖y‖ / supNorm y := div_pos hn_pos hsn_pos
    have hn_d : ‖diskToCubeFun y‖ = (‖y‖ / supNorm y) * ‖y‖ := by
      unfold diskToCubeFun
      rw [ite_eq_right hy, norm_smul, Real.norm_eq_abs, abs_of_pos hratio_pos]
    unfold cubeToDiskFun
    rw [ite_eq_right hdy_ne, supNorm_diskToCubeFun, hn_d]
    unfold diskToCubeFun
    rw [ite_eq_right hy, smul_smul]
    have hmul : ‖y‖ / (‖y‖ / supNorm y * ‖y‖) * (‖y‖ / supNorm y) = 1 := by
      field_simp [ne_of_gt hsn_pos, ne_of_gt hn_pos]
    rw [hmul, one_smul]

lemma continuous_cubeToDiskFun {k : ℕ} : Continuous (@cubeToDiskFun k) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [dist_zero_right] at hy
    rw [show cubeToDiskFun (0 : Euc k) = 0 by simp [cubeToDiskFun], dist_zero_right,
      norm_cubeToDiskFun]
    exact (supNorm_le_norm y).trans_lt hy
  · have hopen : IsOpen ({z : Euc k | z ≠ 0}) := isOpen_ne
    have hcont : ContinuousOn (fun z : Euc k => (supNorm z / ‖z‖) • z) {z : Euc k | z ≠ 0} :=
      (continuous_supNorm.continuousOn.div continuous_norm.continuousOn
        fun z hz => norm_ne_zero_iff.mpr hz).smul continuousOn_id
    have hev : cubeToDiskFun =ᶠ[𝓝 x] fun z : Euc k => (supNorm z / ‖z‖) • z := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => ?_
      change z ≠ 0 at hz
      unfold cubeToDiskFun; rw [ite_eq_right hz]
    exact (hcont.continuousAt (hopen.mem_nhds hx)).congr hev.symm

lemma continuous_diskToCubeFun {k : ℕ} : Continuous (@diskToCubeFun k) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hc_pos : 0 < Real.sqrt k + 1 := by linarith [Real.sqrt_nonneg k]
    refine ⟨ε / (Real.sqrt k + 1), div_pos hε hc_pos, fun z hz => ?_⟩
    rw [dist_zero_right] at hz
    rw [show diskToCubeFun (0 : Euc k) = 0 by simp [diskToCubeFun], dist_zero_right]
    by_cases hz0 : z = 0
    · subst hz0; simpa [diskToCubeFun] using hε
    · have hsn_pos : 0 < supNorm z := supNorm_pos_of_ne_zero hz0
      have hn_le : ‖z‖ / supNorm z ≤ Real.sqrt k := by
        rw [div_le_iff₀ hsn_pos]
        exact norm_le_sqrt_mul_supNorm z
      have hnorm : ‖diskToCubeFun z‖ = (‖z‖ / supNorm z) * ‖z‖ := by
        unfold diskToCubeFun
        rw [ite_eq_right hz0, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (norm_nonneg z) (le_of_lt hsn_pos))]
      rw [hnorm]
      calc (‖z‖ / supNorm z) * ‖z‖
          ≤ Real.sqrt k * ‖z‖ := mul_le_mul_of_nonneg_right hn_le (norm_nonneg z)
        _ ≤ (Real.sqrt k + 1) * ‖z‖ := by nlinarith [norm_nonneg z]
        _ < (Real.sqrt k + 1) * (ε / (Real.sqrt k + 1)) := mul_lt_mul_of_pos_left hz hc_pos
        _ = ε := mul_div_cancel₀ _ (ne_of_gt hc_pos)
  · have hopen : IsOpen ({z : Euc k | z ≠ 0}) := isOpen_ne
    have hcont : ContinuousOn (fun z : Euc k => (‖z‖ / supNorm z) • z) {z : Euc k | z ≠ 0} :=
      (continuous_norm.continuousOn.div continuous_supNorm.continuousOn
        fun z hz => ne_of_gt (supNorm_pos_of_ne_zero hz)).smul continuousOn_id
    have hev : diskToCubeFun =ᶠ[𝓝 y] fun z : Euc k => (‖z‖ / supNorm z) • z := by
      refine Filter.eventually_of_mem (hopen.mem_nhds hy) fun z hz => ?_
      change z ≠ 0 at hz
      unfold diskToCubeFun; rw [ite_eq_right hz]
    exact (hcont.continuousAt (hopen.mem_nhds hy)).congr hev.symm

/-- Global radial homeomorphism `Euc k ≃ₜ Euc k` taking `unitCube k` onto `unitDisk k` and
preserving radii identically (`‖cubeToDiskHomeoEuc k x‖ = supNorm x`). -/
def cubeToDiskHomeoEuc (k : ℕ) : Euc k ≃ₜ Euc k where
  toFun := cubeToDiskFun
  invFun := diskToCubeFun
  left_inv := diskToCube_cubeToDisk
  right_inv := cubeToDisk_diskToCube
  continuous_toFun := continuous_cubeToDiskFun
  continuous_invFun := continuous_diskToCubeFun

/-- Explicit radial homeomorphism between the closed unit `k`-cube and the closed unit `k`-disk. -/
def cubeHomeoDisk (k : ℕ) : unitCube k ≃ₜ unitDisk k where
  toFun x := ⟨cubeToDiskFun x.1, by
    rw [unitDisk, Metric.mem_closedBall, dist_zero_right, norm_cubeToDiskFun]
    exact x.2⟩
  invFun y := ⟨diskToCubeFun y.1, by
    change supNorm (diskToCubeFun y.1) ≤ 1
    rw [supNorm_diskToCubeFun]
    simpa [unitDisk, Metric.mem_closedBall, dist_zero_right] using y.2⟩
  left_inv x := Subtype.ext (diskToCube_cubeToDisk x.1)
  right_inv y := Subtype.ext (cubeToDisk_diskToCube y.1)
  continuous_toFun := continuous_induced_rng.mpr (continuous_cubeToDiskFun.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (continuous_diskToCubeFun.comp continuous_subtype_val)

/-- Explicit radial homeomorphism between the boundary of the unit `k`-cube and `unitSphere k`. -/
def cubeBoundaryHomeoSphere (k : ℕ) : unitCubeBoundary k ≃ₜ unitSphere k where
  toFun x := ⟨cubeToDiskFun x.1, by
    rw [unitSphere, Metric.mem_sphere, dist_zero_right, norm_cubeToDiskFun]
    exact x.2⟩
  invFun y := ⟨diskToCubeFun y.1, by
    change supNorm (diskToCubeFun y.1) = 1
    rw [supNorm_diskToCubeFun]
    simpa [unitSphere, Metric.mem_sphere, dist_zero_right] using y.2⟩
  left_inv x := Subtype.ext (diskToCube_cubeToDisk x.1)
  right_inv y := Subtype.ext (cubeToDisk_diskToCube y.1)
  continuous_toFun := continuous_induced_rng.mpr (continuous_cubeToDiskFun.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr (continuous_diskToCubeFun.comp continuous_subtype_val)

/-- **Generic Radial Extension of a Unit-Sphere Homeomorphism**:
Given two continuous positively homogeneous positive-definite gauges `N₁ : E₁ → ℝ` and
`N₂ : E₂ → ℝ` on normed spaces bounded below by positive multiples of `‖·‖`, any boundary
homeomorphism `φ : {x | N₁ x = 1} ≃ₜ {y | N₂ y = 1}` extends radially to a norm-preserving
homeomorphism `{x | N₁ x ≤ 1} ≃ₜ {y | N₂ y ≤ 1}`! -/
def radialExtendHomeo
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (N₁ : E₁ → ℝ) (N₂ : E₂ → ℝ)
    (hN₁_cont : Continuous N₁) (hN₂_cont : Continuous N₂)
    (hN₁_nonneg : ∀ x, 0 ≤ N₁ x) (hN₂_nonneg : ∀ y, 0 ≤ N₂ y)
    (hN₁_zero : ∀ x, N₁ x = 0 ↔ x = 0) (hN₂_zero : ∀ y, N₂ y = 0 ↔ y = 0)
    (hN₁_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ x, N₁ (c • x) = c * N₁ x)
    (hN₂_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ y, N₂ (c • y) = c * N₂ y)
    (C₁ C₂ : ℝ) (hC₁ : ∀ x, ‖x‖ ≤ C₁ * N₁ x) (hC₂ : ∀ y, ‖y‖ ≤ C₂ * N₂ y)
    (φ : {x : E₁ | N₁ x = 1} ≃ₜ {y : E₂ | N₂ y = 1}) :
    {x : E₁ | N₁ x ≤ 1} ≃ₜ {y : E₂ | N₂ y ≤ 1} := by
  classical
  let fwdE : E₁ → E₂ := fun x =>
    if hx : N₁ x = 0 then 0
    else N₁ x • (φ ⟨(N₁ x)⁻¹ • x, by
      change N₁ ((N₁ x)⁻¹ • x) = 1
      rw [hN₁_smul (inv_nonneg.mpr (hN₁_nonneg x)), inv_mul_cancel₀ hx]⟩).1
  let bwdE : E₂ → E₁ := fun y =>
    if hy : N₂ y = 0 then 0
    else N₂ y • (φ.symm ⟨(N₂ y)⁻¹ • y, by
      change N₂ ((N₂ y)⁻¹ • y) = 1
      rw [hN₂_smul (inv_nonneg.mpr (hN₂_nonneg y)), inv_mul_cancel₀ hy]⟩).1
  have hN₂_fwd : ∀ x, N₂ (fwdE x) = N₁ x := fun x => by
    unfold fwdE
    by_cases hx : N₁ x = 0
    · rw [dite_eq_left hx, hx, (hN₂_zero 0).mpr rfl]
    · rw [dite_eq_right hx, hN₂_smul (hN₁_nonneg x)]
      let u : {z : E₁ | N₁ z = 1} := ⟨(N₁ x)⁻¹ • x, by
        change N₁ ((N₁ x)⁻¹ • x) = 1
        rw [hN₁_smul (inv_nonneg.mpr (hN₁_nonneg x)), inv_mul_cancel₀ hx]⟩
      have h1 : N₂ (φ u).1 = 1 := (φ u).2
      rw [h1, mul_one]
  have hN₁_bwd : ∀ y, N₁ (bwdE y) = N₂ y := fun y => by
    unfold bwdE
    by_cases hy : N₂ y = 0
    · rw [dite_eq_left hy, hy, (hN₁_zero 0).mpr rfl]
    · rw [dite_eq_right hy, hN₁_smul (hN₂_nonneg y)]
      let v : {z : E₂ | N₂ z = 1} := ⟨(N₂ y)⁻¹ • y, by
        change N₂ ((N₂ y)⁻¹ • y) = 1
        rw [hN₂_smul (inv_nonneg.mpr (hN₂_nonneg y)), inv_mul_cancel₀ hy]⟩
      have h1 : N₁ (φ.symm v).1 = 1 := (φ.symm v).2
      rw [h1, mul_one]
  have hleft : ∀ x, bwdE (fwdE x) = x := fun x => by
    by_cases hx : N₁ x = 0
    · have hx0 : x = 0 := (hN₁_zero x).mp hx
      subst hx0
      have h0 : fwdE 0 = 0 := by simp [fwdE, (hN₁_zero 0).mpr rfl]
      rw [h0]
      simp [bwdE, (hN₂_zero 0).mpr rfl]
    · have hfx : N₂ (fwdE x) ≠ 0 := by rwa [hN₂_fwd]
      let u : {z : E₁ | N₁ z = 1} := ⟨(N₁ x)⁻¹ • x, by
        change N₁ _ = 1
        rw [hN₁_smul (inv_nonneg.mpr (hN₁_nonneg x)), inv_mul_cancel₀ hx]⟩
      have hsub : (⟨(N₂ (fwdE x))⁻¹ • fwdE x, by
          change N₂ _ = 1
          rw [hN₂_smul (inv_nonneg.mpr (hN₂_nonneg _)), inv_mul_cancel₀ hfx]⟩ :
          {y : E₂ | N₂ y = 1}) = φ u := by
        apply Subtype.ext
        change (N₂ (fwdE x))⁻¹ • fwdE x = (φ u).1
        rw [hN₂_fwd]
        have hfwdx : fwdE x = N₁ x • (φ u).1 := by
          unfold fwdE; rw [dite_eq_right hx]
        rw [hfwdx, smul_smul, inv_mul_cancel₀ hx, one_smul]
      unfold bwdE
      rw [dite_eq_right hfx, hsub, φ.symm_apply_apply, hN₂_fwd]
      change N₁ x • ((N₁ x)⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  have hright : ∀ y, fwdE (bwdE y) = y := fun y => by
    by_cases hy : N₂ y = 0
    · have hy0 : y = 0 := (hN₂_zero y).mp hy
      subst hy0
      have h0 : bwdE 0 = 0 := by simp [bwdE, (hN₂_zero 0).mpr rfl]
      rw [h0]
      simp [fwdE, (hN₁_zero 0).mpr rfl]
    · have hby : N₁ (bwdE y) ≠ 0 := by rwa [hN₁_bwd]
      let v : {z : E₂ | N₂ z = 1} := ⟨(N₂ y)⁻¹ • y, by
        change N₂ _ = 1
        rw [hN₂_smul (inv_nonneg.mpr (hN₂_nonneg y)), inv_mul_cancel₀ hy]⟩
      have hsub : (⟨(N₁ (bwdE y))⁻¹ • bwdE y, by
          change N₁ _ = 1
          rw [hN₁_smul (inv_nonneg.mpr (hN₁_nonneg _)), inv_mul_cancel₀ hby]⟩ :
          {x : E₁ | N₁ x = 1}) = φ.symm v := by
        apply Subtype.ext
        change (N₁ (bwdE y))⁻¹ • bwdE y = (φ.symm v).1
        rw [hN₁_bwd]
        have hbwdy : bwdE y = N₂ y • (φ.symm v).1 := by
          unfold bwdE; rw [dite_eq_right hy]
        rw [hbwdy, smul_smul, inv_mul_cancel₀ hy, one_smul]
      unfold fwdE
      rw [dite_eq_right hby, hsub, φ.apply_symm_apply, hN₁_bwd]
      change N₂ y • ((N₂ y)⁻¹ • y) = y
      rw [smul_smul, mul_inv_cancel₀ hy, one_smul]
  have hcont_fwd : Continuous fwdE := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : N₁ x = 0
    · have hx0 : x = 0 := (hN₁_zero x).mp hx
      subst hx0
      have h0 : fwdE 0 = 0 := by simp [fwdE, (hN₁_zero 0).mpr rfl]
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (a := fun z => |C₂| * N₁ z) (fun z => ?_) ?_
      · calc ‖fwdE z‖ ≤ C₂ * N₂ (fwdE z) := hC₂ (fwdE z)
          _ = C₂ * N₁ z := by rw [hN₂_fwd]
          _ ≤ |C₂| * N₁ z := mul_le_mul_of_nonneg_right (le_abs_self C₂) (hN₁_nonneg z)
      · have hlim : Tendsto (fun z : E₁ => |C₂| * N₁ z) (𝓝 0) (𝓝 (|C₂| * N₁ 0)) :=
          (continuous_const.mul hN₁_cont).continuousAt
        simpa [(hN₁_zero 0).mpr rfl] using hlim
    · have hopen : IsOpen ({z : E₁ | N₁ z ≠ 0}) := isOpen_ne.preimage hN₁_cont
      let U : Set E₁ := {z : E₁ | N₁ z ≠ 0}
      have hcontU : Continuous (fun z : U =>
          N₁ z.1 • (φ ⟨(N₁ z.1)⁻¹ • z.1, by
            change N₁ _ = 1
            rw [hN₁_smul (inv_nonneg.mpr (hN₁_nonneg z.1)), inv_mul_cancel₀ z.2]⟩).1) := by
        refine (hN₁_cont.comp continuous_subtype_val).smul ?_
        refine continuous_subtype_val.comp (φ.continuous.comp (continuous_induced_rng.mpr ?_))
        exact ((hN₁_cont.comp continuous_subtype_val).inv₀ fun z => z.2).smul continuous_subtype_val
      have hcontOn : ContinuousOn fwdE U := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcontU.congr fun z => ?_
        change N₁ z.1 • _ = fwdE z.1
        unfold fwdE
        rw [dite_eq_right z.2]
      exact hcontOn.continuousAt (hopen.mem_nhds hx)
  have hcont_bwd : Continuous bwdE := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : N₂ y = 0
    · have hy0 : y = 0 := (hN₂_zero y).mp hy
      subst hy0
      have h0 : bwdE 0 = 0 := by simp [bwdE, (hN₂_zero 0).mpr rfl]
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (a := fun z => |C₁| * N₂ z) (fun z => ?_) ?_
      · calc ‖bwdE z‖ ≤ C₁ * N₁ (bwdE z) := hC₁ (bwdE z)
          _ = C₁ * N₂ z := by rw [hN₁_bwd]
          _ ≤ |C₁| * N₂ z := mul_le_mul_of_nonneg_right (le_abs_self C₁) (hN₂_nonneg z)
      · have hlim : Tendsto (fun z : E₂ => |C₁| * N₂ z) (𝓝 0) (𝓝 (|C₁| * N₂ 0)) :=
          (continuous_const.mul hN₂_cont).continuousAt
        simpa [(hN₂_zero 0).mpr rfl] using hlim
    · have hopen : IsOpen ({z : E₂ | N₂ z ≠ 0}) := isOpen_ne.preimage hN₂_cont
      let U : Set E₂ := {z : E₂ | N₂ z ≠ 0}
      have hcontU : Continuous (fun z : U =>
          N₂ z.1 • (φ.symm ⟨(N₂ z.1)⁻¹ • z.1, by
            change N₂ _ = 1
            rw [hN₂_smul (inv_nonneg.mpr (hN₂_nonneg z.1)), inv_mul_cancel₀ z.2]⟩).1) := by
        refine (hN₂_cont.comp continuous_subtype_val).smul ?_
        refine continuous_subtype_val.comp (φ.symm.continuous.comp (continuous_induced_rng.mpr ?_))
        exact ((hN₂_cont.comp continuous_subtype_val).inv₀ fun z => z.2).smul continuous_subtype_val
      have hcontOn : ContinuousOn bwdE U := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine hcontU.congr fun z => ?_
        change N₂ z.1 • _ = bwdE z.1
        unfold bwdE
        rw [dite_eq_right z.2]
      exact hcontOn.continuousAt (hopen.mem_nhds hy)
  exact
    { toFun := fun x => ⟨fwdE x.1, by change N₂ (fwdE x.1) ≤ 1; rw [hN₂_fwd]; exact x.2⟩
      invFun := fun y => ⟨bwdE y.1, by change N₁ (bwdE y.1) ≤ 1; rw [hN₁_bwd]; exact y.2⟩
      left_inv := fun x => Subtype.ext (hleft x.1)
      right_inv := fun y => Subtype.ext (hright y.1)
      continuous_toFun := continuous_induced_rng.mpr (hcont_fwd.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr (hcont_bwd.comp continuous_subtype_val) }

lemma radialExtendHomeo_apply_unit
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (N₁ : E₁ → ℝ) (N₂ : E₂ → ℝ)
    (hN₁_cont : Continuous N₁) (hN₂_cont : Continuous N₂)
    (hN₁_nonneg : ∀ x, 0 ≤ N₁ x) (hN₂_nonneg : ∀ y, 0 ≤ N₂ y)
    (hN₁_zero : ∀ x, N₁ x = 0 ↔ x = 0) (hN₂_zero : ∀ y, N₂ y = 0 ↔ y = 0)
    (hN₁_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ x, N₁ (c • x) = c * N₁ x)
    (hN₂_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ y, N₂ (c • y) = c * N₂ y)
    (C₁ C₂ : ℝ) (hC₁ : ∀ x, ‖x‖ ≤ C₁ * N₁ x) (hC₂ : ∀ y, ‖y‖ ≤ C₂ * N₂ y)
    (φ : {x : E₁ | N₁ x = 1} ≃ₜ {y : E₂ | N₂ y = 1})
    (x : E₁) (hx1 : N₁ x = 1) :
    (radialExtendHomeo N₁ N₂ hN₁_cont hN₂_cont hN₁_nonneg hN₂_nonneg hN₁_zero hN₂_zero
      hN₁_smul hN₂_smul C₁ C₂ hC₁ hC₂ φ ⟨x, le_of_eq hx1⟩).1 = (φ ⟨x, hx1⟩).1 := by
  classical
  have hne : N₁ x ≠ 0 := by rw [hx1]; exact one_ne_zero
  let u : {z : E₁ | N₁ z = 1} := ⟨(N₁ x)⁻¹ • x, by
    change N₁ ((N₁ x)⁻¹ • x) = 1
    rw [hN₁_smul (inv_nonneg.mpr (hN₁_nonneg x)), inv_mul_cancel₀ hne]⟩
  have hEq : (radialExtendHomeo N₁ N₂ hN₁_cont hN₂_cont hN₁_nonneg hN₂_nonneg hN₁_zero hN₂_zero
      hN₁_smul hN₂_smul C₁ C₂ hC₁ hC₂ φ ⟨x, le_of_eq hx1⟩).1 = N₁ x • (φ u).1 := by
    change (if hx : N₁ x = 0 then (0 : E₂) else N₁ x • (φ _).1) = N₁ x • (φ u).1
    rw [dite_eq_right hne]
  rw [hEq, hx1, one_smul]
  exact congrArg (fun z => (φ z).1)
    (Subtype.ext (by change (N₁ x)⁻¹ • x = x; rw [hx1, inv_one, one_smul]))

lemma radialExtendHomeo_norm
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (N₁ : E₁ → ℝ) (N₂ : E₂ → ℝ)
    (hN₁_cont : Continuous N₁) (hN₂_cont : Continuous N₂)
    (hN₁_nonneg : ∀ x, 0 ≤ N₁ x) (hN₂_nonneg : ∀ y, 0 ≤ N₂ y)
    (hN₁_zero : ∀ x, N₁ x = 0 ↔ x = 0) (hN₂_zero : ∀ y, N₂ y = 0 ↔ y = 0)
    (hN₁_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ x, N₁ (c • x) = c * N₁ x)
    (hN₂_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ y, N₂ (c • y) = c * N₂ y)
    (C₁ C₂ : ℝ) (hC₁ : ∀ x, ‖x‖ ≤ C₁ * N₁ x) (hC₂ : ∀ y, ‖y‖ ≤ C₂ * N₂ y)
    (φ : {x : E₁ | N₁ x = 1} ≃ₜ {y : E₂ | N₂ y = 1})
    (x : {x : E₁ | N₁ x ≤ 1}) :
    N₂ (radialExtendHomeo N₁ N₂ hN₁_cont hN₂_cont hN₁_nonneg hN₂_nonneg hN₁_zero hN₂_zero
      hN₁_smul hN₂_smul C₁ C₂ hC₁ hC₂ φ x).1 = N₁ x.1 := by
  classical
  change N₂ (if hx : N₁ x.1 = 0 then (0 : E₂) else N₁ x.1 • (φ _).1) = N₁ x.1
  by_cases hx : N₁ x.1 = 0
  · rw [dite_eq_left hx, hx, (hN₂_zero 0).mpr rfl]
  · let u : {z : E₁ | N₁ z = 1} := ⟨(N₁ x.1)⁻¹ • x.1, by
      change N₁ ((N₁ x.1)⁻¹ • x.1) = 1
      rw [hN₁_smul (inv_nonneg.mpr (hN₁_nonneg x.1)), inv_mul_cancel₀ hx]⟩
    rw [dite_eq_right hx, hN₂_smul (hN₁_nonneg x.1)]
    have h1 : N₂ (φ u).1 = 1 := (φ u).2
    rw [h1, mul_one]

end SupNormAndCubeToBall

/-! ### Section 1B — Explicit Euclidean 4-Ball Decomposition `D² × D² = (D²_{1/2} × D²) ∪ (S¹ × D³)` -/

section EuclideanModel4BallDecomp

/-- Explicit Euclidean 4-ball model `B⁴ := D² × D² ⊆ Euc 2 × Euc 2`. -/
def eucB4 : Set (Euc 2 × Euc 2) := unitDisk 2 ×ˢ unitDisk 2

/-- Inner 4-ball `D²_{1/2} × D² ⊆ B⁴`. -/
def eucB4Inner : Set (Euc 2 × Euc 2) := Metric.closedBall (0 : Euc 2) (1 / 2) ×ˢ unitDisk 2

/-- Outer solid-torus-times-interval attaching region `Annulus_{1/2, 1} × D² ⊆ B⁴`. -/
def eucB4Outer : Set (Euc 2 × Euc 2) :=
  {p : Euc 2 × Euc 2 | 1 / 2 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}

/-- Common seam `S¹_{1/2} × D²` between `eucB4Inner` and `eucB4Outer`. -/
def eucB4Seam : Set (Euc 2 × Euc 2) := Metric.sphere (0 : Euc 2) (1 / 2) ×ˢ unitDisk 2

lemma eucB4_eq_inner_union_outer : eucB4 = eucB4Inner ∪ eucB4Outer := by
  ext ⟨u, v⟩
  simp only [eucB4, eucB4Inner, eucB4Outer, unitDisk, mem_prod, Metric.mem_closedBall,
    dist_zero_right, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hv⟩
    by_cases h : ‖u‖ ≤ 1 / 2
    · exact Or.inl ⟨h, hv⟩
    · exact Or.inr ⟨le_of_not_ge h, hu, hv⟩
  · rintro (⟨hu, hv⟩ | ⟨_, hu, hv⟩)
    · exact ⟨by linarith, hv⟩
    · exact ⟨hu, hv⟩

lemma eucB4_inner_inter_outer : eucB4Inner ∩ eucB4Outer = eucB4Seam := by
  ext ⟨u, v⟩
  simp only [eucB4Inner, eucB4Outer, eucB4Seam, unitDisk, mem_inter_iff, mem_prod,
    Metric.mem_closedBall, Metric.mem_sphere, dist_zero_right, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, hv⟩, ⟨h2, _, _⟩⟩
    exact ⟨le_antisymm h1 h2, hv⟩
  · rintro ⟨heq, hv⟩
    exact ⟨⟨le_of_eq heq, hv⟩, ⟨le_of_eq heq.symm, by linarith, hv⟩⟩

/-- Coordinate splitting `unitCube 2 × Icc (-1) 1 ≃ₜ unitCube 3`. -/
def cube2ProdIccHomeoCube3 : (unitCube 2 × Icc (-1 : ℝ) 1) ≃ₜ unitCube 3 where
  toFun p :=
    ⟨WithLp.toLp 2 ![p.1.1 0, p.1.1 1, p.2.1], by
      rw [unitCube, mem_ofPred_eq, supNorm_le_iff zero_le_one]
      intro i
      fin_cases i
      · exact abs_apply_le_supNorm p.1.1 0 |>.trans p.1.2
      · exact abs_apply_le_supNorm p.1.1 1 |>.trans p.1.2
      · exact abs_le.mpr p.2.2⟩
  invFun z :=
    (⟨WithLp.toLp 2 ![z.1 0, z.1 1], by
        rw [unitCube, mem_ofPred_eq, supNorm_le_iff zero_le_one]
        intro i
        fin_cases i
        · exact abs_apply_le_supNorm z.1 0 |>.trans z.2
        · exact abs_apply_le_supNorm z.1 1 |>.trans z.2⟩,
     ⟨z.1 2, abs_le.mp ((abs_apply_le_supNorm z.1 2).trans z.2)⟩)
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext; ext i; fin_cases i <;> rfl
    · apply Subtype.ext; rfl
  right_inv z := by
    apply Subtype.ext; ext i; fin_cases i <;> rfl
  continuous_toFun := by
    refine continuous_induced_rng.mpr ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst)
    · exact (PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_fst)
    · exact continuous_subtype_val.comp continuous_snd
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · refine continuous_induced_rng.mpr ?_
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val
    · exact continuous_induced_rng.mpr
        ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)

/-- Affine homeomorphism `Icc a b ≃ₜ Icc (-1 : ℝ) 1` for `a < b`. -/
def iccHomeoUnitIcc {a b : ℝ} (hab : a < b) : Icc a b ≃ₜ Icc (-1 : ℝ) 1 where
  toFun t := ⟨2 * (t.1 - a) / (b - a) - 1, by
    have hba : 0 < b - a := sub_pos.mpr hab
    constructor
    · have : 0 ≤ 2 * (t.1 - a) / (b - a) :=
        div_nonneg (by linarith [t.2.1]) (le_of_lt hba)
      linarith
    · have hle : 2 * (t.1 - a) / (b - a) ≤ 2 := by
        rw [div_le_iff₀ hba]; linarith [t.2.2]
      linarith⟩
  invFun s := ⟨a + (s.1 + 1) / 2 * (b - a), by
    have hba : 0 < b - a := sub_pos.mpr hab
    constructor
    · have : 0 ≤ (s.1 + 1) / 2 * (b - a) :=
        mul_nonneg (by linarith [s.2.1]) (le_of_lt hba)
      linarith
    · have hle : (s.1 + 1) / 2 ≤ 1 := by linarith [s.2.2]
      nlinarith⟩
  left_inv t := by
    apply Subtype.ext
    have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    field_simp [hba]; ring
  right_inv s := by
    apply Subtype.ext
    have hba : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    field_simp [hba]; ring
  continuous_toFun := continuous_induced_rng.mpr
    (((continuous_const.mul (continuous_subtype_val.sub continuous_const)).div_const _).sub
      continuous_const)
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_const.add (((continuous_subtype_val.add continuous_const).div_const 2).mul
      continuous_const))

/-- Inner 4-ball `eucB4Inner ≃ₜ unitDisk 2 × unitDisk 2`. -/
def eucB4InnerHomeo : eucB4Inner ≃ₜ (unitDisk 2 × unitDisk 2) where
  toFun p :=
    (⟨(2 : ℝ) • p.1.1, by
      rw [unitDisk, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : ‖p.1.1‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp p.2.1
      linarith⟩,
     ⟨p.1.2, p.2.2⟩)
  invFun q :=
    ⟨((1 / 2 : ℝ) • q.1.1, q.2.1),
      ⟨by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 : ‖q.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
        linarith, q.2.2⟩⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · change (1 / 2 : ℝ) • ((2 : ℝ) • p.1.1) = p.1.1
      rw [smul_smul]; norm_num
    · rfl
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      change (2 : ℝ) • ((1 / 2 : ℝ) • q.1.1) = q.1.1
      rw [smul_smul]; norm_num
    · rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_induced_rng.mpr ((continuous_fst.comp continuous_subtype_val).const_smul (2 : ℝ))
    · exact continuous_induced_rng.mpr (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr
    (((continuous_subtype_val.comp continuous_fst).const_smul (1 / 2 : ℝ)).prodMk
      (continuous_subtype_val.comp continuous_snd))

/-- Common seam `eucB4Seam ≃ₜ unitSphere 2 × unitDisk 2` (`S¹ × D²`). -/
def eucB4SeamHomeo : eucB4Seam ≃ₜ (unitSphere 2 × unitDisk 2) where
  toFun p :=
    (⟨(2 : ℝ) • p.1.1, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 : ‖p.1.1‖ = 1 / 2 := mem_sphere_zero_iff_norm.mp p.2.1
      linarith⟩,
     ⟨p.1.2, p.2.2⟩)
  invFun q :=
    ⟨((1 / 2 : ℝ) • q.1.1, q.2.1),
      ⟨by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have h1 : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
        linarith, q.2.2⟩⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext
    · change (1 / 2 : ℝ) • ((2 : ℝ) • p.1.1) = p.1.1
      rw [smul_smul]; norm_num
    · rfl
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      change (2 : ℝ) • ((1 / 2 : ℝ) • q.1.1) = q.1.1
      rw [smul_smul]; norm_num
    · rfl
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_induced_rng.mpr ((continuous_fst.comp continuous_subtype_val).const_smul (2 : ℝ))
    · exact continuous_induced_rng.mpr (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr
    (((continuous_subtype_val.comp continuous_fst).const_smul (1 / 2 : ℝ)).prodMk
      (continuous_subtype_val.comp continuous_snd))

/-- Outer annulus-times-disk `eucB4Outer ≃ₜ unitSphere 2 × unitDisk 3` (`S¹ × D³`). -/
def eucB4OuterHomeo : eucB4Outer ≃ₜ (unitSphere 2 × unitDisk 3) := by
  let ePolar : eucB4Outer ≃ₜ (unitSphere 2 × (unitDisk 2 × Icc (1 / 2 : ℝ) 1)) :=
    { toFun := fun p =>
        have hpos : 0 < ‖p.1.1‖ := lt_of_lt_of_le (by norm_num) p.2.1
        (⟨‖p.1.1‖⁻¹ • p.1.1, by
          rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ (ne_of_gt hpos)]⟩,
         (⟨p.1.2, by rw [unitDisk, mem_closedBall_zero_iff]; exact p.2.2.2⟩,
          ⟨‖p.1.1‖, p.2.1, p.2.2.1⟩))
      invFun := fun q =>
        ⟨(q.2.2.1 • q.1.1, q.2.1.1), by
          have hr : 0 < q.2.2.1 := lt_of_lt_of_le (by norm_num) q.2.2.2.1
          have hth : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
          have hnorm : ‖q.2.2.1 • q.1.1‖ = q.2.2.1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hth, mul_one]
          exact ⟨by rw [hnorm]; exact q.2.2.2.1, by rw [hnorm]; exact q.2.2.2.2,
            mem_closedBall_zero_iff.mp q.2.1.2⟩⟩
      left_inv := fun p => by
        have hpos : 0 < ‖p.1.1‖ := lt_of_lt_of_le (by norm_num) p.2.1
        apply Subtype.ext; apply Prod.ext
        · change ‖p.1.1‖ • (‖p.1.1‖⁻¹ • p.1.1) = p.1.1
          rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]
        · rfl
      right_inv := fun q => by
        have hr : 0 < q.2.2.1 := lt_of_lt_of_le (by norm_num) q.2.2.2.1
        have hth : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
        have hnorm : ‖q.2.2.1 • q.1.1‖ = q.2.2.1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hth, mul_one]
        apply Prod.ext
        · apply Subtype.ext
          change ‖q.2.2.1 • q.1.1‖⁻¹ • (q.2.2.1 • q.1.1) = q.1.1
          rw [hnorm, smul_smul, inv_mul_cancel₀ (ne_of_gt hr), one_smul]
        · apply Prod.ext
          · rfl
          · apply Subtype.ext; exact hnorm
      continuous_toFun := by
        refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
        · refine continuous_induced_rng.mpr ?_
          have hnorm_cont : Continuous (fun p : eucB4Outer => ‖p.1.1‖) :=
            continuous_norm.comp (continuous_fst.comp continuous_subtype_val)
          exact (hnorm_cont.inv₀ fun p => ne_of_gt (lt_of_lt_of_le (by norm_num) p.2.1)).smul
            (continuous_fst.comp continuous_subtype_val)
        · exact continuous_induced_rng.mpr (continuous_snd.comp continuous_subtype_val)
        · exact continuous_induced_rng.mpr
            (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.mpr
        (((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).smul
            (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))) }
  let eD3 : (unitDisk 2 × Icc (1 / 2 : ℝ) 1) ≃ₜ unitDisk 3 :=
    (((cubeHomeoDisk 2).symm.prodCongr (iccHomeoUnitIcc (by norm_num : (1 / 2 : ℝ) < 1))).trans
      cube2ProdIccHomeoCube3).trans (cubeHomeoDisk 3)
  exact ePolar.trans ((Homeomorph.refl (unitSphere 2)).prodCongr eD3)

/-- **Explicit Model 4-Ball Decomposition**:
`eucB4 = D² × D²` splits along `‖u‖ = 1/2` into inner 4-ball `D²_{1/2} × D² ≃ₜ D² × D²` and
outer attaching tube `Annulus × D² ≃ₜ S¹ × D³` meeting along `S¹ × D²`. -/
theorem model4Ball_decomp_homeo :
    eucB4 = eucB4Inner ∪ eucB4Outer ∧
    eucB4Inner ∩ eucB4Outer = eucB4Seam ∧
    Nonempty (eucB4Inner ≃ₜ (unitDisk 2 × unitDisk 2)) ∧
    Nonempty (eucB4Outer ≃ₜ (unitSphere 2 × unitDisk 3)) ∧
    Nonempty (eucB4Seam ≃ₜ (unitSphere 2 × unitDisk 2)) :=
  ⟨eucB4_eq_inner_union_outer, eucB4_inner_inter_outer,
    ⟨eucB4InnerHomeo⟩, ⟨eucB4OuterHomeo⟩, ⟨eucB4SeamHomeo⟩⟩

end EuclideanModel4BallDecomp

/-! ### Section 1C — Cube 5D Handle Pair `Q5 = ModelH2 ∪_{D²×D²} ModelH3` & Lens Homeomorphism -/

section CubeHandlePair5D

/-- Ambient 5D space `ℝ² × ℝ² × ℝ` for the exact coordinate handle-pair model. -/
abbrev P5 := Euc 2 × Euc 2 × ℝ

/-- Product sup-norm on `Euc 2 × Euc 2`. -/
def supNorm4 (p : Euc 2 × Euc 2) : ℝ := max (supNorm p.1) (supNorm p.2)

/-- Product sup-norm on `P5 = Euc 2 × Euc 2 × ℝ`. -/
def supNorm5 (q : P5) : ℝ := max (supNorm4 (q.1, q.2.1)) |q.2.2|

/-- Double-pyramid (biconvex lens) Minkowski gauge on `P5 = Euc 2 × Euc 2 × ℝ`. -/
def biLensNorm (q : P5) : ℝ := supNorm4 (q.1, q.2.1) + |q.2.2|

lemma supNorm4_nonneg (p : Euc 2 × Euc 2) : 0 ≤ supNorm4 p :=
  le_trans (supNorm_nonneg p.1) (le_max_left _ _)

lemma supNorm4_zero : supNorm4 (0 : Euc 2 × Euc 2) = 0 := by
  simp [supNorm4, supNorm_zero]

lemma supNorm4_eq_zero {p : Euc 2 × Euc 2} : supNorm4 p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h1 : supNorm p.1 ≤ 0 := (le_max_left _ _).trans (le_of_eq h)
    have h2 : supNorm p.2 ≤ 0 := (le_max_right _ _).trans (le_of_eq h)
    exact Prod.ext (supNorm_eq_zero.mp (le_antisymm h1 (supNorm_nonneg _)))
      (supNorm_eq_zero.mp (le_antisymm h2 (supNorm_nonneg _)))
  · rintro rfl; exact supNorm4_zero

lemma supNorm4_smul {c : ℝ} (hc : 0 ≤ c) (p : Euc 2 × Euc 2) :
    supNorm4 (c • p) = c * supNorm4 p := by
  change max (supNorm (c • p.1)) (supNorm (c • p.2)) = c * max (supNorm p.1) (supNorm p.2)
  rw [supNorm_smul, supNorm_smul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]

lemma continuous_supNorm4 : Continuous supNorm4 :=
  (continuous_supNorm.comp continuous_fst).max (continuous_supNorm.comp continuous_snd)

lemma norm_le_two_mul_supNorm4 (p : Euc 2 × Euc 2) : ‖p‖ ≤ 2 * supNorm4 p := by
  have hsqrt : Real.sqrt (2 : ℕ) ≤ 2 := by
    have h2 : ((2 : ℕ) : ℝ) ≤ 2 ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt h2).trans (by rw [Real.sqrt_sq (by norm_num)])
  have h1 : ‖p.1‖ ≤ 2 * supNorm4 p :=
    (norm_le_sqrt_mul_supNorm p.1).trans
      ((mul_le_mul_of_nonneg_right hsqrt (supNorm_nonneg p.1)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  have h2 : ‖p.2‖ ≤ 2 * supNorm4 p :=
    (norm_le_sqrt_mul_supNorm p.2).trans
      ((mul_le_mul_of_nonneg_right hsqrt (supNorm_nonneg p.2)).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  exact max_le h1 h2

lemma supNorm5_nonneg (q : P5) : 0 ≤ supNorm5 q :=
  le_trans (supNorm4_nonneg _) (le_max_left _ _)

lemma supNorm5_eq_zero {q : P5} : supNorm5 q = 0 ↔ q = 0 := by
  constructor
  · intro h
    have h1 : supNorm4 (q.1, q.2.1) = 0 :=
      le_antisymm ((le_max_left _ _).trans (le_of_eq h)) (supNorm4_nonneg _)
    have h2 : |q.2.2| = 0 :=
      le_antisymm ((le_max_right _ _).trans (le_of_eq h)) (abs_nonneg _)
    have hp : (q.1, q.2.1) = (0, 0) := supNorm4_eq_zero.mp h1
    have hq1 : q.1 = 0 := congrArg Prod.fst hp
    have hq2 : q.2.1 = 0 := congrArg Prod.snd hp
    exact Prod.ext hq1 (Prod.ext hq2 (abs_eq_zero.mp h2))
  · rintro rfl; simp [supNorm5, supNorm4, supNorm_zero]

lemma supNorm5_smul {c : ℝ} (hc : 0 ≤ c) (q : P5) : supNorm5 (c • q) = c * supNorm5 q := by
  change max (supNorm4 (c • (q.1, q.2.1))) |c * q.2.2| = c * max (supNorm4 (q.1, q.2.1)) |q.2.2|
  rw [supNorm4_smul hc, abs_mul, abs_of_nonneg hc, mul_max_of_nonneg _ _ hc]

lemma continuous_supNorm5 : Continuous supNorm5 :=
  (continuous_supNorm4.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).max
    (continuous_abs.comp (continuous_snd.comp continuous_snd))

lemma norm_le_two_mul_supNorm5 (q : P5) : ‖q‖ ≤ 2 * supNorm5 q := by
  have hp : ‖(q.1, q.2.1)‖ ≤ 2 * supNorm5 q :=
    (norm_le_two_mul_supNorm4 (q.1, q.2.1)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
  have hz : ‖q.2.2‖ ≤ 2 * supNorm5 q := by
    rw [Real.norm_eq_abs]
    have h1 : |q.2.2| ≤ supNorm5 q := le_max_right _ _
    linarith [supNorm5_nonneg q]
  exact max_le ((le_max_left ‖q.1‖ ‖q.2.1‖).trans hp)
    (max_le ((le_max_right ‖q.1‖ ‖q.2.1‖).trans hp) hz)

lemma biLensNorm_nonneg (q : P5) : 0 ≤ biLensNorm q :=
  add_nonneg (supNorm4_nonneg _) (abs_nonneg _)

lemma biLensNorm_eq_zero {q : P5} : biLensNorm q = 0 ↔ q = 0 := by
  constructor
  · intro h
    change supNorm4 (q.1, q.2.1) + |q.2.2| = 0 at h
    have h1 : supNorm4 (q.1, q.2.1) = 0 := by linarith [supNorm4_nonneg (q.1, q.2.1), abs_nonneg q.2.2]
    have h2 : |q.2.2| = 0 := by linarith [supNorm4_nonneg (q.1, q.2.1), abs_nonneg q.2.2]
    have hp : (q.1, q.2.1) = (0, 0) := supNorm4_eq_zero.mp h1
    have hq1 : q.1 = 0 := congrArg Prod.fst hp
    have hq2 : q.2.1 = 0 := congrArg Prod.snd hp
    exact Prod.ext hq1 (Prod.ext hq2 (abs_eq_zero.mp h2))
  · rintro rfl; simp [biLensNorm, supNorm4, supNorm_zero]

lemma biLensNorm_smul {c : ℝ} (hc : 0 ≤ c) (q : P5) : biLensNorm (c • q) = c * biLensNorm q := by
  change supNorm4 (c • (q.1, q.2.1)) + |c * q.2.2| = c * (supNorm4 (q.1, q.2.1) + |q.2.2|)
  rw [supNorm4_smul hc, abs_mul, abs_of_nonneg hc, mul_add]

lemma continuous_biLensNorm : Continuous biLensNorm :=
  (continuous_supNorm4.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).add
    (continuous_abs.comp (continuous_snd.comp continuous_snd))

lemma supNorm5_le_biLensNorm (q : P5) : supNorm5 q ≤ biLensNorm q :=
  max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (supNorm4_nonneg _))

lemma norm_le_two_mul_biLensNorm (q : P5) : ‖q‖ ≤ 2 * biLensNorm q :=
  (norm_le_two_mul_supNorm5 q).trans
    (mul_le_mul_of_nonneg_left (supNorm5_le_biLensNorm q) (by norm_num))

/-- Closed 4-cube `Q4 = [-1, 1]² × [-1, 1]²`. -/
def Q4 : Set (Euc 2 × Euc 2) := {p : Euc 2 × Euc 2 | supNorm4 p ≤ 1}

/-- Boundary 3-sphere `∂Q4 = {supNorm4 p = 1}`. -/
def Q4Bdry : Set (Euc 2 × Euc 2) := {p : Euc 2 × Euc 2 | supNorm4 p = 1}

/-- Open interior `int(Q4) = {supNorm4 p < 1}`. -/
def Q4Int : Set (Euc 2 × Euc 2) := {p : Euc 2 × Euc 2 | supNorm4 p < 1}

lemma isClosed_Q4 : IsClosed Q4 := isClosed_le continuous_supNorm4 continuous_const
lemma isOpen_Q4Int : IsOpen Q4Int := isOpen_lt continuous_supNorm4 continuous_const

lemma Q4_eq_prod : Q4 = unitCube 2 ×ˢ unitCube 2 := by
  ext ⟨u, v⟩
  simp [Q4, supNorm4, unitCube]

lemma isCompact_Q4 : IsCompact Q4 := by
  rw [Q4_eq_prod]
  exact (isCompact_unitCube 2).prod (isCompact_unitCube 2)

instance : CompactSpace Q4 := isCompact_iff_compactSpace.mp isCompact_Q4

/-- Exact radius-preserving homeomorphism `Q4 ≃ₜ eucB4`. -/
def modelB4HomeoEucB4 : Q4 ≃ₜ eucB4 where
  toFun p :=
    ⟨(cubeToDiskFun p.1.1, cubeToDiskFun p.1.2), by
      have hp : supNorm p.1.1 ≤ 1 ∧ supNorm p.1.2 ≤ 1 := max_le_iff.mp p.2
      exact ⟨by rw [unitDisk, Metric.mem_closedBall, dist_zero_right, norm_cubeToDiskFun]; exact hp.1,
        by rw [unitDisk, Metric.mem_closedBall, dist_zero_right, norm_cubeToDiskFun]; exact hp.2⟩⟩
  invFun q :=
    ⟨(diskToCubeFun q.1.1, diskToCubeFun q.1.2), by
      change max (supNorm (diskToCubeFun q.1.1)) (supNorm (diskToCubeFun q.1.2)) ≤ 1
      rw [supNorm_diskToCubeFun, supNorm_diskToCubeFun]
      exact max_le
        (by simpa [unitDisk, Metric.mem_closedBall, dist_zero_right] using q.2.1)
        (by simpa [unitDisk, Metric.mem_closedBall, dist_zero_right] using q.2.2)⟩
  left_inv p := Subtype.ext (Prod.ext (diskToCube_cubeToDisk p.1.1) (diskToCube_cubeToDisk p.1.2))
  right_inv q := Subtype.ext (Prod.ext (cubeToDisk_diskToCube q.1.1) (cubeToDisk_diskToCube q.1.2))
  continuous_toFun := continuous_induced_rng.mpr
    ((continuous_cubeToDiskFun.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_cubeToDiskFun.comp (continuous_snd.comp continuous_subtype_val)))
  continuous_invFun := continuous_induced_rng.mpr
    ((continuous_diskToCubeFun.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_diskToCubeFun.comp (continuous_snd.comp continuous_subtype_val)))

/-- Closed 5-cube `Q5 = [-1, 1]² × [-1, 1]² × [-1, 1]`. -/
def Q5 : Set P5 := {q : P5 | supNorm5 q ≤ 1}
def Q5Bdry : Set P5 := {q : P5 | supNorm5 q = 1}
def BiLens5 : Set P5 := {q : P5 | biLensNorm q ≤ 1}
def BiLens5Bdry : Set P5 := {q : P5 | biLensNorm q = 1}
def Lens5 : Set P5 := {q : P5 | 0 ≤ q.2.2 ∧ supNorm4 (q.1, q.2.1) + q.2.2 ≤ 1}

/-- Model 5D 2-handle `ModelH2 := [-1, 1]²_x × ([-1, 1]²_y × [-1, 1/3]_z) ≃ₜ D² × D³`. -/
def ModelH2 : Set P5 :=
  {q : P5 | supNorm q.1 ≤ 1 ∧ supNorm q.2.1 ≤ 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 ≤ 1 / 3}

/-- Model 5D 3-handle `ModelH3 := ([-1, 1]²_x × [1/3, 1]_z) × [-1, 1]²_y ≃ₜ D³ × D²`. -/
def ModelH3 : Set P5 :=
  {q : P5 | supNorm q.1 ≤ 1 ∧ supNorm q.2.1 ≤ 1 ∧ 1 / 3 ≤ q.2.2 ∧ q.2.2 ≤ 1}

lemma isCompact_ModelH2 : IsCompact ModelH2 := by
  have hEq : ModelH2 = unitCube 2 ×ˢ (unitCube 2 ×ˢ Icc (-1 : ℝ) (1 / 3)) := by
    ext ⟨x, y, z⟩; simp [ModelH2, unitCube, mem_prod, mem_Icc]
  rw [hEq]
  exact (isCompact_unitCube 2).prod ((isCompact_unitCube 2).prod isCompact_Icc)

lemma isCompact_ModelH3 : IsCompact ModelH3 := by
  have hEq : ModelH3 = unitCube 2 ×ˢ (unitCube 2 ×ˢ Icc (1 / 3 : ℝ) 1) := by
    ext ⟨x, y, z⟩; simp [ModelH3, unitCube, mem_prod, mem_Icc]
  rw [hEq]
  exact (isCompact_unitCube 2).prod ((isCompact_unitCube 2).prod isCompact_Icc)

instance : CompactSpace ModelH2 := isCompact_iff_compactSpace.mp isCompact_ModelH2
instance : CompactSpace ModelH3 := isCompact_iff_compactSpace.mp isCompact_ModelH3

lemma mem_Q5_iff {q : P5} :
    q ∈ Q5 ↔ supNorm q.1 ≤ 1 ∧ supNorm q.2.1 ≤ 1 ∧ -1 ≤ q.2.2 ∧ q.2.2 ≤ 1 := by
  simp only [Q5, mem_ofPred_eq, supNorm5, supNorm4, max_le_iff, abs_le, and_assoc]

lemma ModelH2_subset_Q5 : ModelH2 ⊆ Q5 := fun _ h =>
  mem_Q5_iff.mpr ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2]⟩

lemma ModelH3_subset_Q5 : ModelH3 ⊆ Q5 := fun _ h =>
  mem_Q5_iff.mpr ⟨h.1, h.2.1, by linarith [h.2.2.1], h.2.2.2⟩

lemma Q5_eq_ModelH2_union_ModelH3 : Q5 = ModelH2 ∪ ModelH3 := by
  ext ⟨x, y, z⟩
  simp only [mem_Q5_iff, mem_union, ModelH2, ModelH3, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hy, hz1, hz2⟩
    by_cases h : z ≤ 1 / 3
    · exact Or.inl ⟨hx, hy, hz1, h⟩
    · exact Or.inr ⟨hx, hy, le_of_not_ge h, hz2⟩
  · rintro (⟨hx, hy, hz1, hz2⟩ | ⟨hx, hy, hz1, hz2⟩)
    · exact ⟨hx, hy, hz1, by linarith⟩
    · exact ⟨hx, hy, by linarith, hz2⟩

/-- Explicit homeomorphism `ModelH2 ≃ₜ unitDisk 2 × unitDisk 3` (literal 5D 2-handle). -/
def modelH2HomeoDisk : ModelH2 ≃ₜ (unitDisk 2 × unitDisk 3) := by
  let e1 : ModelH2 ≃ₜ (unitCube 2 × (unitCube 2 × Icc (-1 : ℝ) (1 / 3))) :=
    { toFun := fun q => (⟨q.1.1, q.2.1⟩, (⟨q.1.2.1, q.2.2.1⟩, ⟨q.1.2.2, q.2.2.2.1, q.2.2.2.2⟩))
      invFun := fun p => ⟨(p.1.1, p.2.1.1, p.2.2.1), p.1.2, p.2.1.2, p.2.2.2.1, p.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
        · exact continuous_induced_rng.mpr (continuous_fst.comp continuous_subtype_val)
        · exact continuous_induced_rng.mpr
            (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
        · exact continuous_induced_rng.mpr
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.mpr
        ((continuous_subtype_val.comp continuous_fst).prodMk
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))) }
  let eD3 : (unitCube 2 × Icc (-1 : ℝ) (1 / 3)) ≃ₜ unitDisk 3 :=
    (((Homeomorph.refl (unitCube 2)).prodCongr
      (iccHomeoUnitIcc (by norm_num : (-1 : ℝ) < 1 / 3))).trans cube2ProdIccHomeoCube3).trans
      (cubeHomeoDisk 3)
  exact e1.trans ((cubeHomeoDisk 2).prodCongr eD3)

/-- Explicit homeomorphism `ModelH3 ≃ₜ unitDisk 3 × unitDisk 2` (literal 5D 3-handle). -/
def modelH3HomeoDisk : ModelH3 ≃ₜ (unitDisk 3 × unitDisk 2) := by
  let e1 : ModelH3 ≃ₜ ((unitCube 2 × Icc (1 / 3 : ℝ) 1) × unitCube 2) :=
    { toFun := fun q => ((⟨q.1.1, q.2.1⟩, ⟨q.1.2.2, q.2.2.2.1, q.2.2.2.2⟩), ⟨q.1.2.1, q.2.2.1⟩)
      invFun := fun p => ⟨(p.1.1.1, p.2.1, p.1.2.1), p.1.1.2, p.2.2, p.1.2.2.1, p.1.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_
        · exact continuous_induced_rng.mpr (continuous_fst.comp continuous_subtype_val)
        · exact continuous_induced_rng.mpr
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
        · exact continuous_induced_rng.mpr
            (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.mpr
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_subtype_val.comp continuous_snd).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))) }
  let eD3 : (unitCube 2 × Icc (1 / 3 : ℝ) 1) ≃ₜ unitDisk 3 :=
    (((Homeomorph.refl (unitCube 2)).prodCongr
      (iccHomeoUnitIcc (by norm_num : (1 / 3 : ℝ) < 1))).trans cube2ProdIccHomeoCube3).trans
      (cubeHomeoDisk 3)
  exact e1.trans (eD3.prodCongr (cubeHomeoDisk 2))

/-- Attaching region `S¹ × D³` of `ModelH2`. -/
def ModelA2 : Set P5 := {q : P5 | q ∈ ModelH2 ∧ supNorm q.1 = 1}

/-- Belt neighborhood `D² × S²` of `ModelH2`. -/
def ModelBelt2 : Set P5 :=
  {q : P5 | q ∈ ModelH2 ∧ (supNorm q.2.1 = 1 ∨ q.2.2 = -1 ∨ q.2.2 = 1 / 3)}

/-- Attaching region `S² × D²` of `ModelH3`. -/
def ModelAttach3 : Set P5 :=
  {q : P5 | q ∈ ModelH3 ∧ (supNorm q.1 = 1 ∨ q.2.2 = 1 / 3 ∨ q.2.2 = 1)}

/-- Northern hemisphere `D²_+ × D²` of `ModelAttach3` (attaching to the base 4-ball outside `A2`). -/
def ModelA3 : Set P5 := {q : P5 | q ∈ ModelH3 ∧ (supNorm q.1 = 1 ∨ q.2.2 = 1)}

/-- Belt neighborhood `D³ × S¹` of `ModelH3`. -/
def ModelBelt3 : Set P5 := {q : P5 | q ∈ ModelH3 ∧ supNorm q.2.1 = 1}

/-- Belt 2-sphere `{0} × S²` of `ModelH2`. -/
def beltSphereH2 : Set P5 :=
  {q : P5 | q ∈ ModelH2 ∧ q.1 = 0 ∧ (supNorm q.2.1 = 1 ∨ q.2.2 = -1 ∨ q.2.2 = 1 / 3)}

/-- Attaching 2-sphere `S² × {0}` of `ModelH3`. -/
def attachingSphereH3 : Set P5 :=
  {q : P5 | q ∈ ModelH3 ∧ q.2.1 = 0 ∧ (supNorm q.1 = 1 ∨ q.2.2 = 1 / 3 ∨ q.2.2 = 1)}

/-- **Exact Single Transverse Intersection of Model 2-Handle Belt & 3-Handle Attaching Spheres**:
`beltSphereH2 ∩ attachingSphereH3 = {(0, 0, 1/3)}`! -/
theorem modelCancel_belt_inter_attaching_singleton :
    beltSphereH2 ∩ attachingSphereH3 = {((0 : Euc 2), (0 : Euc 2), (1 / 3 : ℝ))} := by
  ext ⟨x, y, z⟩
  simp only [mem_inter_iff, beltSphereH2, attachingSphereH3, ModelH2, ModelH3, mem_ofPred_eq,
    mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨_, _, _, hz1⟩, hx0, _⟩, ⟨⟨_, _, hz2, _⟩, hy0, _⟩⟩
    exact ⟨hx0, hy0, le_antisymm hz1 hz2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨⟨⟨by simp [supNorm_zero], by simp [supNorm_zero], by norm_num, le_rfl⟩,
      rfl, Or.inr (Or.inr rfl)⟩,
      ⟨⟨by simp [supNorm_zero], by simp [supNorm_zero], le_rfl, by norm_num⟩,
      rfl, Or.inr (Or.inl rfl)⟩⟩

/-- Total attaching 4-ball face `B4Att = ModelA2 ∪ ModelA3 ⊂ ∂Q5`. -/
def B4Att : Set P5 := {q : P5 | q ∈ Q5 ∧ (supNorm q.1 = 1 ∨ q.2.2 = 1)}

/-- Total surgered top 4-ball face `B4Top ⊂ ∂Q5`. -/
def B4Top : Set P5 := {q : P5 | q ∈ Q5 ∧ (supNorm q.2.1 = 1 ∨ q.2.2 = -1)}

lemma Q5Bdry_eq_B4Att_union_B4Top : Q5Bdry = B4Att ∪ B4Top := by
  ext ⟨x, y, z⟩
  simp only [Q5Bdry, B4Att, B4Top, mem_union, mem_ofPred_eq, mem_Q5_iff, supNorm5, supNorm4]
  constructor
  · intro h
    have hle : max (max (supNorm x) (supNorm y)) |z| ≤ 1 := le_of_eq h
    have hx : supNorm x ≤ 1 := (le_max_left _ _).trans ((le_max_left _ _).trans hle)
    have hy : supNorm y ≤ 1 := (le_max_right _ _).trans ((le_max_left _ _).trans hle)
    have hz : -1 ≤ z ∧ z ≤ 1 := abs_le.mp ((le_max_right _ _).trans hle)
    rcases max_choice (max (supNorm x) (supNorm y)) |z| with h1 | h1
    · rw [h1] at h
      rcases max_choice (supNorm x) (supNorm y) with h2 | h2
      · rw [h2] at h; exact Or.inl ⟨⟨hx, hy, hz.1, hz.2⟩, Or.inl h⟩
      · rw [h2] at h; exact Or.inr ⟨⟨hx, hy, hz.1, hz.2⟩, Or.inl h⟩
    · rw [h1] at h
      rcases eq_or_eq_neg_of_abs_eq h with hz1 | hz1
      · exact Or.inl ⟨⟨hx, hy, hz.1, hz.2⟩, Or.inr hz1⟩
      · exact Or.inr ⟨⟨hx, hy, hz.1, hz.2⟩, Or.inr hz1⟩
  · rintro (⟨⟨hx, hy, hz1, hz2⟩, h | h⟩ | ⟨⟨hx, hy, hz1, hz2⟩, h | h⟩)
    · apply le_antisymm
      · exact max_le (max_le hx hy) (abs_le.mpr ⟨hz1, hz2⟩)
      · rw [← h]; exact (le_max_left _ _).trans (le_max_left _ _)
    · apply le_antisymm
      · exact max_le (max_le hx hy) (abs_le.mpr ⟨hz1, hz2⟩)
      · have : |z| = 1 := by rw [h]; norm_num
        rw [← this]; exact le_max_right _ _
    · apply le_antisymm
      · exact max_le (max_le hx hy) (abs_le.mpr ⟨hz1, hz2⟩)
      · rw [← h]; exact (le_max_right _ _).trans (le_max_left _ _)
    · apply le_antisymm
      · exact max_le (max_le hx hy) (abs_le.mpr ⟨hz1, hz2⟩)
      · have : |z| = 1 := by rw [h]; norm_num
        rw [← this]; exact le_max_right _ _

lemma mem_Q5Bdry_iff {q : P5} : q ∈ Q5Bdry ↔ q ∈ B4Att ∨ q ∈ B4Top := by
  rw [Q5Bdry_eq_B4Att_union_B4Top]; rfl

/-- Polynomial flattening map `B4Att → Q4`: `(x, y, z) ↦ (((5 - 3*z) / 8) • x, y)`. -/
def gAttFun (q : P5) : Euc 2 × Euc 2 := (((5 - 3 * q.2.2) / 8) • q.1, q.2.1)

/-- Explicit inverse `Q4 → B4Att`. -/
def gAttInv (p : Euc 2 × Euc 2) : P5 :=
  if supNorm p.1 ≤ 1 / 4 then ((4 : ℝ) • p.1, p.2, 1)
  else ((1 / supNorm p.1) • p.1, p.2, (5 - 8 * supNorm p.1) / 3)

/-- Homeomorphism `gAttHomeo : B4Att ≃ₜ Q4`, sending `ModelA2` onto `1/2 ≤ supNorm u ≤ 1` and
`ModelA3` onto `supNorm u ≤ 1/2`! -/
def gAttHomeo : B4Att ≃ₜ Q4 := by
  have hcont_inv : ContinuousOn gAttInv Q4 := by
    let S₁ : Set (Euc 2 × Euc 2) := {p | supNorm p.1 ≤ 1 / 4}
    let S₂ : Set (Euc 2 × Euc 2) := {p | 1 / 4 ≤ supNorm p.1}
    have hS₁_cl : IsClosed S₁ := isClosed_le (continuous_supNorm.comp continuous_fst) continuous_const
    have hS₂_cl : IsClosed S₂ := isClosed_le continuous_const (continuous_supNorm.comp continuous_fst)
    have hcov : Q4 ⊆ S₁ ∪ S₂ := fun p _ => le_total (supNorm p.1) (1 / 4)
    have hc1 : ContinuousOn gAttInv S₁ := by
      have hf : Continuous (fun p : Euc 2 × Euc 2 => ((4 : ℝ) • p.1, p.2, (1 : ℝ))) :=
        (continuous_fst.const_smul (4 : ℝ)).prodMk (continuous_snd.prodMk continuous_const)
      refine hf.continuousOn.congr fun p hp => ?_
      change supNorm p.1 ≤ 1 / 4 at hp
      change gAttInv p = ((4 : ℝ) • p.1, p.2, (1 : ℝ))
      unfold gAttInv; rw [ite_eq_left hp]
    have hc2 : ContinuousOn gAttInv S₂ := by
      have hf : ContinuousOn
          (fun p : Euc 2 × Euc 2 =>
            ((1 / supNorm p.1) • p.1, p.2, (5 - 8 * supNorm p.1) / 3)) S₂ := by
        refine ContinuousOn.prodMk ?_ (ContinuousOn.prodMk continuousOn_snd ?_)
        · exact (continuousOn_const.div (continuous_supNorm.comp continuous_fst).continuousOn
            fun p hp => by
              change (1 / 4 : ℝ) ≤ supNorm p.1 at hp
              change supNorm p.1 ≠ 0; linarith).smul continuousOn_fst
        · exact (continuousOn_const.sub
            (continuousOn_const.mul (continuous_supNorm.comp continuous_fst).continuousOn)).div_const 3
      refine hf.congr fun p hp => ?_
      change gAttInv p = ((1 / supNorm p.1) • p.1, p.2, (5 - 8 * supNorm p.1) / 3)
      unfold gAttInv
      by_cases hle : supNorm p.1 ≤ 1 / 4
      · have heq : supNorm p.1 = 1 / 4 := le_antisymm hle hp
        rw [ite_eq_left hle, heq]
        apply Prod.ext
        · norm_num
        · apply Prod.ext; rfl; norm_num
      · rw [ite_eq_right hle]
    exact (hc1.union_of_isClosed hc2 hS₁_cl hS₂_cl).mono hcov
  exact
    { toFun := fun q => ⟨gAttFun q.1, by
        have hq := mem_Q5_iff.mp q.2.1
        change max (supNorm (((5 - 3 * q.1.2.2) / 8) • q.1.1)) (supNorm q.1.2.1) ≤ 1
        rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.2])]
        exact max_le (by nlinarith [hq.1, hq.2.2.1, supNorm_nonneg q.1.1]) hq.2.1⟩
      invFun := fun p => ⟨gAttInv p.1, by
        have hp : supNorm p.1.1 ≤ 1 ∧ supNorm p.1.2 ≤ 1 := max_le_iff.mp p.2
        unfold gAttInv
        by_cases h : supNorm p.1.1 ≤ 1 / 4
        · rw [ite_eq_left h]
          refine ⟨mem_Q5_iff.mpr ⟨?_, hp.2, by norm_num, le_rfl⟩, Or.inr rfl⟩
          rw [supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
        · rw [ite_eq_right h]
          have hpos : 0 < supNorm p.1.1 := by linarith [not_le.mp h]
          have hsn1 : supNorm ((1 / supNorm p.1.1) • p.1.1) = 1 := by
            rw [supNorm_smul, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel (ne_of_gt hpos)]
          refine ⟨mem_Q5_iff.mpr ⟨le_of_eq hsn1, hp.2, by linarith [hp.1], by linarith [not_le.mp h]⟩,
            Or.inl hsn1⟩⟩
      left_inv := fun q => by
        apply Subtype.ext
        have hq := mem_Q5_iff.mp q.2.1
        change gAttInv (gAttFun q.1) = q.1
        unfold gAttInv gAttFun
        have hsn_u : supNorm (((5 - 3 * q.1.2.2) / 8) • q.1.1) =
            (5 - 3 * q.1.2.2) / 8 * supNorm q.1.1 := by
          rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.2])]
        by_cases hz : q.1.2.2 = 1
        · have hle : supNorm (((5 - 3 * q.1.2.2) / 8) • q.1.1) ≤ 1 / 4 := by
            rw [hsn_u, hz]; linarith [hq.1]
          rw [ite_eq_left hle]
          apply Prod.ext
          · change (4 : ℝ) • (((5 - 3 * q.1.2.2) / 8) • q.1.1) = q.1.1
            rw [hz, smul_smul]; norm_num
          · apply Prod.ext
            · rfl
            · exact hz.symm
        · have hx1 : supNorm q.1.1 = 1 := q.2.2.resolve_right hz
          have hgt : ¬ supNorm (((5 - 3 * q.1.2.2) / 8) • q.1.1) ≤ 1 / 4 := by
            rw [hsn_u, hx1, mul_one]
            have hzlt : q.1.2.2 < 1 := lt_of_le_of_ne hq.2.2.2 hz
            linarith
          rw [ite_eq_right hgt, hsn_u, hx1, mul_one]
          have hc : (5 - 3 * q.1.2.2) / 8 ≠ 0 := by linarith [hq.2.2.2]
          apply Prod.ext
          · rw [smul_smul, one_div_mul_cancel hc, one_smul]
          · apply Prod.ext
            · rfl
            · ring
      right_inv := fun p => by
        apply Subtype.ext
        change gAttFun (gAttInv p.1) = p.1
        unfold gAttInv gAttFun
        by_cases h : supNorm p.1.1 ≤ 1 / 4
        · rw [ite_eq_left h]
          apply Prod.ext
          · rw [smul_smul]; norm_num
          · rfl
        · rw [ite_eq_right h]
          have hpos : 0 < supNorm p.1.1 := by linarith [not_le.mp h]
          apply Prod.ext
          · rw [smul_smul]
            have hm : (5 - 3 * ((5 - 8 * supNorm p.1.1) / 3)) / 8 * (1 / supNorm p.1.1) = 1 := by
              field_simp [ne_of_gt hpos]; ring
            rw [hm, one_smul]
          · rfl
      continuous_toFun := continuous_induced_rng.mpr <|
        (((continuous_const.sub (continuous_const.mul
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).div_const 8).smul
          (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
      continuous_invFun := continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp hcont_inv) }

/-- Polynomial flattening map `B4Top → Q4`: `(x, y, z) ↦ (x, ((5 + 3*z) / 8) • y)`. -/
def gTopFun (q : P5) : Euc 2 × Euc 2 := (q.1, ((5 + 3 * q.2.2) / 8) • q.2.1)

/-- Explicit inverse `Q4 → B4Top`. -/
def gTopInv (p : Euc 2 × Euc 2) : P5 :=
  if supNorm p.2 ≤ 1 / 4 then (p.1, (4 : ℝ) • p.2, -1)
  else (p.1, (1 / supNorm p.2) • p.2, (8 * supNorm p.2 - 5) / 3)

/-- Homeomorphism `gTopHomeo : B4Top ≃ₜ Q4`. -/
def gTopHomeo : B4Top ≃ₜ Q4 := by
  have hcont_inv : ContinuousOn gTopInv Q4 := by
    let S₁ : Set (Euc 2 × Euc 2) := {p | supNorm p.2 ≤ 1 / 4}
    let S₂ : Set (Euc 2 × Euc 2) := {p | 1 / 4 ≤ supNorm p.2}
    have hS₁_cl : IsClosed S₁ := isClosed_le (continuous_supNorm.comp continuous_snd) continuous_const
    have hS₂_cl : IsClosed S₂ := isClosed_le continuous_const (continuous_supNorm.comp continuous_snd)
    have hcov : Q4 ⊆ S₁ ∪ S₂ := fun p _ => le_total (supNorm p.2) (1 / 4)
    have hc1 : ContinuousOn gTopInv S₁ := by
      have hf : Continuous (fun p : Euc 2 × Euc 2 => (p.1, (4 : ℝ) • p.2, (-1 : ℝ))) :=
        continuous_fst.prodMk ((continuous_snd.const_smul (4 : ℝ)).prodMk continuous_const)
      refine hf.continuousOn.congr fun p hp => ?_
      change supNorm p.2 ≤ 1 / 4 at hp
      change gTopInv p = (p.1, (4 : ℝ) • p.2, (-1 : ℝ))
      unfold gTopInv; rw [ite_eq_left hp]
    have hc2 : ContinuousOn gTopInv S₂ := by
      have hf : ContinuousOn
          (fun p : Euc 2 × Euc 2 =>
            (p.1, (1 / supNorm p.2) • p.2, (8 * supNorm p.2 - 5) / 3)) S₂ := by
        refine ContinuousOn.prodMk continuousOn_fst (ContinuousOn.prodMk ?_ ?_)
        · exact (continuousOn_const.div (continuous_supNorm.comp continuous_snd).continuousOn
            fun p hp => by
              change (1 / 4 : ℝ) ≤ supNorm p.2 at hp
              change supNorm p.2 ≠ 0; linarith).smul continuousOn_snd
        · exact ((continuousOn_const.mul
            (continuous_supNorm.comp continuous_snd).continuousOn).sub continuousOn_const).div_const 3
      refine hf.congr fun p hp => ?_
      change gTopInv p = (p.1, (1 / supNorm p.2) • p.2, (8 * supNorm p.2 - 5) / 3)
      unfold gTopInv
      by_cases hle : supNorm p.2 ≤ 1 / 4
      · have heq : supNorm p.2 = 1 / 4 := le_antisymm hle hp
        rw [ite_eq_left hle, heq]
        apply Prod.ext
        · rfl
        · apply Prod.ext; norm_num; norm_num
      · rw [ite_eq_right hle]
    exact (hc1.union_of_isClosed hc2 hS₁_cl hS₂_cl).mono hcov
  exact
    { toFun := fun q => ⟨gTopFun q.1, by
        have hq := mem_Q5_iff.mp q.2.1
        change max (supNorm q.1.1) (supNorm (((5 + 3 * q.1.2.2) / 8) • q.1.2.1)) ≤ 1
        rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.1])]
        exact max_le hq.1 (by nlinarith [hq.2.1, hq.2.2.2, supNorm_nonneg q.1.2.1])⟩
      invFun := fun p => ⟨gTopInv p.1, by
        have hp : supNorm p.1.1 ≤ 1 ∧ supNorm p.1.2 ≤ 1 := max_le_iff.mp p.2
        unfold gTopInv
        by_cases h : supNorm p.1.2 ≤ 1 / 4
        · rw [ite_eq_left h]
          refine ⟨mem_Q5_iff.mpr ⟨hp.1, ?_, le_rfl, by norm_num⟩, Or.inr rfl⟩
          rw [supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
        · rw [ite_eq_right h]
          have hpos : 0 < supNorm p.1.2 := by linarith [not_le.mp h]
          have hsn1 : supNorm ((1 / supNorm p.1.2) • p.1.2) = 1 := by
            rw [supNorm_smul, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_cancel (ne_of_gt hpos)]
          refine ⟨mem_Q5_iff.mpr ⟨hp.1, le_of_eq hsn1, by linarith [not_le.mp h], by linarith [hp.2]⟩,
            Or.inl hsn1⟩⟩
      left_inv := fun q => by
        apply Subtype.ext
        have hq := mem_Q5_iff.mp q.2.1
        change gTopInv (gTopFun q.1) = q.1
        unfold gTopInv gTopFun
        have hsn_v : supNorm (((5 + 3 * q.1.2.2) / 8) • q.1.2.1) =
            (5 + 3 * q.1.2.2) / 8 * supNorm q.1.2.1 := by
          rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.1])]
        by_cases hz : q.1.2.2 = -1
        · have hle : supNorm (((5 + 3 * q.1.2.2) / 8) • q.1.2.1) ≤ 1 / 4 := by
            rw [hsn_v, hz]; linarith [hq.2.1]
          rw [ite_eq_left hle]
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · change (4 : ℝ) • (((5 + 3 * q.1.2.2) / 8) • q.1.2.1) = q.1.2.1
              rw [hz, smul_smul]; norm_num
            · exact hz.symm
        · have hy1 : supNorm q.1.2.1 = 1 := q.2.2.resolve_right hz
          have hgt : ¬ supNorm (((5 + 3 * q.1.2.2) / 8) • q.1.2.1) ≤ 1 / 4 := by
            rw [hsn_v, hy1, mul_one]
            have hzgt : -1 < q.1.2.2 := lt_of_le_of_ne hq.2.2.1 (Ne.symm hz)
            linarith
          rw [ite_eq_right hgt, hsn_v, hy1, mul_one]
          have hc : (5 + 3 * q.1.2.2) / 8 ≠ 0 := by linarith [hq.2.2.1]
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rw [smul_smul, one_div_mul_cancel hc, one_smul]
            · ring
      right_inv := fun p => by
        apply Subtype.ext
        change gTopFun (gTopInv p.1) = p.1
        unfold gTopInv gTopFun
        by_cases h : supNorm p.1.2 ≤ 1 / 4
        · rw [ite_eq_left h]
          apply Prod.ext
          · rfl
          · rw [smul_smul]; norm_num
        · rw [ite_eq_right h]
          have hpos : 0 < supNorm p.1.2 := by linarith [not_le.mp h]
          apply Prod.ext
          · rfl
          · rw [smul_smul]
            have hm : (5 + 3 * ((8 * supNorm p.1.2 - 5) / 3)) / 8 * (1 / supNorm p.1.2) = 1 := by
              field_simp [ne_of_gt hpos]; ring
            rw [hm, one_smul]
      continuous_toFun := continuous_induced_rng.mpr <|
        (continuous_fst.comp continuous_subtype_val).prodMk
          (((continuous_const.add (continuous_const.mul
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))).div_const 8).smul
            (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
      continuous_invFun := continuous_induced_rng.mpr (continuousOn_iff_continuous_domRestrict.mp hcont_inv) }

/-- Equator transition map on `Q4Bdry` aligning `gTopFun` with `gAttFun` on `B4Att ∩ B4Top`. -/
def hMuBdryFun (p : Euc 2 × Euc 2) : Euc 2 × Euc 2 :=
  if supNorm p.2 ≤ 1 / 4 then (p.1, (4 : ℝ) • p.2)
  else if supNorm p.1 = 1 then (((5 / 4 : ℝ) - supNorm p.2) • p.1, (1 / supNorm p.2) • p.2)
  else ((1 / 4 : ℝ) • p.1, p.2)

/-- Exact inverse of `hMuBdryFun` on `Q4Bdry` (`Prod.swap ∘ hMuBdryFun ∘ Prod.swap`). -/
def hMuBdryInv (p : Euc 2 × Euc 2) : Euc 2 × Euc 2 :=
  Prod.swap (hMuBdryFun (Prod.swap p))

lemma hMuBdryFun_mem (p : Euc 2 × Euc 2) (hp : p ∈ Q4Bdry) : hMuBdryFun p ∈ Q4Bdry := by
  have hmax : max (supNorm p.1) (supNorm p.2) = 1 := hp
  have h1 : supNorm p.1 ≤ 1 := (le_max_left _ _).trans (le_of_eq hmax)
  have h2 : supNorm p.2 ≤ 1 := (le_max_right _ _).trans (le_of_eq hmax)
  unfold hMuBdryFun
  by_cases hc1 : supNorm p.2 ≤ 1 / 4
  · rw [ite_eq_left hc1]
    have hx1 : supNorm p.1 = 1 := by
      rcases max_choice (supNorm p.1) (supNorm p.2) with hm | hm
      · rw [hm] at hmax; exact hmax
      · rw [hm] at hmax; linarith
    change max (supNorm p.1) (supNorm ((4 : ℝ) • p.2)) = 1
    rw [hx1, supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact max_eq_left (by linarith)
  · rw [ite_eq_right hc1]
    have hpos2 : 0 < supNorm p.2 := by linarith [not_le.mp hc1]
    by_cases hc2 : supNorm p.1 = 1
    · rw [ite_eq_left hc2]
      change max (supNorm (((5 / 4 : ℝ) - supNorm p.2) • p.1))
        (supNorm ((1 / supNorm p.2) • p.2)) = 1
      rw [supNorm_smul, supNorm_smul, hc2, mul_one,
        abs_of_nonneg (by linarith : 0 ≤ (5 / 4 : ℝ) - supNorm p.2),
        abs_of_pos (one_div_pos.mpr hpos2), one_div_mul_cancel (ne_of_gt hpos2)]
      exact max_eq_right (by linarith [not_le.mp hc1])
    · rw [ite_eq_right hc2]
      have hy1 : supNorm p.2 = 1 := by
        rcases max_choice (supNorm p.1) (supNorm p.2) with hm | hm
        · rw [hm] at hmax; exact absurd hmax hc2
        · rw [hm] at hmax; exact hmax
      change max (supNorm ((1 / 4 : ℝ) • p.1)) (supNorm p.2) = 1
      rw [hy1, supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact max_eq_right (by linarith)

lemma hMuBdryInv_hMuBdryFun (p : Euc 2 × Euc 2) (hp : p ∈ Q4Bdry) :
    hMuBdryInv (hMuBdryFun p) = p := by
  have hmax : max (supNorm p.1) (supNorm p.2) = 1 := hp
  have h1 : supNorm p.1 ≤ 1 := (le_max_left _ _).trans (le_of_eq hmax)
  have h2 : supNorm p.2 ≤ 1 := (le_max_right _ _).trans (le_of_eq hmax)
  unfold hMuBdryInv hMuBdryFun
  by_cases hc1 : supNorm p.2 ≤ 1 / 4
  · rw [ite_eq_left hc1]
    have hx1 : supNorm p.1 = 1 := by
      rcases max_choice (supNorm p.1) (supNorm p.2) with hm | hm
      · rw [hm] at hmax; exact hmax
      · rw [hm] at hmax; linarith
    have hnot1 : ¬ supNorm p.1 ≤ 1 / 4 := by linarith
    dsimp only [Prod.swap]
    rw [ite_eq_right hnot1]
    by_cases h4 : supNorm ((4 : ℝ) • p.2) = 1
    · rw [ite_eq_left h4, hx1]
      have hp2 : supNorm p.2 = 1 / 4 := by
        rw [supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4; linarith
      apply Prod.ext
      · norm_num
      · rw [smul_smul]; norm_num
    · rw [ite_eq_right h4]
      apply Prod.ext
      · rfl
      · rw [smul_smul]; norm_num
  · rw [ite_eq_right hc1]
    have hgt : 1 / 4 < supNorm p.2 := not_le.mp hc1
    have hpos2 : 0 < supNorm p.2 := by linarith
    by_cases hc2 : supNorm p.1 = 1
    · rw [ite_eq_left hc2]
      dsimp only [Prod.swap]
      have hsn1 : supNorm (((5 / 4 : ℝ) - supNorm p.2) • p.1) = 5 / 4 - supNorm p.2 := by
        rw [supNorm_smul, hc2, mul_one, abs_of_nonneg (by linarith)]
      have hsn2 : supNorm ((1 / supNorm p.2) • p.2) = 1 := by
        rw [supNorm_smul, abs_of_pos (one_div_pos.mpr hpos2), one_div_mul_cancel (ne_of_gt hpos2)]
      by_cases hy1 : supNorm p.2 = 1
      · have hle : supNorm (((5 / 4 : ℝ) - supNorm p.2) • p.1) ≤ 1 / 4 := by
          rw [hsn1, hy1]; norm_num
        rw [ite_eq_left hle, hy1]
        apply Prod.ext
        · rw [smul_smul]; norm_num
        · norm_num
      · have hnot : ¬ supNorm (((5 / 4 : ℝ) - supNorm p.2) • p.1) ≤ 1 / 4 := by
          rw [hsn1]; have : supNorm p.2 < 1 := lt_of_le_of_ne h2 hy1; linarith
        rw [ite_eq_right hnot, ite_eq_left hsn2, hsn1]
        have hnz : (5 / 4 : ℝ) - supNorm p.2 ≠ 0 := by linarith
        apply Prod.ext
        · change (1 / (5 / 4 - supNorm p.2)) • ((5 / 4 - supNorm p.2) • p.1) = p.1
          rw [smul_smul, one_div_mul_cancel hnz, one_smul]
        · change ((5 / 4 - (5 / 4 - supNorm p.2)) • ((1 / supNorm p.2) • p.2)) = p.2
          rw [smul_smul]
          have hm : (5 / 4 - (5 / 4 - supNorm p.2)) * (1 / supNorm p.2) = 1 := by
            field_simp [ne_of_gt hpos2]; ring
          rw [hm, one_smul]
    · rw [ite_eq_right hc2]
      dsimp only [Prod.swap]
      have hle : supNorm ((1 / 4 : ℝ) • p.1) ≤ 1 / 4 := by
        rw [supNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith
      rw [ite_eq_left hle]
      apply Prod.ext
      · rw [smul_smul]; norm_num
      · rfl

lemma continuousOn_hMuBdryFun : ContinuousOn hMuBdryFun Q4Bdry := by
  let C₁ : Set (Euc 2 × Euc 2) := {p ∈ Q4Bdry | supNorm p.2 ≤ 1 / 4}
  let C₂ : Set (Euc 2 × Euc 2) := {p ∈ Q4Bdry | supNorm p.1 = 1 ∧ 1 / 4 ≤ supNorm p.2}
  let C₃ : Set (Euc 2 × Euc 2) := {p ∈ Q4Bdry | supNorm p.2 = 1}
  have hQ4B_cl : IsClosed Q4Bdry := isClosed_eq continuous_supNorm4 continuous_const
  have hC₁_cl : IsClosed C₁ :=
    hQ4B_cl.inter (isClosed_le (continuous_supNorm.comp continuous_snd) continuous_const)
  have hC₂_cl : IsClosed C₂ :=
    hQ4B_cl.inter ((isClosed_eq (continuous_supNorm.comp continuous_fst) continuous_const).inter
      (isClosed_le continuous_const (continuous_supNorm.comp continuous_snd)))
  have hC₃_cl : IsClosed C₃ :=
    hQ4B_cl.inter (isClosed_eq (continuous_supNorm.comp continuous_snd) continuous_const)
  have hcov : Q4Bdry ⊆ (C₁ ∪ C₂) ∪ C₃ := by
    intro p hp
    have hmax : max (supNorm p.1) (supNorm p.2) = 1 := hp
    by_cases hy1 : supNorm p.2 = 1
    · exact Or.inr ⟨hp, hy1⟩
    · have hx1 : supNorm p.1 = 1 := by
        rcases max_choice (supNorm p.1) (supNorm p.2) with hm | hm
        · rw [hm] at hmax; exact hmax
        · rw [hm] at hmax; exact absurd hmax hy1
      by_cases hle : supNorm p.2 ≤ 1 / 4
      · exact Or.inl (Or.inl ⟨hp, hle⟩)
      · exact Or.inl (Or.inr ⟨hp, hx1, le_of_not_ge hle⟩)
  have hc1 : ContinuousOn hMuBdryFun C₁ := by
    have hf : Continuous (fun p : Euc 2 × Euc 2 => (p.1, (4 : ℝ) • p.2)) :=
      continuous_fst.prodMk (continuous_snd.const_smul (4 : ℝ))
    refine hf.continuousOn.congr fun p hp => ?_
    unfold hMuBdryFun; rw [ite_eq_left hp.2]
  have hc2 : ContinuousOn hMuBdryFun C₂ := by
    have hf : ContinuousOn
        (fun p : Euc 2 × Euc 2 =>
          (((5 / 4 : ℝ) - supNorm p.2) • p.1, (1 / supNorm p.2) • p.2)) C₂ := by
      refine ContinuousOn.prodMk ?_ ?_
      · exact (continuousOn_const.sub (continuous_supNorm.comp continuous_snd).continuousOn).smul
          continuousOn_fst
      · exact (continuousOn_const.div (continuous_supNorm.comp continuous_snd).continuousOn
          fun p hp => by
            change supNorm p.2 ≠ 0; linarith [hp.2.2]).smul continuousOn_snd
    refine hf.congr fun p hp => ?_
    change hMuBdryFun p = (((5 / 4 : ℝ) - supNorm p.2) • p.1, (1 / supNorm p.2) • p.2)
    unfold hMuBdryFun
    by_cases hle : supNorm p.2 ≤ 1 / 4
    · have heq : supNorm p.2 = 1 / 4 := le_antisymm hle hp.2.2
      rw [ite_eq_left hle, heq]
      apply Prod.ext <;> norm_num
    · rw [ite_eq_right hle, ite_eq_left hp.2.1]
  have hc3 : ContinuousOn hMuBdryFun C₃ := by
    have hf : Continuous (fun p : Euc 2 × Euc 2 => ((1 / 4 : ℝ) • p.1, p.2)) :=
      (continuous_fst.const_smul (1 / 4 : ℝ)).prodMk continuous_snd
    refine hf.continuousOn.congr fun p hp => ?_
    unfold hMuBdryFun
    have hnot : ¬ supNorm p.2 ≤ 1 / 4 := by linarith [hp.2]
    rw [ite_eq_right hnot]
    by_cases hx1 : supNorm p.1 = 1
    · rw [ite_eq_left hx1, hp.2]
      apply Prod.ext <;> norm_num
    · rw [ite_eq_right hx1]
  exact ((hc1.union_of_isClosed hc2 hC₁_cl hC₂_cl).union_of_isClosed hc3 (hC₁_cl.union hC₂_cl)
    hC₃_cl).mono hcov

/-- Boundary self-homeomorphism `hMuBdryHomeo : Q4Bdry ≃ₜ Q4Bdry`. -/
def hMuBdryHomeo : Q4Bdry ≃ₜ Q4Bdry := by
  have hswap_mem : ∀ p : Euc 2 × Euc 2, p ∈ Q4Bdry → Prod.swap p ∈ Q4Bdry := fun p hp => by
    change max (supNorm p.2) (supNorm p.1) = 1
    rw [max_comm]; exact hp
  have hinv_cont : ContinuousOn hMuBdryInv Q4Bdry :=
    continuous_swap.continuousOn.comp
      (continuousOn_hMuBdryFun.comp continuous_swap.continuousOn hswap_mem)
      (fun _ _ => mem_univ _)
  exact
    { toFun := fun p => ⟨hMuBdryFun p.1, hMuBdryFun_mem p.1 p.2⟩
      invFun := fun p => ⟨hMuBdryInv p.1, hswap_mem _ (hMuBdryFun_mem _ (hswap_mem _ p.2))⟩
      left_inv := fun p => Subtype.ext (hMuBdryInv_hMuBdryFun p.1 p.2)
      right_inv := fun p => Subtype.ext <| by
        have h := hMuBdryInv_hMuBdryFun (Prod.swap p.1) (hswap_mem p.1 p.2)
        have h' := congrArg Prod.swap h
        simpa [hMuBdryInv, Prod.swap_swap] using h'
      continuous_toFun := continuous_induced_rng.mpr
        (continuousOn_iff_continuous_domRestrict.mp continuousOn_hMuBdryFun)
      continuous_invFun := continuous_induced_rng.mpr
        (continuousOn_iff_continuous_domRestrict.mp hinv_cont) }

/-- Radial extension `hMuHomeo : Q4 ≃ₜ Q4` of `hMuBdryHomeo`. -/
def hMuHomeo : Q4 ≃ₜ Q4 :=
  radialExtendHomeo supNorm4 supNorm4 continuous_supNorm4 continuous_supNorm4
    supNorm4_nonneg supNorm4_nonneg (fun _ => supNorm4_eq_zero) (fun _ => supNorm4_eq_zero)
    (fun hc => supNorm4_smul hc) (fun hc => supNorm4_smul hc)
    2 2 norm_le_two_mul_supNorm4 norm_le_two_mul_supNorm4 hMuBdryHomeo

/-- Aligned top-face homeomorphism `gTopAligned : B4Top ≃ₜ Q4` agreeing with `gAttHomeo` on the
equator `B4Att ∩ B4Top`! -/
def gTopAligned : B4Top ≃ₜ Q4 := gTopHomeo.trans hMuHomeo

lemma gAttFun_mem_Q4Bdry_of_inter {q : P5} (hAtt : q ∈ B4Att) (hTop : q ∈ B4Top) :
    gAttFun q ∈ Q4Bdry := by
  have hq := mem_Q5_iff.mp hAtt.1
  change max (supNorm (((5 - 3 * q.2.2) / 8) • q.1)) (supNorm q.2.1) = 1
  rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.2])]
  rcases hTop.2 with hy1 | hzm1
  · rw [hy1]
    exact max_eq_right (by nlinarith [hq.1, hq.2.2.1, supNorm_nonneg q.1])
  · have hx1 : supNorm q.1 = 1 := hAtt.2.resolve_right (by linarith)
    rw [hzm1, hx1]
    have h1 : (5 - 3 * (-1 : ℝ)) / 8 * 1 = 1 := by norm_num
    rw [h1]
    exact max_eq_left hq.2.1

lemma gTopFun_mem_Q4Bdry_of_inter {q : P5} (hAtt : q ∈ B4Att) (hTop : q ∈ B4Top) :
    gTopFun q ∈ Q4Bdry := by
  have hq := mem_Q5_iff.mp hAtt.1
  change max (supNorm q.1) (supNorm (((5 + 3 * q.2.2) / 8) • q.2.1)) = 1
  rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.1])]
  rcases hAtt.2 with hx1 | hz1
  · rw [hx1]
    exact max_eq_left (by nlinarith [hq.2.1, hq.2.2.2, supNorm_nonneg q.2.1])
  · have hy1 : supNorm q.2.1 = 1 := hTop.2.resolve_right (by linarith)
    rw [hz1, hy1]
    have h1 : (5 + 3 * (1 : ℝ)) / 8 * 1 = 1 := by norm_num
    rw [h1]
    exact max_eq_right hq.1

lemma gTopAligned_eq_gAtt_on_inter {q : P5} (hAtt : q ∈ B4Att) (hTop : q ∈ B4Top) :
    (gTopAligned ⟨q, hTop⟩).1 = (gAttHomeo ⟨q, hAtt⟩).1 := by
  have hq := mem_Q5_iff.mp hAtt.1
  have htop_bdry : supNorm4 (gTopFun q) = 1 := gTopFun_mem_Q4Bdry_of_inter hAtt hTop
  have hrad := radialExtendHomeo_apply_unit supNorm4 supNorm4 continuous_supNorm4 continuous_supNorm4
    supNorm4_nonneg supNorm4_nonneg (fun _ => supNorm4_eq_zero) (fun _ => supNorm4_eq_zero)
    (fun hc => supNorm4_smul hc) (fun hc => supNorm4_smul hc)
    2 2 norm_le_two_mul_supNorm4 norm_le_two_mul_supNorm4 hMuBdryHomeo (gTopFun q) htop_bdry
  change (hMuHomeo (gTopHomeo ⟨q, hTop⟩)).1 = gAttFun q
  have heq_sub : gTopHomeo ⟨q, hTop⟩ = ⟨gTopFun q, le_of_eq htop_bdry⟩ := rfl
  rw [heq_sub]
  change (radialExtendHomeo _ _ _ _ _ _ _ _ _ _ _ _ _ _ hMuBdryHomeo ⟨gTopFun q, le_of_eq htop_bdry⟩).1 = _
  rw [hrad]
  change hMuBdryFun (gTopFun q) = gAttFun q
  unfold hMuBdryFun gTopFun gAttFun
  have hsn_v : supNorm (((5 + 3 * q.2.2) / 8) • q.2.1) = (5 + 3 * q.2.2) / 8 * supNorm q.2.1 := by
    rw [supNorm_smul, abs_of_nonneg (by linarith [hq.2.2.1])]
  rcases hTop.2 with hy1 | hzm1
  · rcases hAtt.2 with hx1 | hz1
    · by_cases hzm : q.2.2 = -1
      · have hle : supNorm (((5 + 3 * q.2.2) / 8) • q.2.1) ≤ 1 / 4 := by
          rw [hsn_v, hzm, hy1]; norm_num
        rw [ite_eq_left hle, hzm]
        apply Prod.ext
        · norm_num
        · rw [smul_smul]; norm_num
      · have hgt : ¬ supNorm (((5 + 3 * q.2.2) / 8) • q.2.1) ≤ 1 / 4 := by
          rw [hsn_v, hy1, mul_one]
          have : -1 < q.2.2 := lt_of_le_of_ne hq.2.2.1 (Ne.symm hzm)
          linarith
        rw [ite_eq_right hgt, ite_eq_left hx1, hsn_v, hy1, mul_one]
        have hc : (5 + 3 * q.2.2) / 8 ≠ 0 := by linarith [hq.2.2.1]
        apply Prod.ext
        · change ((5 / 4 : ℝ) - (5 + 3 * q.2.2) / 8) • q.1 = ((5 - 3 * q.2.2) / 8) • q.1
          congr 1; ring
        · change (1 / ((5 + 3 * q.2.2) / 8)) • (((5 + 3 * q.2.2) / 8) • q.2.1) = q.2.1
          rw [smul_smul, one_div_mul_cancel hc, one_smul]
    · have hnot : ¬ supNorm (((5 + 3 * q.2.2) / 8) • q.2.1) ≤ 1 / 4 := by
        rw [hsn_v, hz1, hy1]; norm_num
      rw [ite_eq_right hnot]
      by_cases hx1 : supNorm q.1 = 1
      · rw [ite_eq_left hx1, hsn_v, hz1, hy1]
        apply Prod.ext
        · change ((5 / 4 : ℝ) - (5 + 3 * 1) / 8 * 1) • q.1 = ((5 - 3 * 1) / 8) • q.1
          congr 1; norm_num
        · change (1 / ((5 + 3 * 1) / 8 * 1)) • (((5 + 3 * 1) / 8) • q.2.1) = q.2.1
          rw [smul_smul]; norm_num
      · rw [ite_eq_right hx1, hz1]
        apply Prod.ext
        · congr 1; norm_num
        · norm_num
  · have hx1 : supNorm q.1 = 1 := hAtt.2.resolve_right (by linarith)
    have hle : supNorm (((5 + 3 * q.2.2) / 8) • q.2.1) ≤ 1 / 4 := by
      rw [hsn_v, hzm1]; linarith [hq.2.1]
    rw [ite_eq_left hle, hzm1]
    apply Prod.ext
    · norm_num
    · rw [smul_smul]; norm_num

/-- Boundary forward map `Q5Bdry → BiLens5Bdry` sending `B4Att` onto `{z ≤ 0}` and `B4Top` onto
`{z ≥ 0}`. -/
def phiBdryFwd (q : Q5Bdry) : BiLens5Bdry := by
  classical
  exact if hAtt : q.1 ∈ B4Att then
    let w := gAttHomeo ⟨q.1, hAtt⟩
    ⟨(w.1.1, w.1.2, -(1 - supNorm4 w.1)), by
      change supNorm4 w.1 + |-(1 - supNorm4 w.1)| = 1
      rw [abs_neg, abs_of_nonneg (sub_nonneg.mpr w.2)]; ring⟩
  else
    have hTop : q.1 ∈ B4Top := (mem_Q5Bdry_iff.mp q.2).resolve_left hAtt
    let w := gTopAligned ⟨q.1, hTop⟩
    ⟨(w.1.1, w.1.2, 1 - supNorm4 w.1), by
      change supNorm4 w.1 + |1 - supNorm4 w.1| = 1
      rw [abs_of_nonneg (sub_nonneg.mpr w.2)]; ring⟩

lemma phiBdryFwd_apply_B4Att (q : Q5Bdry) (hAtt : q.1 ∈ B4Att) :
    (phiBdryFwd q).1 = ((gAttHomeo ⟨q.1, hAtt⟩).1.1, (gAttHomeo ⟨q.1, hAtt⟩).1.2,
      -(1 - supNorm4 (gAttHomeo ⟨q.1, hAtt⟩).1)) := by
  classical
  simp only [phiBdryFwd, dite_eq_left hAtt]

lemma phiBdryFwd_apply_B4Top (q : Q5Bdry) (hTop : q.1 ∈ B4Top) :
    (phiBdryFwd q).1 = ((gTopAligned ⟨q.1, hTop⟩).1.1, (gTopAligned ⟨q.1, hTop⟩).1.2,
      1 - supNorm4 (gTopAligned ⟨q.1, hTop⟩).1) := by
  classical
  by_cases hAtt : q.1 ∈ B4Att
  · rw [phiBdryFwd_apply_B4Att q hAtt]
    have hEq : (gTopAligned ⟨q.1, hTop⟩).1 = (gAttHomeo ⟨q.1, hAtt⟩).1 :=
      gTopAligned_eq_gAtt_on_inter hAtt hTop
    have h1 : supNorm4 (gAttHomeo ⟨q.1, hAtt⟩).1 = 1 := gAttFun_mem_Q4Bdry_of_inter hAtt hTop
    rw [hEq, h1]
    exact Prod.ext rfl (Prod.ext rfl (by ring))
  · simp only [phiBdryFwd, dite_eq_right hAtt]

/-- Boundary homeomorphism `phiBdryHomeo : Q5Bdry ≃ₜ BiLens5Bdry` sending `B4Att` onto the southern
hemisphere `{z ≤ 0}` and `B4Top` onto the northern hemisphere `{z ≥ 0}` of `∂BiLens5`. -/
def phiBdryHomeo : Q5Bdry ≃ₜ BiLens5Bdry := by
  classical
  let bwd : BiLens5Bdry → Q5Bdry := fun r =>
    have hwQ4 : (r.1.1, r.1.2.1) ∈ Q4 := by
      have h : supNorm4 (r.1.1, r.1.2.1) + |r.1.2.2| = 1 := r.2
      change supNorm4 (r.1.1, r.1.2.1) ≤ 1
      linarith [abs_nonneg r.1.2.2]
    if hz : r.1.2.2 ≤ 0 then
      let q := gAttHomeo.symm ⟨(r.1.1, r.1.2.1), hwQ4⟩
      ⟨q.1, mem_Q5Bdry_iff.mpr (Or.inl q.2)⟩
    else
      let q := gTopAligned.symm ⟨(r.1.1, r.1.2.1), hwQ4⟩
      ⟨q.1, mem_Q5Bdry_iff.mpr (Or.inr q.2)⟩
  have hbwd_le : ∀ (r : BiLens5Bdry) (hw : (r.1.1, r.1.2.1) ∈ Q4) (_hz : r.1.2.2 ≤ 0),
      (bwd r).1 = (gAttHomeo.symm ⟨(r.1.1, r.1.2.1), hw⟩).1 := fun r hw hz => by
    simp only [bwd, dite_eq_left hz]
  have hbwd_ge : ∀ (r : BiLens5Bdry) (hw : (r.1.1, r.1.2.1) ∈ Q4) (hz : 0 ≤ r.1.2.2),
      (bwd r).1 = (gTopAligned.symm ⟨(r.1.1, r.1.2.1), hw⟩).1 := fun r hw hz => by
    by_cases hle : r.1.2.2 ≤ 0
    · have hz0 : r.1.2.2 = 0 := le_antisymm hle hz
      have hsn1 : supNorm4 (r.1.1, r.1.2.1) = 1 := by
        have h : supNorm4 (r.1.1, r.1.2.1) + |r.1.2.2| = 1 := r.2
        rw [hz0, abs_zero, add_zero] at h; exact h
      rw [hbwd_le r hw hle]
      let q := gAttHomeo.symm ⟨(r.1.1, r.1.2.1), hw⟩
      have hq_att : q.1 ∈ B4Att := q.2
      have hq_gAtt : gAttFun q.1 = (r.1.1, r.1.2.1) :=
        congrArg Subtype.val (gAttHomeo.apply_symm_apply ⟨(r.1.1, r.1.2.1), hw⟩)
      have hq_top : q.1 ∈ B4Top := by
        have hq5 := mem_Q5_iff.mp hq_att.1
        refine ⟨hq_att.1, ?_⟩
        have hmax : max (supNorm (((5 - 3 * q.1.2.2) / 8) • q.1.1)) (supNorm q.1.2.1) = 1 := by
          change supNorm4 (gAttFun q.1) = 1; rw [hq_gAtt]; exact hsn1
        rcases max_choice (supNorm (((5 - 3 * q.1.2.2) / 8) • q.1.1)) (supNorm q.1.2.1) with hm | hm
        · rw [hm, supNorm_smul, abs_of_nonneg (by linarith [hq5.2.2.2])] at hmax
          right
          have h53 : (5 - 3 * q.1.2.2) / 8 ≤ 1 := by linarith [hq5.2.2.1]
          nlinarith [hq5.1, supNorm_nonneg q.1.1]
        · rw [hm] at hmax; exact Or.inl hmax
      have hEq : gTopAligned ⟨q.1, hq_top⟩ = ⟨(r.1.1, r.1.2.1), hw⟩ := by
        apply Subtype.ext
        rw [gTopAligned_eq_gAtt_on_inter hq_att hq_top]
        exact hq_gAtt
      exact (congrArg Subtype.val (gTopAligned.symm_apply_eq.mpr hEq.symm)).symm
    · simp only [bwd, dite_eq_right hle]
  have hcont_fwd : Continuous phiBdryFwd := by
    let S₁ : Set Q5Bdry := {q | q.1 ∈ B4Att}
    let S₂ : Set Q5Bdry := {q | q.1 ∈ B4Top}
    have hB4Att_cl : IsClosed B4Att :=
      (isClosed_le continuous_supNorm5 continuous_const).inter
        ((isClosed_eq (continuous_supNorm.comp continuous_fst) continuous_const).union
          (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const))
    have hB4Top_cl : IsClosed B4Top :=
      (isClosed_le continuous_supNorm5 continuous_const).inter
        ((isClosed_eq (continuous_supNorm.comp (continuous_fst.comp continuous_snd)) continuous_const).union
          (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const))
    have hS₁_cl : IsClosed S₁ := hB4Att_cl.preimage continuous_subtype_val
    have hS₂_cl : IsClosed S₂ := hB4Top_cl.preimage continuous_subtype_val
    have hcov : (Set.univ : Set Q5Bdry) ⊆ S₁ ∪ S₂ := fun q _ => mem_Q5Bdry_iff.mp q.2
    have hc1 : ContinuousOn phiBdryFwd S₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_induced_rng.mpr ?_
      change Continuous (fun q : S₁ => (phiBdryFwd q.1).1)
      have hfun : (fun q : S₁ => (phiBdryFwd q.1).1) = fun q : S₁ =>
          let w := gAttHomeo ⟨q.1.1, q.2⟩
          (w.1.1, w.1.2, -(1 - supNorm4 w.1)) := funext fun q => phiBdryFwd_apply_B4Att q.1 q.2
      rw [hfun]
      have hsub1 : Continuous (fun q : S₁ => (⟨q.1.1, q.2⟩ : B4Att)) :=
        continuous_induced_rng.mpr
          (show Continuous (fun q : S₁ => (q.1.1 : P5)) from
            continuous_subtype_val.comp continuous_subtype_val)
      have hw : Continuous (fun q : S₁ => (gAttHomeo ⟨q.1.1, q.2⟩).1) :=
        continuous_subtype_val.comp (gAttHomeo.continuous.comp hsub1)
      exact (continuous_fst.comp hw).prodMk ((continuous_snd.comp hw).prodMk
        (continuous_const.sub (continuous_supNorm4.comp hw)).neg)
    have hc2 : ContinuousOn phiBdryFwd S₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_induced_rng.mpr ?_
      change Continuous (fun q : S₂ => (phiBdryFwd q.1).1)
      have hfun : (fun q : S₂ => (phiBdryFwd q.1).1) = fun q : S₂ =>
          let w := gTopAligned ⟨q.1.1, q.2⟩
          (w.1.1, w.1.2, 1 - supNorm4 w.1) := funext fun q => phiBdryFwd_apply_B4Top q.1 q.2
      rw [hfun]
      have hsub2 : Continuous (fun q : S₂ => (⟨q.1.1, q.2⟩ : B4Top)) :=
        continuous_induced_rng.mpr
          (show Continuous (fun q : S₂ => (q.1.1 : P5)) from
            continuous_subtype_val.comp continuous_subtype_val)
      have hw : Continuous (fun q : S₂ => (gTopAligned ⟨q.1.1, q.2⟩).1) :=
        continuous_subtype_val.comp (gTopAligned.continuous.comp hsub2)
      exact (continuous_fst.comp hw).prodMk ((continuous_snd.comp hw).prodMk
        (continuous_const.sub (continuous_supNorm4.comp hw)))
    exact continuousOn_univ.mp ((hc1.union_of_isClosed hc2 hS₁_cl hS₂_cl).mono hcov)
  have hcont_bwd : Continuous bwd := by
    let T₁ : Set BiLens5Bdry := {r | r.1.2.2 ≤ 0}
    let T₂ : Set BiLens5Bdry := {r | 0 ≤ r.1.2.2}
    have hT₁_cl : IsClosed T₁ :=
      isClosed_le (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
    have hT₂_cl : IsClosed T₂ :=
      isClosed_le continuous_const (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
    have hcov : (Set.univ : Set BiLens5Bdry) ⊆ T₁ ∪ T₂ := fun r _ => le_total r.1.2.2 0
    have hw_cont : Continuous (fun r : BiLens5Bdry =>
        (⟨(r.1.1, r.1.2.1), by
          have h : supNorm4 (r.1.1, r.1.2.1) + |r.1.2.2| = 1 := r.2
          change supNorm4 (r.1.1, r.1.2.1) ≤ 1; linarith [abs_nonneg r.1.2.2]⟩ : Q4)) :=
      continuous_induced_rng.mpr
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))
    have hc1 : ContinuousOn bwd T₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_induced_rng.mpr ?_
      change Continuous (fun r : T₁ => (bwd r.1).1)
      have hfun : (fun r : T₁ => (bwd r.1).1) = fun r : T₁ =>
          (gAttHomeo.symm ⟨(r.1.1.1, r.1.1.2.1), by
            have h : supNorm4 (r.1.1.1, r.1.1.2.1) + |r.1.1.2.2| = 1 := r.1.2
            change supNorm4 (r.1.1.1, r.1.1.2.1) ≤ 1; linarith [abs_nonneg r.1.1.2.2]⟩).1 :=
        funext fun r => hbwd_le r.1 _ r.2
      rw [hfun]
      exact continuous_subtype_val.comp (gAttHomeo.symm.continuous.comp
        (hw_cont.comp continuous_subtype_val))
    have hc2 : ContinuousOn bwd T₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_induced_rng.mpr ?_
      change Continuous (fun r : T₂ => (bwd r.1).1)
      have hfun : (fun r : T₂ => (bwd r.1).1) = fun r : T₂ =>
          (gTopAligned.symm ⟨(r.1.1.1, r.1.1.2.1), by
            have h : supNorm4 (r.1.1.1, r.1.1.2.1) + |r.1.1.2.2| = 1 := r.1.2
            change supNorm4 (r.1.1.1, r.1.1.2.1) ≤ 1; linarith [abs_nonneg r.1.1.2.2]⟩).1 :=
        funext fun r => hbwd_ge r.1 _ r.2
      rw [hfun]
      exact continuous_subtype_val.comp (gTopAligned.symm.continuous.comp
        (hw_cont.comp continuous_subtype_val))
    exact continuousOn_univ.mp ((hc1.union_of_isClosed hc2 hT₁_cl hT₂_cl).mono hcov)
  exact
    { toFun := phiBdryFwd
      invFun := bwd
      left_inv := fun q => by
        apply Subtype.ext
        rcases mem_Q5Bdry_iff.mp q.2 with hAtt | hTop
        · have h1 := phiBdryFwd_apply_B4Att q hAtt
          have hle : (phiBdryFwd q).1.2.2 ≤ 0 := by
            rw [h1]; dsimp only
            have hq4 : supNorm4 (gAttHomeo ⟨q.1, hAtt⟩).1 ≤ 1 := (gAttHomeo ⟨q.1, hAtt⟩).2
            linarith
          have hw : ((phiBdryFwd q).1.1, (phiBdryFwd q).1.2.1) = (gAttHomeo ⟨q.1, hAtt⟩).1 := by
            rw [h1]
          have hwQ4 : ((phiBdryFwd q).1.1, (phiBdryFwd q).1.2.1) ∈ Q4 :=
            hw ▸ (gAttHomeo ⟨q.1, hAtt⟩).2
          rw [hbwd_le (phiBdryFwd q) hwQ4 hle]
          have hsub : (⟨((phiBdryFwd q).1.1, (phiBdryFwd q).1.2.1), hwQ4⟩ : Q4) =
              gAttHomeo ⟨q.1, hAtt⟩ := Subtype.ext hw
          rw [hsub]
          exact congrArg Subtype.val (gAttHomeo.symm_apply_apply ⟨q.1, hAtt⟩)
        · have h1 := phiBdryFwd_apply_B4Top q hTop
          have hge : 0 ≤ (phiBdryFwd q).1.2.2 := by
            rw [h1]; dsimp only
            have hq4 : supNorm4 (gTopAligned ⟨q.1, hTop⟩).1 ≤ 1 := (gTopAligned ⟨q.1, hTop⟩).2
            linarith
          have hw : ((phiBdryFwd q).1.1, (phiBdryFwd q).1.2.1) = (gTopAligned ⟨q.1, hTop⟩).1 := by
            rw [h1]
          have hwQ4 : ((phiBdryFwd q).1.1, (phiBdryFwd q).1.2.1) ∈ Q4 :=
            hw ▸ (gTopAligned ⟨q.1, hTop⟩).2
          rw [hbwd_ge (phiBdryFwd q) hwQ4 hge]
          have hsub : (⟨((phiBdryFwd q).1.1, (phiBdryFwd q).1.2.1), hwQ4⟩ : Q4) =
              gTopAligned ⟨q.1, hTop⟩ := Subtype.ext hw
          rw [hsub]
          exact congrArg Subtype.val (gTopAligned.symm_apply_apply ⟨q.1, hTop⟩)
      right_inv := fun r => by
        apply Subtype.ext
        have hw : (r.1.1, r.1.2.1) ∈ Q4 := by
          have h : supNorm4 (r.1.1, r.1.2.1) + |r.1.2.2| = 1 := r.2
          change supNorm4 (r.1.1, r.1.2.1) ≤ 1; linarith [abs_nonneg r.1.2.2]
        by_cases hle : r.1.2.2 ≤ 0
        · have h1 := hbwd_le r hw hle
          have hAtt : (bwd r).1 ∈ B4Att := h1 ▸ (gAttHomeo.symm ⟨(r.1.1, r.1.2.1), hw⟩).2
          rw [phiBdryFwd_apply_B4Att (bwd r) hAtt]
          have hEq : gAttHomeo ⟨(bwd r).1, hAtt⟩ = ⟨(r.1.1, r.1.2.1), hw⟩ := by
            have hsub : (⟨(bwd r).1, hAtt⟩ : B4Att) = gAttHomeo.symm ⟨(r.1.1, r.1.2.1), hw⟩ :=
              Subtype.ext h1
            rw [hsub, gAttHomeo.apply_symm_apply]
          rw [hEq]
          have h : supNorm4 (r.1.1, r.1.2.1) + |r.1.2.2| = 1 := r.2
          rw [abs_of_nonpos hle] at h
          exact Prod.ext rfl (Prod.ext rfl (by linarith))
        · have hge : 0 ≤ r.1.2.2 := le_of_not_ge hle
          have h1 := hbwd_ge r hw hge
          have hTop : (bwd r).1 ∈ B4Top := h1 ▸ (gTopAligned.symm ⟨(r.1.1, r.1.2.1), hw⟩).2
          rw [phiBdryFwd_apply_B4Top (bwd r) hTop]
          have hEq : gTopAligned ⟨(bwd r).1, hTop⟩ = ⟨(r.1.1, r.1.2.1), hw⟩ := by
            have hsub : (⟨(bwd r).1, hTop⟩ : B4Top) = gTopAligned.symm ⟨(r.1.1, r.1.2.1), hw⟩ :=
              Subtype.ext h1
            rw [hsub, gTopAligned.apply_symm_apply]
          rw [hEq]
          have h : supNorm4 (r.1.1, r.1.2.1) + |r.1.2.2| = 1 := r.2
          rw [abs_of_nonneg hge] at h
          exact Prod.ext rfl (Prod.ext rfl (by linarith))
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_bwd }

lemma phiBdryHomeo_apply_B4Att (q : Q5Bdry) (hAtt : q.1 ∈ B4Att) :
    (phiBdryHomeo q).1 = ((gAttHomeo ⟨q.1, hAtt⟩).1.1, (gAttHomeo ⟨q.1, hAtt⟩).1.2,
      -(1 - supNorm4 (gAttHomeo ⟨q.1, hAtt⟩).1)) :=
  phiBdryFwd_apply_B4Att q hAtt

lemma phiBdryHomeo_apply_B4Top (q : Q5Bdry) (hTop : q.1 ∈ B4Top) :
    (phiBdryHomeo q).1 = ((gTopAligned ⟨q.1, hTop⟩).1.1, (gTopAligned ⟨q.1, hTop⟩).1.2,
      1 - supNorm4 (gTopAligned ⟨q.1, hTop⟩).1) :=
  phiBdryFwd_apply_B4Top q hTop

/-- Radial solid homeomorphism `phiSolidHomeo : Q5 ≃ₜ BiLens5`. -/
def phiSolidHomeo : Q5 ≃ₜ BiLens5 :=
  radialExtendHomeo supNorm5 biLensNorm continuous_supNorm5 continuous_biLensNorm
    supNorm5_nonneg biLensNorm_nonneg (fun _ => supNorm5_eq_zero) (fun _ => biLensNorm_eq_zero)
    (fun hc => supNorm5_smul hc) (fun hc => biLensNorm_smul hc)
    2 2 norm_le_two_mul_supNorm5 norm_le_two_mul_biLensNorm phiBdryHomeo

/-- Linear vertical shift `biLensToLensHomeo : BiLens5 ≃ₜ Lens5` flattening the southern hemisphere
of `BiLens5` onto the flat base `Q4 × {0}` and mapping the northern hemisphere onto the roof
`u = 1 - supNorm4 w`. -/
def biLensToLensHomeo : BiLens5 ≃ₜ Lens5 where
  toFun r :=
    ⟨(r.1.1, r.1.2.1, (r.1.2.2 + (1 - supNorm4 (r.1.1, r.1.2.1))) / 2), by
      have h : supNorm4 (r.1.1, r.1.2.1) + |r.1.2.2| ≤ 1 := r.2
      have habs : -r.1.2.2 ≤ 1 - supNorm4 (r.1.1, r.1.2.1) ∧
          r.1.2.2 ≤ 1 - supNorm4 (r.1.1, r.1.2.1) := by
        have := abs_le.mp (show |r.1.2.2| ≤ 1 - supNorm4 (r.1.1, r.1.2.1) by linarith)
        exact ⟨by linarith [this.1], this.2⟩
      exact ⟨by linarith, by linarith⟩⟩
  invFun s :=
    ⟨(s.1.1, s.1.2.1, 2 * s.1.2.2 - (1 - supNorm4 (s.1.1, s.1.2.1))), by
      change supNorm4 (s.1.1, s.1.2.1) + |2 * s.1.2.2 - (1 - supNorm4 (s.1.1, s.1.2.1))| ≤ 1
      have h0 : 0 ≤ s.1.2.2 := s.2.1
      have h1 : supNorm4 (s.1.1, s.1.2.1) + s.1.2.2 ≤ 1 := s.2.2
      have habs : |2 * s.1.2.2 - (1 - supNorm4 (s.1.1, s.1.2.1))| ≤
          1 - supNorm4 (s.1.1, s.1.2.1) := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith⟩
  left_inv r := Subtype.ext (Prod.ext rfl (Prod.ext rfl (by ring)))
  right_inv s := Subtype.ext (Prod.ext rfl (Prod.ext rfl (by ring)))
  continuous_toFun := continuous_induced_rng.mpr <|
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        (((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).add
          (continuous_const.sub (continuous_supNorm4.comp
            ((continuous_fst.comp continuous_subtype_val).prodMk
              (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))))).div_const 2))
  continuous_invFun := continuous_induced_rng.mpr <|
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        ((continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))).sub
          (continuous_const.sub (continuous_supNorm4.comp
            ((continuous_fst.comp continuous_subtype_val).prodMk
              (continuous_fst.comp (continuous_snd.comp continuous_subtype_val)))))))

/-- **Complete 5D Handle-Pair-to-Lens Homeomorphism (`eHandle : Q5 ≃ₜ Lens5`)**:
Maps the glued 5D cancelling handle pair `Q5 = ModelH2 ∪_{D² × D²} ModelH3` onto the 5D pyramid
lens `Lens5 = {(w, u) | 0 ≤ u ≤ 1 - supNorm4 w}`, flattening the total attaching face
`B4Att = ModelA2 ∪ ModelA3` onto `Q4 × {0}` via `gAttHomeo` and the total surgered top face
`B4Top` onto the roof `u = 1 - supNorm4 w` via `gTopAligned`! -/
def eHandle : Q5 ≃ₜ Lens5 := phiSolidHomeo.trans biLensToLensHomeo

lemma eHandle_on_B4Att {q : P5} (hAtt : q ∈ B4Att) :
    (eHandle ⟨q, hAtt.1⟩).1 = ((gAttHomeo ⟨q, hAtt⟩).1.1, (gAttHomeo ⟨q, hAtt⟩).1.2, 0) := by
  have hbdry : supNorm5 q = 1 := mem_Q5Bdry_iff.mpr (Or.inl hAtt)
  have hrad := radialExtendHomeo_apply_unit supNorm5 biLensNorm continuous_supNorm5 continuous_biLensNorm
    supNorm5_nonneg biLensNorm_nonneg (fun _ => supNorm5_eq_zero) (fun _ => biLensNorm_eq_zero)
    (fun hc => supNorm5_smul hc) (fun hc => biLensNorm_smul hc)
    2 2 norm_le_two_mul_supNorm5 norm_le_two_mul_biLensNorm phiBdryHomeo q hbdry
  have hphi : (phiSolidHomeo ⟨q, hAtt.1⟩).1 =
      ((gAttHomeo ⟨q, hAtt⟩).1.1, (gAttHomeo ⟨q, hAtt⟩).1.2,
        -(1 - supNorm4 (gAttHomeo ⟨q, hAtt⟩).1)) := by
    change (radialExtendHomeo _ _ _ _ _ _ _ _ _ _ _ _ _ _ phiBdryHomeo ⟨q, le_of_eq hbdry⟩).1 = _
    rw [hrad]
    exact phiBdryHomeo_apply_B4Att ⟨q, hbdry⟩ hAtt
  change ((phiSolidHomeo ⟨q, hAtt.1⟩).1.1, (phiSolidHomeo ⟨q, hAtt.1⟩).1.2.1,
    ((phiSolidHomeo ⟨q, hAtt.1⟩).1.2.2 + (1 - supNorm4 ((phiSolidHomeo ⟨q, hAtt.1⟩).1.1,
      (phiSolidHomeo ⟨q, hAtt.1⟩).1.2.1))) / 2) = _
  rw [hphi]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

lemma eHandle_on_B4Top {q : P5} (hTop : q ∈ B4Top) :
    (eHandle ⟨q, hTop.1⟩).1 = ((gTopAligned ⟨q, hTop⟩).1.1, (gTopAligned ⟨q, hTop⟩).1.2,
      1 - supNorm4 (gTopAligned ⟨q, hTop⟩).1) := by
  have hbdry : supNorm5 q = 1 := mem_Q5Bdry_iff.mpr (Or.inr hTop)
  have hrad := radialExtendHomeo_apply_unit supNorm5 biLensNorm continuous_supNorm5 continuous_biLensNorm
    supNorm5_nonneg biLensNorm_nonneg (fun _ => supNorm5_eq_zero) (fun _ => biLensNorm_eq_zero)
    (fun hc => supNorm5_smul hc) (fun hc => biLensNorm_smul hc)
    2 2 norm_le_two_mul_supNorm5 norm_le_two_mul_biLensNorm phiBdryHomeo q hbdry
  have hphi : (phiSolidHomeo ⟨q, hTop.1⟩).1 =
      ((gTopAligned ⟨q, hTop⟩).1.1, (gTopAligned ⟨q, hTop⟩).1.2,
        1 - supNorm4 (gTopAligned ⟨q, hTop⟩).1) := by
    change (radialExtendHomeo _ _ _ _ _ _ _ _ _ _ _ _ _ _ phiBdryHomeo ⟨q, le_of_eq hbdry⟩).1 = _
    rw [hrad]
    exact phiBdryHomeo_apply_B4Top ⟨q, hbdry⟩ hTop
  change ((phiSolidHomeo ⟨q, hTop.1⟩).1.1, (phiSolidHomeo ⟨q, hTop.1⟩).1.2.1,
    ((phiSolidHomeo ⟨q, hTop.1⟩).1.2.2 + (1 - supNorm4 ((phiSolidHomeo ⟨q, hTop.1⟩).1.1,
      (phiSolidHomeo ⟨q, hTop.1⟩).1.2.1))) / 2) = _
  rw [hphi]
  exact Prod.ext rfl (Prod.ext rfl (by ring))

lemma eHandle_snd_eq_zero_iff (q : Q5) : (eHandle q).1.2.2 = 0 ↔ q.1 ∈ B4Att := by
  constructor
  · intro hz0
    set r := phiSolidHomeo q
    have hr_s : r.1.2.2 = -(1 - supNorm4 (r.1.1, r.1.2.1)) := by
      change (r.1.2.2 + (1 - supNorm4 (r.1.1, r.1.2.1))) / 2 = 0 at hz0
      linarith
    have hnorm : biLensNorm r.1 = 1 := by
      have hw : supNorm4 (r.1.1, r.1.2.1) ≤ 1 := by
        have h : supNorm4 (r.1.1, r.1.2.1) + |r.1.2.2| ≤ 1 := r.2
        linarith [abs_nonneg r.1.2.2]
      change supNorm4 (r.1.1, r.1.2.1) + |r.1.2.2| = 1
      rw [hr_s, abs_neg, abs_of_nonneg (sub_nonneg.mpr hw)]; ring
    have hq_bdry : supNorm5 q.1 = 1 := by
      have hn := radialExtendHomeo_norm supNorm5 biLensNorm continuous_supNorm5 continuous_biLensNorm
        supNorm5_nonneg biLensNorm_nonneg (fun _ => supNorm5_eq_zero) (fun _ => biLensNorm_eq_zero)
        (fun hc => supNorm5_smul hc) (fun hc => biLensNorm_smul hc)
        2 2 norm_le_two_mul_supNorm5 norm_le_two_mul_biLensNorm phiBdryHomeo q
      change biLensNorm r.1 = supNorm5 q.1 at hn
      linarith
    have hrad := radialExtendHomeo_apply_unit supNorm5 biLensNorm continuous_supNorm5 continuous_biLensNorm
      supNorm5_nonneg biLensNorm_nonneg (fun _ => supNorm5_eq_zero) (fun _ => biLensNorm_eq_zero)
      (fun hc => supNorm5_smul hc) (fun hc => biLensNorm_smul hc)
      2 2 norm_le_two_mul_supNorm5 norm_le_two_mul_biLensNorm phiBdryHomeo q.1 hq_bdry
    rcases mem_Q5Bdry_iff.mp hq_bdry with hAtt | hTop
    · exact hAtt
    · by_contra hnotAtt
      have hr_eq : r.1 = ((gTopAligned ⟨q.1, hTop⟩).1.1, (gTopAligned ⟨q.1, hTop⟩).1.2,
          1 - supNorm4 (gTopAligned ⟨q.1, hTop⟩).1) :=
        hrad.trans (phiBdryHomeo_apply_B4Top ⟨q.1, hq_bdry⟩ hTop)
      have h1 : supNorm4 (gTopAligned ⟨q.1, hTop⟩).1 = 1 := by
        rw [hr_eq] at hr_s
        dsimp only at hr_s
        linarith
      have htop_sn : supNorm4 (gTopHomeo ⟨q.1, hTop⟩).1 = 1 := by
        have hn := radialExtendHomeo_norm supNorm4 supNorm4 continuous_supNorm4 continuous_supNorm4
          supNorm4_nonneg supNorm4_nonneg (fun _ => supNorm4_eq_zero) (fun _ => supNorm4_eq_zero)
          (fun hc => supNorm4_smul hc) (fun hc => supNorm4_smul hc)
          2 2 norm_le_two_mul_supNorm4 norm_le_two_mul_supNorm4 hMuBdryHomeo (gTopHomeo ⟨q.1, hTop⟩)
        change supNorm4 (gTopAligned ⟨q.1, hTop⟩).1 = supNorm4 (gTopHomeo ⟨q.1, hTop⟩).1 at hn
        linarith
      have hq5 := mem_Q5_iff.mp q.2
      have hmax : max (supNorm q.1.1) (supNorm (((5 + 3 * q.1.2.2) / 8) • q.1.2.1)) = 1 := htop_sn
      rcases max_choice (supNorm q.1.1) (supNorm (((5 + 3 * q.1.2.2) / 8) • q.1.2.1)) with hm | hm
      · rw [hm] at hmax; exact hnotAtt ⟨q.2, Or.inl hmax⟩
      · rw [hm, supNorm_smul, abs_of_nonneg (by linarith [hq5.2.2.1])] at hmax
        have h53 : (5 + 3 * q.1.2.2) / 8 ≤ 1 := by linarith [hq5.2.2.2]
        have hz1 : q.1.2.2 = 1 := by nlinarith [hq5.2.1, supNorm_nonneg q.1.2.1]
        exact hnotAtt ⟨q.2, Or.inr hz1⟩
  · intro hAtt
    have h := eHandle_on_B4Att hAtt
    exact congrArg (fun p : P5 => p.2.2) h

lemma eHandle_on_roof_iff (q : Q5) :
    (eHandle q).1.2.2 = 1 - supNorm4 ((eHandle q).1.1, (eHandle q).1.2.1) ↔ q.1 ∈ B4Top := by
  constructor
  · intro hroof
    set r := phiSolidHomeo q
    have hr_s : r.1.2.2 = 1 - supNorm4 (r.1.1, r.1.2.1) := by
      change (r.1.2.2 + (1 - supNorm4 (r.1.1, r.1.2.1))) / 2 =
        1 - supNorm4 (r.1.1, r.1.2.1) at hroof
      linarith
    have hnorm : biLensNorm r.1 = 1 := by
      have hw : supNorm4 (r.1.1, r.1.2.1) ≤ 1 := by
        have h : supNorm4 (r.1.1, r.1.2.1) + |r.1.2.2| ≤ 1 := r.2
        linarith [abs_nonneg r.1.2.2]
      change supNorm4 (r.1.1, r.1.2.1) + |r.1.2.2| = 1
      rw [hr_s, abs_of_nonneg (sub_nonneg.mpr hw)]; ring
    have hq_bdry : supNorm5 q.1 = 1 := by
      have hn := radialExtendHomeo_norm supNorm5 biLensNorm continuous_supNorm5 continuous_biLensNorm
        supNorm5_nonneg biLensNorm_nonneg (fun _ => supNorm5_eq_zero) (fun _ => biLensNorm_eq_zero)
        (fun hc => supNorm5_smul hc) (fun hc => biLensNorm_smul hc)
        2 2 norm_le_two_mul_supNorm5 norm_le_two_mul_biLensNorm phiBdryHomeo q
      change biLensNorm r.1 = supNorm5 q.1 at hn
      linarith
    have hrad := radialExtendHomeo_apply_unit supNorm5 biLensNorm continuous_supNorm5 continuous_biLensNorm
      supNorm5_nonneg biLensNorm_nonneg (fun _ => supNorm5_eq_zero) (fun _ => biLensNorm_eq_zero)
      (fun hc => supNorm5_smul hc) (fun hc => biLensNorm_smul hc)
      2 2 norm_le_two_mul_supNorm5 norm_le_two_mul_biLensNorm phiBdryHomeo q.1 hq_bdry
    rcases mem_Q5Bdry_iff.mp hq_bdry with hAtt | hTop
    · by_contra hnotTop
      have hr_eq : r.1 = ((gAttHomeo ⟨q.1, hAtt⟩).1.1, (gAttHomeo ⟨q.1, hAtt⟩).1.2,
          -(1 - supNorm4 (gAttHomeo ⟨q.1, hAtt⟩).1)) :=
        hrad.trans (phiBdryHomeo_apply_B4Att ⟨q.1, hq_bdry⟩ hAtt)
      have h1 : supNorm4 (gAttHomeo ⟨q.1, hAtt⟩).1 = 1 := by
        rw [hr_eq] at hr_s; dsimp only at hr_s; linarith
      have hq5 := mem_Q5_iff.mp q.2
      have hmax : max (supNorm (((5 - 3 * q.1.2.2) / 8) • q.1.1)) (supNorm q.1.2.1) = 1 := h1
      rcases max_choice (supNorm (((5 - 3 * q.1.2.2) / 8) • q.1.1)) (supNorm q.1.2.1) with hm | hm
      · rw [hm, supNorm_smul, abs_of_nonneg (by linarith [hq5.2.2.2])] at hmax
        have h53 : (5 - 3 * q.1.2.2) / 8 ≤ 1 := by linarith [hq5.2.2.1]
        have hzm1 : q.1.2.2 = -1 := by nlinarith [hq5.1, supNorm_nonneg q.1.1]
        exact hnotTop ⟨q.2, Or.inr hzm1⟩
      · rw [hm] at hmax; exact hnotTop ⟨q.2, Or.inl hmax⟩
    · exact hTop
  · intro hTop
    have h := eHandle_on_B4Top hTop
    rw [h]

end CubeHandlePair5D

/-! ### Section 1D — Glued Compact Quotient `ModelCancel23Pair5D` & Cancellation Homeomorphism -/

section ModelCancel23Pair5DSection

/-- Roof height function `hRoof w = 1/3 + (1/3) * max(0, 1 - 2 * supNorm4 w)` separating the
embedded handle-pair lens from the upper collar inside `Q4 × [0, 1]`. -/
def hRoof (w : Euc 2 × Euc 2) : ℝ :=
  1 / 3 + (1 / 3) * max 0 (1 - 2 * supNorm4 w)

lemma continuous_hRoof : Continuous hRoof :=
  continuous_const.add (continuous_const.mul
    (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_supNorm4))))

lemma hRoof_ge_third (w : Euc 2 × Euc 2) : 1 / 3 ≤ hRoof w := by
  unfold hRoof; linarith [le_max_left (0 : ℝ) (1 - 2 * supNorm4 w)]

lemma hRoof_le_two_thirds (w : Euc 2 × Euc 2) : hRoof w ≤ 2 / 3 := by
  unfold hRoof
  have hle : max (0 : ℝ) (1 - 2 * supNorm4 w) ≤ 1 :=
    max_le (by norm_num) (by linarith [supNorm4_nonneg w])
  linarith

lemma hRoof_eq_third_of_ge_half {w : Euc 2 × Euc 2} (hw : 1 / 2 ≤ supNorm4 w) :
    hRoof w = 1 / 3 := by
  unfold hRoof
  rw [max_eq_left (by linarith)]
  ring

lemma hRoof_scaleHalf (w : Euc 2 × Euc 2) (hw : w ∈ Q4) :
    hRoof ((1 / 2 : ℝ) • w) = 1 / 3 + (1 / 3) * (1 - supNorm4 w) := by
  unfold hRoof
  rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h1 : 1 - 2 * ((1 / 2 : ℝ) * supNorm4 w) = 1 - supNorm4 w := by ring
  rw [h1, max_eq_right (sub_nonneg.mpr hw)]

/-- Disjoint union of the four topological pieces of the 5D cancelling 2/3-handle pair:
1. Lower collar `Q4 × [0, 1/3]`,
2. 2-handle `ModelH2 ≃ₜ D² × D³`,
3. 3-handle `ModelH3 ≃ₜ D³ × D²`,
4. Upper collar `Q4 × [0, 1]`. -/
abbrev ModelCancelRaw : Type :=
  ((Q4 × Icc (0 : ℝ) (1 / 3)) ⊕ ModelH2) ⊕ (ModelH3 ⊕ (Q4 × unitInterval))

/-- Convenience constructors for the 4 pieces of `ModelCancelRaw`. -/
def mkLower (w : Q4) (t : Icc (0 : ℝ) (1 / 3)) : ModelCancelRaw := Sum.inl (Sum.inl (w, t))
def mkH2 (q : ModelH2) : ModelCancelRaw := Sum.inl (Sum.inr q)
def mkH3 (q : ModelH3) : ModelCancelRaw := Sum.inr (Sum.inl q)
def mkUpper (w : Q4) (s : unitInterval) : ModelCancelRaw := Sum.inr (Sum.inr (w, s))

/-- Rescaling `w ↦ (1/2) • w` embedding `Q4` as the inner 4-cube `B⁴_in ⊂ int(Q4)`. -/
def scaleHalfQ4 (w : Q4) : Q4 :=
  ⟨(1 / 2 : ℝ) • w.1, by
    change supNorm4 ((1 / 2 : ℝ) • w.1) ≤ 1
    rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hw : supNorm4 w.1 ≤ 1 := w.2
    linarith⟩

/-- The five exact topological gluing relations assembling `ModelCancel23Pair5D`:
1. `H²` and `H³` glued along `D² × D²_+ = D²_- × D²` (`z = 1/3`),
2. `H²` attached along `ModelA2 ≃ₜ S¹ × D³` to `LowerCollar` at `t = 1/3`,
3. `H³` attached along `ModelA3 ≃ₜ D²_+ × D²` to `LowerCollar` at `t = 1/3`,
4. `UpperCollar` glued to `LowerCollar` outside `int(B⁴_in)` (`supNorm4 w ≥ 1/2`),
5. `UpperCollar` glued to the surgered top face `B4Top` of `H² ∪ H³` via `scaleHalfQ4 ∘ gTopAligned`. -/
inductive ModelCancelRel : ModelCancelRaw → ModelCancelRaw → Prop
  | glueH2H3 (q : P5) (h2 : q ∈ ModelH2) (h3 : q ∈ ModelH3) :
      ModelCancelRel (mkH2 ⟨q, h2⟩) (mkH3 ⟨q, h3⟩)
  | attachH2 (q : P5) (h2 : q ∈ ModelH2) (hAtt : q ∈ B4Att) :
      ModelCancelRel (mkH2 ⟨q, h2⟩)
        (mkLower (scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩)) ⟨1 / 3, by norm_num, le_rfl⟩)
  | attachH3 (q : P5) (h3 : q ∈ ModelH3) (hAtt : q ∈ B4Att) :
      ModelCancelRel (mkH3 ⟨q, h3⟩)
        (mkLower (scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩)) ⟨1 / 3, by norm_num, le_rfl⟩)
  | glueOut (w : Q4) (hw : 1 / 2 ≤ supNorm4 w.1) :
      ModelCancelRel (mkUpper w 0) (mkLower w ⟨1 / 3, by norm_num, le_rfl⟩)
  | glueTopH2 (q : P5) (h2 : q ∈ ModelH2) (hTop : q ∈ B4Top) :
      ModelCancelRel (mkH2 ⟨q, h2⟩) (mkUpper (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)) 0)
  | glueTopH3 (q : P5) (h3 : q ∈ ModelH3) (hTop : q ∈ B4Top) :
      ModelCancelRel (mkH3 ⟨q, h3⟩) (mkUpper (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)) 0)

/-- **The Glued Compact 5D Topological Cancelling 2/3-Handle Model (`ModelCancel23Pair5D`)**. -/
abbrev ModelCancel23Pair5D : Type := Quot ModelCancelRel

instance : CompactSpace ModelCancel23Pair5D :=
  ⟨by
    have hsurj : Set.range (Quot.mk ModelCancelRel) = Set.univ :=
      Set.range_eq_univ.mpr Quot.mk_surjective
    rw [← hsurj]
    exact isCompact_range continuous_quot_mk⟩

/-- Affine embedding of the 5D lens `Lens5` into `Q4 × unitInterval`. -/
def affineLens (s : Lens5) : Q4 × unitInterval :=
  (scaleHalfQ4 ⟨(s.1.1, s.1.2.1), by
      change supNorm4 (s.1.1, s.1.2.1) ≤ 1; linarith [s.2.1, s.2.2]⟩,
   ⟨1 / 3 + (1 / 3) * s.1.2.2, mem_Icc.mpr ⟨by linarith [s.2.1], by
      have hle : s.1.2.2 ≤ 1 := by linarith [supNorm4_nonneg (s.1.1, s.1.2.1), s.2.2]
      linarith⟩⟩)

lemma continuous_affineLens : Continuous affineLens := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_induced_rng.mpr ?_
    exact ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).const_smul (1 / 2 : ℝ)
  · exact continuous_induced_rng.mpr
      (continuous_const.add (continuous_const.mul
        (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

/-- Forward map on the 4 pieces of `ModelCancelRaw` into `Q4 × unitInterval`. -/
def modelCancelRawToProd : ModelCancelRaw → Q4 × unitInterval
  | Sum.inl (Sum.inl (w, t)) => (w, ⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩)
  | Sum.inl (Sum.inr q) => affineLens (eHandle ⟨q.1, ModelH2_subset_Q5 q.2⟩)
  | Sum.inr (Sum.inl q) => affineLens (eHandle ⟨q.1, ModelH3_subset_Q5 q.2⟩)
  | Sum.inr (Sum.inr (w, s)) =>
      (w, ⟨hRoof w.1 + (s : ℝ) * (1 - hRoof w.1), mem_Icc.mpr <| by
        have h1 := hRoof_ge_third w.1
        have h2 := hRoof_le_two_thirds w.1
        have hs0 : 0 ≤ (s : ℝ) := s.2.1
        have hs1 : (s : ℝ) ≤ 1 := s.2.2
        exact ⟨by nlinarith, by nlinarith⟩⟩)

lemma continuous_modelCancelRawToProd : Continuous modelCancelRawToProd := by
  have h1 : Continuous (fun p : Q4 × Icc (0 : ℝ) (1 / 3) =>
      (p.1, (⟨p.2.1, mem_Icc.mpr ⟨p.2.2.1, by linarith [p.2.2.2]⟩⟩ : unitInterval))) := by
    refine continuous_fst.prodMk ?_
    exact continuous_induced_rng.mpr
      (show Continuous (fun p : Q4 × Icc (0 : ℝ) (1 / 3) => (p.2.1 : ℝ)) from
        continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous (fun q : ModelH2 => affineLens (eHandle ⟨q.1, ModelH2_subset_Q5 q.2⟩)) :=
    continuous_affineLens.comp (eHandle.continuous.comp
      (continuous_induced_rng.mpr continuous_subtype_val))
  have h3 : Continuous (fun q : ModelH3 => affineLens (eHandle ⟨q.1, ModelH3_subset_Q5 q.2⟩)) :=
    continuous_affineLens.comp (eHandle.continuous.comp
      (continuous_induced_rng.mpr continuous_subtype_val))
  have h4 : Continuous (fun p : Q4 × unitInterval =>
      (p.1, (⟨hRoof p.1.1 + (p.2 : ℝ) * (1 - hRoof p.1.1), mem_Icc.mpr <| by
        have h1 := hRoof_ge_third p.1.1
        have h2 := hRoof_le_two_thirds p.1.1
        have hs0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
        have hs1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
        exact ⟨by nlinarith, by nlinarith⟩⟩ : unitInterval))) := by
    refine continuous_fst.prodMk (continuous_induced_rng.mpr ?_)
    have hr : Continuous (fun p : Q4 × unitInterval => hRoof p.1.1) :=
      continuous_hRoof.comp (continuous_subtype_val.comp continuous_fst)
    exact hr.add ((continuous_subtype_val.comp continuous_snd).mul (continuous_const.sub hr))
  exact ((h1.sumElim h2).sumElim (h3.sumElim h4)).congr fun x => by
    rcases x with (_ | _) | (_ | _) <;> rfl

lemma modelCancelRawToProd_respects {a b : ModelCancelRaw} (h : ModelCancelRel a b) :
    modelCancelRawToProd a = modelCancelRawToProd b := by
  cases h with
  | glueH2H3 q h2 h3 => rfl
  | attachH2 q h2 hAtt =>
      change affineLens (eHandle ⟨q, ModelH2_subset_Q5 h2⟩) = _
      have he := eHandle_on_B4Att hAtt
      apply Prod.ext
      · apply Subtype.ext; change (1 / 2 : ℝ) • ((eHandle ⟨q, hAtt.1⟩).1.1,
          (eHandle ⟨q, hAtt.1⟩).1.2.1) = (1 / 2 : ℝ) • (gAttHomeo ⟨q, hAtt⟩).1
        rw [he]
      · apply Subtype.ext
        change 1 / 3 + (1 / 3) * (eHandle ⟨q, hAtt.1⟩).1.2.2 = 1 / 3
        rw [he]; ring
  | attachH3 q h3 hAtt =>
      change affineLens (eHandle ⟨q, ModelH3_subset_Q5 h3⟩) = _
      have he := eHandle_on_B4Att hAtt
      apply Prod.ext
      · apply Subtype.ext; change (1 / 2 : ℝ) • ((eHandle ⟨q, hAtt.1⟩).1.1,
          (eHandle ⟨q, hAtt.1⟩).1.2.1) = (1 / 2 : ℝ) • (gAttHomeo ⟨q, hAtt⟩).1
        rw [he]
      · apply Subtype.ext
        change 1 / 3 + (1 / 3) * (eHandle ⟨q, hAtt.1⟩).1.2.2 = 1 / 3
        rw [he]; ring
  | glueOut w hw =>
      refine Prod.ext rfl (Subtype.ext ?_)
      change hRoof w.1 + (0 : ℝ) * (1 - hRoof w.1) = 1 / 3
      rw [hRoof_eq_third_of_ge_half hw]; ring
  | glueTopH2 q h2 hTop =>
      change affineLens (eHandle ⟨q, ModelH2_subset_Q5 h2⟩) = _
      have he := eHandle_on_B4Top hTop
      apply Prod.ext
      · apply Subtype.ext; change (1 / 2 : ℝ) • ((eHandle ⟨q, hTop.1⟩).1.1,
          (eHandle ⟨q, hTop.1⟩).1.2.1) = (1 / 2 : ℝ) • (gTopAligned ⟨q, hTop⟩).1
        rw [he]
      · apply Subtype.ext
        change 1 / 3 + (1 / 3) * (eHandle ⟨q, hTop.1⟩).1.2.2 =
          hRoof ((1 / 2 : ℝ) • (gTopAligned ⟨q, hTop⟩).1) + (0 : ℝ) * _
        rw [he, hRoof_scaleHalf _ (gTopAligned ⟨q, hTop⟩).2]; ring
  | glueTopH3 q h3 hTop =>
      change affineLens (eHandle ⟨q, ModelH3_subset_Q5 h3⟩) = _
      have he := eHandle_on_B4Top hTop
      apply Prod.ext
      · apply Subtype.ext; change (1 / 2 : ℝ) • ((eHandle ⟨q, hTop.1⟩).1.1,
          (eHandle ⟨q, hTop.1⟩).1.2.1) = (1 / 2 : ℝ) • (gTopAligned ⟨q, hTop⟩).1
        rw [he]
      · apply Subtype.ext
        change 1 / 3 + (1 / 3) * (eHandle ⟨q, hTop.1⟩).1.2.2 =
          hRoof ((1 / 2 : ℝ) • (gTopAligned ⟨q, hTop⟩).1) + (0 : ℝ) * _
        rw [he, hRoof_scaleHalf _ (gTopAligned ⟨q, hTop⟩).2]; ring

/-- Descended continuous map `ModelCancel23Pair5D → Q4 × unitInterval`. -/
def modelCancelToProdFun : ModelCancel23Pair5D → Q4 × unitInterval :=
  Quot.lift modelCancelRawToProd (fun _ _ h => modelCancelRawToProd_respects h)

lemma continuous_modelCancelToProdFun : Continuous modelCancelToProdFun :=
  continuous_quot_lift _ continuous_modelCancelRawToProd

/-- Embed `Q5 = ModelH2 ∪ ModelH3` into `ModelCancel23Pair5D`. -/
def toHandleModel (q : Q5) : ModelCancel23Pair5D :=
  if hz : q.1.2.2 ≤ 1 / 3 then
    Quot.mk ModelCancelRel (mkH2 ⟨q.1, (mem_Q5_iff.mp q.2).1, (mem_Q5_iff.mp q.2).2.1,
      (mem_Q5_iff.mp q.2).2.2.1, hz⟩)
  else
    Quot.mk ModelCancelRel (mkH3 ⟨q.1, (mem_Q5_iff.mp q.2).1, (mem_Q5_iff.mp q.2).2.1,
      le_of_not_ge hz, (mem_Q5_iff.mp q.2).2.2.2⟩)

lemma toHandleModel_of_ModelH2 (q : ModelH2) :
    toHandleModel ⟨q.1, ModelH2_subset_Q5 q.2⟩ = Quot.mk ModelCancelRel (mkH2 q) := by
  unfold toHandleModel
  rw [dite_eq_left q.2.2.2.2]

lemma toHandleModel_of_ModelH3 (q : ModelH3) :
    toHandleModel ⟨q.1, ModelH3_subset_Q5 q.2⟩ = Quot.mk ModelCancelRel (mkH3 q) := by
  unfold toHandleModel
  by_cases hz : q.1.2.2 ≤ 1 / 3
  · rw [dite_eq_left hz]
    exact Quot.sound (ModelCancelRel.glueH2H3 q.1 ⟨q.2.1, q.2.2.1, by linarith [q.2.2.2.1], hz⟩ q.2)
  · rw [dite_eq_right hz]

lemma modelCancelToProdFun_toHandleModel (q : Q5) :
    modelCancelToProdFun (toHandleModel q) = affineLens (eHandle q) := by
  unfold toHandleModel
  by_cases hz : q.1.2.2 ≤ 1 / 3
  · rw [dite_eq_left hz]; rfl
  · rw [dite_eq_right hz]; rfl

/-- Explicit inverse section `Q4 × unitInterval → ModelCancel23Pair5D`. -/
def prodToModelCancelFun (p : Q4 × unitInterval) : ModelCancel23Pair5D :=
  if h1 : (p.2 : ℝ) ≤ 1 / 3 then
    Quot.mk ModelCancelRel (mkLower p.1 ⟨p.2.1, mem_Icc.mpr ⟨p.2.2.1, h1⟩⟩)
  else if h2 : (p.2 : ℝ) < hRoof p.1.1 then
    have hsn : supNorm4 ((2 : ℝ) • p.1.1) + (3 * (p.2 : ℝ) - 1) ≤ 1 := by
      rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 2)]
      have hr : 1 / 3 < hRoof p.1.1 := lt_trans (not_le.mp h1) h2
      have hhalf : supNorm4 p.1.1 < 1 / 2 := by
        by_contra hge
        rw [hRoof_eq_third_of_ge_half (not_lt.mp hge)] at hr
        exact lt_irrefl _ hr
      have hr_eq : hRoof p.1.1 = 1 / 3 + (1 / 3) * (1 - 2 * supNorm4 p.1.1) := by
        unfold hRoof; rw [max_eq_right (by linarith)]
      linarith
    toHandleModel (eHandle.symm ⟨((2 : ℝ) • p.1.1.1, (2 : ℝ) • p.1.1.2, 3 * (p.2 : ℝ) - 1),
      ⟨by linarith [not_le.mp h1], hsn⟩⟩)
  else
    have hden : 0 < 1 - hRoof p.1.1 := by linarith [hRoof_le_two_thirds p.1.1]
    Quot.mk ModelCancelRel (mkUpper p.1 ⟨((p.2 : ℝ) - hRoof p.1.1) / (1 - hRoof p.1.1),
      mem_Icc.mpr ⟨div_nonneg (by linarith [not_lt.mp h2]) (le_of_lt hden),
       (div_le_one hden).mpr (by linarith [p.2.2.2])⟩⟩)

lemma prodToModelCancel_left_inv (x : ModelCancel23Pair5D) :
    prodToModelCancelFun (modelCancelToProdFun x) = x := by
  induction x using Quot.ind with
  | _ a =>
    rcases a with (⟨w, t⟩ | q) | (q | ⟨w, s⟩)
    · -- Lower collar
      change prodToModelCancelFun (w, ⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩) =
        Quot.mk ModelCancelRel (mkLower w t)
      have ht : t.1 ≤ 1 / 3 := t.2.2
      simp only [prodToModelCancelFun, dite_eq_left ht]
    · -- 2-handle `ModelH2`
      change prodToModelCancelFun (affineLens (eHandle ⟨q.1, ModelH2_subset_Q5 q.2⟩)) =
        Quot.mk ModelCancelRel (mkH2 q)
      set s := eHandle ⟨q.1, ModelH2_subset_Q5 q.2⟩
      have hsn_w : supNorm4 (s.1.1, s.1.2.1) ≤ 1 := by linarith [s.2.1, s.2.2]
      have hroof_eq : hRoof (scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1 =
          1 / 3 + (1 / 3) * (1 - supNorm4 (s.1.1, s.1.2.1)) :=
        hRoof_scaleHalf _ hsn_w
      by_cases h1 : 1 / 3 + (1 / 3) * s.1.2.2 ≤ 1 / 3
      · dsimp only [prodToModelCancelFun, affineLens]
        rw [dite_eq_left h1]
        have hs0 : s.1.2.2 = 0 := le_antisymm (by linarith) s.2.1
        have hAtt : q.1 ∈ B4Att := (eHandle_snd_eq_zero_iff ⟨q.1, ModelH2_subset_Q5 q.2⟩).mp hs0
        have he := eHandle_on_B4Att hAtt
        have hw_eq : scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩ =
            scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩) := by
          apply Subtype.ext; change (1 / 2 : ℝ) • (s.1.1, s.1.2.1) = _
          rw [show s = eHandle ⟨q.1, hAtt.1⟩ from rfl, he]; rfl
        have h0 : 0 ≤ 1 / 3 + (1 / 3) * s.1.2.2 := by linarith [s.2.1]
        have ht_eq : (⟨1 / 3 + (1 / 3) * s.1.2.2, mem_Icc.mpr ⟨h0, h1⟩⟩ : Icc (0 : ℝ) (1 / 3)) =
            ⟨1 / 3, by norm_num, le_rfl⟩ := by
          apply Subtype.ext; dsimp; linarith
        rw [hw_eq, ht_eq]
        exact (Quot.sound (ModelCancelRel.attachH2 q.1 q.2 hAtt)).symm
      · by_cases h2 : 1 / 3 + (1 / 3) * s.1.2.2 < hRoof (scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1
        · dsimp only [prodToModelCancelFun, affineLens]
          rw [dite_eq_right h1, dite_eq_left h2]
          have hsub : ∀ hmem, (⟨((2 : ℝ) • ((scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1.1),
              (2 : ℝ) • ((scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1.2),
              3 * (1 / 3 + (1 / 3) * s.1.2.2) - 1), hmem⟩ : Lens5) = s := fun _ => by
            apply Subtype.ext; apply Prod.ext
            · change (2 : ℝ) • ((1 / 2 : ℝ) • s.1.1) = s.1.1
              rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
            · apply Prod.ext
              · change (2 : ℝ) • ((1 / 2 : ℝ) • s.1.2.1) = s.1.2.1
                rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
              · ring
          refine (congrArg (fun x => toHandleModel (eHandle.symm x)) (hsub _)).trans ?_
          rw [eHandle.symm_apply_apply]
          exact toHandleModel_of_ModelH2 q
        · dsimp only [prodToModelCancelFun, affineLens]
          rw [dite_eq_right h1, dite_eq_right h2]
          have hs_roof : s.1.2.2 = 1 - supNorm4 (s.1.1, s.1.2.1) := by
            rw [hroof_eq] at h2
            exact le_antisymm (by linarith [s.2.2]) (by linarith [not_lt.mp h2])
          have hTop : q.1 ∈ B4Top :=
            (eHandle_on_roof_iff ⟨q.1, ModelH2_subset_Q5 q.2⟩).mp hs_roof
          have he := eHandle_on_B4Top hTop
          have hw_eq : scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩ =
              scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩) := by
            apply Subtype.ext; change (1 / 2 : ℝ) • (s.1.1, s.1.2.1) = _
            rw [show s = eHandle ⟨q.1, hTop.1⟩ from rfl, he]; rfl
          refine (congrArg (Quot.mk ModelCancelRel) (congrArg₂ mkUpper hw_eq (Subtype.ext ?_))).trans
            (Quot.sound (ModelCancelRel.glueTopH2 q.1 q.2 hTop)).symm
          change (1 / 3 + (1 / 3) * s.1.2.2 - hRoof (scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1) /
            (1 - hRoof (scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1) = 0
          rw [hroof_eq, hs_roof, sub_self, zero_div]
    · -- 3-handle `ModelH3`
      change prodToModelCancelFun (affineLens (eHandle ⟨q.1, ModelH3_subset_Q5 q.2⟩)) =
        Quot.mk ModelCancelRel (mkH3 q)
      set s := eHandle ⟨q.1, ModelH3_subset_Q5 q.2⟩
      have hsn_w : supNorm4 (s.1.1, s.1.2.1) ≤ 1 := by linarith [s.2.1, s.2.2]
      have hroof_eq : hRoof (scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1 =
          1 / 3 + (1 / 3) * (1 - supNorm4 (s.1.1, s.1.2.1)) :=
        hRoof_scaleHalf _ hsn_w
      by_cases h1 : 1 / 3 + (1 / 3) * s.1.2.2 ≤ 1 / 3
      · dsimp only [prodToModelCancelFun, affineLens]
        rw [dite_eq_left h1]
        have hs0 : s.1.2.2 = 0 := le_antisymm (by linarith) s.2.1
        have hAtt : q.1 ∈ B4Att := (eHandle_snd_eq_zero_iff ⟨q.1, ModelH3_subset_Q5 q.2⟩).mp hs0
        have he := eHandle_on_B4Att hAtt
        have hw_eq : scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩ =
            scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩) := by
          apply Subtype.ext; change (1 / 2 : ℝ) • (s.1.1, s.1.2.1) = _
          rw [show s = eHandle ⟨q.1, hAtt.1⟩ from rfl, he]; rfl
        have h0 : 0 ≤ 1 / 3 + (1 / 3) * s.1.2.2 := by linarith [s.2.1]
        have ht_eq : (⟨1 / 3 + (1 / 3) * s.1.2.2, mem_Icc.mpr ⟨h0, h1⟩⟩ : Icc (0 : ℝ) (1 / 3)) =
            ⟨1 / 3, by norm_num, le_rfl⟩ := by
          apply Subtype.ext; dsimp; linarith
        rw [hw_eq, ht_eq]
        exact (Quot.sound (ModelCancelRel.attachH3 q.1 q.2 hAtt)).symm
      · by_cases h2 : 1 / 3 + (1 / 3) * s.1.2.2 < hRoof (scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1
        · dsimp only [prodToModelCancelFun, affineLens]
          rw [dite_eq_right h1, dite_eq_left h2]
          have hsub : ∀ hmem, (⟨((2 : ℝ) • ((scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1.1),
              (2 : ℝ) • ((scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1.2),
              3 * (1 / 3 + (1 / 3) * s.1.2.2) - 1), hmem⟩ : Lens5) = s := fun _ => by
            apply Subtype.ext; apply Prod.ext
            · change (2 : ℝ) • ((1 / 2 : ℝ) • s.1.1) = s.1.1
              rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
            · apply Prod.ext
              · change (2 : ℝ) • ((1 / 2 : ℝ) • s.1.2.1) = s.1.2.1
                rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
              · ring
          refine (congrArg (fun x => toHandleModel (eHandle.symm x)) (hsub _)).trans ?_
          rw [eHandle.symm_apply_apply]
          exact toHandleModel_of_ModelH3 q
        · dsimp only [prodToModelCancelFun, affineLens]
          rw [dite_eq_right h1, dite_eq_right h2]
          have hs_roof : s.1.2.2 = 1 - supNorm4 (s.1.1, s.1.2.1) := by
            rw [hroof_eq] at h2
            exact le_antisymm (by linarith [s.2.2]) (by linarith [not_lt.mp h2])
          have hTop : q.1 ∈ B4Top :=
            (eHandle_on_roof_iff ⟨q.1, ModelH3_subset_Q5 q.2⟩).mp hs_roof
          have he := eHandle_on_B4Top hTop
          have hw_eq : scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩ =
              scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩) := by
            apply Subtype.ext; change (1 / 2 : ℝ) • (s.1.1, s.1.2.1) = _
            rw [show s = eHandle ⟨q.1, hTop.1⟩ from rfl, he]; rfl
          refine (congrArg (Quot.mk ModelCancelRel) (congrArg₂ mkUpper hw_eq (Subtype.ext ?_))).trans
            (Quot.sound (ModelCancelRel.glueTopH3 q.1 q.2 hTop)).symm
          change (1 / 3 + (1 / 3) * s.1.2.2 - hRoof (scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1) /
            (1 - hRoof (scaleHalfQ4 ⟨(s.1.1, s.1.2.1), hsn_w⟩).1) = 0
          rw [hroof_eq, hs_roof, sub_self, zero_div]
    · -- Upper collar
      change prodToModelCancelFun (w, ⟨hRoof w.1 + (s : ℝ) * (1 - hRoof w.1), _⟩) =
        Quot.mk ModelCancelRel (mkUpper w s)
      have hden : 0 < 1 - hRoof w.1 := by linarith [hRoof_le_two_thirds w.1]
      by_cases h1 : hRoof w.1 + (s : ℝ) * (1 - hRoof w.1) ≤ 1 / 3
      · simp only [prodToModelCancelFun, dite_eq_left h1]
        have hr1 : hRoof w.1 = 1 / 3 := le_antisymm (by nlinarith [s.2.1]) (hRoof_ge_third w.1)
        have hs0 : s = 0 := by
          apply Subtype.ext; change (s : ℝ) = 0; nlinarith [s.2.1]
        have hw_ge : 1 / 2 ≤ supNorm4 w.1 := by
          by_contra hlt
          have : hRoof w.1 = 1 / 3 + (1 / 3) * (1 - 2 * supNorm4 w.1) := by
            unfold hRoof; rw [max_eq_right (by linarith [not_le.mp hlt])]
          linarith [not_le.mp hlt]
        refine (congrArg (Quot.mk ModelCancelRel) (congrArg (mkLower w) (Subtype.ext ?_))).trans
          ((Quot.sound (ModelCancelRel.glueOut w hw_ge)).symm.trans
            (congrArg (Quot.mk ModelCancelRel) (congrArg (mkUpper w) hs0.symm)))
        change hRoof w.1 + (s : ℝ) * (1 - hRoof w.1) = 1 / 3
        rw [hr1, hs0]; norm_num
      · have hnot2 : ¬ hRoof w.1 + (s : ℝ) * (1 - hRoof w.1) < hRoof w.1 := by
          push Not; nlinarith [s.2.1]
        simp only [prodToModelCancelFun, dite_eq_right h1, dite_eq_right hnot2]
        congr 1; apply congrArg (mkUpper w); apply Subtype.ext
        change (hRoof w.1 + (s : ℝ) * (1 - hRoof w.1) - hRoof w.1) / (1 - hRoof w.1) = (s : ℝ)
        field_simp [ne_of_gt hden]; ring

lemma prodToModelCancel_right_inv (p : Q4 × unitInterval) :
    modelCancelToProdFun (prodToModelCancelFun p) = p := by
  by_cases h1 : (p.2 : ℝ) ≤ 1 / 3
  · simp only [prodToModelCancelFun, dite_eq_left h1]; rfl
  · by_cases h2 : (p.2 : ℝ) < hRoof p.1.1
    · simp only [prodToModelCancelFun, dite_eq_right h1, dite_eq_left h2]
      rw [modelCancelToProdFun_toHandleModel, eHandle.apply_symm_apply]
      apply Prod.ext
      · apply Subtype.ext; apply Prod.ext
        · change (1 / 2 : ℝ) • ((2 : ℝ) • p.1.1.1) = p.1.1.1
          rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
        · change (1 / 2 : ℝ) • ((2 : ℝ) • p.1.1.2) = p.1.1.2
          rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
      · apply Subtype.ext; change 1 / 3 + (1 / 3) * (3 * (p.2 : ℝ) - 1) = (p.2 : ℝ); ring
    · simp only [prodToModelCancelFun, dite_eq_right h1, dite_eq_right h2]
      have hden : 1 - hRoof p.1.1 ≠ 0 := ne_of_gt (by linarith [hRoof_le_two_thirds p.1.1])
      refine Prod.ext rfl (Subtype.ext ?_)
      change hRoof p.1.1 + ((p.2 : ℝ) - hRoof p.1.1) / (1 - hRoof p.1.1) * (1 - hRoof p.1.1) = (p.2 : ℝ)
      rw [div_mul_cancel₀ _ hden]; ring

/-- **Part 1 Headline Theorem (`modelCancel23Pair5D_homeo_prod`)**:
Explicit topological homeomorphism `ModelCancel23Pair5D ≃ₜ Q4 × unitInterval` cancelling the
2-handle + 3-handle pair in dimension 5, fixing the bottom face `Q4 × {0}` and the entire vertical
side boundary `∂Q4 × unitInterval` identically! -/
def modelCancel23Pair5D_homeo_prod : ModelCancel23Pair5D ≃ₜ (Q4 × unitInterval) :=
  Continuous.homeoOfEquivCompactToT2
    (f :=
      { toFun := modelCancelToProdFun
        invFun := prodToModelCancelFun
        left_inv := prodToModelCancel_left_inv
        right_inv := prodToModelCancel_right_inv })
    continuous_modelCancelToProdFun

/-- **Euclidean `D² × D²` Form (`model23CancelBlock_homeo_prod`)**:
Cancelling 5D handle-pair homeomorphism onto `(unitDisk 2 ×ˢ unitDisk 2) × unitInterval`. -/
def model23CancelBlock_homeo_prod : ModelCancel23Pair5D ≃ₜ (eucB4 × unitInterval) :=
  modelCancel23Pair5D_homeo_prod.trans (modelB4HomeoEucB4.prodCongr (Homeomorph.refl unitInterval))

lemma modelCancel23Pair5D_homeo_prod_bottom (w : Q4) :
    modelCancel23Pair5D_homeo_prod (Quot.mk ModelCancelRel (mkLower w ⟨0, le_rfl, by norm_num⟩)) =
      (w, 0) :=
  Prod.ext rfl (Subtype.ext rfl)

lemma modelCancel23Pair5D_homeo_prod_lower (w : Q4) (t : Icc (0 : ℝ) (1 / 3)) :
    modelCancel23Pair5D_homeo_prod (Quot.mk ModelCancelRel (mkLower w t)) =
      (w, ⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩) := rfl

lemma modelCancel23Pair5D_homeo_prod_side_upper (w : Q4) (hw : supNorm4 w.1 = 1) (s : unitInterval) :
    modelCancel23Pair5D_homeo_prod (Quot.mk ModelCancelRel (mkUpper w s)) =
      (w, ⟨1 / 3 + (2 / 3) * (s : ℝ), mem_Icc.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change hRoof w.1 + (s : ℝ) * (1 - hRoof w.1) = 1 / 3 + (2 / 3) * (s : ℝ)
  rw [hRoof_eq_third_of_ge_half (by linarith)]
  ring

lemma modelCancel23Pair5D_homeo_prod_h2_int (q : ModelH2) :
    (modelCancel23Pair5D_homeo_prod (Quot.mk ModelCancelRel (mkH2 q))).1.1 ∈ Q4Int := by
  change supNorm4 ((1 / 2 : ℝ) • _) < 1
  rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  set s := eHandle ⟨q.1, ModelH2_subset_Q5 q.2⟩
  have h1 : supNorm4 (s.1.1, s.1.2.1) ≤ 1 := by linarith [s.2.1, s.2.2]
  linarith

lemma modelCancel23Pair5D_homeo_prod_h3_int (q : ModelH3) :
    (modelCancel23Pair5D_homeo_prod (Quot.mk ModelCancelRel (mkH3 q))).1.1 ∈ Q4Int := by
  change supNorm4 ((1 / 2 : ℝ) • _) < 1
  rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  set s := eHandle ⟨q.1, ModelH3_subset_Q5 q.2⟩
  have h1 : supNorm4 (s.1.1, s.1.2.1) ≤ 1 := by linarith [s.2.1, s.2.2]
  linarith

end ModelCancel23Pair5DSection

/-! ## Part 2 — Normal-Radius Shrinking Isotopy & Topological 5D 2/3-Handle Cobordisms -/

section NormalRadiusShrinking

/-- Piecewise-linear radial scaling `[0, ∞) → [0, ∞)` sending `0 ↦ 0`, `a ↦ b`, `1 ↦ 1`. -/
def radScale (a b s : ℝ) : ℝ :=
  if s ≤ a then (b / a) * s else b + ((1 - b) / (1 - a)) * (s - a)

/-- Multiplicative radial ratio `radScale a b s / s`, constant equal to `b / a` on `[0, a]`
so there is zero singularity at the origin `s = 0`! -/
def radRatio (a b s : ℝ) : ℝ :=
  if s ≤ a then b / a else (b + ((1 - b) / (1 - a)) * (s - a)) / s

lemma radScale_nonneg {a b s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hs : 0 ≤ s) : 0 ≤ radScale a b s := by
  unfold radScale
  by_cases h : s ≤ a
  · rw [ite_eq_left h]; exact mul_nonneg (div_nonneg (le_of_lt hb0) (le_of_lt ha0)) hs
  · rw [ite_eq_right h]
    have hgt : 0 < s - a := sub_pos.mpr (not_le.mp h)
    have hq : 0 < (1 - b) / (1 - a) := div_pos (by linarith) (by linarith)
    nlinarith

lemma radScale_le_one_iff {a b s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    radScale a b s ≤ 1 ↔ s ≤ 1 := by
  unfold radScale
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  by_cases h : s ≤ a
  · rw [ite_eq_left h]
    have hle1 : (b / a) * s ≤ b := by
      calc (b / a) * s ≤ (b / a) * a := mul_le_mul_of_nonneg_left h (div_nonneg (le_of_lt hb0) (le_of_lt ha0))
        _ = b := div_mul_cancel₀ b (ne_of_gt ha0)
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · rw [ite_eq_right h]
    constructor
    · intro hle
      have h1 : ((1 - b) / (1 - a)) * (s - a) ≤ 1 - b := by linarith
      have h2 : (s - a) / (1 - a) ≤ 1 := by
        have hmul : (1 - b) * ((s - a) / (1 - a)) ≤ (1 - b) * 1 := by
          have heq : (1 - b) * ((s - a) / (1 - a)) = ((1 - b) / (1 - a)) * (s - a) := by ring
          linarith
        exact le_of_mul_le_mul_left hmul h1b
      have h3 : s - a ≤ 1 - a := (div_le_one h1a).mp h2
      linarith
    · intro hs1
      have h3 : s - a ≤ 1 - a := by linarith
      have h2 : (s - a) / (1 - a) ≤ 1 := (div_le_one h1a).mpr h3
      have h1 : ((1 - b) / (1 - a)) * (s - a) ≤ 1 - b := by
        have heq : ((1 - b) / (1 - a)) * (s - a) = (1 - b) * ((s - a) / (1 - a)) := by ring
        rw [heq]; nlinarith
      linarith

lemma radScale_le_b_iff {a b s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    radScale a b s ≤ b ↔ s ≤ a := by
  unfold radScale
  by_cases h : s ≤ a
  · rw [ite_eq_left h]
    refine ⟨fun _ => h, fun _ => ?_⟩
    calc (b / a) * s ≤ (b / a) * a :=
          mul_le_mul_of_nonneg_left h (div_nonneg (le_of_lt hb0) (le_of_lt ha0))
      _ = b := div_mul_cancel₀ b (ne_of_gt ha0)
  · rw [ite_eq_right h]
    have hgt : 0 < s - a := sub_pos.mpr (not_le.mp h)
    have hq : 0 < (1 - b) / (1 - a) := div_pos (by linarith) (by linarith)
    exact ⟨fun hle => absurd hle (by nlinarith), fun hsa => absurd hsa h⟩

lemma radScale_inv {a b s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    radScale b a (radScale a b s) = s := by
  by_cases h : s ≤ a
  · have hle : radScale a b s ≤ b := (radScale_le_b_iff ha0 ha1 hb0 hb1).mpr h
    unfold radScale at hle ⊢
    rw [ite_eq_left h] at hle ⊢
    rw [ite_eq_left hle]
    field_simp [ne_of_gt ha0, ne_of_gt hb0]
  · have hgt : ¬ radScale a b s ≤ b := mt (radScale_le_b_iff ha0 ha1 hb0 hb1).mp h
    unfold radScale at hgt ⊢
    rw [ite_eq_right h] at hgt ⊢
    rw [ite_eq_right hgt]
    have h1a : 1 - a ≠ 0 := ne_of_gt (by linarith)
    have h1b : 1 - b ≠ 0 := ne_of_gt (by linarith)
    field_simp [h1a, h1b]; ring

lemma radRatio_pos {a b s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    0 < radRatio a b s := by
  unfold radRatio
  by_cases h : s ≤ a
  · rw [ite_eq_left h]; exact div_pos hb0 ha0
  · rw [ite_eq_right h]
    have hs : 0 < s := lt_trans ha0 (not_le.mp h)
    have hnum : 0 < b + ((1 - b) / (1 - a)) * (s - a) := by
      have hq : 0 < (1 - b) / (1 - a) := div_pos (by linarith) (by linarith)
      have hsa : 0 < s - a := sub_pos.mpr (not_le.mp h)
      nlinarith
    exact div_pos hnum hs

lemma radRatio_mul_eq_radScale {a b s : ℝ} (ha0 : 0 < a) :
    radRatio a b s * s = radScale a b s := by
  unfold radRatio radScale
  by_cases h : s ≤ a
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    have hs : s ≠ 0 := ne_of_gt (lt_trans ha0 (not_le.mp h))
    exact div_mul_cancel₀ _ hs

lemma radRatio_self {a s : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : radRatio a a s = 1 := by
  unfold radRatio
  by_cases h : s ≤ a
  · rw [ite_eq_left h, div_self (ne_of_gt ha0)]
  · rw [ite_eq_right h]
    have hs : s ≠ 0 := ne_of_gt (lt_trans ha0 (not_le.mp h))
    have h1a : 1 - a ≠ 0 := ne_of_gt (by linarith)
    rw [div_self h1a, one_mul, add_sub_cancel, div_self hs]

lemma radRatio_one {a b : ℝ} (ha1 : a < 1) : radRatio a b 1 = 1 := by
  unfold radRatio
  rw [ite_eq_right (not_le.mpr ha1), div_mul_cancel₀ _ (ne_of_gt (by linarith)),
    add_sub_cancel, div_one]

lemma continuousOn_radRatio :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => radRatio p.1.1 p.1.2 p.2)
      ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Set.univ) := by
  let D : Set ((ℝ × ℝ) × ℝ) := (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Set.univ
  let D₁ : Set ((ℝ × ℝ) × ℝ) := {p | p.2 ≤ p.1.1}
  let D₂ : Set ((ℝ × ℝ) × ℝ) := {p | p.1.1 ≤ p.2}
  have hD₁_cl : IsClosed D₁ := isClosed_le continuous_snd (continuous_fst.comp continuous_fst)
  have hD₂_cl : IsClosed D₂ := isClosed_le (continuous_fst.comp continuous_fst) continuous_snd
  have hcov : D ⊆ (D ∩ D₁) ∪ (D ∩ D₂) := fun p hp => by
    rcases le_total p.2 p.1.1 with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  have hopenD : IsOpen D := (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_univ
  have hc1 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => radRatio p.1.1 p.1.2 p.2) (D ∩ D₁) := by
    have hf : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => p.1.2 / p.1.1) (D ∩ D₁) :=
      (continuous_snd.comp continuous_fst).continuousOn.div
        (continuous_fst.comp continuous_fst).continuousOn
        fun p hp => ne_of_gt hp.1.1.1.1
    refine hf.congr fun p hp => ?_
    have hp2 : p.2 ≤ p.1.1 := hp.2
    change radRatio p.1.1 p.1.2 p.2 = p.1.2 / p.1.1
    unfold radRatio; rw [ite_eq_left hp2]
  have hc2 : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => radRatio p.1.1 p.1.2 p.2) (D ∩ D₂) := by
    have hf : ContinuousOn (fun p : (ℝ × ℝ) × ℝ =>
        (p.1.2 + ((1 - p.1.2) / (1 - p.1.1)) * (p.2 - p.1.1)) / p.2) (D ∩ D₂) := by
      refine ContinuousOn.div ?_ continuousOn_snd fun p hp =>
        ne_of_gt (lt_of_lt_of_le hp.1.1.1.1 hp.2)
      refine (continuous_snd.comp continuous_fst).continuousOn.add (ContinuousOn.mul ?_ ?_)
      · exact (continuousOn_const.sub (continuous_snd.comp continuous_fst).continuousOn).div
          (continuousOn_const.sub (continuous_fst.comp continuous_fst).continuousOn)
          fun p hp => by
            change 1 - p.1.1 ≠ 0; linarith [hp.1.1.1.2]
      · exact continuousOn_snd.sub (continuous_fst.comp continuous_fst).continuousOn
    refine hf.congr fun p hp => ?_
    change radRatio p.1.1 p.1.2 p.2 =
      (p.1.2 + ((1 - p.1.2) / (1 - p.1.1)) * (p.2 - p.1.1)) / p.2
    unfold radRatio
    by_cases hle : p.2 ≤ p.1.1
    · have heq : p.2 = p.1.1 := le_antisymm hle hp.2
      rw [ite_eq_left hle, heq, sub_self, mul_zero, add_zero]
    · rw [ite_eq_right hle]
  rw [continuousOn_iff_continuous_domRestrict]
  have hS₁ : IsClosed ((Subtype.val : D → _) ⁻¹' D₁) := hD₁_cl.preimage continuous_subtype_val
  have hS₂ : IsClosed ((Subtype.val : D → _) ⁻¹' D₂) := hD₂_cl.preimage continuous_subtype_val
  have hcovD : (Set.univ : Set D) ⊆ ((Subtype.val : D → _) ⁻¹' D₁) ∪
      ((Subtype.val : D → _) ⁻¹' D₂) := fun p _ => le_total p.1.2 p.1.1.1
  have h1' : ContinuousOn (D.domRestrict (fun p : (ℝ × ℝ) × ℝ => radRatio p.1.1 p.1.2 p.2))
      ((Subtype.val : D → _) ⁻¹' D₁) := by
    have : D.domRestrict (fun p : (ℝ × ℝ) × ℝ => radRatio p.1.1 p.1.2 p.2) =
        (fun p : (ℝ × ℝ) × ℝ => radRatio p.1.1 p.1.2 p.2) ∘ Subtype.val := rfl
    rw [this]
    exact hc1.comp continuous_subtype_val.continuousOn fun p hp => ⟨p.2, hp⟩
  have h2' : ContinuousOn (D.domRestrict (fun p : (ℝ × ℝ) × ℝ => radRatio p.1.1 p.1.2 p.2))
      ((Subtype.val : D → _) ⁻¹' D₂) := by
    have : D.domRestrict (fun p : (ℝ × ℝ) × ℝ => radRatio p.1.1 p.1.2 p.2) =
        (fun p : (ℝ × ℝ) × ℝ => radRatio p.1.1 p.1.2 p.2) ∘ Subtype.val := rfl
    rw [this]
    exact hc2.comp continuous_subtype_val.continuousOn fun p hp => ⟨p.2, hp⟩
  exact continuousOn_univ.mp ((h1'.union_of_isClosed h2' hS₁ hS₂).mono hcovD)

/-- Radial disk map on `unitDisk 2` mapping `closedBall 0 a` onto `closedBall 0 b` while fixing
`0` and `unitSphere 2` pointwise. -/
def diskRadialMap {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (x : unitDisk 2) : unitDisk 2 :=
  ⟨radRatio a b ‖x.1‖ • x.1, by
    change radRatio a b ‖x.1‖ • x.1 ∈ Metric.closedBall (0 : Euc 2) 1
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos (radRatio_pos ha0 ha1 hb0 hb1), radRatio_mul_eq_radScale ha0,
      radScale_le_one_iff ha0 ha1 hb0 hb1]
    exact mem_closedBall_zero_iff.mp x.2⟩

lemma diskRadialMap_norm {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (x : unitDisk 2) : ‖(diskRadialMap ha0 ha1 hb0 hb1 x).1‖ = radScale a b ‖x.1‖ := by
  change ‖radRatio a b ‖x.1‖ • x.1‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (radRatio_pos ha0 ha1 hb0 hb1),
    radRatio_mul_eq_radScale ha0]

lemma diskRadialMap_inv {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (x : unitDisk 2) :
    diskRadialMap hb0 hb1 ha0 ha1 (diskRadialMap ha0 ha1 hb0 hb1 x) = x := by
  apply Subtype.ext
  change radRatio b a ‖(diskRadialMap ha0 ha1 hb0 hb1 x).1‖ • (radRatio a b ‖x.1‖ • x.1) = x.1
  rw [diskRadialMap_norm, smul_smul]
  by_cases hx : x.1 = 0
  · rw [hx, smul_zero]
  · have hpos : 0 < ‖x.1‖ := norm_pos_iff.mpr hx
    have hmul : radRatio b a (radScale a b ‖x.1‖) * radRatio a b ‖x.1‖ * ‖x.1‖ = 1 * ‖x.1‖ := by
      rw [mul_assoc, radRatio_mul_eq_radScale ha0, radRatio_mul_eq_radScale hb0,
        radScale_inv ha0 ha1 hb0 hb1, one_mul]
    have h1 : radRatio b a (radScale a b ‖x.1‖) * radRatio a b ‖x.1‖ = 1 :=
      mul_right_cancel₀ (ne_of_gt hpos) hmul
    rw [h1, one_smul]

private def shrinkRadius (r₁ r₂ : ℝ) (t : unitInterval) : ℝ :=
  (1 - (t : ℝ)) * r₁ + (t : ℝ) * r₂

private lemma shrinkRadius_pos {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₂0 : 0 < r₂) (t : unitInterval) :
    0 < shrinkRadius r₁ r₂ t := by
  unfold shrinkRadius
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  by_cases ht : (t : ℝ) = 0
  · rw [ht]; linarith
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne h0 (Ne.symm ht)
    have h1t : 0 ≤ 1 - (t : ℝ) := by linarith
    have ha : 0 ≤ (1 - (t : ℝ)) * r₁ := mul_nonneg h1t (le_of_lt hr₁0)
    have hb : 0 < (t : ℝ) * r₂ := mul_pos htpos hr₂0
    linarith

private lemma shrinkRadius_lt_one {r₁ r₂ : ℝ} (hr₁1 : r₁ < 1) (hr₂1 : r₂ < 1) (t : unitInterval) :
    shrinkRadius r₁ r₂ t < 1 := by
  unfold shrinkRadius
  have h0 : 0 ≤ (t : ℝ) := t.2.1
  have h1 : (t : ℝ) ≤ 1 := t.2.2
  by_cases ht : (t : ℝ) = 0
  · rw [ht]; linarith
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne h0 (Ne.symm ht)
    have h1t : 0 ≤ 1 - (t : ℝ) := by linarith
    have ha : (1 - (t : ℝ)) * r₁ ≤ (1 - (t : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left (le_of_lt hr₁1) h1t
    have hb : (t : ℝ) * r₂ < (t : ℝ) * 1 := mul_lt_mul_of_pos_left hr₂1 htpos
    linarith

private lemma continuous_shrinkRadius (r₁ r₂ : ℝ) : Continuous (shrinkRadius r₁ r₂) :=
  ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

private lemma continuous_diskRadialShrink_fwd {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    Continuous (fun p : unitInterval × unitDisk 2 =>
      diskRadialMap hr₁0 hr₁1 (shrinkRadius_pos hr₁0 hr₂0 p.1)
        (shrinkRadius_lt_one hr₁1 hr₂1 p.1) p.2) := by
  refine continuous_induced_rng.mpr ?_
  have hratio : Continuous (fun p : unitInterval × unitDisk 2 =>
      radRatio r₁ (shrinkRadius r₁ r₂ p.1) ‖p.2.1‖) := by
    let g : unitInterval × unitDisk 2 → (ℝ × ℝ) × ℝ :=
      fun p => ((r₁, shrinkRadius r₁ r₂ p.1), ‖p.2.1‖)
    have hg_cont : Continuous g :=
      (continuous_const.prodMk ((continuous_shrinkRadius r₁ r₂).comp continuous_fst)).prodMk
        (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
    have hg_mem : ∀ p, g p ∈ ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Set.univ) := fun p =>
      ⟨⟨⟨hr₁0, hr₁1⟩, ⟨shrinkRadius_pos hr₁0 hr₂0 p.1, shrinkRadius_lt_one hr₁1 hr₂1 p.1⟩⟩,
        mem_univ _⟩
    exact continuousOn_radRatio.comp_continuous hg_cont hg_mem
  exact hratio.smul (continuous_subtype_val.comp continuous_snd)

private lemma continuous_diskRadialShrink_bwd {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    Continuous (fun p : unitInterval × unitDisk 2 =>
      diskRadialMap (shrinkRadius_pos hr₁0 hr₂0 p.1)
        (shrinkRadius_lt_one hr₁1 hr₂1 p.1) hr₁0 hr₁1 p.2) := by
  refine continuous_induced_rng.mpr ?_
  have hratio : Continuous (fun p : unitInterval × unitDisk 2 =>
      radRatio (shrinkRadius r₁ r₂ p.1) r₁ ‖p.2.1‖) := by
    let g : unitInterval × unitDisk 2 → (ℝ × ℝ) × ℝ :=
      fun p => ((shrinkRadius r₁ r₂ p.1, r₁), ‖p.2.1‖)
    have hg_cont : Continuous g :=
      (((continuous_shrinkRadius r₁ r₂).comp continuous_fst).prodMk continuous_const).prodMk
        (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
    have hg_mem : ∀ p, g p ∈ ((Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ×ˢ Set.univ) := fun p =>
      ⟨⟨⟨shrinkRadius_pos hr₁0 hr₂0 p.1, shrinkRadius_lt_one hr₁1 hr₂1 p.1⟩, ⟨hr₁0, hr₁1⟩⟩,
        mem_univ _⟩
    exact continuousOn_radRatio.comp_continuous hg_cont hg_mem
  exact hratio.smul (continuous_subtype_val.comp continuous_snd)

private lemma continuous_diskRadialMap {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    Continuous (diskRadialMap ha0 ha1 hb0 hb1) := by
  refine continuous_induced_rng.mpr ?_
  have hratio : Continuous (fun x : unitDisk 2 => radRatio a b ‖x.1‖) := by
    let g : unitDisk 2 → (ℝ × ℝ) × ℝ := fun x => ((a, b), ‖x.1‖)
    have hg_cont : Continuous g :=
      continuous_const.prodMk (continuous_norm.comp continuous_subtype_val)
    exact continuousOn_radRatio.comp_continuous hg_cont fun _ =>
      ⟨⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, mem_univ _⟩
  exact hratio.smul continuous_subtype_val

/-- **Piecewise-Linear Radial Normal-Fiber Shrinking Isotopy on `unitDisk 2`**:
For ANY `0 < r₁ < 1` and `0 < r₂ < 1`, constructs an explicit `GlobalIsotopy (unitDisk 2)`
that fixes `0` and the boundary circle `unitSphere 2` pointwise at all times `t ∈ [0, 1]`, and
at `t = 1` carries `closedBall 0 r₁` onto `closedBall 0 r₂`! -/
def diskRadialShrinkIsotopy {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) : GlobalIsotopy (unitDisk 2) where
  homeo t :=
    { toFun := diskRadialMap hr₁0 hr₁1 (shrinkRadius_pos hr₁0 hr₂0 t)
        (shrinkRadius_lt_one hr₁1 hr₂1 t)
      invFun := diskRadialMap (shrinkRadius_pos hr₁0 hr₂0 t)
        (shrinkRadius_lt_one hr₁1 hr₂1 t) hr₁0 hr₁1
      left_inv := diskRadialMap_inv hr₁0 hr₁1 (shrinkRadius_pos hr₁0 hr₂0 t)
        (shrinkRadius_lt_one hr₁1 hr₂1 t)
      right_inv := diskRadialMap_inv (shrinkRadius_pos hr₁0 hr₂0 t)
        (shrinkRadius_lt_one hr₁1 hr₂1 t) hr₁0 hr₁1
      continuous_toFun := continuous_diskRadialMap hr₁0 hr₁1 (shrinkRadius_pos hr₁0 hr₂0 t)
        (shrinkRadius_lt_one hr₁1 hr₂1 t)
      continuous_invFun := continuous_diskRadialMap (shrinkRadius_pos hr₁0 hr₂0 t)
        (shrinkRadius_lt_one hr₁1 hr₂1 t) hr₁0 hr₁1 }
  homeo_zero := by
    apply Homeomorph.ext
    intro x
    apply Subtype.ext
    change radRatio r₁ (shrinkRadius r₁ r₂ 0) ‖x.1‖ • x.1 = x.1
    have hEq : shrinkRadius r₁ r₂ 0 = r₁ := by
      change (1 - (0 : ℝ)) * r₁ + 0 * r₂ = r₁; ring
    rw [hEq, radRatio_self hr₁0 hr₁1, one_smul]
  continuous_fwd := continuous_diskRadialShrink_fwd hr₁0 hr₁1 hr₂0 hr₂1
  continuous_bwd := continuous_diskRadialShrink_bwd hr₁0 hr₁1 hr₂0 hr₂1

lemma diskRadialShrinkIsotopy_fix_zero {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (t : unitInterval) :
    ((diskRadialShrinkIsotopy hr₁0 hr₁1 hr₂0 hr₂1).homeo t
      ⟨0, by simp [unitDisk]⟩).1 = 0 := by
  change radRatio r₁ _ ‖(0 : Euc 2)‖ • (0 : Euc 2) = 0
  exact smul_zero _

lemma diskRadialShrinkIsotopy_fix_sphere {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (t : unitInterval) (x : unitDisk 2) (hx : ‖x.1‖ = 1) :
    (diskRadialShrinkIsotopy hr₁0 hr₁1 hr₂0 hr₂1).homeo t x = x := by
  apply Subtype.ext
  change radRatio r₁ _ ‖x.1‖ • x.1 = x.1
  rw [hx, radRatio_one hr₁1, one_smul]

lemma diskRadialShrinkIsotopy_time_one_ball {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) (x : unitDisk 2) :
    ‖((diskRadialShrinkIsotopy hr₁0 hr₁1 hr₂0 hr₂1).homeo 1 x).1‖ ≤ r₂ ↔ ‖x.1‖ ≤ r₁ := by
  have h1 : shrinkRadius r₁ r₂ 1 = r₂ := by
    change (1 - (1 : ℝ)) * r₁ + 1 * r₂ = r₂; ring
  have hnorm : ‖((diskRadialShrinkIsotopy hr₁0 hr₁1 hr₂0 hr₂1).homeo 1 x).1‖ =
      radScale r₁ r₂ ‖x.1‖ := by
    change ‖radRatio r₁ (shrinkRadius r₁ r₂ 1) ‖x.1‖ • x.1‖ = _
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (radRatio_pos hr₁0 hr₁1 hr₂0 hr₂1),
      radRatio_mul_eq_radScale hr₁0]
  rw [hnorm]
  exact radScale_le_b_iff hr₁0 hr₁1 hr₂0 hr₂1

private lemma tubeExtend_exists
    {M : Type*} [TopologicalSpace M]
    (β : unitSphere 3 × unitDisk 2 → M)
    (hβ_cont : Continuous β)
    (eRange : (unitSphere 3 × unitDisk 2) ≃ₜ Set.range β)
    (heRange : ∀ p, (eRange p).1 = β p)
    (hRange_cl : IsClosed (Set.range β))
    (hβ_open : IsOpen (β '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1})))
    (isoD : GlobalIsotopy (unitDisk 2))
    (hfix_sph : ∀ (t : unitInterval) (y : unitDisk 2), ‖y.1‖ = 1 → isoD.homeo t y = y) :
    ∃ G : GlobalIsotopy M,
      (∀ (t : unitInterval) (m : M),
        m ∉ β '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1}) → G.homeo t m = m) ∧
      (∀ (t : unitInterval) (θ : unitSphere 3) (y : unitDisk 2),
        G.homeo t (β (θ, y)) = β (θ, isoD.homeo t y)) := by
  classical
  let U_tube : Set M := β '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1})
  let fwdM : unitInterval → M → M := fun t m =>
    if hm : m ∈ Set.range β then
      β ((eRange.symm ⟨m, hm⟩).1, isoD.homeo t (eRange.symm ⟨m, hm⟩).2)
    else m
  let bwdM : unitInterval → M → M := fun t m =>
    if hm : m ∈ Set.range β then
      β ((eRange.symm ⟨m, hm⟩).1, (isoD.homeo t).symm (eRange.symm ⟨m, hm⟩).2)
    else m
  have hsymm_β : ∀ (θ : unitSphere 3) (y : unitDisk 2) (hm : β (θ, y) ∈ Set.range β),
      eRange.symm ⟨β (θ, y), hm⟩ = (θ, y) := fun θ y hm => by
    have hsub : (⟨β (θ, y), hm⟩ : Set.range β) = eRange (θ, y) := Subtype.ext (heRange (θ, y)).symm
    rw [hsub, eRange.symm_apply_apply]
  have hfwd_β : ∀ (t : unitInterval) (θ : unitSphere 3) (y : unitDisk 2),
      fwdM t (β (θ, y)) = β (θ, isoD.homeo t y) := fun t θ y => by
    have hm : β (θ, y) ∈ Set.range β := ⟨(θ, y), rfl⟩
    simp only [fwdM, dite_eq_left hm, hsymm_β θ y hm]
  have hbwd_β : ∀ (t : unitInterval) (θ : unitSphere 3) (y : unitDisk 2),
      bwdM t (β (θ, y)) = β (θ, (isoD.homeo t).symm y) := fun t θ y => by
    have hm : β (θ, y) ∈ Set.range β := ⟨(θ, y), rfl⟩
    simp only [bwdM, dite_eq_left hm, hsymm_β θ y hm]
  have hfwd_out : ∀ (t : unitInterval) (m : M), m ∉ U_tube → fwdM t m = m := fun t m hm => by
    by_cases hr : m ∈ Set.range β
    · rcases hr with ⟨⟨θ, y⟩, rfl⟩
      rw [hfwd_β]
      have hy1 : ‖y.1‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp y.2)
          (not_lt.mp fun hlt => hm ⟨(θ, y), ⟨mem_univ _, hlt⟩, rfl⟩)
      rw [hfix_sph t y hy1]
    · simp only [fwdM, dite_eq_right hr]
  have hbwd_out : ∀ (t : unitInterval) (m : M), m ∉ U_tube → bwdM t m = m := fun t m hm => by
    by_cases hr : m ∈ Set.range β
    · rcases hr with ⟨⟨θ, y⟩, rfl⟩
      rw [hbwd_β]
      have hy1 : ‖y.1‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp y.2)
          (not_lt.mp fun hlt => hm ⟨(θ, y), ⟨mem_univ _, hlt⟩, rfl⟩)
      have hfix' : (isoD.homeo t).symm y = y := (isoD.homeo t).symm_apply_eq.mpr (hfix_sph t y hy1).symm
      rw [hfix']
    · simp only [bwdM, dite_eq_right hr]
  let A : Set (unitInterval × M) := Set.univ ×ˢ Set.range β
  let B : Set (unitInterval × M) := Set.univ ×ˢ U_tubeᶜ
  have hA_cl : IsClosed A := isClosed_univ.prod hRange_cl
  have hB_cl : IsClosed B := isClosed_univ.prod hβ_open.isClosed_compl
  have hcov : (Set.univ : Set (unitInterval × M)) ⊆ A ∪ B := fun ⟨_, m⟩ _ => by
    by_cases hr : m ∈ Set.range β
    · exact Or.inl ⟨mem_univ _, hr⟩
    · exact Or.inr ⟨mem_univ _, fun hmem => by rcases hmem with ⟨p, _, rfl⟩; exact hr ⟨p, rfl⟩⟩
  have hz_cont : Continuous (fun q : A => eRange.symm ⟨q.1.2, q.2.2⟩) :=
    eRange.symm.continuous.comp
      (continuous_induced_rng.mpr (continuous_snd.comp continuous_subtype_val))
  have ht_cont : Continuous (fun q : A => q.1.1) := continuous_fst.comp continuous_subtype_val
  have hfwd_cont : Continuous (fun p : unitInterval × M => fwdM p.1 p.2) := by
    have hcA : ContinuousOn (fun p : unitInterval × M => fwdM p.1 p.2) A := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (A.domRestrict fun p : unitInterval × M => fwdM p.1 p.2) = fun q : A =>
          β ((eRange.symm ⟨q.1.2, q.2.2⟩).1,
            isoD.homeo q.1.1 (eRange.symm ⟨q.1.2, q.2.2⟩).2) := by
        funext q
        change fwdM q.1.1 q.1.2 = _
        simp only [fwdM, dite_eq_left q.2.2]
      rw [hfun]
      have h1 : Continuous (fun q : A => (eRange.symm ⟨q.1.2, q.2.2⟩).1) :=
        continuous_fst.comp hz_cont
      have h2 : Continuous (fun q : A => (q.1.1, (eRange.symm ⟨q.1.2, q.2.2⟩).2)) :=
        ht_cont.prodMk (continuous_snd.comp hz_cont)
      have h3 : Continuous (fun q : A => isoD.homeo q.1.1 (eRange.symm ⟨q.1.2, q.2.2⟩).2) :=
        isoD.continuous_fwd.comp h2
      exact hβ_cont.comp (h1.prodMk h3)
    have hcB : ContinuousOn (fun p : unitInterval × M => fwdM p.1 p.2) B :=
      continuous_snd.continuousOn.congr fun p hp => hfwd_out p.1 p.2 hp.2
    exact continuousOn_univ.mp ((hcA.union_of_isClosed hcB hA_cl hB_cl).mono hcov)
  have hbwd_cont : Continuous (fun p : unitInterval × M => bwdM p.1 p.2) := by
    have hcA : ContinuousOn (fun p : unitInterval × M => bwdM p.1 p.2) A := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (A.domRestrict fun p : unitInterval × M => bwdM p.1 p.2) = fun q : A =>
          β ((eRange.symm ⟨q.1.2, q.2.2⟩).1,
            (isoD.homeo q.1.1).symm (eRange.symm ⟨q.1.2, q.2.2⟩).2) := by
        funext q
        change bwdM q.1.1 q.1.2 = _
        simp only [bwdM, dite_eq_left q.2.2]
      rw [hfun]
      have h1 : Continuous (fun q : A => (eRange.symm ⟨q.1.2, q.2.2⟩).1) :=
        continuous_fst.comp hz_cont
      have h2 : Continuous (fun q : A => (q.1.1, (eRange.symm ⟨q.1.2, q.2.2⟩).2)) :=
        ht_cont.prodMk (continuous_snd.comp hz_cont)
      have h3 : Continuous (fun q : A => (isoD.homeo q.1.1).symm (eRange.symm ⟨q.1.2, q.2.2⟩).2) :=
        isoD.continuous_bwd.comp h2
      exact hβ_cont.comp (h1.prodMk h3)
    have hcB : ContinuousOn (fun p : unitInterval × M => bwdM p.1 p.2) B :=
      continuous_snd.continuousOn.congr fun p hp => hbwd_out p.1 p.2 hp.2
    exact continuousOn_univ.mp ((hcA.union_of_isClosed hcB hA_cl hB_cl).mono hcov)
  refine ⟨
    { homeo := fun t =>
        { toFun := fwdM t
          invFun := bwdM t
          left_inv := fun m => by
            by_cases hr : m ∈ Set.range β
            · rcases hr with ⟨⟨θ, y⟩, rfl⟩
              rw [hfwd_β, hbwd_β, (isoD.homeo t).symm_apply_apply]
            · simp only [fwdM, bwdM, dite_eq_right hr]
          right_inv := fun m => by
            by_cases hr : m ∈ Set.range β
            · rcases hr with ⟨⟨θ, y⟩, rfl⟩
              rw [hbwd_β, hfwd_β, (isoD.homeo t).apply_symm_apply]
            · simp only [fwdM, bwdM, dite_eq_right hr]
          continuous_toFun := hfwd_cont.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hbwd_cont.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := by
        apply Homeomorph.ext
        intro m
        by_cases hr : m ∈ Set.range β
        · rcases hr with ⟨⟨θ, y⟩, rfl⟩
          change fwdM 0 (β (θ, y)) = β (θ, y)
          rw [hfwd_β, isoD.homeo_zero]; rfl
        · change fwdM 0 m = m; simp only [fwdM, dite_eq_right hr]
      continuous_fwd := hfwd_cont
      continuous_bwd := hbwd_cont },
    hfwd_out, hfwd_β⟩

/-- **Standalone 3-Handle Attaching-Tube Normal-Radius Shrinking Lemma
(`shrink_attaching_tube_normal_radius`)**:
Given ANY topological embedding `β : unitSphere 3 × unitDisk 2 → M` into a Hausdorff space `M`
whose interior tube `U_tube := β '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1})` is open in `M`,
and ANY radii `0 < r₁ < 1`, `0 < r₂ < 1`, constructs an explicit global topological isotopy
`G : GlobalIsotopy M` such that:
1. `G` fixes `M \ U_tube` pointwise at ALL times `t ∈ [0, 1]`,
2. `G` fixes the core attaching 2-sphere `β '' (Set.univ ×ˢ {0})` pointwise at ALL times `t`,
3. `G.homeo 1` carries the tube `β '' (Set.univ ×ˢ {y | ‖y.1‖ ≤ r₁})` onto the shrunk tube
   `β '' (Set.univ ×ˢ {y | ‖y.1‖ ≤ r₂})`! -/
theorem shrink_attaching_tube_normal_radius
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (β : unitSphere 3 × unitDisk 2 → M)
    (hβ_cont : Continuous β) (hβ_inj : Function.Injective β)
    (hβ_open : IsOpen (β '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1})))
    {r₁ r₂ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    ∃ G : GlobalIsotopy M,
      (∀ (t : unitInterval) (m : M),
        m ∉ β '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1}) → G.homeo t m = m) ∧
      (∀ (t : unitInterval) (θ : unitSphere 3),
        G.homeo t (β (θ, ⟨0, by simp [unitDisk]⟩)) = β (θ, ⟨0, by simp [unitDisk]⟩)) ∧
      (G.homeo 1 '' (β '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ ≤ r₁})) =
        β '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ ≤ r₂})) := by
  have hcomp_S2 : CompactSpace (unitSphere 3) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hcomp_D2 : CompactSpace (unitDisk 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let eRange : (unitSphere 3 × unitDisk 2) ≃ₜ Set.range β :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective β hβ_inj)
      (continuous_induced_rng.mpr hβ_cont)
  have hRange_cl : IsClosed (Set.range β) := (isCompact_range hβ_cont).isClosed
  obtain ⟨G, hG_out, hG_β⟩ := tubeExtend_exists β hβ_cont eRange (fun _ => rfl) hRange_cl hβ_open
    (diskRadialShrinkIsotopy hr₁0 hr₁1 hr₂0 hr₂1)
    (diskRadialShrinkIsotopy_fix_sphere hr₁0 hr₁1 hr₂0 hr₂1)
  refine ⟨G, hG_out, fun t θ => ?_, ?_⟩
  · rw [hG_β]
    congr 2
    exact Subtype.ext (diskRadialShrinkIsotopy_fix_zero hr₁0 hr₁1 hr₂0 hr₂1 t)
  · ext m
    constructor
    · rintro ⟨m', ⟨⟨θ, y⟩, ⟨_, hy1⟩, rfl⟩, rfl⟩
      refine ⟨(θ, (diskRadialShrinkIsotopy hr₁0 hr₁1 hr₂0 hr₂1).homeo 1 y), ⟨mem_univ _, ?_⟩,
        (hG_β 1 θ y).symm⟩
      exact (diskRadialShrinkIsotopy_time_one_ball hr₁0 hr₁1 hr₂0 hr₂1 y).mpr hy1
    · rintro ⟨⟨θ, z⟩, ⟨_, hz2⟩, rfl⟩
      let y := ((diskRadialShrinkIsotopy hr₁0 hr₁1 hr₂0 hr₂1).homeo 1).symm z
      have hy1 : ‖y.1‖ ≤ r₁ := by
        rw [← diskRadialShrinkIsotopy_time_one_ball hr₁0 hr₁1 hr₂0 hr₂1 y]
        simpa [y] using hz2
      refine ⟨β (θ, y), ⟨(θ, y), ⟨mem_univ _, hy1⟩, rfl⟩, ?_⟩
      rw [hG_β]
      simp [y]

end NormalRadiusShrinking

/-! ### Section 2B — Abstract Topological 5D 2/3-Handle Cobordisms -/

section TopologicalHandleCobordisms5D

/-- **5D Topological Lower 2-Handle Cobordism (`Lower2HandleCobordism5D W_lo M₀ M_mid ι`)**:
Models a purely topological 5D cobordism `W_lo` from `M₀` to `M_mid` decomposed into:
- a closed lower collar `collarLo ≃ₜ M₀ × [0, 1/3]`,
- a locally finite, pairwise disjoint family of closed 2-handles `H2 i ≃ₜ ModelH2` (`≃ₜ D² × D³`),
- pairwise disjoint locally finite attaching tubes `A i ⊆ M₀` (`attach2 i : ModelA2 ≃ₜ A i`,
  `≃ₜ S¹ × D³`),
- exposing the belt neighborhoods `belt2 i : ModelBelt2 → M_mid` (`≃ₜ D² × S²`),
compatible with both smooth Morse 2-handles on `{F_self ≤ 5/2}` and purely topological gluings! -/
structure Lower2HandleCobordism5D
    (W_lo M₀ M_mid ι : Type*)
    [TopologicalSpace W_lo] [TopologicalSpace M₀] [TopologicalSpace M_mid] where
  collarLo : Set W_lo
  isClosed_collarLo : IsClosed collarLo
  collarLoHomeo : collarLo ≃ₜ (M₀ × Icc (0 : ℝ) (1 / 3))
  H2 : ι → Set W_lo
  isClosed_H2 : ∀ i, IsClosed (H2 i)
  disjoint_H2 : Pairwise (Disjoint on H2)
  locallyFinite_H2 : LocallyFinite H2
  h2Chart : ∀ i, H2 i ≃ₜ ModelH2
  cover_lo : collarLo ∪ ⋃ i, H2 i = Set.univ
  /-- Attaching tubes `A i ⊆ M₀` (`S¹ × D³`). -/
  A : ι → Set M₀
  isClosed_A : ∀ i, IsClosed (A i)
  disjoint_A : Pairwise (Disjoint on A)
  locallyFinite_A : LocallyFinite A
  attach2 : ∀ i, ModelA2 ≃ₜ A i
  /-- Attaching seam compatibility: `H2 i` glues to `collarLo` at `t = 1/3` along `attach2 i`. -/
  h2_attach_eq : ∀ (i : ι) (q : ModelA2),
    ((h2Chart i).symm ⟨q.1, q.2.1⟩).1 =
      (collarLoHomeo.symm ((attach2 i q).1, ⟨1 / 3, by norm_num, le_rfl⟩)).1
  /-- Belt neighborhoods `D² × S² → M_mid` and top-boundary embedding `topEmb : M_mid → W_lo`. -/
  topEmb : M_mid → W_lo
  continuous_topEmb : Continuous topEmb
  belt2 : ι → ModelBelt2 → M_mid
  continuous_belt2 : ∀ i, Continuous (belt2 i)
  topEmb_belt2 : ∀ (i : ι) (q : ModelBelt2),
    topEmb (belt2 i q) = ((h2Chart i).symm ⟨q.1, q.2.1⟩).1

/-- **5D Topological Upper 3-Handle Cobordism (`Upper3HandleCobordism5D W_hi M_mid M₁ κ`)**:
Models a purely topological 5D cobordism `W_hi` from `M_mid` to `M₁` decomposed into:
- a locally finite, pairwise disjoint family of closed 3-handles `H3 j ≃ₜ ModelH3` (`≃ₜ D³ × D²`),
- a closed upper collar `collarHi ≃ₜ M₁ × unitInterval`,
- pairwise disjoint locally finite attaching tubes `C j ⊆ M_mid` (`attach3 j : ModelAttach3 ≃ₜ C j`,
  `≃ₜ S² × D²`),
compatible with both smooth Morse 3-handles on `{F_self ≥ 5/2}` and topological collar twists! -/
structure Upper3HandleCobordism5D
    (W_hi M_mid M₁ κ : Type*)
    [TopologicalSpace W_hi] [TopologicalSpace M_mid] [TopologicalSpace M₁] where
  collarHi : Set W_hi
  isClosed_collarHi : IsClosed collarHi
  collarHiHomeo : collarHi ≃ₜ (M₁ × unitInterval)
  H3 : κ → Set W_hi
  isClosed_H3 : ∀ j, IsClosed (H3 j)
  disjoint_H3 : Pairwise (Disjoint on H3)
  locallyFinite_H3 : LocallyFinite H3
  h3Chart : ∀ j, H3 j ≃ₜ ModelH3
  cover_hi : collarHi ∪ ⋃ j, H3 j = Set.univ
  /-- Attaching tubes `C j ⊆ M_mid` (`S² × D²`). -/
  C : κ → Set M_mid
  isClosed_C : ∀ j, IsClosed (C j)
  disjoint_C : Pairwise (Disjoint on C)
  locallyFinite_C : LocallyFinite C
  attach3 : ∀ j, ModelAttach3 ≃ₜ C j
  /-- Bottom-boundary embedding `botEmb : M_mid → W_hi` matching `H3 j` along `attach3 j`. -/
  botEmb : M_mid → W_hi
  continuous_botEmb : Continuous botEmb
  botEmb_attach3 : ∀ (j : κ) (q : ModelAttach3),
    botEmb (attach3 j q).1 = ((h3Chart j).symm ⟨q.1, q.2.1⟩).1

/-- **Topological Middle-Level Collar-Twist Transport on `Upper3HandleCobordism5D`**:
Twisting the bottom boundary `M_mid` of `Upper3HandleCobordism5D` by ANY topological
self-homeomorphism `h : M_mid ≃ₜ M_mid` (e.g., `h = F.homeo 1` for the simultaneous topological
Whitney isotopy `F : GlobalIsotopy M_mid`!) yields an `Upper3HandleCobordism5D` whose attaching
tubes are literally `h '' C j` with parametrizations `h ∘ attach3 j`! -/
def Upper3HandleCobordism5D.twistBottom
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [TopologicalSpace M_mid] [TopologicalSpace M₁]
    (U : Upper3HandleCobordism5D W_hi M_mid M₁ κ) (h : M_mid ≃ₜ M_mid) :
    Upper3HandleCobordism5D W_hi M_mid M₁ κ where
  collarHi := U.collarHi
  isClosed_collarHi := U.isClosed_collarHi
  collarHiHomeo := U.collarHiHomeo
  H3 := U.H3
  isClosed_H3 := U.isClosed_H3
  disjoint_H3 := U.disjoint_H3
  locallyFinite_H3 := U.locallyFinite_H3
  h3Chart := U.h3Chart
  cover_hi := U.cover_hi
  C := fun j => h '' U.C j
  isClosed_C := fun j => h.isClosedMap _ (U.isClosed_C j)
  disjoint_C := fun _i _j hij => Set.disjoint_image_of_injective h.injective (U.disjoint_C hij)
  locallyFinite_C := fun m => by
    obtain ⟨O, hOnhds, hOfin⟩ := U.locallyFinite_C (h.symm m)
    refine ⟨h.symm ⁻¹' O, h.symm.continuous.continuousAt.preimage_mem_nhds hOnhds,
      hOfin.subset fun j hj => ?_⟩
    rcases hj with ⟨y, ⟨z, hzC, rfl⟩, hyO⟩
    change h.symm (h z) ∈ O at hyO
    rw [h.symm_apply_apply] at hyO
    exact ⟨z, hzC, hyO⟩
  attach3 := fun j =>
    (U.attach3 j).trans
      { toFun := fun x => ⟨h x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y => ⟨h.symm y.1, by
          rcases y.2 with ⟨z, hzC, hEq⟩
          have : h.symm y.1 = z := by rw [← hEq, h.symm_apply_apply]
          rwa [this]⟩
        left_inv := fun x => Subtype.ext (h.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (h.apply_symm_apply y.1)
        continuous_toFun := continuous_induced_rng.mpr (h.continuous.comp continuous_subtype_val)
        continuous_invFun := continuous_induced_rng.mpr (h.symm.continuous.comp continuous_subtype_val) }
  botEmb := U.botEmb ∘ h.symm
  continuous_botEmb := U.continuous_botEmb.comp h.symm.continuous
  botEmb_attach3 := fun j q => by
    change U.botEmb (h.symm (h (U.attach3 j q).1)) = _
    rw [h.symm_apply_apply]
    exact U.botEmb_attach3 j q

/-- **Topological 5D 2/3-Handle Cobordism With Geometric Cancellation Pairing
(`Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ`)**:
Purely topological 5D cobordism `W'` (ZERO smooth structure required!) split into closed lower
2-handle cobordism `W_lo` and closed upper 3-handle cobordism `W_hi` meeting along `M_mid`,
equipped with a bijection `perm : ι ≃ κ` and locally finite pairwise disjoint closed 4-balls
`B i ⊆ M₀` (with surgered top 4-balls `B1 i ⊆ M₁` and exterior base identification `extBaseIso`)
satisfying the standard topological geometric cancellation conditions of Freedman–Quinn Ch. 7.3.1:
- Each `i`-th 2-handle attaches inside `B i` along `scaleHalfQ4 ∘ gAttHomeo` on `ModelA2`,
- Each `(perm i)`-th 3-handle attaches along the northern belt hemisphere `z = 1/3` of `H2 i`
  (matching coordinates identically, giving the unique transverse intersection point!) and along
  `scaleHalfQ4 ∘ gAttHomeo` on `ModelA3 ⊆ B i \ int(A i)`,
- The surgered top face `B4Top` of `H2 i ∪ H3 (perm i)` meets `collarHi` at `s = 0` inside `B1 i`
  along `scaleHalfQ4 ∘ gTopAligned`,
- Outside the inner 4-balls `B_in i`, `collarLo` at `t = 1/3` meets `collarHi` at `s = 0` directly
  (via `chartB1 i⁻¹ ∘ chartB i` on `B i \ int(B_in i)` and via `extBaseIso` on `(⋃ i, intB i)ᶜ`). -/
structure Topological23HandleCobordism5D
    (W' M₀ M_mid M₁ ι κ : Type*)
    [TopologicalSpace W'] [T2Space W']
    [TopologicalSpace M₀] [TopologicalSpace M_mid] [TopologicalSpace M₁] where
  W_lo : Set W'
  W_hi : Set W'
  isClosed_W_lo : IsClosed W_lo
  isClosed_W_hi : IsClosed W_hi
  cover_W : W_lo ∪ W_hi = Set.univ
  lo : Lower2HandleCobordism5D W_lo M₀ M_mid ι
  hi : Upper3HandleCobordism5D W_hi M_mid M₁ κ
  /-- Middle-level gluing: `topEmb` on `W_lo` and `botEmb` on `W_hi` agree in `W'`. -/
  mid_agree : ∀ m : M_mid, (lo.topEmb m).1 = (hi.botEmb m).1
  /-- Bijection pairing 2-handles with cancelling 3-handles. -/
  perm : ι ≃ κ
  /-- Locally finite pairwise disjoint closed 4-balls `B i ⊆ M₀` enclosing each cancelling pair. -/
  B : ι → Set M₀
  isClosed_B : ∀ i, IsClosed (B i)
  disjoint_B : Pairwise (Disjoint on B)
  locallyFinite_B : LocallyFinite B
  chartB : ∀ i, B i ≃ₜ Q4
  isOpen_intB : ∀ i, IsOpen {m : M₀ | ∃ h : m ∈ B i, (chartB i ⟨m, h⟩).1 ∈ Q4Int}
  /-- Corresponding surgered top 4-balls `B1 i ⊆ M₁`. -/
  B1 : ι → Set M₁
  isClosed_B1 : ∀ i, IsClosed (B1 i)
  disjoint_B1 : Pairwise (Disjoint on B1)
  locallyFinite_B1 : LocallyFinite B1
  chartB1 : ∀ i, B1 i ≃ₜ Q4
  isOpen_intB1 : ∀ i, IsOpen {m : M₁ | ∃ h : m ∈ B1 i, (chartB1 i ⟨m, h⟩).1 ∈ Q4Int}
  /-- Exterior base identification outside `⋃ i, intB i`. -/
  extBaseIso :
    ((⋃ i, {m : M₀ | ∃ h : m ∈ B i, (chartB i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₀) ≃ₜ
    ((⋃ i, {m : M₁ | ∃ h : m ∈ B1 i, (chartB1 i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₁)
  /-- On `∂B i`, `extBaseIso` agrees with `chartB1 i⁻¹ ∘ chartB i`. -/
  extBaseIso_on_bdry : ∀ (i : ι) (w : Q4) (_hw : supNorm4 w.1 = 1)
      (hm : ((chartB i).symm w).1 ∈
        ((⋃ k, {m : M₀ | ∃ h : m ∈ B k, (chartB k ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₀)),
    (extBaseIso ⟨((chartB i).symm w).1, hm⟩).1 = ((chartB1 i).symm w).1
  /-- 2-handle attaching alignment inside `B i`. -/
  attach2_in_B : ∀ (i : ι) (q : ModelA2) (hAtt : q.1 ∈ B4Att),
    (lo.attach2 i q).1 = ((chartB i).symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩))).1
  /-- 3-handle southern-hemisphere alignment onto the northern belt of `H2 i` (`z = 1/3`). -/
  attach3_south_on_belt2 : ∀ (i : ι) (q : P5) (h2 : q ∈ ModelH2) (h3 : q ∈ ModelH3),
    ((lo.h2Chart i).symm ⟨q, h2⟩).1.1 = ((hi.h3Chart (perm i)).symm ⟨q, h3⟩).1.1
  /-- 3-handle northern-hemisphere alignment onto `B i \ int(A i)` at `t = 1/3`. -/
  attach3_north_on_lower : ∀ (i : ι) (q : P5) (h3 : q ∈ ModelH3) (hAtt : q ∈ B4Att),
    ((hi.h3Chart (perm i)).symm ⟨q, h3⟩).1.1 =
      (lo.collarLoHomeo.symm
        (((chartB i).symm (scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩))).1,
         ⟨1 / 3, by norm_num, le_rfl⟩)).1.1
  /-- Unattached belt of `H2 i` meets `collarHi` at `s = 0` inside `B1 i`. -/
  belt2_south_on_upper : ∀ (i : ι) (q : P5) (h2 : q ∈ ModelH2) (hTop : q ∈ B4Top),
    ((lo.h2Chart i).symm ⟨q, h2⟩).1.1 =
      (hi.collarHiHomeo.symm
        (((chartB1 i).symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩))).1, 0)).1.1
  /-- Belt of `H3 (perm i)` meets `collarHi` at `s = 0` inside `B1 i`. -/
  belt3_on_upper : ∀ (i : ι) (q : P5) (h3 : q ∈ ModelH3) (hTop : q ∈ B4Top),
    ((hi.h3Chart (perm i)).symm ⟨q, h3⟩).1.1 =
      (hi.collarHiHomeo.symm
        (((chartB1 i).symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩))).1, 0)).1.1
  /-- Outside `int(B_in i)` inside `B i`, `collarHi` at `s = 0` meets `collarLo` at `t = 1/3`. -/
  collar_glue_in_B : ∀ (i : ι) (w : Q4) (_hw : 1 / 2 ≤ supNorm4 w.1),
    (hi.collarHiHomeo.symm (((chartB1 i).symm w).1, 0)).1.1 =
      (lo.collarLoHomeo.symm (((chartB i).symm w).1, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1
  /-- Outside `⋃ i, intB i`, `collarHi` at `s = 0` meets `collarLo` at `t = 1/3` via `extBaseIso`. -/
  collar_glue_ext : ∀ (m : ((⋃ i, {m : M₀ | ∃ h : m ∈ B i, (chartB i ⟨m, h⟩).1 ∈ Q4Int})ᶜ : Set M₀)),
    (hi.collarHiHomeo.symm ((extBaseIso m).1, 0)).1.1 =
      (lo.collarLoHomeo.symm (m.1, ⟨1 / 3, by norm_num, le_rfl⟩)).1.1
  /-- Exact seam exclusivity conditions (the 6 pairwise intersections among `collarLo`, `H2`, `H3`,
  `collarHi` inside `W'` occur ONLY along their prescribed attaching/belt boundaries!). -/
  inter_lower_H2 : ∀ (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH2),
    (lo.collarLoHomeo.symm (m, t)).1.1 = ((lo.h2Chart i).symm q).1.1 →
      ∃ hAtt : q.1 ∈ B4Att,
        t.1 = 1 / 3 ∧ m = ((chartB i).symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩))).1
  inter_lower_H3 : ∀ (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (q : ModelH3),
    (lo.collarLoHomeo.symm (m, t)).1.1 = ((hi.h3Chart (perm i)).symm q).1.1 →
      ∃ hAtt : q.1 ∈ B4Att,
        t.1 = 1 / 3 ∧ m = ((chartB i).symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩))).1
  inter_H2_H3 : ∀ (i k : ι) (q₂ : ModelH2) (q₃ : ModelH3),
    ((lo.h2Chart i).symm q₂).1.1 = ((hi.h3Chart (perm k)).symm q₃).1.1 →
      i = k ∧ q₂.1 = q₃.1
  inter_upper_H2 : ∀ (i : ι) (m₁ : M₁) (s : unitInterval) (q : ModelH2),
    (hi.collarHiHomeo.symm (m₁, s)).1.1 = ((lo.h2Chart i).symm q).1.1 →
      ∃ hTop : q.1 ∈ B4Top,
        s = 0 ∧ m₁ = ((chartB1 i).symm (scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩))).1
  inter_upper_H3 : ∀ (i : ι) (m₁ : M₁) (s : unitInterval) (q : ModelH3),
    (hi.collarHiHomeo.symm (m₁, s)).1.1 = ((hi.h3Chart (perm i)).symm q).1.1 →
      ∃ hTop : q.1 ∈ B4Top,
        s = 0 ∧ m₁ = ((chartB1 i).symm (scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩))).1
  inter_lower_upper : ∀ (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (m₁ : M₁) (s : unitInterval),
    (lo.collarLoHomeo.symm (m, t)).1.1 = (hi.collarHiHomeo.symm (m₁, s)).1.1 →
      t.1 = 1 / 3 ∧ s = 0 ∧
      (∀ (i : ι) (hm : m ∈ B i), ∃ hm₁ : m₁ ∈ B1 i,
        chartB i ⟨m, hm⟩ = chartB1 i ⟨m₁, hm₁⟩ ∧ 1 / 2 ≤ supNorm4 (chartB i ⟨m, hm⟩).1) ∧
      (∀ (i : ι) (hm₁ : m₁ ∈ B1 i), ∃ hm : m ∈ B i,
        chartB i ⟨m, hm⟩ = chartB1 i ⟨m₁, hm₁⟩ ∧ 1 / 2 ≤ supNorm4 (chartB i ⟨m, hm⟩).1) ∧
      (∀ (hm : m ∈ ((⋃ i, {x : M₀ | ∃ h : x ∈ B i, (chartB i ⟨x, h⟩).1 ∈ Q4Int})ᶜ : Set M₀)),
        m₁ = (extBaseIso ⟨m, hm⟩).1)

namespace Topological23HandleCobordism5D

variable {W' M₀ M_mid M₁ ι κ : Type*}
variable [TopologicalSpace W'] [T2Space W']
variable [TopologicalSpace M₀] [TopologicalSpace M_mid] [TopologicalSpace M₁]

/-- Bottom boundary embedding `M₀ → W'` (`m ↦ collarLo(m, 0)`). -/
def bottomEmb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (m : M₀) : W' :=
  (H.lo.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1

/-- Open interior `intB i ⊆ B i ⊆ M₀` of the `i`-th 4-ball. -/
abbrev intB (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) : Set M₀ :=
  {m : M₀ | ∃ h : m ∈ H.B i, (H.chartB i ⟨m, h⟩).1 ∈ Q4Int}

/-- Open interior `intB1 i ⊆ B1 i ⊆ M₁` of the `i`-th surgered top 4-ball. -/
abbrev intB1 (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) : Set M₁ :=
  {m : M₁ | ∃ h : m ∈ H.B1 i, (H.chartB1 i ⟨m, h⟩).1 ∈ Q4Int}

/-- Lower collar embedding into `W'`. -/
def collarLoEmb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (p : M₀ × Icc (0 : ℝ) (1 / 3)) : W' :=
  (H.lo.collarLoHomeo.symm p).1.1

/-- Upper collar embedding into `W'`. -/
def collarHiEmb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (p : M₁ × unitInterval) : W' :=
  (H.hi.collarHiHomeo.symm p).1.1

/-- `i`-th 2-handle embedding into `W'`. -/
def h2Emb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) (q : ModelH2) : W' :=
  ((H.lo.h2Chart i).symm q).1.1

/-- `j`-th 3-handle embedding into `W'`. -/
def h3Emb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (j : κ) (q : ModelH3) : W' :=
  ((H.hi.h3Chart j).symm q).1.1

end Topological23HandleCobordism5D

end TopologicalHandleCobordisms5D

/-! ## Part 3 — Main Topological 5D 2/3-Handle Cancellation Theorems -/

section MainTopologicalCancellation5D

private lemma locallyFinite_image_of_isClosedEmbedding
    {A X α : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {f : A → X} (hf : IsClosedEmbedding f) {S : α → Set A} (hS : LocallyFinite S) :
    LocallyFinite (fun i => f '' S i) := by
  intro x
  by_cases hx : x ∈ Set.range f
  · rcases hx with ⟨a, rfl⟩
    obtain ⟨U, hUnhds, hUfin⟩ := hS a
    rw [hf.isInducing.nhds_eq_comap] at hUnhds
    obtain ⟨V, hVnhds, hVU⟩ := Filter.mem_comap.mp hUnhds
    refine ⟨V, hVnhds, hUfin.subset fun i hi => ?_⟩
    rcases hi with ⟨y, ⟨z, hzS, rfl⟩, hyV⟩
    exact ⟨z, hzS, hVU hyV⟩
  · refine ⟨(Set.range f)ᶜ, hf.isClosed_range.isOpen_compl.mem_nhds hx, Set.finite_empty.subset ?_⟩
    intro i hi
    rcases hi with ⟨y, ⟨z, _, rfl⟩, hyNot⟩
    exact False.elim (hyNot ⟨z, rfl⟩)

private lemma locallyFinite_union_pair
    {X α : Type*} [TopologicalSpace X] {S T : α → Set X}
    (hS : LocallyFinite S) (hT : LocallyFinite T) :
    LocallyFinite (fun i => S i ∪ T i) := by
  intro x
  obtain ⟨U₁, hU₁, hf₁⟩ := hS x
  obtain ⟨U₂, hU₂, hf₂⟩ := hT x
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hf₁.union hf₂).subset fun i hi => ?_⟩
  rcases hi with ⟨y, hyS | hyT, hy₁, hy₂⟩
  · exact Or.inl ⟨y, hyS, hy₁⟩
  · exact Or.inr ⟨y, hyT, hy₂⟩

private lemma locallyFinite_prod_univ
    {X Y α : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : α → Set X}
    (hS : LocallyFinite S) :
    LocallyFinite (fun i => S i ×ˢ (Set.univ : Set Y)) := by
  intro ⟨x, y⟩
  obtain ⟨U, hU, hf⟩ := hS x
  have hnhds : U ×ˢ (Set.univ : Set Y) ∈ 𝓝 (x, y) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hU Filter.univ_mem
  refine ⟨U ×ˢ Set.univ, hnhds, hf.subset fun i hi => ?_⟩
  rcases hi with ⟨⟨a, b⟩, ⟨haS, _⟩, ⟨haU, _⟩⟩
  exact ⟨a, haS, haU⟩

private lemma scaleHalfQ4_mem_Q4Int (w : Q4) : (scaleHalfQ4 w).1 ∈ Q4Int := by
  change supNorm4 ((1 / 2 : ℝ) • w.1) < 1
  rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hw : supNorm4 w.1 ≤ 1 := w.2
  linarith

namespace Topological23HandleCobordism5D

variable {W' M₀ M_mid M₁ ι κ : Type*}
variable [TopologicalSpace W'] [T2Space W']
variable [TopologicalSpace M₀] [TopologicalSpace M_mid] [TopologicalSpace M₁]

/-- Lower collar as a closed subset of `W'`. -/
def collarLoSet (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) : Set W' :=
  Subtype.val '' H.lo.collarLo

/-- Upper collar as a closed subset of `W'`. -/
def collarHiSet (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) : Set W' :=
  Subtype.val '' H.hi.collarHi

/-- `i`-th 2-handle as a closed subset of `W'`. -/
def h2Set (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) : Set W' :=
  Subtype.val '' H.lo.H2 i

/-- `j`-th 3-handle as a closed subset of `W'`. -/
def h3Set (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (j : κ) : Set W' :=
  Subtype.val '' H.hi.H3 j

lemma isClosedEmbedding_collarLoEmb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    IsClosedEmbedding H.collarLoEmb :=
  (H.isClosed_W_lo.isClosedEmbedding_subtypeVal.comp
    H.lo.isClosed_collarLo.isClosedEmbedding_subtypeVal).comp
    H.lo.collarLoHomeo.symm.isClosedEmbedding

lemma isClosedEmbedding_collarHiEmb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    IsClosedEmbedding H.collarHiEmb :=
  (H.isClosed_W_hi.isClosedEmbedding_subtypeVal.comp
    H.hi.isClosed_collarHi.isClosedEmbedding_subtypeVal).comp
    H.hi.collarHiHomeo.symm.isClosedEmbedding

lemma isClosedEmbedding_h2Emb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    IsClosedEmbedding (H.h2Emb i) :=
  (H.isClosed_W_lo.isClosedEmbedding_subtypeVal.comp
    (H.lo.isClosed_H2 i).isClosedEmbedding_subtypeVal).comp
    (H.lo.h2Chart i).symm.isClosedEmbedding

lemma isClosedEmbedding_h3Emb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (j : κ) :
    IsClosedEmbedding (H.h3Emb j) :=
  (H.isClosed_W_hi.isClosedEmbedding_subtypeVal.comp
    (H.hi.isClosed_H3 j).isClosedEmbedding_subtypeVal).comp
    (H.hi.h3Chart j).symm.isClosedEmbedding

lemma range_collarLoEmb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    Set.range H.collarLoEmb = H.collarLoSet := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(H.lo.collarLoHomeo.symm p).1, (H.lo.collarLoHomeo.symm p).2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨H.lo.collarLoHomeo ⟨y, hy⟩, ?_⟩
    change (H.lo.collarLoHomeo.symm (H.lo.collarLoHomeo ⟨y, hy⟩)).1.1 = y.1
    rw [H.lo.collarLoHomeo.symm_apply_apply]

lemma range_collarHiEmb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    Set.range H.collarHiEmb = H.collarHiSet := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(H.hi.collarHiHomeo.symm p).1, (H.hi.collarHiHomeo.symm p).2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨H.hi.collarHiHomeo ⟨y, hy⟩, ?_⟩
    change (H.hi.collarHiHomeo.symm (H.hi.collarHiHomeo ⟨y, hy⟩)).1.1 = y.1
    rw [H.hi.collarHiHomeo.symm_apply_apply]

lemma range_h2Emb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    Set.range (H.h2Emb i) = H.h2Set i := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨((H.lo.h2Chart i).symm q).1, ((H.lo.h2Chart i).symm q).2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨H.lo.h2Chart i ⟨y, hy⟩, ?_⟩
    change ((H.lo.h2Chart i).symm (H.lo.h2Chart i ⟨y, hy⟩)).1.1 = y.1
    rw [(H.lo.h2Chart i).symm_apply_apply]

lemma range_h3Emb (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (j : κ) :
    Set.range (H.h3Emb j) = H.h3Set j := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨((H.hi.h3Chart j).symm q).1, ((H.hi.h3Chart j).symm q).2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨H.hi.h3Chart j ⟨y, hy⟩, ?_⟩
    change ((H.hi.h3Chart j).symm (H.hi.h3Chart j ⟨y, hy⟩)).1.1 = y.1
    rw [(H.hi.h3Chart j).symm_apply_apply]

lemma isClosed_collarLoSet (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    IsClosed H.collarLoSet :=
  H.range_collarLoEmb ▸ H.isClosedEmbedding_collarLoEmb.isClosed_range

lemma isClosed_collarHiSet (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    IsClosed H.collarHiSet :=
  H.range_collarHiEmb ▸ H.isClosedEmbedding_collarHiEmb.isClosed_range

lemma isClosed_h2Set (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    IsClosed (H.h2Set i) :=
  (H.range_h2Emb i) ▸ (H.isClosedEmbedding_h2Emb i).isClosed_range

lemma isClosed_h3Set (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (j : κ) :
    IsClosed (H.h3Set j) :=
  (H.range_h3Emb j) ▸ (H.isClosedEmbedding_h3Emb j).isClosed_range

lemma cover_four_pieces (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    H.collarLoSet ∪ H.collarHiSet ∪ (⋃ i, H.h2Set i) ∪ (⋃ i, H.h3Set (H.perm i)) = Set.univ := by
  ext x
  simp only [mem_univ, iff_true, mem_union, mem_iUnion]
  have hx : x ∈ H.W_lo ∪ H.W_hi := H.cover_W.symm ▸ mem_univ x
  rcases hx with hlo | hhi
  · have hcov : (⟨x, hlo⟩ : H.W_lo) ∈ H.lo.collarLo ∪ ⋃ i, H.lo.H2 i :=
      H.lo.cover_lo.symm ▸ mem_univ _
    rcases hcov with hc | hh2
    · exact Or.inl (Or.inl (Or.inl ⟨⟨x, hlo⟩, hc, rfl⟩))
    · rcases mem_iUnion.mp hh2 with ⟨i, hi⟩
      exact Or.inl (Or.inr ⟨i, ⟨x, hlo⟩, hi, rfl⟩)
  · have hcov : (⟨x, hhi⟩ : H.W_hi) ∈ H.hi.collarHi ∪ ⋃ j, H.hi.H3 j :=
      H.hi.cover_hi.symm ▸ mem_univ _
    rcases hcov with hc | hh3
    · exact Or.inl (Or.inl (Or.inr ⟨⟨x, hhi⟩, hc, rfl⟩))
    · rcases mem_iUnion.mp hh3 with ⟨j, hj⟩
      refine Or.inr ⟨H.perm.symm j, ⟨x, hhi⟩, ?_, rfl⟩
      rwa [H.perm.apply_symm_apply]

lemma locallyFinite_h2Set (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    LocallyFinite H.h2Set :=
  locallyFinite_image_of_isClosedEmbedding H.isClosed_W_lo.isClosedEmbedding_subtypeVal
    H.lo.locallyFinite_H2

lemma locallyFinite_h3Set_perm (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    LocallyFinite (fun i => H.h3Set (H.perm i)) := by
  have hlf : LocallyFinite H.h3Set :=
    locallyFinite_image_of_isClosedEmbedding H.isClosed_W_hi.isClosedEmbedding_subtypeVal
      H.hi.locallyFinite_H3
  exact hlf.comp_injective H.perm.injective

lemma intB_subset_B (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    H.intB i ⊆ H.B i := fun _ ⟨h, _⟩ => h

lemma intB1_subset_B1 (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    H.intB1 i ⊆ H.B1 i := fun _ ⟨h, _⟩ => h

/-- The `i`-th closed cancelling 5-ball block `Block i ⊆ W'`, assembled from the lower collar over
`B i`, the 2-handle `H2 i`, its cancelling 3-handle `H3 (perm i)`, and the upper collar over
`B1 i`. -/
def Block (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) : Set W' :=
  (H.collarLoEmb '' (H.B i ×ˢ Set.univ)) ∪
  (H.h2Set i) ∪
  (H.h3Set (H.perm i)) ∪
  (H.collarHiEmb '' (H.B1 i ×ˢ Set.univ))

/-- Open interior `BlockInt i ⊆ Block i` (strictly inside `intB i` / `intB1 i` on the collars,
and containing the entire handle pair `H2 i ∪ H3 (perm i)`). -/
def BlockInt (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) : Set W' :=
  (H.collarLoEmb '' (H.intB i ×ˢ Set.univ)) ∪
  (H.h2Set i) ∪
  (H.h3Set (H.perm i)) ∪
  (H.collarHiEmb '' (H.intB1 i ×ˢ Set.univ))

lemma isClosed_Block (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    IsClosed (H.Block i) :=
  (((H.isClosedEmbedding_collarLoEmb.isClosedMap _ ((H.isClosed_B i).prod isClosed_univ)).union
    (H.isClosed_h2Set i)).union
    (H.isClosed_h3Set (H.perm i))).union
    (H.isClosedEmbedding_collarHiEmb.isClosedMap _ ((H.isClosed_B1 i).prod isClosed_univ))

lemma locallyFinite_Block (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    LocallyFinite H.Block :=
  locallyFinite_union_pair
    (locallyFinite_union_pair
      (locallyFinite_union_pair
        (locallyFinite_image_of_isClosedEmbedding H.isClosedEmbedding_collarLoEmb
          (locallyFinite_prod_univ H.locallyFinite_B))
        H.locallyFinite_h2Set)
      H.locallyFinite_h3Set_perm)
    (locallyFinite_image_of_isClosedEmbedding H.isClosedEmbedding_collarHiEmb
      (locallyFinite_prod_univ H.locallyFinite_B1))

lemma BlockInt_subset_Block (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    H.BlockInt i ⊆ H.Block i := by
  intro x hx
  rcases hx with ((h1 | h2) | h3) | h4
  · rcases h1 with ⟨p, ⟨hm, _⟩, rfl⟩
    exact Or.inl (Or.inl (Or.inl ⟨p, ⟨H.intB_subset_B i hm, mem_univ _⟩, rfl⟩))
  · exact Or.inl (Or.inl (Or.inr h2))
  · exact Or.inl (Or.inr h3)
  · rcases h4 with ⟨p, ⟨hm1, _⟩, rfl⟩
    exact Or.inr ⟨p, ⟨H.intB1_subset_B1 i hm1, mem_univ _⟩, rfl⟩

lemma disjoint_Block (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    Pairwise (Disjoint on H.Block) := by
  intro i j hij
  change Disjoint (H.Block i) (H.Block j)
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hB : Disjoint (H.B i) (H.B j) := H.disjoint_B hij
  have hB1 : Disjoint (H.B1 i) (H.B1 j) := H.disjoint_B1 hij
  rcases hxi with ((h1 | h2) | h3) | h4
  · -- x ∈ collarLo B i
    rcases h1 with ⟨⟨m, t⟩, ⟨hmB, _⟩, rfl⟩
    rcases hxj with ((h1' | h2') | h3') | h4'
    · rcases h1' with ⟨⟨m', t'⟩, ⟨hm'B, _⟩, hEq⟩
      have hmt := H.isClosedEmbedding_collarLoEmb.injective hEq
      have hm_eq : m' = m := congrArg Prod.fst hmt
      exact Set.disjoint_left.mp hB hmB (hm_eq ▸ hm'B)
    · rw [← H.range_h2Emb j] at h2'
      rcases h2' with ⟨q, hEq⟩
      obtain ⟨hAtt, _, hmEq⟩ := H.inter_lower_H2 j m t q hEq.symm
      have hmBj : m ∈ H.B j := hmEq ▸ ((H.chartB j).symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩))).2
      exact Set.disjoint_left.mp hB hmB hmBj
    · rw [← H.range_h3Emb (H.perm j)] at h3'
      rcases h3' with ⟨q, hEq⟩
      obtain ⟨hAtt, _, hmEq⟩ := H.inter_lower_H3 j m t q hEq.symm
      have hmBj : m ∈ H.B j := hmEq ▸ ((H.chartB j).symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩))).2
      exact Set.disjoint_left.mp hB hmB hmBj
    · rcases h4' with ⟨⟨m₁, s⟩, ⟨hm₁B1, _⟩, hEq⟩
      obtain ⟨_, _, hlu, _, _⟩ := H.inter_lower_upper m t m₁ s hEq.symm
      obtain ⟨hm₁B1i, _, _⟩ := hlu i hmB
      exact Set.disjoint_left.mp hB1 hm₁B1i hm₁B1
  · -- x ∈ h2Set i
    rw [← H.range_h2Emb i] at h2
    rcases h2 with ⟨q, rfl⟩
    rcases hxj with ((h1' | h2') | h3') | h4'
    · rcases h1' with ⟨⟨m', t'⟩, ⟨hm'B, _⟩, hEq⟩
      obtain ⟨hAtt, _, hmEq⟩ := H.inter_lower_H2 i m' t' q hEq
      have hm'Bi : m' ∈ H.B i := hmEq ▸ ((H.chartB i).symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩))).2
      exact Set.disjoint_left.mp hB hm'Bi hm'B
    · rw [← H.range_h2Emb j] at h2'
      rcases h2' with ⟨q', hEq⟩
      have hSub : ((H.lo.h2Chart j).symm q').1 = ((H.lo.h2Chart i).symm q).1 := Subtype.ext hEq
      exact Set.disjoint_left.mp (H.lo.disjoint_H2 hij)
        (((H.lo.h2Chart i).symm q).2) (hSub ▸ ((H.lo.h2Chart j).symm q').2)
    · rw [← H.range_h3Emb (H.perm j)] at h3'
      rcases h3' with ⟨q', hEq⟩
      exact hij (H.inter_H2_H3 i j q q' hEq.symm).1
    · rcases h4' with ⟨⟨m₁, s⟩, ⟨hm₁B1, _⟩, hEq⟩
      obtain ⟨hTop, _, hm₁Eq⟩ := H.inter_upper_H2 i m₁ s q hEq
      have hm₁Bi : m₁ ∈ H.B1 i :=
        hm₁Eq ▸ ((H.chartB1 i).symm (scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩))).2
      exact Set.disjoint_left.mp hB1 hm₁Bi hm₁B1
  · -- x ∈ h3Set (perm i)
    rw [← H.range_h3Emb (H.perm i)] at h3
    rcases h3 with ⟨q, rfl⟩
    rcases hxj with ((h1' | h2') | h3') | h4'
    · rcases h1' with ⟨⟨m', t'⟩, ⟨hm'B, _⟩, hEq⟩
      obtain ⟨hAtt, _, hmEq⟩ := H.inter_lower_H3 i m' t' q hEq
      have hm'Bi : m' ∈ H.B i := hmEq ▸ ((H.chartB i).symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩))).2
      exact Set.disjoint_left.mp hB hm'Bi hm'B
    · rw [← H.range_h2Emb j] at h2'
      rcases h2' with ⟨q', hEq⟩
      exact hij (H.inter_H2_H3 j i q' q hEq).1.symm
    · rw [← H.range_h3Emb (H.perm j)] at h3'
      rcases h3' with ⟨q', hEq⟩
      have hSub : ((H.hi.h3Chart (H.perm j)).symm q').1 = ((H.hi.h3Chart (H.perm i)).symm q).1 :=
        Subtype.ext hEq
      exact Set.disjoint_left.mp (H.hi.disjoint_H3 (H.perm.injective.ne hij))
        (((H.hi.h3Chart (H.perm i)).symm q).2) (hSub ▸ ((H.hi.h3Chart (H.perm j)).symm q').2)
    · rcases h4' with ⟨⟨m₁, s⟩, ⟨hm₁B1, _⟩, hEq⟩
      obtain ⟨hTop, _, hm₁Eq⟩ := H.inter_upper_H3 i m₁ s q hEq
      have hm₁Bi : m₁ ∈ H.B1 i :=
        hm₁Eq ▸ ((H.chartB1 i).symm (scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩))).2
      exact Set.disjoint_left.mp hB1 hm₁Bi hm₁B1
  · -- x ∈ collarHi B1 i
    rcases h4 with ⟨⟨m₁, s⟩, ⟨hm₁B1, _⟩, rfl⟩
    rcases hxj with ((h1' | h2') | h3') | h4'
    · rcases h1' with ⟨⟨m', t'⟩, ⟨hm'B, _⟩, hEq⟩
      obtain ⟨_, _, _, hul, _⟩ := H.inter_lower_upper m' t' m₁ s hEq
      obtain ⟨hm'Bi, _, _⟩ := hul i hm₁B1
      exact Set.disjoint_left.mp hB hm'Bi hm'B
    · rw [← H.range_h2Emb j] at h2'
      rcases h2' with ⟨q, hEq⟩
      obtain ⟨hTop, _, hm₁Eq⟩ := H.inter_upper_H2 j m₁ s q hEq.symm
      have hm₁Bj : m₁ ∈ H.B1 j :=
        hm₁Eq ▸ ((H.chartB1 j).symm (scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩))).2
      exact Set.disjoint_left.mp hB1 hm₁B1 hm₁Bj
    · rw [← H.range_h3Emb (H.perm j)] at h3'
      rcases h3' with ⟨q, hEq⟩
      obtain ⟨hTop, _, hm₁Eq⟩ := H.inter_upper_H3 j m₁ s q hEq.symm
      have hm₁Bj : m₁ ∈ H.B1 j :=
        hm₁Eq ▸ ((H.chartB1 j).symm (scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩))).2
      exact Set.disjoint_left.mp hB1 hm₁B1 hm₁Bj
    · rcases h4' with ⟨⟨m₁', s'⟩, ⟨hm₁'B1, _⟩, hEq⟩
      have hms := H.isClosedEmbedding_collarHiEmb.injective hEq
      have hm₁_eq : m₁' = m₁ := congrArg Prod.fst hms
      exact Set.disjoint_left.mp hB1 hm₁B1 (hm₁_eq ▸ hm₁'B1)

lemma collarLoEmb_mem_BlockInt_iff (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (i : ι) (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) :
    H.collarLoEmb (m, t) ∈ H.BlockInt i ↔ m ∈ H.intB i := by
  constructor
  · intro hx
    rcases hx with ((h1 | h2) | h3) | h4
    · rcases h1 with ⟨⟨m', t'⟩, ⟨hm', _⟩, hEq⟩
      have hm_eq : m' = m := congrArg Prod.fst (H.isClosedEmbedding_collarLoEmb.injective hEq)
      exact hm_eq ▸ hm'
    · rw [← H.range_h2Emb i] at h2
      rcases h2 with ⟨q, hEq⟩
      obtain ⟨hAtt, _, hmEq⟩ := H.inter_lower_H2 i m t q hEq.symm
      set w := scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩)
      have hmB : m ∈ H.B i := hmEq ▸ ((H.chartB i).symm w).2
      refine ⟨hmB, ?_⟩
      have hsub : (⟨m, hmB⟩ : H.B i) = (H.chartB i).symm w := Subtype.ext hmEq
      rw [hsub, (H.chartB i).apply_symm_apply]
      exact scaleHalfQ4_mem_Q4Int _
    · rw [← H.range_h3Emb (H.perm i)] at h3
      rcases h3 with ⟨q, hEq⟩
      obtain ⟨hAtt, _, hmEq⟩ := H.inter_lower_H3 i m t q hEq.symm
      set w := scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩)
      have hmB : m ∈ H.B i := hmEq ▸ ((H.chartB i).symm w).2
      refine ⟨hmB, ?_⟩
      have hsub : (⟨m, hmB⟩ : H.B i) = (H.chartB i).symm w := Subtype.ext hmEq
      rw [hsub, (H.chartB i).apply_symm_apply]
      exact scaleHalfQ4_mem_Q4Int _
    · rcases h4 with ⟨⟨m₁, s⟩, ⟨⟨hm₁B1, hInt1⟩, _⟩, hEq⟩
      obtain ⟨_, _, _, hul, _⟩ := H.inter_lower_upper m t m₁ s hEq.symm
      obtain ⟨hmB, hChartEq, _⟩ := hul i hm₁B1
      exact ⟨hmB, hChartEq.symm ▸ hInt1⟩
  · intro hm
    exact Or.inl (Or.inl (Or.inl ⟨(m, t), ⟨hm, mem_univ _⟩, rfl⟩))

lemma collarHiEmb_mem_BlockInt_iff (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (i : ι) (m₁ : M₁) (s : unitInterval) :
    H.collarHiEmb (m₁, s) ∈ H.BlockInt i ↔ m₁ ∈ H.intB1 i := by
  constructor
  · intro hx
    rcases hx with ((h1 | h2) | h3) | h4
    · rcases h1 with ⟨⟨m, t⟩, ⟨⟨hmB, hInt⟩, _⟩, hEq⟩
      obtain ⟨_, _, hlu, _, _⟩ := H.inter_lower_upper m t m₁ s hEq
      obtain ⟨hm₁B1, hChartEq, _⟩ := hlu i hmB
      exact ⟨hm₁B1, hChartEq ▸ hInt⟩
    · rw [← H.range_h2Emb i] at h2
      rcases h2 with ⟨q, hEq⟩
      obtain ⟨hTop, _, hm₁Eq⟩ := H.inter_upper_H2 i m₁ s q hEq.symm
      set w := scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩)
      have hm₁B1 : m₁ ∈ H.B1 i := hm₁Eq ▸ ((H.chartB1 i).symm w).2
      refine ⟨hm₁B1, ?_⟩
      have hsub : (⟨m₁, hm₁B1⟩ : H.B1 i) = (H.chartB1 i).symm w := Subtype.ext hm₁Eq
      rw [hsub, (H.chartB1 i).apply_symm_apply]
      exact scaleHalfQ4_mem_Q4Int _
    · rw [← H.range_h3Emb (H.perm i)] at h3
      rcases h3 with ⟨q, hEq⟩
      obtain ⟨hTop, _, hm₁Eq⟩ := H.inter_upper_H3 i m₁ s q hEq.symm
      set w := scaleHalfQ4 (gTopAligned ⟨q.1, hTop⟩)
      have hm₁B1 : m₁ ∈ H.B1 i := hm₁Eq ▸ ((H.chartB1 i).symm w).2
      refine ⟨hm₁B1, ?_⟩
      have hsub : (⟨m₁, hm₁B1⟩ : H.B1 i) = (H.chartB1 i).symm w := Subtype.ext hm₁Eq
      rw [hsub, (H.chartB1 i).apply_symm_apply]
      exact scaleHalfQ4_mem_Q4Int _
    · rcases h4 with ⟨⟨m₁', s'⟩, ⟨hm₁', _⟩, hEq⟩
      have hm₁_eq : m₁' = m₁ := congrArg Prod.fst (H.isClosedEmbedding_collarHiEmb.injective hEq)
      exact hm₁_eq ▸ hm₁'
  · intro hm₁
    exact Or.inr ⟨(m₁, s), ⟨hm₁, mem_univ _⟩, rfl⟩

lemma isOpen_BlockInt (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    IsOpen (H.BlockInt i) := by
  rw [← isClosed_compl_iff]
  have hEq : (H.BlockInt i)ᶜ =
      (H.collarLoEmb '' ((H.intB i)ᶜ ×ˢ Set.univ)) ∪
      (H.collarHiEmb '' ((H.intB1 i)ᶜ ×ˢ Set.univ)) ∪
      (⋃ k : {k : ι // k ≠ i}, H.h2Set k.1) ∪
      (⋃ k : {k : ι // k ≠ i}, H.h3Set (H.perm k.1)) := by
    ext x
    constructor
    · intro hxNot
      have hxCov : x ∈ H.collarLoSet ∪ H.collarHiSet ∪
          (⋃ k, H.h2Set k) ∪ (⋃ k, H.h3Set (H.perm k)) := H.cover_four_pieces.symm ▸ mem_univ x
      rcases hxCov with ((hLo | hHi) | hH2) | hH3
      · rw [← H.range_collarLoEmb] at hLo
        rcases hLo with ⟨⟨m, t⟩, rfl⟩
        have hm : m ∉ H.intB i := fun hm =>
          hxNot ((H.collarLoEmb_mem_BlockInt_iff i m t).mpr hm)
        exact Or.inl (Or.inl (Or.inl ⟨(m, t), ⟨hm, mem_univ _⟩, rfl⟩))
      · rw [← H.range_collarHiEmb] at hHi
        rcases hHi with ⟨⟨m₁, s⟩, rfl⟩
        have hm₁ : m₁ ∉ H.intB1 i := fun hm₁ =>
          hxNot ((H.collarHiEmb_mem_BlockInt_iff i m₁ s).mpr hm₁)
        exact Or.inl (Or.inl (Or.inr ⟨(m₁, s), ⟨hm₁, mem_univ _⟩, rfl⟩))
      · rcases mem_iUnion.mp hH2 with ⟨k, hxk⟩
        have hki : k ≠ i := fun hEq => hxNot (Or.inl (Or.inl (Or.inr (hEq ▸ hxk))))
        exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨k, hki⟩, hxk⟩))
      · rcases mem_iUnion.mp hH3 with ⟨k, hxk⟩
        have hki : k ≠ i := fun hEq => hxNot (Or.inl (Or.inr (hEq ▸ hxk)))
        exact Or.inr (mem_iUnion.mpr ⟨⟨k, hki⟩, hxk⟩)
    · intro hx hMem
      rcases hx with ((hLo | hHi) | hH2) | hH3
      · rcases hLo with ⟨⟨m, t⟩, ⟨hm, _⟩, rfl⟩
        exact hm ((H.collarLoEmb_mem_BlockInt_iff i m t).mp hMem)
      · rcases hHi with ⟨⟨m₁, s⟩, ⟨hm₁, _⟩, rfl⟩
        exact hm₁ ((H.collarHiEmb_mem_BlockInt_iff i m₁ s).mp hMem)
      · rcases mem_iUnion.mp hH2 with ⟨⟨k, hki⟩, hxk⟩
        have hxBk : x ∈ H.Block k := Or.inl (Or.inl (Or.inr hxk))
        exact Set.disjoint_left.mp (H.disjoint_Block hki) hxBk (H.BlockInt_subset_Block i hMem)
      · rcases mem_iUnion.mp hH3 with ⟨⟨k, hki⟩, hxk⟩
        have hxBk : x ∈ H.Block k := Or.inl (Or.inr hxk)
        exact Set.disjoint_left.mp (H.disjoint_Block hki) hxBk (H.BlockInt_subset_Block i hMem)
  rw [hEq]
  have h1 : IsClosed (H.collarLoEmb '' ((H.intB i)ᶜ ×ˢ Set.univ)) :=
    H.isClosedEmbedding_collarLoEmb.isClosedMap _
      ((H.isOpen_intB i).isClosed_compl.prod isClosed_univ)
  have h2 : IsClosed (H.collarHiEmb '' ((H.intB1 i)ᶜ ×ˢ Set.univ)) :=
    H.isClosedEmbedding_collarHiEmb.isClosedMap _
      ((H.isOpen_intB1 i).isClosed_compl.prod isClosed_univ)
  have h3 : IsClosed (⋃ k : {k : ι // k ≠ i}, H.h2Set k.1) :=
    (H.locallyFinite_h2Set.comp_injective Subtype.val_injective).isClosed_iUnion
      fun k => H.isClosed_h2Set k.1
  have h4 : IsClosed (⋃ k : {k : ι // k ≠ i}, H.h3Set (H.perm k.1)) :=
    (H.locallyFinite_h3Set_perm.comp_injective Subtype.val_injective).isClosed_iUnion
      fun k => H.isClosed_h3Set (H.perm k.1)
  exact ((h1.union h2).union h3).union h4

/-! ### Assembling `blockHomeoModel : ModelCancel23Pair5D ≃ₜ Block i` and `eCancel i` -/

/-- Raw 4-piece embedding of `ModelCancelRaw` into `W'` for the `i`-th cancelling handle pair. -/
def blockMapRaw (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    ModelCancelRaw → W'
  | Sum.inl (Sum.inl (w, t)) => H.collarLoEmb (((H.chartB i).symm w).1, t)
  | Sum.inl (Sum.inr q) => H.h2Emb i q
  | Sum.inr (Sum.inl q) => H.h3Emb (H.perm i) q
  | Sum.inr (Sum.inr (w, s)) => H.collarHiEmb (((H.chartB1 i).symm w).1, s)

lemma blockMapRaw_mem_Block (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (i : ι) (a : ModelCancelRaw) : H.blockMapRaw i a ∈ H.Block i := by
  rcases a with (⟨w, t⟩ | q) | (q | ⟨w, s⟩)
  · exact Or.inl (Or.inl (Or.inl ⟨(((H.chartB i).symm w).1, t), ⟨((H.chartB i).symm w).2, mem_univ _⟩, rfl⟩))
  · exact Or.inl (Or.inl (Or.inr (H.range_h2Emb i ▸ ⟨q, rfl⟩)))
  · exact Or.inl (Or.inr (H.range_h3Emb (H.perm i) ▸ ⟨q, rfl⟩))
  · exact Or.inr ⟨(((H.chartB1 i).symm w).1, s), ⟨((H.chartB1 i).symm w).2, mem_univ _⟩, rfl⟩

lemma continuous_blockMapRaw (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    Continuous (H.blockMapRaw i) := by
  have h1 : Continuous (fun p : Q4 × Icc (0 : ℝ) (1 / 3) =>
      H.collarLoEmb (((H.chartB i).symm p.1).1, p.2)) :=
    H.isClosedEmbedding_collarLoEmb.continuous.comp
      ((continuous_subtype_val.comp ((H.chartB i).symm.continuous.comp continuous_fst)).prodMk
        continuous_snd)
  have h2 : Continuous (H.h2Emb i) := (H.isClosedEmbedding_h2Emb i).continuous
  have h3 : Continuous (H.h3Emb (H.perm i)) := (H.isClosedEmbedding_h3Emb (H.perm i)).continuous
  have h4 : Continuous (fun p : Q4 × unitInterval =>
      H.collarHiEmb (((H.chartB1 i).symm p.1).1, p.2)) :=
    H.isClosedEmbedding_collarHiEmb.continuous.comp
      ((continuous_subtype_val.comp ((H.chartB1 i).symm.continuous.comp continuous_fst)).prodMk
        continuous_snd)
  exact ((h1.sumElim h2).sumElim (h3.sumElim h4)).congr fun a => by
    rcases a with (_ | _) | (_ | _) <;> rfl

lemma blockMapRaw_respects (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι)
    {a b : ModelCancelRaw} (h : ModelCancelRel a b) :
    H.blockMapRaw i a = H.blockMapRaw i b := by
  cases h with
  | glueH2H3 q h2 h3 =>
      exact H.attach3_south_on_belt2 i q h2 h3
  | attachH2 q h2 hAtt =>
      have hsn1 : supNorm q.1 = 1 := by
        rcases hAtt.2 with h1 | hz1
        · exact h1
        · linarith [h2.2.2.2]
      let qA : ModelA2 := ⟨q, h2, hsn1⟩
      have hloEq := congrArg Subtype.val (H.lo.h2_attach_eq i qA)
      have hattEq := H.attach2_in_B i qA hAtt
      change ((H.lo.h2Chart i).symm ⟨q, h2⟩).1.1 = _
      rw [hloEq, hattEq]; rfl
  | attachH3 q h3 hAtt =>
      exact H.attach3_north_on_lower i q h3 hAtt
  | glueOut w hw =>
      exact H.collar_glue_in_B i w hw
  | glueTopH2 q h2 hTop =>
      exact H.belt2_south_on_upper i q h2 hTop
  | glueTopH3 q h3 hTop =>
      exact H.belt3_on_upper i q h3 hTop

/-- Descended continuous bijection `ModelCancel23Pair5D → Block i`. -/
def blockMapFun (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    ModelCancel23Pair5D → H.Block i :=
  fun x => ⟨Quot.lift (H.blockMapRaw i) (fun _ _ h => H.blockMapRaw_respects i h) x, by
    induction x using Quot.ind with
    | _ a => exact H.blockMapRaw_mem_Block i a⟩

lemma continuous_blockMapFun (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    Continuous (H.blockMapFun i) :=
  continuous_induced_rng.mpr (continuous_quot_lift _ (H.continuous_blockMapRaw i))

lemma bijective_blockMapFun (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    Function.Bijective (H.blockMapFun i) := by
  constructor
  · -- Injective
    intro x y hxy
    have hval : (H.blockMapFun i x).1 = (H.blockMapFun i y).1 := congrArg Subtype.val hxy
    induction x using Quot.ind with
    | _ a =>
      induction y using Quot.ind with
      | _ b =>
        change H.blockMapRaw i a = H.blockMapRaw i b at hval
        rcases a with (⟨w₁, t₁⟩ | q₁) | (q₁ | ⟨w₁, s₁⟩) <;>
        rcases b with (⟨w₂, t₂⟩ | q₂) | (q₂ | ⟨w₂, s₂⟩)
        · -- lower / lower
          have hmt := H.isClosedEmbedding_collarLoEmb.injective hval
          have hw : w₁ = w₂ := (H.chartB i).symm.injective (Subtype.ext (congrArg Prod.fst hmt))
          have ht : t₁ = t₂ := congrArg Prod.snd hmt
          subst hw; subst ht; rfl
        · -- lower / H2
          obtain ⟨hAtt, htEq, hmEq⟩ := H.inter_lower_H2 i _ t₁ q₂ hval
          have hw : w₁ = scaleHalfQ4 (gAttHomeo ⟨q₂.1, hAtt⟩) :=
            (H.chartB i).symm.injective (Subtype.ext hmEq)
          have ht : t₁ = ⟨1 / 3, by norm_num, le_rfl⟩ := Subtype.ext htEq
          subst hw; subst ht
          exact (Quot.sound (ModelCancelRel.attachH2 q₂.1 q₂.2 hAtt)).symm
        · -- lower / H3
          obtain ⟨hAtt, htEq, hmEq⟩ := H.inter_lower_H3 i _ t₁ q₂ hval
          have hw : w₁ = scaleHalfQ4 (gAttHomeo ⟨q₂.1, hAtt⟩) :=
            (H.chartB i).symm.injective (Subtype.ext hmEq)
          have ht : t₁ = ⟨1 / 3, by norm_num, le_rfl⟩ := Subtype.ext htEq
          subst hw; subst ht
          exact (Quot.sound (ModelCancelRel.attachH3 q₂.1 q₂.2 hAtt)).symm
        · -- lower / upper
          obtain ⟨htEq, hsEq, hlu, _, _⟩ := H.inter_lower_upper _ t₁ _ s₂ hval
          obtain ⟨hm₁, hChartEq, hGe⟩ := hlu i ((H.chartB i).symm w₁).2
          have hsub1 : (⟨((H.chartB i).symm w₁).1, ((H.chartB i).symm w₁).2⟩ : H.B i) =
              (H.chartB i).symm w₁ := rfl
          have hsub2 : (⟨((H.chartB1 i).symm w₂).1, hm₁⟩ : H.B1 i) = (H.chartB1 i).symm w₂ := rfl
          rw [hsub1, (H.chartB i).apply_symm_apply] at hChartEq hGe
          rw [hsub2, (H.chartB1 i).apply_symm_apply] at hChartEq
          have ht : t₁ = ⟨1 / 3, by norm_num, le_rfl⟩ := Subtype.ext htEq
          subst ht; subst hsEq; subst hChartEq
          exact (Quot.sound (ModelCancelRel.glueOut w₁ hGe)).symm
        · -- H2 / lower
          obtain ⟨hAtt, htEq, hmEq⟩ := H.inter_lower_H2 i _ t₂ q₁ hval.symm
          have hw : w₂ = scaleHalfQ4 (gAttHomeo ⟨q₁.1, hAtt⟩) :=
            (H.chartB i).symm.injective (Subtype.ext hmEq)
          have ht : t₂ = ⟨1 / 3, by norm_num, le_rfl⟩ := Subtype.ext htEq
          subst hw; subst ht
          exact Quot.sound (ModelCancelRel.attachH2 q₁.1 q₁.2 hAtt)
        · -- H2 / H2
          have hq := (H.isClosedEmbedding_h2Emb i).injective hval
          subst hq; rfl
        · -- H2 / H3
          have hqEq := (H.inter_H2_H3 i i q₁ q₂ hval).2
          rcases q₁ with ⟨p₁, hp₁⟩
          rcases q₂ with ⟨p₂, hp₂⟩
          dsimp at hqEq; subst hqEq
          exact Quot.sound (ModelCancelRel.glueH2H3 p₁ hp₁ hp₂)
        · -- H2 / upper
          obtain ⟨hTop, hsEq, hm₁Eq⟩ := H.inter_upper_H2 i _ s₂ q₁ hval.symm
          have hw : w₂ = scaleHalfQ4 (gTopAligned ⟨q₁.1, hTop⟩) :=
            (H.chartB1 i).symm.injective (Subtype.ext hm₁Eq)
          subst hw; subst hsEq
          exact Quot.sound (ModelCancelRel.glueTopH2 q₁.1 q₁.2 hTop)
        · -- H3 / lower
          obtain ⟨hAtt, htEq, hmEq⟩ := H.inter_lower_H3 i _ t₂ q₁ hval.symm
          have hw : w₂ = scaleHalfQ4 (gAttHomeo ⟨q₁.1, hAtt⟩) :=
            (H.chartB i).symm.injective (Subtype.ext hmEq)
          have ht : t₂ = ⟨1 / 3, by norm_num, le_rfl⟩ := Subtype.ext htEq
          subst hw; subst ht
          exact Quot.sound (ModelCancelRel.attachH3 q₁.1 q₁.2 hAtt)
        · -- H3 / H2
          have hqEq := (H.inter_H2_H3 i i q₂ q₁ hval.symm).2
          rcases q₁ with ⟨p₁, hp₁⟩
          rcases q₂ with ⟨p₂, hp₂⟩
          dsimp at hqEq; subst hqEq
          exact (Quot.sound (ModelCancelRel.glueH2H3 p₂ hp₂ hp₁)).symm
        · -- H3 / H3
          have hq := (H.isClosedEmbedding_h3Emb (H.perm i)).injective hval
          subst hq; rfl
        · -- H3 / upper
          obtain ⟨hTop, hsEq, hm₁Eq⟩ := H.inter_upper_H3 i _ s₂ q₁ hval.symm
          have hw : w₂ = scaleHalfQ4 (gTopAligned ⟨q₁.1, hTop⟩) :=
            (H.chartB1 i).symm.injective (Subtype.ext hm₁Eq)
          subst hw; subst hsEq
          exact Quot.sound (ModelCancelRel.glueTopH3 q₁.1 q₁.2 hTop)
        · -- upper / lower
          obtain ⟨htEq, hsEq, hlu, _, _⟩ := H.inter_lower_upper _ t₂ _ s₁ hval.symm
          obtain ⟨hm₁, hChartEq, hGe⟩ := hlu i ((H.chartB i).symm w₂).2
          have hsub1 : (⟨((H.chartB i).symm w₂).1, ((H.chartB i).symm w₂).2⟩ : H.B i) =
              (H.chartB i).symm w₂ := rfl
          have hsub2 : (⟨((H.chartB1 i).symm w₁).1, hm₁⟩ : H.B1 i) = (H.chartB1 i).symm w₁ := rfl
          rw [hsub1, (H.chartB i).apply_symm_apply] at hChartEq hGe
          rw [hsub2, (H.chartB1 i).apply_symm_apply] at hChartEq
          have ht : t₂ = ⟨1 / 3, by norm_num, le_rfl⟩ := Subtype.ext htEq
          subst ht; subst hsEq; subst hChartEq
          exact Quot.sound (ModelCancelRel.glueOut w₂ hGe)
        · -- upper / H2
          obtain ⟨hTop, hsEq, hm₁Eq⟩ := H.inter_upper_H2 i _ s₁ q₂ hval
          have hw : w₁ = scaleHalfQ4 (gTopAligned ⟨q₂.1, hTop⟩) :=
            (H.chartB1 i).symm.injective (Subtype.ext hm₁Eq)
          subst hw; subst hsEq
          exact (Quot.sound (ModelCancelRel.glueTopH2 q₂.1 q₂.2 hTop)).symm
        · -- upper / H3
          obtain ⟨hTop, hsEq, hm₁Eq⟩ := H.inter_upper_H3 i _ s₁ q₂ hval
          have hw : w₁ = scaleHalfQ4 (gTopAligned ⟨q₂.1, hTop⟩) :=
            (H.chartB1 i).symm.injective (Subtype.ext hm₁Eq)
          subst hw; subst hsEq
          exact (Quot.sound (ModelCancelRel.glueTopH3 q₂.1 q₂.2 hTop)).symm
        · -- upper / upper
          have hms := H.isClosedEmbedding_collarHiEmb.injective hval
          have hw : w₁ = w₂ := (H.chartB1 i).symm.injective (Subtype.ext (congrArg Prod.fst hms))
          have hs : s₁ = s₂ := congrArg Prod.snd hms
          subst hw; subst hs; rfl
  · -- Surjective
    rintro ⟨x, hx⟩
    rcases hx with ((h1 | h2) | h3) | h4
    · rcases h1 with ⟨⟨m, t⟩, ⟨hmB, _⟩, rfl⟩
      refine ⟨Quot.mk ModelCancelRel (mkLower (H.chartB i ⟨m, hmB⟩) t), Subtype.ext ?_⟩
      change H.collarLoEmb (((H.chartB i).symm (H.chartB i ⟨m, hmB⟩)).1, t) = H.collarLoEmb (m, t)
      rw [(H.chartB i).symm_apply_apply]
    · rw [← H.range_h2Emb i] at h2
      rcases h2 with ⟨q, rfl⟩
      exact ⟨Quot.mk ModelCancelRel (mkH2 q), rfl⟩
    · rw [← H.range_h3Emb (H.perm i)] at h3
      rcases h3 with ⟨q, rfl⟩
      exact ⟨Quot.mk ModelCancelRel (mkH3 q), rfl⟩
    · rcases h4 with ⟨⟨m₁, s⟩, ⟨hm₁B1, _⟩, rfl⟩
      refine ⟨Quot.mk ModelCancelRel (mkUpper (H.chartB1 i ⟨m₁, hm₁B1⟩) s), Subtype.ext ?_⟩
      change H.collarHiEmb (((H.chartB1 i).symm (H.chartB1 i ⟨m₁, hm₁B1⟩)).1, s) =
        H.collarHiEmb (m₁, s)
      rw [(H.chartB1 i).symm_apply_apply]

/-- **Block-to-Model Homeomorphism (`blockHomeoModel`)**:
Every cancelling 2/3-handle pair block `Block i ⊆ W'` is canonically homeomorphic to the
compact Euclidean model `ModelCancel23Pair5D`! -/
def blockHomeoModel (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    ModelCancel23Pair5D ≃ₜ H.Block i :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (H.blockMapFun i) (H.bijective_blockMapFun i))
    (H.continuous_blockMapFun i)

/-- Product chart `(Q4 × unitInterval) ≃ₜ (B i ×ˢ univ)` induced by `chartB i`. -/
def blockProdEquiv (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    (Q4 × unitInterval) ≃ₜ (H.B i ×ˢ (Set.univ : Set unitInterval)) where
  toFun p := ⟨(((H.chartB i).symm p.1).1, p.2), ⟨((H.chartB i).symm p.1).2, mem_univ _⟩⟩
  invFun q := (H.chartB i ⟨q.1.1, q.2.1⟩, q.1.2)
  left_inv p := Prod.ext ((H.chartB i).apply_symm_apply p.1) rfl
  right_inv q := Subtype.ext (Prod.ext (congrArg Subtype.val ((H.chartB i).symm_apply_apply ⟨q.1.1, q.2.1⟩)) rfl)
  continuous_toFun := continuous_induced_rng.mpr
    ((continuous_subtype_val.comp ((H.chartB i).symm.continuous.comp continuous_fst)).prodMk
      continuous_snd)
  continuous_invFun :=
    ((H.chartB i).continuous.comp
      (continuous_induced_rng.mpr
        (show Continuous (fun q : H.B i ×ˢ (Set.univ : Set unitInterval) => q.1.1) from
          continuous_fst.comp continuous_subtype_val))).prodMk
      (continuous_snd.comp continuous_subtype_val)

/-- **Local Topological Cancelling 5-Ball Homeomorphism (`eCancel i`)**:
Composes `(blockHomeoModel i).symm` with the Part 1 theorem `modelCancel23Pair5D_homeo_prod` to
cancel the `i`-th 2-handle + 3-handle pair inside `Block i`, fixing the bottom face `B i × {0}`
and the entire vertical side boundary `∂B i × unitInterval`! -/
def eCancel (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (i : ι) :
    H.Block i ≃ₜ (H.B i ×ˢ (Set.univ : Set unitInterval)) :=
  (H.blockHomeoModel i).symm.trans (modelCancel23Pair5D_homeo_prod.trans (H.blockProdEquiv i))

lemma eCancel_apply_model (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (i : ι) (z : ModelCancel23Pair5D) :
    H.eCancel i (H.blockHomeoModel i z) = H.blockProdEquiv i (modelCancel23Pair5D_homeo_prod z) := by
  change H.blockProdEquiv i (modelCancel23Pair5D_homeo_prod ((H.blockHomeoModel i).symm (H.blockHomeoModel i z))) = _
  rw [(H.blockHomeoModel i).symm_apply_apply]

lemma eCancel_collarLo (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (i : ι) (m : M₀) (hm : m ∈ H.B i) (t : Icc (0 : ℝ) (1 / 3))
    (hx : H.collarLoEmb (m, t) ∈ H.Block i) :
    (H.eCancel i ⟨H.collarLoEmb (m, t), hx⟩).1 =
      (m, ⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩) := by
  let z : ModelCancel23Pair5D := Quot.mk ModelCancelRel (mkLower (H.chartB i ⟨m, hm⟩) t)
  have hz : H.blockHomeoModel i z = ⟨H.collarLoEmb (m, t), hx⟩ := by
    apply Subtype.ext
    change H.collarLoEmb (((H.chartB i).symm (H.chartB i ⟨m, hm⟩)).1, t) = H.collarLoEmb (m, t)
    rw [(H.chartB i).symm_apply_apply]
  rw [← hz, H.eCancel_apply_model i z, modelCancel23Pair5D_homeo_prod_lower]
  apply Prod.ext
  · change ((H.chartB i).symm (H.chartB i ⟨m, hm⟩)).1 = m
    rw [(H.chartB i).symm_apply_apply]
  · rfl

lemma eCancel_collarHi_bdry (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (i : ι) (m₁ : M₁) (hm₁ : m₁ ∈ H.B1 i) (s : unitInterval)
    (hw : supNorm4 (H.chartB1 i ⟨m₁, hm₁⟩).1 = 1)
    (hx : H.collarHiEmb (m₁, s) ∈ H.Block i) :
    (H.eCancel i ⟨H.collarHiEmb (m₁, s), hx⟩).1 =
      (((H.chartB i).symm (H.chartB1 i ⟨m₁, hm₁⟩)).1,
        ⟨1 / 3 + (2 / 3) * (s : ℝ), mem_Icc.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩) := by
  let w : Q4 := H.chartB1 i ⟨m₁, hm₁⟩
  let z : ModelCancel23Pair5D := Quot.mk ModelCancelRel (mkUpper w s)
  have hz : H.blockHomeoModel i z = ⟨H.collarHiEmb (m₁, s), hx⟩ := by
    apply Subtype.ext
    change H.collarHiEmb (((H.chartB1 i).symm w).1, s) = H.collarHiEmb (m₁, s)
    simp only [w, (H.chartB1 i).symm_apply_apply]
  rw [← hz, H.eCancel_apply_model i z, modelCancel23Pair5D_homeo_prod_side_upper w hw s]
  rfl

lemma eCancel_maps_BlockInt_iff (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (i : ι) (x : H.Block i) :
    x.1 ∈ H.BlockInt i ↔ (H.eCancel i x).1 ∈ H.intB i ×ˢ (Set.univ : Set unitInterval) := by
  obtain ⟨z, rfl⟩ := (H.blockHomeoModel i).surjective x
  rw [H.eCancel_apply_model i z]
  induction z using Quot.ind with
  | _ a =>
    rcases a with (⟨w, t⟩ | q) | (q | ⟨w, s⟩)
    · -- lower
      change H.collarLoEmb (((H.chartB i).symm w).1, t) ∈ H.BlockInt i ↔
        (((H.chartB i).symm w).1, _) ∈ H.intB i ×ˢ Set.univ
      rw [H.collarLoEmb_mem_BlockInt_iff, mem_prod]
      simp only [mem_univ, and_true]
    · -- H2
      have hL : (H.blockHomeoModel i (Quot.mk ModelCancelRel (mkH2 q))).1 ∈ H.BlockInt i :=
        Or.inl (Or.inl (Or.inr (H.range_h2Emb i ▸ ⟨q, rfl⟩)))
      have hR : (H.blockProdEquiv i (modelCancel23Pair5D_homeo_prod
          (Quot.mk ModelCancelRel (mkH2 q)))).1 ∈ H.intB i ×ˢ Set.univ := by
        refine ⟨⟨((H.chartB i).symm _).2, ?_⟩, mem_univ _⟩
        change (H.chartB i ((H.chartB i).symm _)).1 ∈ Q4Int
        rw [(H.chartB i).apply_symm_apply]
        exact modelCancel23Pair5D_homeo_prod_h2_int q
      exact iff_of_true hL hR
    · -- H3
      have hL : (H.blockHomeoModel i (Quot.mk ModelCancelRel (mkH3 q))).1 ∈ H.BlockInt i :=
        Or.inl (Or.inr (H.range_h3Emb (H.perm i) ▸ ⟨q, rfl⟩))
      have hR : (H.blockProdEquiv i (modelCancel23Pair5D_homeo_prod
          (Quot.mk ModelCancelRel (mkH3 q)))).1 ∈ H.intB i ×ˢ Set.univ := by
        refine ⟨⟨((H.chartB i).symm _).2, ?_⟩, mem_univ _⟩
        change (H.chartB i ((H.chartB i).symm _)).1 ∈ Q4Int
        rw [(H.chartB i).apply_symm_apply]
        exact modelCancel23Pair5D_homeo_prod_h3_int q
      exact iff_of_true hL hR
    · -- upper
      change H.collarHiEmb (((H.chartB1 i).symm w).1, s) ∈ H.BlockInt i ↔
        (((H.chartB i).symm w).1, _) ∈ H.intB i ×ˢ Set.univ
      rw [H.collarHiEmb_mem_BlockInt_iff, mem_prod]
      simp only [mem_univ, and_true]
      constructor
      · rintro ⟨hm₁, hInt1⟩
        refine ⟨((H.chartB i).symm w).2, ?_⟩
        have hsub : (⟨((H.chartB i).symm w).1, ((H.chartB i).symm w).2⟩ : H.B i) =
            (H.chartB i).symm w := rfl
        rw [hsub, (H.chartB i).apply_symm_apply]
        have hsub1 : (⟨((H.chartB1 i).symm w).1, hm₁⟩ : H.B1 i) = (H.chartB1 i).symm w := rfl
        rwa [hsub1, (H.chartB1 i).apply_symm_apply] at hInt1
      · rintro ⟨hm, hInt⟩
        refine ⟨((H.chartB1 i).symm w).2, ?_⟩
        have hsub1 : (⟨((H.chartB1 i).symm w).1, ((H.chartB1 i).symm w).2⟩ : H.B1 i) =
            (H.chartB1 i).symm w := rfl
        rw [hsub1, (H.chartB1 i).apply_symm_apply]
        have hsub : (⟨((H.chartB i).symm w).1, hm⟩ : H.B i) = (H.chartB i).symm w := rfl
        rwa [hsub, (H.chartB i).apply_symm_apply] at hInt

/-! ### Exterior Product Homeomorphism Outside `⋃ i, BlockInt i` -/

/-- Exterior region of `W'` outside all open cancelling block interiors. -/
def Wout (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) : Set W' :=
  (⋃ i, H.BlockInt i)ᶜ

/-- Exterior region of `M₀ × unitInterval` outside all open 4-ball cylinders. -/
def Yout (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) : Set (M₀ × unitInterval) :=
  (⋃ i, H.intB i ×ˢ (Set.univ : Set unitInterval))ᶜ

lemma mem_Wout_collarLo_iff (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) :
    H.collarLoEmb (m, t) ∈ H.Wout ↔ m ∈ ((⋃ i, H.intB i)ᶜ : Set M₀) := by
  simp only [Wout, mem_compl_iff, mem_iUnion, H.collarLoEmb_mem_BlockInt_iff]

lemma mem_Wout_collarHi_iff (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (m₁ : M₁) (s : unitInterval) :
    H.collarHiEmb (m₁, s) ∈ H.Wout ↔ m₁ ∈ ((⋃ i, H.intB1 i)ᶜ : Set M₁) := by
  simp only [Wout, mem_compl_iff, mem_iUnion, H.collarHiEmb_mem_BlockInt_iff]

lemma mem_Yout_iff (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (m : M₀) (t : unitInterval) :
    (m, t) ∈ H.Yout ↔ m ∈ ((⋃ i, H.intB i)ᶜ : Set M₀) := by
  simp only [Yout, mem_compl_iff, mem_iUnion, mem_prod, mem_univ, and_true]

lemma Wout_subset_collars (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    H.Wout ⊆ H.collarLoSet ∪ H.collarHiSet := by
  intro x hx
  have hcov : x ∈ H.collarLoSet ∪ H.collarHiSet ∪
      (⋃ i, H.h2Set i) ∪ (⋃ i, H.h3Set (H.perm i)) := H.cover_four_pieces.symm ▸ mem_univ x
  rcases hcov with ((hLo | hHi) | hH2) | hH3
  · exact Or.inl hLo
  · exact Or.inr hHi
  · rcases mem_iUnion.mp hH2 with ⟨i, hi⟩
    exact False.elim (hx (mem_iUnion.mpr ⟨i, Or.inl (Or.inl (Or.inr hi))⟩))
  · rcases mem_iUnion.mp hH3 with ⟨i, hi⟩
    exact False.elim (hx (mem_iUnion.mpr ⟨i, Or.inl (Or.inr hi)⟩))

/-- Explicit inverse map `Yout → W'` for the exterior product homeomorphism. -/
def exteriorBwdRaw (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (y : H.Yout) : W' :=
  if h1 : (y.1.2 : ℝ) ≤ 1 / 3 then
    H.collarLoEmb (y.1.1, ⟨y.1.2.1, y.1.2.2.1, h1⟩)
  else
    have hm : y.1.1 ∈ ((⋃ i, H.intB i)ᶜ : Set M₀) := (H.mem_Yout_iff y.1.1 y.1.2).mp y.2
    H.collarHiEmb ((H.extBaseIso ⟨y.1.1, hm⟩).1,
      ⟨(3 * (y.1.2 : ℝ) - 1) / 2, mem_Icc.mpr ⟨by linarith [not_le.mp h1], by linarith [y.1.2.2.2]⟩⟩)

/-- **Exterior Product Homeomorphism (`exteriorProductHomeo`)**:
Glues `collarLo` on `[0, 1/3]` with `extBaseIso⁻¹ × id` on `collarHi` over `[1/3, 1]` to obtain
`((⋃ i, BlockInt i)ᶜ) ≃ₜ ((⋃ i, intB i ×ˢ univ)ᶜ)`! -/
def exteriorProductHomeo (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    H.Wout ≃ₜ H.Yout := by
  classical
  let eLo : (M₀ × Icc (0 : ℝ) (1 / 3)) ≃ₜ H.collarLoSet :=
    { toFun := fun p => ⟨H.collarLoEmb p, H.range_collarLoEmb ▸ ⟨p, rfl⟩⟩
      invFun := fun x => H.lo.collarLoHomeo
        ⟨⟨x.1, by rcases x.2 with ⟨y, _, hEq⟩; exact hEq ▸ y.2⟩,
         by rcases x.2 with ⟨⟨y, hyW⟩, hyC, hEq⟩
            convert hyC using 1; exact Subtype.ext hEq.symm⟩
      left_inv := fun p => by
        change H.lo.collarLoHomeo (H.lo.collarLoHomeo.symm p) = p
        exact H.lo.collarLoHomeo.apply_symm_apply p
      right_inv := fun x => by
        apply Subtype.ext
        rcases x with ⟨_, ⟨⟨y, hyW⟩, hyC, rfl⟩⟩
        change (H.lo.collarLoHomeo.symm (H.lo.collarLoHomeo ⟨⟨y, hyW⟩, hyC⟩)).1.1 = y
        rw [H.lo.collarLoHomeo.symm_apply_apply]
      continuous_toFun := continuous_induced_rng.mpr H.isClosedEmbedding_collarLoEmb.continuous
      continuous_invFun := H.lo.collarLoHomeo.continuous.comp
        (continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_subtype_val)) }
  let eHi : (M₁ × unitInterval) ≃ₜ H.collarHiSet :=
    { toFun := fun p => ⟨H.collarHiEmb p, H.range_collarHiEmb ▸ ⟨p, rfl⟩⟩
      invFun := fun x => H.hi.collarHiHomeo
        ⟨⟨x.1, by rcases x.2 with ⟨y, _, hEq⟩; exact hEq ▸ y.2⟩,
         by rcases x.2 with ⟨⟨y, hyW⟩, hyC, hEq⟩
            convert hyC using 1; exact Subtype.ext hEq.symm⟩
      left_inv := fun p => by
        change H.hi.collarHiHomeo (H.hi.collarHiHomeo.symm p) = p
        exact H.hi.collarHiHomeo.apply_symm_apply p
      right_inv := fun x => by
        apply Subtype.ext
        rcases x with ⟨_, ⟨⟨y, hyW⟩, hyC, rfl⟩⟩
        change (H.hi.collarHiHomeo.symm (H.hi.collarHiHomeo ⟨⟨y, hyW⟩, hyC⟩)).1.1 = y
        rw [H.hi.collarHiHomeo.symm_apply_apply]
      continuous_toFun := continuous_induced_rng.mpr H.isClosedEmbedding_collarHiEmb.continuous
      continuous_invFun := H.hi.collarHiHomeo.continuous.comp
        (continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_subtype_val)) }
  have heLo_apply : ∀ p, (eLo p).1 = H.collarLoEmb p := fun _ => rfl
  have heHi_apply : ∀ p, (eHi p).1 = H.collarHiEmb p := fun _ => rfl
  have heLo_symm : ∀ p (h : H.collarLoEmb p ∈ H.collarLoSet), eLo.symm ⟨H.collarLoEmb p, h⟩ = p :=
    fun p h => by
      have hsub : (⟨H.collarLoEmb p, h⟩ : H.collarLoSet) = eLo p := Subtype.ext rfl
      rw [hsub, eLo.symm_apply_apply]
  have heHi_symm : ∀ p (h : H.collarHiEmb p ∈ H.collarHiSet), eHi.symm ⟨H.collarHiEmb p, h⟩ = p :=
    fun p h => by
      have hsub : (⟨H.collarHiEmb p, h⟩ : H.collarHiSet) = eHi p := Subtype.ext rfl
      rw [hsub, eHi.symm_apply_apply]
  let fwdRaw : H.Wout → M₀ × unitInterval := fun x =>
    if hLo : x.1 ∈ H.collarLoSet then
      let p := eLo.symm ⟨x.1, hLo⟩
      (p.1, ⟨p.2.1, mem_Icc.mpr ⟨p.2.2.1, by linarith [p.2.2.2]⟩⟩)
    else
      have hHi : x.1 ∈ H.collarHiSet := (H.Wout_subset_collars x.2).resolve_left hLo
      let p := eHi.symm ⟨x.1, hHi⟩
      have hm₁ : p.1 ∈ ((⋃ i, H.intB1 i)ᶜ : Set M₁) := by
        rw [← H.mem_Wout_collarHi_iff p.1 p.2]
        have hEq : H.collarHiEmb p = x.1 :=
          (heHi_apply p).symm.trans (congrArg Subtype.val (eHi.apply_symm_apply ⟨x.1, hHi⟩))
        rw [hEq]; exact x.2
      ((H.extBaseIso.symm ⟨p.1, hm₁⟩).1,
        ⟨1 / 3 + (2 / 3) * (p.2 : ℝ), mem_Icc.mpr ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩⟩)
  have hfwd_Lo : ∀ (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (hx : H.collarLoEmb (m, t) ∈ H.Wout),
      fwdRaw ⟨H.collarLoEmb (m, t), hx⟩ =
        (m, ⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩) := fun m t hx => by
    have hLo : H.collarLoEmb (m, t) ∈ H.collarLoSet := H.range_collarLoEmb ▸ ⟨(m, t), rfl⟩
    simp only [fwdRaw, dite_eq_left hLo, heLo_symm (m, t) hLo]
  have hfwd_Hi : ∀ (m₁ : M₁) (s : unitInterval) (hx : H.collarHiEmb (m₁, s) ∈ H.Wout)
      (hm₁ : m₁ ∈ ((⋃ i, H.intB1 i)ᶜ : Set M₁)),
      fwdRaw ⟨H.collarHiEmb (m₁, s), hx⟩ =
        ((H.extBaseIso.symm ⟨m₁, hm₁⟩).1,
          ⟨1 / 3 + (2 / 3) * (s : ℝ), mem_Icc.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩) :=
    fun m₁ s hx hm₁ => by
      by_cases hLo : H.collarHiEmb (m₁, s) ∈ H.collarLoSet
      · rw [← H.range_collarLoEmb] at hLo
        rcases hLo with ⟨⟨m, t⟩, hEq⟩
        have hmOut : m ∈ ((⋃ i, H.intB i)ᶜ : Set M₀) := by
          rw [← H.mem_Wout_collarLo_iff m t, hEq]; exact hx
        obtain ⟨htEq, hsEq, _, _, hExt⟩ := H.inter_lower_upper m t m₁ s hEq
        have hm₁Eq : m₁ = (H.extBaseIso ⟨m, hmOut⟩).1 := hExt hmOut
        have hsub : (⟨m₁, hm₁⟩ : ((⋃ i, H.intB1 i)ᶜ : Set M₁)) = H.extBaseIso ⟨m, hmOut⟩ :=
          Subtype.ext hm₁Eq
        have hsymm : (H.extBaseIso.symm ⟨m₁, hm₁⟩).1 = m := by
          rw [hsub, H.extBaseIso.symm_apply_apply]
        have heq_lo := hfwd_Lo m t (hEq.symm ▸ hx)
        have hsubx : (⟨H.collarHiEmb (m₁, s), hx⟩ : H.Wout) = ⟨H.collarLoEmb (m, t), hEq.symm ▸ hx⟩ :=
          Subtype.ext hEq.symm
        rw [hsubx, heq_lo, hsymm]
        refine Prod.ext rfl (Subtype.ext ?_)
        change t.1 = 1 / 3 + (2 / 3) * (s : ℝ)
        rw [htEq, hsEq]; norm_num
      · have hHi : H.collarHiEmb (m₁, s) ∈ H.collarHiSet := H.range_collarHiEmb ▸ ⟨(m₁, s), rfl⟩
        simp only [fwdRaw, dite_eq_right hLo, heHi_symm (m₁, s) hHi]
  have hfwd_mem : ∀ x : H.Wout, fwdRaw x ∈ H.Yout := fun x => by
    rcases H.Wout_subset_collars x.2 with hLo | hHi
    · rw [← H.range_collarLoEmb] at hLo
      rcases hLo with ⟨⟨m, t⟩, hEq⟩
      have hx' : H.collarLoEmb (m, t) ∈ H.Wout := hEq.symm ▸ x.2
      have hsub : x = ⟨H.collarLoEmb (m, t), hx'⟩ := Subtype.ext hEq.symm
      rw [hsub, hfwd_Lo m t hx', H.mem_Yout_iff]
      exact (H.mem_Wout_collarLo_iff m t).mp hx'
    · rw [← H.range_collarHiEmb] at hHi
      rcases hHi with ⟨⟨m₁, s⟩, hEq⟩
      have hx' : H.collarHiEmb (m₁, s) ∈ H.Wout := hEq.symm ▸ x.2
      have hm₁ : m₁ ∈ ((⋃ i, H.intB1 i)ᶜ : Set M₁) := (H.mem_Wout_collarHi_iff m₁ s).mp hx'
      have hsub : x = ⟨H.collarHiEmb (m₁, s), hx'⟩ := Subtype.ext hEq.symm
      rw [hsub, hfwd_Hi m₁ s hx' hm₁, H.mem_Yout_iff]
      exact (H.extBaseIso.symm ⟨m₁, hm₁⟩).2
  have hbwd_le : ∀ (y : H.Yout) (h1 : (y.1.2 : ℝ) ≤ 1 / 3),
      H.exteriorBwdRaw y = H.collarLoEmb (y.1.1, ⟨y.1.2.1, y.1.2.2.1, h1⟩) := fun y h1 => by
    simp only [exteriorBwdRaw, dite_eq_left h1]
  have hbwd_ge : ∀ (y : H.Yout) (h1 : 1 / 3 ≤ (y.1.2 : ℝ))
      (hm : y.1.1 ∈ ((⋃ i, H.intB i)ᶜ : Set M₀)),
      H.exteriorBwdRaw y = H.collarHiEmb ((H.extBaseIso ⟨y.1.1, hm⟩).1,
        ⟨(3 * (y.1.2 : ℝ) - 1) / 2, mem_Icc.mpr ⟨by linarith, by linarith [y.1.2.2.2]⟩⟩) :=
    fun y h1 hm => by
      by_cases hle : (y.1.2 : ℝ) ≤ 1 / 3
      · rw [hbwd_le y hle]
        have ht : (y.1.2 : ℝ) = 1 / 3 := le_antisymm hle h1
        have hs0 : (⟨(3 * (y.1.2 : ℝ) - 1) / 2,
            mem_Icc.mpr ⟨by linarith, by linarith [y.1.2.2.2]⟩⟩ : unitInterval) = 0 := by
          apply Subtype.ext; change (3 * (y.1.2 : ℝ) - 1) / 2 = 0; linarith
        have ht3 : (⟨y.1.2.1, y.1.2.2.1, hle⟩ : Icc (0 : ℝ) (1 / 3)) =
            ⟨1 / 3, by norm_num, le_rfl⟩ := Subtype.ext ht
        rw [hs0, ht3]
        exact (H.collar_glue_ext ⟨y.1.1, hm⟩).symm
      · simp only [exteriorBwdRaw, dite_eq_right hle]
  have hbwd_mem : ∀ y : H.Yout, H.exteriorBwdRaw y ∈ H.Wout := fun y => by
    by_cases h1 : (y.1.2 : ℝ) ≤ 1 / 3
    · rw [hbwd_le y h1, H.mem_Wout_collarLo_iff]
      exact (H.mem_Yout_iff y.1.1 y.1.2).mp y.2
    · have hm : y.1.1 ∈ ((⋃ i, H.intB i)ᶜ : Set M₀) := (H.mem_Yout_iff y.1.1 y.1.2).mp y.2
      rw [hbwd_ge y (le_of_not_ge h1) hm, H.mem_Wout_collarHi_iff]
      exact (H.extBaseIso ⟨y.1.1, hm⟩).2
  have hfwd_cont : Continuous fwdRaw := by
    let S₁ : Set H.Wout := (Subtype.val : H.Wout → W') ⁻¹' H.collarLoSet
    let S₂ : Set H.Wout := (Subtype.val : H.Wout → W') ⁻¹' H.collarHiSet
    have hS₁ : IsClosed S₁ := H.isClosed_collarLoSet.preimage continuous_subtype_val
    have hS₂ : IsClosed S₂ := H.isClosed_collarHiSet.preimage continuous_subtype_val
    have hcov : (Set.univ : Set H.Wout) ⊆ S₁ ∪ S₂ := fun x _ => H.Wout_subset_collars x.2
    have hc1 : ContinuousOn fwdRaw S₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (S₁.domRestrict fwdRaw) = fun q : S₁ =>
          let p := eLo.symm ⟨q.1.1, q.2⟩
          (p.1, ⟨p.2.1, mem_Icc.mpr ⟨p.2.2.1, by linarith [p.2.2.2]⟩⟩) := by
        funext q
        change fwdRaw q.1 = _
        dsimp only [fwdRaw]
        have hq : q.1.1 ∈ H.collarLoSet := q.2
        rw [dite_eq_left hq]
      rw [hfun]
      have hp : Continuous (fun q : S₁ => eLo.symm ⟨q.1.1, q.2⟩) :=
        eLo.symm.continuous.comp
          (continuous_induced_rng.mpr
            (show Continuous (fun q : S₁ => q.1.1) from
              continuous_subtype_val.comp continuous_subtype_val))
      exact (continuous_fst.comp hp).prodMk
        (continuous_induced_rng.mpr
          (show Continuous (fun q : S₁ => ((eLo.symm ⟨q.1.1, q.2⟩).2 : ℝ)) from
            continuous_subtype_val.comp (continuous_snd.comp hp)))
    have hc2 : ContinuousOn fwdRaw S₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (S₂.domRestrict fwdRaw) = fun q : S₂ =>
          let p := eHi.symm ⟨q.1.1, q.2⟩
          have hm₁ : p.1 ∈ ((⋃ i, H.intB1 i)ᶜ : Set M₁) := by
            rw [← H.mem_Wout_collarHi_iff p.1 p.2]
            have hEq : H.collarHiEmb p = q.1.1 :=
              (heHi_apply p).symm.trans (congrArg Subtype.val (eHi.apply_symm_apply ⟨q.1.1, q.2⟩))
            rw [hEq]; exact q.1.2
          ((H.extBaseIso.symm ⟨p.1, hm₁⟩).1,
            ⟨1 / 3 + (2 / 3) * (p.2 : ℝ),
              mem_Icc.mpr ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩⟩) := by
        funext q
        change fwdRaw q.1 = _
        set p := eHi.symm ⟨q.1.1, q.2⟩
        have hEq : H.collarHiEmb p = q.1.1 :=
          (heHi_apply p).symm.trans (congrArg Subtype.val (eHi.apply_symm_apply ⟨q.1.1, q.2⟩))
        have hsub : q.1 = ⟨H.collarHiEmb p, hEq.symm ▸ q.1.2⟩ := Subtype.ext hEq.symm
        have hm₁ : p.1 ∈ ((⋃ i, H.intB1 i)ᶜ : Set M₁) :=
          (H.mem_Wout_collarHi_iff p.1 p.2).mp (hEq.symm ▸ q.1.2)
        exact (congrArg fwdRaw hsub).trans (hfwd_Hi p.1 p.2 (hEq.symm ▸ q.1.2) hm₁)
      rw [hfun]
      have hp : Continuous (fun q : S₂ => eHi.symm ⟨q.1.1, q.2⟩) :=
        eHi.symm.continuous.comp
          (continuous_induced_rng.mpr
            (show Continuous (fun q : S₂ => q.1.1) from
              continuous_subtype_val.comp continuous_subtype_val))
      refine Continuous.prodMk ?_ ?_
      · exact continuous_subtype_val.comp (H.extBaseIso.symm.continuous.comp
          (continuous_induced_rng.mpr (continuous_fst.comp hp)))
      · exact continuous_induced_rng.mpr
          (continuous_const.add (continuous_const.mul
            (continuous_subtype_val.comp (continuous_snd.comp hp))))
    exact continuousOn_univ.mp ((hc1.union_of_isClosed hc2 hS₁ hS₂).mono hcov)
  have hbwd_cont : Continuous H.exteriorBwdRaw := by
    let T₁ : Set H.Yout := {y : H.Yout | (y.1.2 : ℝ) ≤ 1 / 3}
    let T₂ : Set H.Yout := {y : H.Yout | 1 / 3 ≤ (y.1.2 : ℝ)}
    have hT₁ : IsClosed T₁ :=
      isClosed_le (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
        continuous_const
    have hT₂ : IsClosed T₂ :=
      isClosed_le continuous_const
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hcov : (Set.univ : Set H.Yout) ⊆ T₁ ∪ T₂ := fun y _ => le_total (y.1.2 : ℝ) (1 / 3)
    have hc1 : ContinuousOn H.exteriorBwdRaw T₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (T₁.domRestrict H.exteriorBwdRaw) = fun q : T₁ =>
          H.collarLoEmb (q.1.1.1, ⟨q.1.1.2.1, q.1.1.2.2.1, q.2⟩) := by
        funext q; exact hbwd_le q.1 q.2
      rw [hfun]
      exact H.isClosedEmbedding_collarLoEmb.continuous.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          (continuous_induced_rng.mpr
            (show Continuous (fun q : T₁ => (q.1.1.2 : ℝ)) from
              continuous_subtype_val.comp (continuous_snd.comp
                (continuous_subtype_val.comp continuous_subtype_val)))))
    have hc2 : ContinuousOn H.exteriorBwdRaw T₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : (T₂.domRestrict H.exteriorBwdRaw) = fun q : T₂ =>
          H.collarHiEmb
            ((H.extBaseIso ⟨q.1.1.1, (H.mem_Yout_iff q.1.1.1 q.1.1.2).mp q.1.2⟩).1,
             ⟨(3 * (q.1.1.2 : ℝ) - 1) / 2,
              mem_Icc.mpr ⟨by linarith [show (1 / 3 : ℝ) ≤ q.1.1.2.1 from q.2],
                by linarith [q.1.1.2.2.2]⟩⟩) := by
        funext q
        exact hbwd_ge q.1 q.2 ((H.mem_Yout_iff q.1.1.1 q.1.1.2).mp q.1.2)
      rw [hfun]
      refine H.isClosedEmbedding_collarHiEmb.continuous.comp (Continuous.prodMk ?_ ?_)
      · exact continuous_subtype_val.comp (H.extBaseIso.continuous.comp
          (continuous_induced_rng.mpr
            (show Continuous (fun q : T₂ => q.1.1.1) from
              continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))))
      · exact continuous_induced_rng.mpr
          (((continuous_const.mul (continuous_subtype_val.comp
            (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))).sub
            continuous_const).div_const 2)
    exact continuousOn_univ.mp ((hc1.union_of_isClosed hc2 hT₁ hT₂).mono hcov)
  exact
    { toFun := fun x => ⟨fwdRaw x, hfwd_mem x⟩
      invFun := fun y => ⟨H.exteriorBwdRaw y, hbwd_mem y⟩
      left_inv := fun x => by
        apply Subtype.ext
        rcases H.Wout_subset_collars x.2 with hLo | hHi
        · rw [← H.range_collarLoEmb] at hLo
          rcases hLo with ⟨⟨m, t⟩, hEq⟩
          have hx' : H.collarLoEmb (m, t) ∈ H.Wout := hEq.symm ▸ x.2
          have hsub : x = ⟨H.collarLoEmb (m, t), hx'⟩ := Subtype.ext hEq.symm
          rw [hsub]
          have hfwd_eq : fwdRaw ⟨H.collarLoEmb (m, t), hx'⟩ =
              (m, ⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩) := hfwd_Lo m t hx'
          have hsuby : (⟨fwdRaw ⟨H.collarLoEmb (m, t), hx'⟩, hfwd_mem _⟩ : H.Yout) =
              ⟨(m, ⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩), hfwd_eq ▸ hfwd_mem _⟩ :=
            Subtype.ext hfwd_eq
          change H.exteriorBwdRaw ⟨fwdRaw ⟨H.collarLoEmb (m, t), hx'⟩, hfwd_mem _⟩ = H.collarLoEmb (m, t)
          rw [hsuby, hbwd_le _ t.2.2]
        · rw [← H.range_collarHiEmb] at hHi
          rcases hHi with ⟨⟨m₁, s⟩, hEq⟩
          have hx' : H.collarHiEmb (m₁, s) ∈ H.Wout := hEq.symm ▸ x.2
          have hm₁ : m₁ ∈ ((⋃ i, H.intB1 i)ᶜ : Set M₁) := (H.mem_Wout_collarHi_iff m₁ s).mp hx'
          have hsub : x = ⟨H.collarHiEmb (m₁, s), hx'⟩ := Subtype.ext hEq.symm
          rw [hsub]
          have hfwd_eq := hfwd_Hi m₁ s hx' hm₁
          have hsuby : (⟨fwdRaw ⟨H.collarHiEmb (m₁, s), hx'⟩, hfwd_mem _⟩ : H.Yout) =
              ⟨((H.extBaseIso.symm ⟨m₁, hm₁⟩).1,
                ⟨1 / 3 + (2 / 3) * (s : ℝ),
                  mem_Icc.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩),
                hfwd_eq ▸ hfwd_mem _⟩ := Subtype.ext hfwd_eq
          change H.exteriorBwdRaw ⟨fwdRaw ⟨H.collarHiEmb (m₁, s), hx'⟩, hfwd_mem _⟩ = H.collarHiEmb (m₁, s)
          rw [hsuby, hbwd_ge _ (show (1 / 3 : ℝ) ≤ 1 / 3 + (2 / 3) * (s : ℝ) by linarith [s.2.1])
            (H.extBaseIso.symm ⟨m₁, hm₁⟩).2]
          congr 1
          apply Prod.ext
          · exact congrArg Subtype.val (H.extBaseIso.apply_symm_apply ⟨m₁, hm₁⟩)
          · apply Subtype.ext; change (3 * (1 / 3 + (2 / 3) * (s : ℝ)) - 1) / 2 = (s : ℝ); ring
      right_inv := fun y => by
        apply Subtype.ext
        by_cases h1 : (y.1.2 : ℝ) ≤ 1 / 3
        · have hb := hbwd_le y h1
          have hsubx : (⟨H.exteriorBwdRaw y, hbwd_mem y⟩ : H.Wout) =
              ⟨H.collarLoEmb (y.1.1, ⟨y.1.2.1, y.1.2.2.1, h1⟩), hb ▸ hbwd_mem y⟩ :=
            Subtype.ext hb
          change fwdRaw ⟨H.exteriorBwdRaw y, hbwd_mem y⟩ = y.1
          rw [hsubx, hfwd_Lo]
        · have hm : y.1.1 ∈ ((⋃ i, H.intB i)ᶜ : Set M₀) := (H.mem_Yout_iff y.1.1 y.1.2).mp y.2
          have hb := hbwd_ge y (le_of_not_ge h1) hm
          have hsubx : (⟨H.exteriorBwdRaw y, hbwd_mem y⟩ : H.Wout) =
              ⟨H.collarHiEmb ((H.extBaseIso ⟨y.1.1, hm⟩).1,
                ⟨(3 * (y.1.2 : ℝ) - 1) / 2,
                  mem_Icc.mpr ⟨by linarith [not_le.mp h1], by linarith [y.1.2.2.2]⟩⟩),
                hb ▸ hbwd_mem y⟩ := Subtype.ext hb
          change fwdRaw ⟨H.exteriorBwdRaw y, hbwd_mem y⟩ = y.1
          rw [hsubx, hfwd_Hi _ _ _ (H.extBaseIso ⟨y.1.1, hm⟩).2]
          apply Prod.ext
          · exact congrArg Subtype.val (H.extBaseIso.symm_apply_apply ⟨y.1.1, hm⟩)
          · apply Subtype.ext
            change 1 / 3 + (2 / 3) * ((3 * (y.1.2 : ℝ) - 1) / 2) = (y.1.2 : ℝ); ring
      continuous_toFun := continuous_induced_rng.mpr hfwd_cont
      continuous_invFun := continuous_induced_rng.mpr hbwd_cont }

lemma exteriorProductHomeo_collarLo (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (m : M₀) (t : Icc (0 : ℝ) (1 / 3)) (hx : H.collarLoEmb (m, t) ∈ H.Wout) :
    (H.exteriorProductHomeo ⟨H.collarLoEmb (m, t), hx⟩).1 =
      (m, ⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩) := by
  have hY : (m, (⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩ : unitInterval)) ∈ H.Yout := by
    rw [H.mem_Yout_iff]
    exact (H.mem_Wout_collarLo_iff m t).mp hx
  have hinv : (H.exteriorProductHomeo.symm
      ⟨(m, ⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩), hY⟩).1 = H.collarLoEmb (m, t) := by
    change H.exteriorBwdRaw ⟨(m, ⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩), hY⟩ = _
    simp only [exteriorBwdRaw, dite_eq_left t.2.2]
  have hsub : H.exteriorProductHomeo.symm
      ⟨(m, ⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩), hY⟩ =
      ⟨H.collarLoEmb (m, t), hx⟩ := Subtype.ext hinv
  have hEq := congrArg (fun z => (H.exteriorProductHomeo z).1) hsub.symm
  simpa [H.exteriorProductHomeo.apply_symm_apply] using hEq

lemma exteriorProductHomeo_collarHi (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (m₁ : M₁) (s : unitInterval) (hx : H.collarHiEmb (m₁, s) ∈ H.Wout)
    (hm₁ : m₁ ∈ ((⋃ i, H.intB1 i)ᶜ : Set M₁)) :
    (H.exteriorProductHomeo ⟨H.collarHiEmb (m₁, s), hx⟩).1 =
      ((H.extBaseIso.symm ⟨m₁, hm₁⟩).1,
        ⟨1 / 3 + (2 / 3) * (s : ℝ), mem_Icc.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩) := by
  let m : M₀ := (H.extBaseIso.symm ⟨m₁, hm₁⟩).1
  have hm : m ∈ ((⋃ i, H.intB i)ᶜ : Set M₀) := (H.extBaseIso.symm ⟨m₁, hm₁⟩).2
  let t : unitInterval :=
    ⟨1 / 3 + (2 / 3) * (s : ℝ), mem_Icc.mpr ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩
  have hY : (m, t) ∈ H.Yout := (H.mem_Yout_iff m t).mpr hm
  have hinv : (H.exteriorProductHomeo.symm ⟨(m, t), hY⟩).1 = H.collarHiEmb (m₁, s) := by
    change H.exteriorBwdRaw ⟨(m, t), hY⟩ = H.collarHiEmb (m₁, s)
    unfold exteriorBwdRaw
    by_cases h1 : (t : ℝ) ≤ 1 / 3
    · rw [dite_eq_left h1]
      have hs0 : s = 0 := by
        apply Subtype.ext; change (s : ℝ) = 0
        have : 1 / 3 + (2 / 3) * (s : ℝ) ≤ 1 / 3 := h1
        linarith [s.2.1]
      have ht3 : (⟨t.1, t.2.1, h1⟩ : Icc (0 : ℝ) (1 / 3)) = ⟨1 / 3, by norm_num, le_rfl⟩ := by
        apply Subtype.ext; change 1 / 3 + (2 / 3) * (s : ℝ) = 1 / 3; rw [hs0]; norm_num
      change H.collarLoEmb (m, ⟨t.1, t.2.1, h1⟩) = H.collarHiEmb (m₁, s)
      rw [ht3, hs0]
      refine (H.collar_glue_ext ⟨m, hm⟩).symm.trans ?_
      change H.collarHiEmb ((H.extBaseIso ⟨m, hm⟩).1, 0) = H.collarHiEmb (m₁, 0)
      congr 1; apply Prod.ext
      · exact congrArg Subtype.val (H.extBaseIso.apply_symm_apply ⟨m₁, hm₁⟩)
      · rfl
    · rw [dite_eq_right h1]
      change H.collarHiEmb ((H.extBaseIso ⟨m, hm⟩).1,
        ⟨(3 * (t : ℝ) - 1) / 2, _⟩) = H.collarHiEmb (m₁, s)
      congr 1; apply Prod.ext
      · exact congrArg Subtype.val (H.extBaseIso.apply_symm_apply ⟨m₁, hm₁⟩)
      · apply Subtype.ext; change (3 * (1 / 3 + (2 / 3) * (s : ℝ)) - 1) / 2 = (s : ℝ); ring
  have hsub : H.exteriorProductHomeo.symm ⟨(m, t), hY⟩ = ⟨H.collarHiEmb (m₁, s), hx⟩ :=
    Subtype.ext hinv
  have hEq := congrArg (fun z => (H.exteriorProductHomeo z).1) hsub.symm
  rw [H.exteriorProductHomeo.apply_symm_apply] at hEq
  exact hEq

/-- Seam agreement between `eCancel i` and `exteriorProductHomeo` on `Block i ∩ Wout = ∂B i × I`. -/
lemma eCancel_agree_exteriorProductHomeo
    (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ)
    (i : ι) (x : W') (hxK : x ∈ H.Block i) (hxOut : x ∈ H.Wout) :
    (H.eCancel i ⟨x, hxK⟩).1 = (H.exteriorProductHomeo ⟨x, hxOut⟩).1 := by
  have hxK' := hxK
  rcases hxK' with ((h1 | h2) | h3) | h4
  · rcases h1 with ⟨⟨m, t⟩, ⟨hmB, _⟩, rfl⟩
    rw [H.eCancel_collarLo i m hmB t hxK, H.exteriorProductHomeo_collarLo m t hxOut]
  · exact False.elim (hxOut (mem_iUnion.mpr ⟨i, Or.inl (Or.inl (Or.inr h2))⟩))
  · exact False.elim (hxOut (mem_iUnion.mpr ⟨i, Or.inl (Or.inr h3)⟩))
  · rcases h4 with ⟨⟨m₁, s⟩, ⟨hm₁B1, _⟩, rfl⟩
    have hm₁Out : m₁ ∈ ((⋃ k, H.intB1 k)ᶜ : Set M₁) :=
      (H.mem_Wout_collarHi_iff m₁ s).mp hxOut
    have hm₁NotInt : m₁ ∉ H.intB1 i := fun h => hm₁Out (mem_iUnion.mpr ⟨i, h⟩)
    let w : Q4 := H.chartB1 i ⟨m₁, hm₁B1⟩
    have hw : supNorm4 w.1 = 1 := by
      have hle : supNorm4 w.1 ≤ 1 := w.2
      have hnotlt : ¬ supNorm4 w.1 < 1 := fun hlt => hm₁NotInt ⟨hm₁B1, hlt⟩
      exact le_antisymm hle (not_lt.mp hnotlt)
    rw [H.eCancel_collarHi_bdry i m₁ hm₁B1 s hw hxK,
      H.exteriorProductHomeo_collarHi m₁ s hxOut hm₁Out]
    refine Prod.ext ?_ rfl
    have hmOut : ((H.chartB i).symm w).1 ∈ ((⋃ k, H.intB k)ᶜ : Set M₀) := by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨k, hmk, hIntk⟩
      have hki : k = i := by
        by_contra hne
        exact Set.disjoint_left.mp (H.disjoint_B hne) hmk ((H.chartB i).symm w).2
      subst k
      have hsub : (⟨((H.chartB i).symm w).1, hmk⟩ : H.B i) = (H.chartB i).symm w := rfl
      rw [hsub, (H.chartB i).apply_symm_apply] at hIntk
      have hlt : supNorm4 w.1 < 1 := hIntk
      linarith
    have hExt : (H.extBaseIso ⟨((H.chartB i).symm w).1, hmOut⟩).1 = m₁ := by
      rw [H.extBaseIso_on_bdry i w hw hmOut]
      exact congrArg Subtype.val ((H.chartB1 i).symm_apply_apply ⟨m₁, hm₁B1⟩)
    have hsub : H.extBaseIso ⟨((H.chartB i).symm w).1, hmOut⟩ = ⟨m₁, hm₁Out⟩ := Subtype.ext hExt
    exact (congrArg Subtype.val (H.extBaseIso.eq_symm_apply.mpr hsub))

/-- **Global Cancelling Product Homeomorphism (`topologicalCancellingProductHomeo`)**:
Simultaneously cancels ALL (possibly infinitely many!) locally finite pairwise disjoint 2/3-handle
pairs in `W'` via `ParallelCancellation.paste_locallyFinite_block_homeomorph`, producing an
explicit topological homeomorphism **`W' ≃ₜ M₀ × unitInterval`**! -/
def topologicalCancellingProductHomeo
    (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    W' ≃ₜ M₀ × unitInterval :=
  paste_locallyFinite_block_homeomorph
    H.Block H.BlockInt
    (fun i => H.B i ×ˢ (Set.univ : Set unitInterval))
    (fun i => H.intB i ×ˢ (Set.univ : Set unitInterval))
    H.isClosed_Block
    (fun i => (H.isClosed_B i).prod isClosed_univ)
    H.isOpen_BlockInt
    (fun i => (H.isOpen_intB i).prod isOpen_univ)
    H.BlockInt_subset_Block
    (fun i => Set.prod_mono (H.intB_subset_B i) Subset.rfl)
    H.locallyFinite_Block
    (locallyFinite_prod_univ H.locallyFinite_B)
    H.disjoint_Block
    (fun _ _ hij => Set.disjoint_left.mpr fun _ hp1 hp2 =>
      Set.disjoint_left.mp (H.disjoint_B hij) hp1.1 hp2.1)
    H.exteriorProductHomeo
    H.eCancel
    H.eCancel_maps_BlockInt_iff
    H.eCancel_agree_exteriorProductHomeo

private lemma paste_locallyFinite_block_homeomorph_eq
    {W Y α : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    (K U : α → Set W) (L V : α → Set Y)
    (hK_closed : ∀ i, IsClosed (K i)) (hL_closed : ∀ i, IsClosed (L i))
    (hU_open : ∀ i, IsOpen (U i)) (hV_open : ∀ i, IsOpen (V i))
    (hUK : ∀ i, U i ⊆ K i) (hVL : ∀ i, V i ⊆ L i)
    (hK_lf : LocallyFinite K) (hL_lf : LocallyFinite L)
    (hK_disj : Pairwise (Disjoint on K)) (hL_disj : Pairwise (Disjoint on L))
    (eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ ((⋃ i, V i)ᶜ : Set Y))
    (eBlock : ∀ i, K i ≃ₜ L i)
    (hmaps_UV : ∀ i (x : K i), x.1 ∈ U i ↔ (eBlock i x).1 ∈ V i)
    (hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      (eBlock i ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1)
    (x : W) (y : Y)
    (hIn : ∀ i (hxK : x ∈ K i), (eBlock i ⟨x, hxK⟩).1 = y)
    (hOut : ∀ (hxOut : x ∈ (⋃ j, U j)ᶜ), (eOut ⟨x, hxOut⟩).1 = y) :
    paste_locallyFinite_block_homeomorph K U L V hK_closed hL_closed hU_open hV_open
      hUK hVL hK_lf hL_lf hK_disj hL_disj eOut eBlock hmaps_UV hagree x = y := by
  classical
  change (if hx : ∃ i, x ∈ K i then (eBlock hx.choose ⟨x, hx.choose_spec⟩).1
    else (eOut ⟨x, _⟩).1) = y
  by_cases hx : ∃ i, x ∈ K i
  · rw [dite_eq_left hx]; exact hIn hx.choose hx.choose_spec
  · rw [dite_eq_right hx]; exact hOut _

lemma topologicalCancellingProductHomeo_bottom
    (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) (m : M₀) :
    H.topologicalCancellingProductHomeo (H.bottomEmb m) = (m, 0) := by
  refine paste_locallyFinite_block_homeomorph_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (H.bottomEmb m) (m, 0) (fun i hxK => ?_) (fun hxOut => ?_)
  · have hmB : m ∈ H.B i := by
      rcases hxK with ((h1 | h2) | h3) | h4
      · rcases h1 with ⟨⟨m', t'⟩, ⟨hm'B, _⟩, hEq⟩
        have hm_eq : m' = m := congrArg Prod.fst (H.isClosedEmbedding_collarLoEmb.injective hEq)
        exact hm_eq ▸ hm'B
      · rw [← H.range_h2Emb i] at h2
        rcases h2 with ⟨q, hEq⟩
        obtain ⟨_, htEq, _⟩ := H.inter_lower_H2 i m ⟨0, le_rfl, by norm_num⟩ q hEq.symm
        norm_num at htEq
      · rw [← H.range_h3Emb (H.perm i)] at h3
        rcases h3 with ⟨q, hEq⟩
        obtain ⟨_, htEq, _⟩ := H.inter_lower_H3 i m ⟨0, le_rfl, by norm_num⟩ q hEq.symm
        norm_num at htEq
      · rcases h4 with ⟨⟨m₁, s⟩, _, hEq⟩
        obtain ⟨htEq, _, _, _, _⟩ := H.inter_lower_upper m ⟨0, le_rfl, by norm_num⟩ m₁ s hEq.symm
        norm_num at htEq
    exact (H.eCancel_collarLo i m hmB ⟨0, le_rfl, by norm_num⟩ hxK).trans
      (Prod.ext rfl (Subtype.ext rfl))
  · exact (H.exteriorProductHomeo_collarLo m ⟨0, le_rfl, by norm_num⟩ hxOut).trans
      (Prod.ext rfl (Subtype.ext rfl))

end Topological23HandleCobordism5D

/-- **Part 3 Headline Theorem A (`topological_cancelling_2_3_handles_product_5d`)**:
Any purely topological 5D 2/3-handle cobordism `W'` with locally finite geometrically cancelling
pairs (ZERO smooth structure assumed on `W'`!) is topologically homeomorphic to the product
`M₀ × unitInterval` via a homeomorphism fixing the bottom boundary `M₀ × {0}`! -/
theorem topological_cancelling_2_3_handles_product_5d
    {W' M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W'] [T2Space W']
    [TopologicalSpace M₀] [TopologicalSpace M_mid] [TopologicalSpace M₁]
    (H : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    ∃ e : W' ≃ₜ M₀ × unitInterval, ∀ m : M₀, e (H.bottomEmb m) = (m, 0) :=
  ⟨H.topologicalCancellingProductHomeo, H.topologicalCancellingProductHomeo_bottom⟩

/-- **Part 3 Headline Theorem B (`topological_product_of_collarTwist_23_handles_5d`)**:
Freedman–Quinn Ch. 7.3.1 Topological 5D Handle Cancellation via a **PURELY TOPOLOGICAL**
middle-level Whitney isotopy `F : GlobalIsotopy M_mid`!
Chaining `MiddleLevelGeometricCancel5D.cobordism_homeo_twisted_of_isotopy` (`W ≃ₜ W'`) with
`topological_cancelling_2_3_handles_product_5d` (`W' ≃ₜ M₀ × unitInterval`) proves
**`Nonempty (W ≃ₜ M₀ × unitInterval)`** for the ORIGINAL 5D cobordism `W` with **ZERO smooth
structure on `W'`** (completely circumventing Donaldson's obstruction!). -/
theorem topological_product_of_collarTwist_23_handles_5d
    {W W' M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [TopologicalSpace W'] [T2Space W']
    [TopologicalSpace M₀] [TopologicalSpace M_mid] [TopologicalSpace M₁]
    {C : CobordismMiddleCollar W M_mid} {C' : CobordismMiddleCollar W' M_mid}
    {F : GlobalIsotopy M_mid}
    (T : CobordismCollarTwistEquiv C C' F)
    (H' : Topological23HandleCobordism5D W' M₀ M_mid M₁ ι κ) :
    Nonempty (W ≃ₜ M₀ × unitInterval) :=
  ⟨(cobordism_homeo_twisted_of_isotopy T).trans H'.topologicalCancellingProductHomeo⟩

end MainTopologicalCancellation5D

/-! ## Part 4 — Concrete Non-Vacuity Witness Over `Euc 4` -/

section NonVacuityEuc4

/-- Coordinate splitting homeomorphism `Euc 4 ≃ₜ Euc 2 × Euc 2`. -/
def euc4HomeoProd22 : Euc 4 ≃ₜ (Euc 2 × Euc 2) where
  toFun x := (WithLp.toLp 2 ![x 0, x 1], WithLp.toLp 2 ![x 2, x 3])
  invFun p := WithLp.toLp 2 ![p.1 0, p.1 1, p.2 0, p.2 1]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ?_
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact PiLp.continuous_apply 2 _ 0
      · exact PiLp.continuous_apply 2 _ 1
    · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact PiLp.continuous_apply 2 _ 2
      · exact PiLp.continuous_apply 2 _ 3
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
    · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    · exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd

private def B_ex : Set (Euc 4) := euc4HomeoProd22 ⁻¹' Q4

private lemma isClosed_B_ex : IsClosed B_ex :=
  isClosed_Q4.preimage euc4HomeoProd22.continuous

private def chartB_ex : B_ex ≃ₜ Q4 where
  toFun x := ⟨euc4HomeoProd22 x.1, x.2⟩
  invFun w := ⟨euc4HomeoProd22.symm w.1, by
    change euc4HomeoProd22 (euc4HomeoProd22.symm w.1) ∈ Q4
    rw [euc4HomeoProd22.apply_symm_apply]; exact w.2⟩
  left_inv x := Subtype.ext (euc4HomeoProd22.symm_apply_apply x.1)
  right_inv w := Subtype.ext (euc4HomeoProd22.apply_symm_apply w.1)
  continuous_toFun := continuous_induced_rng.mpr
    (euc4HomeoProd22.continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr
    (euc4HomeoProd22.symm.continuous.comp continuous_subtype_val)

private abbrev hRoofEuc4 (x : Euc 4) : ℝ := hRoof (euc4HomeoProd22 x)

private lemma continuous_hRoofEuc4 : Continuous hRoofEuc4 :=
  continuous_hRoof.comp euc4HomeoProd22.continuous

private def collarLoEx : Set (Euc 4 × unitInterval) := {p | (p.2 : ℝ) ≤ 1 / 3}

private def collarHiEx : Set (Euc 4 × unitInterval) := {p | hRoofEuc4 p.1 ≤ (p.2 : ℝ)}

private lemma isClosed_collarLoEx : IsClosed collarLoEx :=
  isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const

private lemma isClosed_collarHiEx : IsClosed collarHiEx :=
  isClosed_le (continuous_hRoofEuc4.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd)

private def embedQ5 (q : Q5) : Euc 4 × unitInterval :=
  (euc4HomeoProd22.symm (affineLens (eHandle q)).1.1, (affineLens (eHandle q)).2)

private lemma continuous_embedQ5 : Continuous embedQ5 :=
  (euc4HomeoProd22.symm.continuous.comp
    (continuous_subtype_val.comp (continuous_fst.comp (continuous_affineLens.comp eHandle.continuous)))).prodMk
    (continuous_snd.comp (continuous_affineLens.comp eHandle.continuous))

private lemma injective_embedQ5 : Function.Injective embedQ5 := by
  intro q₁ q₂ hEq
  have h1 : (affineLens (eHandle q₁)).1.1 = (affineLens (eHandle q₂)).1.1 :=
    euc4HomeoProd22.symm.injective (congrArg Prod.fst hEq)
  have h2 : ((affineLens (eHandle q₁)).2 : ℝ) = ((affineLens (eHandle q₂)).2 : ℝ) :=
    congrArg (fun p => (p.2 : ℝ)) hEq
  have ha1 : (1 / 2 : ℝ) • (eHandle q₁).1.1 = (1 / 2 : ℝ) • (eHandle q₂).1.1 :=
    congrArg Prod.fst h1
  have ha2 : (1 / 2 : ℝ) • (eHandle q₁).1.2.1 = (1 / 2 : ℝ) • (eHandle q₂).1.2.1 :=
    congrArg Prod.snd h1
  have hx : (eHandle q₁).1.1 = (eHandle q₂).1.1 := by
    have := congrArg (fun v : Euc 2 => (2 : ℝ) • v) ha1
    simpa [smul_smul] using this
  have hy : (eHandle q₁).1.2.1 = (eHandle q₂).1.2.1 := by
    have := congrArg (fun v : Euc 2 => (2 : ℝ) • v) ha2
    simpa [smul_smul] using this
  have hz : (eHandle q₁).1.2.2 = (eHandle q₂).1.2.2 := by
    change 1 / 3 + (1 / 3) * (eHandle q₁).1.2.2 = 1 / 3 + (1 / 3) * (eHandle q₂).1.2.2 at h2
    linarith
  exact eHandle.injective (Subtype.ext (Prod.ext hx (Prod.ext hy hz)))

private def embedH2Ex (q : ModelH2) : Euc 4 × unitInterval :=
  embedQ5 ⟨q.1, ModelH2_subset_Q5 q.2⟩

private def embedH3Ex (q : ModelH3) : Euc 4 × unitInterval :=
  embedQ5 ⟨q.1, ModelH3_subset_Q5 q.2⟩

private lemma continuous_embedH2Ex : Continuous embedH2Ex :=
  continuous_embedQ5.comp (continuous_induced_rng.mpr continuous_subtype_val)

private lemma continuous_embedH3Ex : Continuous embedH3Ex :=
  continuous_embedQ5.comp (continuous_induced_rng.mpr continuous_subtype_val)

private lemma injective_embedH2Ex : Function.Injective embedH2Ex := fun _ _ h =>
  Subtype.ext (congrArg (fun z : Q5 => z.1) (injective_embedQ5 h))

private lemma injective_embedH3Ex : Function.Injective embedH3Ex := fun _ _ h =>
  Subtype.ext (congrArg (fun z : Q5 => z.1) (injective_embedQ5 h))

private def H2Ex : Set (Euc 4 × unitInterval) := Set.range embedH2Ex

private def H3Ex : Set (Euc 4 × unitInterval) := Set.range embedH3Ex

private lemma isClosed_H2Ex : IsClosed H2Ex :=
  (isCompact_range continuous_embedH2Ex).isClosed

private lemma isClosed_H3Ex : IsClosed H3Ex :=
  (isCompact_range continuous_embedH3Ex).isClosed

private def WLoEx : Set (Euc 4 × unitInterval) := collarLoEx ∪ H2Ex

private def WHiEx : Set (Euc 4 × unitInterval) := collarHiEx ∪ H3Ex

private lemma isClosed_WLoEx : IsClosed WLoEx := isClosed_collarLoEx.union isClosed_H2Ex

private lemma isClosed_WHiEx : IsClosed WHiEx := isClosed_collarHiEx.union isClosed_H3Ex

private def MMidEx : Set (Euc 4 × unitInterval) := WLoEx ∩ WHiEx

private lemma cover_WEx : WLoEx ∪ WHiEx = Set.univ := by
  ext ⟨x, t⟩
  simp only [mem_univ, iff_true, mem_union, WLoEx, WHiEx]
  by_cases h1 : (t : ℝ) ≤ 1 / 3
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : hRoofEuc4 x ≤ (t : ℝ)
    · exact Or.inr (Or.inl h2)
    · have ht1 : 1 / 3 < (t : ℝ) := not_le.mp h1
      have ht2 : (t : ℝ) < hRoof (euc4HomeoProd22 x) := not_le.mp h2
      have hhalf : supNorm4 (euc4HomeoProd22 x) < 1 / 2 := by
        by_contra hge
        rw [hRoof_eq_third_of_ge_half (not_lt.mp hge)] at ht2
        linarith
      have hroof_eq : hRoof (euc4HomeoProd22 x) =
          1 / 3 + (1 / 3) * (1 - 2 * supNorm4 (euc4HomeoProd22 x)) := by
        unfold hRoof; rw [max_eq_right (by linarith)]
      have hsn : supNorm4 ((2 : ℝ) • euc4HomeoProd22 x) + (3 * (t : ℝ) - 1) ≤ 1 := by
        rw [supNorm4_smul (by norm_num : (0 : ℝ) ≤ 2)]; linarith
      let u : Lens5 :=
        ⟨((2 : ℝ) • (euc4HomeoProd22 x).1, (2 : ℝ) • (euc4HomeoProd22 x).2, 3 * (t : ℝ) - 1),
          ⟨by linarith, hsn⟩⟩
      let q : Q5 := eHandle.symm u
      have hEq : embedQ5 q = (x, t) := by
        unfold embedQ5
        rw [eHandle.apply_symm_apply]
        apply Prod.ext
        · have hw : (affineLens u).1.1 = euc4HomeoProd22 x := by
            apply Prod.ext
            · change (1 / 2 : ℝ) • ((2 : ℝ) • (euc4HomeoProd22 x).1) = (euc4HomeoProd22 x).1
              rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
            · change (1 / 2 : ℝ) • ((2 : ℝ) • (euc4HomeoProd22 x).2) = (euc4HomeoProd22 x).2
              rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
          rw [hw, euc4HomeoProd22.symm_apply_apply]
        · apply Subtype.ext
          change 1 / 3 + (1 / 3) * (3 * (t : ℝ) - 1) = (t : ℝ); ring
      have hq := mem_Q5_iff.mp q.2
      by_cases hz : q.1.2.2 ≤ 1 / 3
      · exact Or.inl (Or.inr ⟨⟨q.1, hq.1, hq.2.1, hq.2.2.1, hz⟩, hEq⟩)
      · exact Or.inr (Or.inr ⟨⟨q.1, hq.1, hq.2.1, le_of_not_ge hz, hq.2.2.2⟩, hEq⟩)

private lemma compact_ModelA2 : CompactSpace ModelA2 := by
  have hcl2 : IsClosed ModelH2 :=
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace ModelH2)).isClosed
  have hcl : IsClosed ModelA2 :=
    hcl2.inter (isClosed_eq (continuous_supNorm.comp continuous_fst) continuous_const)
  have hcp : IsCompact ModelA2 :=
    IsCompact.of_isClosed_subset (isCompact_iff_compactSpace.mpr inferInstance) hcl
      (fun _ h => h.1)
  exact isCompact_iff_compactSpace.mp hcp

private lemma compact_ModelAttach3 : CompactSpace ModelAttach3 := by
  have hcl3 : IsClosed ModelH3 :=
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace ModelH3)).isClosed
  have hcl : IsClosed ModelAttach3 :=
    hcl3.inter
      ((isClosed_eq (continuous_supNorm.comp continuous_fst) continuous_const).union
        ((isClosed_eq (continuous_snd.comp continuous_snd) continuous_const).union
          (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)))
  have hcp : IsCompact ModelAttach3 :=
    IsCompact.of_isClosed_subset (isCompact_iff_compactSpace.mpr inferInstance) hcl
      (fun _ h => h.1)
  exact isCompact_iff_compactSpace.mp hcp

private lemma embedQ5_on_B4Att {q : P5} (hAtt : q ∈ B4Att) :
    embedQ5 ⟨q, hAtt.1⟩ =
      (euc4HomeoProd22.symm (scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩)).1,
       ⟨1 / 3, by norm_num, by norm_num⟩) := by
  have he := eHandle_on_B4Att hAtt
  apply Prod.ext
  · change euc4HomeoProd22.symm ((1 / 2 : ℝ) • ((eHandle ⟨q, hAtt.1⟩).1.1,
      (eHandle ⟨q, hAtt.1⟩).1.2.1)) = euc4HomeoProd22.symm ((1 / 2 : ℝ) • (gAttHomeo ⟨q, hAtt⟩).1)
    rw [he]
  · apply Subtype.ext
    change 1 / 3 + (1 / 3) * (eHandle ⟨q, hAtt.1⟩).1.2.2 = 1 / 3
    rw [he]; ring

private lemma embedQ5_on_B4Top {q : P5} (hTop : q ∈ B4Top) :
    embedQ5 ⟨q, hTop.1⟩ =
      (euc4HomeoProd22.symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1,
       ⟨hRoof (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1,
        mem_Icc.mpr ⟨by linarith [hRoof_ge_third (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1],
          by linarith [hRoof_le_two_thirds (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1]⟩⟩) := by
  have he := eHandle_on_B4Top hTop
  apply Prod.ext
  · change euc4HomeoProd22.symm ((1 / 2 : ℝ) • ((eHandle ⟨q, hTop.1⟩).1.1,
      (eHandle ⟨q, hTop.1⟩).1.2.1)) = euc4HomeoProd22.symm ((1 / 2 : ℝ) • (gTopAligned ⟨q, hTop⟩).1)
    rw [he]
  · apply Subtype.ext
    change 1 / 3 + (1 / 3) * (eHandle ⟨q, hTop.1⟩).1.2.2 =
      hRoof ((1 / 2 : ℝ) • (gTopAligned ⟨q, hTop⟩).1)
    rw [he, hRoof_scaleHalf _ (gTopAligned ⟨q, hTop⟩).2]

private lemma embedH2Ex_belt_mem_MMid (q : ModelBelt2) :
    embedH2Ex ⟨q.1, q.2.1⟩ ∈ MMidEx := by
  refine ⟨Or.inr ⟨⟨q.1, q.2.1⟩, rfl⟩, ?_⟩
  rcases q.2.2 with hy | hz1 | hz3
  · have hTop : q.1 ∈ B4Top := ⟨ModelH2_subset_Q5 q.2.1, Or.inl hy⟩
    refine Or.inl ?_
    change hRoofEuc4 (embedQ5 ⟨q.1, hTop.1⟩).1 ≤ ((embedQ5 ⟨q.1, hTop.1⟩).2 : ℝ)
    rw [embedQ5_on_B4Top hTop]
    change hRoof (euc4HomeoProd22 (euc4HomeoProd22.symm _)) ≤ _
    rw [euc4HomeoProd22.apply_symm_apply]
  · have hTop : q.1 ∈ B4Top := ⟨ModelH2_subset_Q5 q.2.1, Or.inr hz1⟩
    refine Or.inl ?_
    change hRoofEuc4 (embedQ5 ⟨q.1, hTop.1⟩).1 ≤ ((embedQ5 ⟨q.1, hTop.1⟩).2 : ℝ)
    rw [embedQ5_on_B4Top hTop]
    change hRoof (euc4HomeoProd22 (euc4HomeoProd22.symm _)) ≤ _
    rw [euc4HomeoProd22.apply_symm_apply]
  · refine Or.inr ⟨⟨q.1, q.2.1.1, q.2.1.2.1, le_of_eq hz3.symm, by linarith⟩, rfl⟩

private lemma embedH3Ex_attach_mem_MMid (q : ModelAttach3) :
    embedH3Ex ⟨q.1, q.2.1⟩ ∈ MMidEx := by
  refine ⟨?_, Or.inr ⟨⟨q.1, q.2.1⟩, rfl⟩⟩
  rcases q.2.2 with hx | hz3 | hz1
  · have hAtt : q.1 ∈ B4Att := ⟨ModelH3_subset_Q5 q.2.1, Or.inl hx⟩
    refine Or.inl ?_
    change ((embedQ5 ⟨q.1, hAtt.1⟩).2 : ℝ) ≤ 1 / 3
    rw [embedQ5_on_B4Att hAtt]
  · refine Or.inr ⟨⟨q.1, q.2.1.1, q.2.1.2.1, by linarith, le_of_eq hz3⟩, rfl⟩
  · have hAtt : q.1 ∈ B4Att := ⟨ModelH3_subset_Q5 q.2.1, Or.inr hz1⟩
    refine Or.inl ?_
    change ((embedQ5 ⟨q.1, hAtt.1⟩).2 : ℝ) ≤ 1 / 3
    rw [embedQ5_on_B4Att hAtt]

private def attach2ExFun (q : ModelA2) : Euc 4 :=
  euc4HomeoProd22.symm (scaleHalfQ4 (gAttHomeo ⟨q.1, ModelH2_subset_Q5 q.2.1, Or.inl q.2.2⟩)).1

private lemma continuous_attach2ExFun : Continuous attach2ExFun := by
  have h1 : Continuous (fun q : ModelA2 => (gAttHomeo ⟨q.1, ModelH2_subset_Q5 q.2.1, Or.inl q.2.2⟩).1) :=
    continuous_subtype_val.comp (gAttHomeo.continuous.comp
      (continuous_induced_rng.mpr (show Continuous (fun q : ModelA2 => q.1) from continuous_subtype_val)))
  exact euc4HomeoProd22.symm.continuous.comp (h1.const_smul (1 / 2 : ℝ))

private lemma injective_attach2ExFun : Function.Injective attach2ExFun := by
  intro q₁ q₂ hEq
  have h1 : (scaleHalfQ4 (gAttHomeo ⟨q₁.1, ModelH2_subset_Q5 q₁.2.1, Or.inl q₁.2.2⟩)).1 =
      (scaleHalfQ4 (gAttHomeo ⟨q₂.1, ModelH2_subset_Q5 q₂.2.1, Or.inl q₂.2.2⟩)).1 :=
    euc4HomeoProd22.symm.injective hEq
  have h2 : (gAttHomeo ⟨q₁.1, ModelH2_subset_Q5 q₁.2.1, Or.inl q₁.2.2⟩).1 =
      (gAttHomeo ⟨q₂.1, ModelH2_subset_Q5 q₂.2.1, Or.inl q₂.2.2⟩).1 := by
    have := congrArg (fun p : Euc 2 × Euc 2 => (2 : ℝ) • p) h1
    simpa [scaleHalfQ4, smul_smul] using this
  have h3 := gAttHomeo.injective (Subtype.ext h2)
  exact Subtype.ext (congrArg (fun z : B4Att => z.1) h3)

private def attach3ExFun (q : ModelAttach3) : MMidEx :=
  ⟨embedH3Ex ⟨q.1, q.2.1⟩, embedH3Ex_attach_mem_MMid q⟩

private lemma continuous_attach3ExFun : Continuous attach3ExFun :=
  continuous_induced_rng.mpr
    (continuous_embedH3Ex.comp (continuous_induced_rng.mpr continuous_subtype_val))

private lemma injective_attach3ExFun : Function.Injective attach3ExFun := fun _ _ h =>
  Subtype.ext (congrArg (fun z : ModelH3 => z.1)
    (injective_embedH3Ex (congrArg (fun z : MMidEx => z.1) h)))

private def loEx : Lower2HandleCobordism5D WLoEx (Euc 4) MMidEx Unit := by
  have _ : CompactSpace ModelA2 := compact_ModelA2
  let collarLo : Set WLoEx := (Subtype.val : WLoEx → _) ⁻¹' collarLoEx
  let H2Set : Set WLoEx := (Subtype.val : WLoEx → _) ⁻¹' H2Ex
  let h2ToWLo : ModelH2 → H2Set := fun q =>
    ⟨⟨embedH2Ex q, Or.inr ⟨q, rfl⟩⟩, ⟨q, rfl⟩⟩
  have hh2_bij : Function.Bijective h2ToWLo := by
    constructor
    · intro q₁ q₂ h
      exact injective_embedH2Ex (congrArg (fun z => z.1.1) h)
    · rintro ⟨⟨x, hxW⟩, ⟨q, hEq⟩⟩
      exact ⟨q, Subtype.ext (Subtype.ext hEq)⟩
  let eH2 : ModelH2 ≃ₜ H2Set :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective h2ToWLo hh2_bij)
      (continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_embedH2Ex))
  let eAtt2 : ModelA2 ≃ₜ Set.range attach2ExFun :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective attach2ExFun injective_attach2ExFun)
      (continuous_induced_rng.mpr continuous_attach2ExFun)
  let eColLo : collarLo ≃ₜ (Euc 4 × Icc (0 : ℝ) (1 / 3)) :=
    { toFun := fun x => (x.1.1.1, ⟨x.1.1.2.1, x.1.1.2.2.1, x.2⟩)
      invFun := fun p =>
        ⟨⟨(p.1, ⟨p.2.1, mem_Icc.mpr ⟨p.2.2.1, by linarith [p.2.2.2]⟩⟩), Or.inl p.2.2.2⟩, p.2.2.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext (Prod.ext rfl (Subtype.ext rfl)))
      right_inv := fun _ => Prod.ext rfl (Subtype.ext rfl)
      continuous_toFun :=
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk
          (continuous_induced_rng.mpr
            (show Continuous (fun x : collarLo => (x.1.1.2 : ℝ)) from
              continuous_subtype_val.comp (continuous_snd.comp
                (continuous_subtype_val.comp continuous_subtype_val))))
      continuous_invFun := continuous_induced_rng.mpr (continuous_induced_rng.mpr
        (continuous_fst.prodMk
          (continuous_induced_rng.mpr
            (show Continuous (fun p : Euc 4 × Icc (0 : ℝ) (1 / 3) => p.2.1) from
              continuous_subtype_val.comp continuous_snd)))) }
  exact
    { collarLo := collarLo
      isClosed_collarLo := isClosed_collarLoEx.preimage continuous_subtype_val
      collarLoHomeo := eColLo
      H2 := fun _ => H2Set
      isClosed_H2 := fun _ => isClosed_H2Ex.preimage continuous_subtype_val
      disjoint_H2 := fun i j hij => absurd (Subsingleton.elim i j) hij
      locallyFinite_H2 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
      h2Chart := fun _ => eH2.symm
      cover_lo := by
        ext ⟨x, hx⟩
        simp only [mem_union, mem_iUnion, mem_univ, iff_true, collarLo, H2Set, mem_preimage]
        rcases hx with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨(), h2⟩
      A := fun _ => Set.range attach2ExFun
      isClosed_A := fun _ => (isCompact_range continuous_attach2ExFun).isClosed
      disjoint_A := fun i j hij => absurd (Subsingleton.elim i j) hij
      locallyFinite_A := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
      attach2 := fun _ => eAtt2
      h2_attach_eq := fun _ q => by
        apply Subtype.ext
        change embedH2Ex ⟨q.1, q.2.1⟩ = (attach2ExFun q, ⟨1 / 3, by norm_num, by norm_num⟩)
        exact embedQ5_on_B4Att ⟨ModelH2_subset_Q5 q.2.1, Or.inl q.2.2⟩
      topEmb := fun m => ⟨m.1, m.2.1⟩
      continuous_topEmb := continuous_induced_rng.mpr continuous_subtype_val
      belt2 := fun _ q => ⟨embedH2Ex ⟨q.1, q.2.1⟩, embedH2Ex_belt_mem_MMid q⟩
      continuous_belt2 := fun _ => continuous_induced_rng.mpr
        (continuous_embedH2Ex.comp (continuous_induced_rng.mpr continuous_subtype_val))
      topEmb_belt2 := fun _ _ => rfl }

private def hiEx : Upper3HandleCobordism5D WHiEx MMidEx (Euc 4) Unit := by
  have _ : CompactSpace ModelAttach3 := compact_ModelAttach3
  let collarHi : Set WHiEx := (Subtype.val : WHiEx → _) ⁻¹' collarHiEx
  let H3Set : Set WHiEx := (Subtype.val : WHiEx → _) ⁻¹' H3Ex
  let h3ToWHi : ModelH3 → H3Set := fun q =>
    ⟨⟨embedH3Ex q, Or.inr ⟨q, rfl⟩⟩, ⟨q, rfl⟩⟩
  have hh3_bij : Function.Bijective h3ToWHi := by
    constructor
    · intro q₁ q₂ h
      exact injective_embedH3Ex (congrArg (fun z => z.1.1) h)
    · rintro ⟨⟨x, hxW⟩, ⟨q, hEq⟩⟩
      exact ⟨q, Subtype.ext (Subtype.ext hEq)⟩
  let eH3 : ModelH3 ≃ₜ H3Set :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective h3ToWHi hh3_bij)
      (continuous_induced_rng.mpr (continuous_induced_rng.mpr continuous_embedH3Ex))
  let eAtt3 : ModelAttach3 ≃ₜ Set.range attach3ExFun :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofInjective attach3ExFun injective_attach3ExFun)
      (continuous_induced_rng.mpr continuous_attach3ExFun)
  let eColHi : collarHi ≃ₜ (Euc 4 × unitInterval) :=
    { toFun := fun x =>
        (x.1.1.1,
         ⟨((x.1.1.2 : ℝ) - hRoofEuc4 x.1.1.1) / (1 - hRoofEuc4 x.1.1.1),
          mem_Icc.mpr <| by
            have hden : 0 < 1 - hRoofEuc4 x.1.1.1 := by
              linarith [hRoof_le_two_thirds (euc4HomeoProd22 x.1.1.1)]
            have hge : hRoofEuc4 x.1.1.1 ≤ (x.1.1.2 : ℝ) := x.2
            exact ⟨div_nonneg (by linarith) (le_of_lt hden),
              (div_le_one hden).mpr (by linarith [x.1.1.2.2.2])⟩⟩)
      invFun := fun p =>
        have hmemI : hRoofEuc4 p.1 + (p.2 : ℝ) * (1 - hRoofEuc4 p.1) ∈ Icc (0 : ℝ) 1 := by
          have h1 := hRoof_ge_third (euc4HomeoProd22 p.1)
          have h2 := hRoof_le_two_thirds (euc4HomeoProd22 p.1)
          exact ⟨by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩
        have hmemHi : hRoofEuc4 p.1 ≤ hRoofEuc4 p.1 + (p.2 : ℝ) * (1 - hRoofEuc4 p.1) := by
          have h2 := hRoof_le_two_thirds (euc4HomeoProd22 p.1)
          nlinarith [p.2.2.1]
        ⟨⟨(p.1, ⟨hRoofEuc4 p.1 + (p.2 : ℝ) * (1 - hRoofEuc4 p.1), hmemI⟩), Or.inl hmemHi⟩, hmemHi⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext
          have hden : 1 - hRoofEuc4 x.1.1.1 ≠ 0 :=
            ne_of_gt (by linarith [hRoof_le_two_thirds (euc4HomeoProd22 x.1.1.1)])
          change hRoofEuc4 x.1.1.1 +
            ((x.1.1.2 : ℝ) - hRoofEuc4 x.1.1.1) / (1 - hRoofEuc4 x.1.1.1) *
              (1 - hRoofEuc4 x.1.1.1) = (x.1.1.2 : ℝ)
          rw [div_mul_cancel₀ _ hden]; ring
      right_inv := fun p => by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          have hden : 1 - hRoofEuc4 p.1 ≠ 0 :=
            ne_of_gt (by linarith [hRoof_le_two_thirds (euc4HomeoProd22 p.1)])
          change (hRoofEuc4 p.1 + (p.2 : ℝ) * (1 - hRoofEuc4 p.1) - hRoofEuc4 p.1) /
            (1 - hRoofEuc4 p.1) = (p.2 : ℝ)
          field_simp [hden]; ring
      continuous_toFun := by
        have hx : Continuous (fun x : collarHi => x.1.1.1) :=
          continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
        have ht : Continuous (fun x : collarHi => (x.1.1.2 : ℝ)) :=
          continuous_subtype_val.comp (continuous_snd.comp
            (continuous_subtype_val.comp continuous_subtype_val))
        have hr : Continuous (fun x : collarHi => hRoofEuc4 x.1.1.1) :=
          continuous_hRoofEuc4.comp hx
        refine hx.prodMk (continuous_induced_rng.mpr ?_)
        exact (ht.sub hr).div (continuous_const.sub hr) fun x =>
          ne_of_gt (by linarith [hRoof_le_two_thirds (euc4HomeoProd22 x.1.1.1)])
      continuous_invFun := by
        have hr : Continuous (fun p : Euc 4 × unitInterval => hRoofEuc4 p.1) :=
          continuous_hRoofEuc4.comp continuous_fst
        refine continuous_induced_rng.mpr (continuous_induced_rng.mpr
          (continuous_fst.prodMk (continuous_induced_rng.mpr ?_)))
        exact hr.add ((continuous_subtype_val.comp continuous_snd).mul (continuous_const.sub hr)) }
  exact
    { collarHi := collarHi
      isClosed_collarHi := isClosed_collarHiEx.preimage continuous_subtype_val
      collarHiHomeo := eColHi
      H3 := fun _ => H3Set
      isClosed_H3 := fun _ => isClosed_H3Ex.preimage continuous_subtype_val
      disjoint_H3 := fun i j hij => absurd (Subsingleton.elim i j) hij
      locallyFinite_H3 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
      h3Chart := fun _ => eH3.symm
      cover_hi := by
        ext ⟨x, hx⟩
        simp only [mem_union, mem_iUnion, mem_univ, iff_true, collarHi, H3Set, mem_preimage]
        rcases hx with h1 | h2
        · exact Or.inl h1
        · exact Or.inr ⟨(), h2⟩
      C := fun _ => Set.range attach3ExFun
      isClosed_C := fun _ => (isCompact_range continuous_attach3ExFun).isClosed
      disjoint_C := fun i j hij => absurd (Subsingleton.elim i j) hij
      locallyFinite_C := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
      attach3 := fun _ => eAtt3
      botEmb := fun m => ⟨m.1, m.2.2⟩
      continuous_botEmb := continuous_induced_rng.mpr continuous_subtype_val
      botEmb_attach3 := fun _ _ => rfl }

private def HEx :
    Topological23HandleCobordism5D (Euc 4 × unitInterval) (Euc 4) MMidEx (Euc 4) Unit Unit where
  W_lo := WLoEx
  W_hi := WHiEx
  isClosed_W_lo := isClosed_WLoEx
  isClosed_W_hi := isClosed_WHiEx
  cover_W := cover_WEx
  lo := loEx
  hi := hiEx
  mid_agree := fun _ => rfl
  perm := Equiv.refl Unit
  B := fun _ => B_ex
  isClosed_B := fun _ => isClosed_B_ex
  disjoint_B := fun i j hij => absurd (Subsingleton.elim i j) hij
  locallyFinite_B := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
  chartB := fun _ => chartB_ex
  isOpen_intB := fun _ => by
    have hEq : {m : Euc 4 | ∃ h : m ∈ B_ex, (chartB_ex ⟨m, h⟩).1 ∈ Q4Int} =
        euc4HomeoProd22 ⁻¹' Q4Int := by
      ext m
      constructor
      · rintro ⟨_, hInt⟩; exact hInt
      · intro hInt
        have hle : supNorm4 (euc4HomeoProd22 m) ≤ 1 := le_of_lt hInt
        exact ⟨hle, hInt⟩
    rw [hEq]
    exact (isOpen_lt continuous_supNorm4 continuous_const).preimage euc4HomeoProd22.continuous
  B1 := fun _ => B_ex
  isClosed_B1 := fun _ => isClosed_B_ex
  disjoint_B1 := fun i j hij => absurd (Subsingleton.elim i j) hij
  locallyFinite_B1 := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
  chartB1 := fun _ => chartB_ex
  isOpen_intB1 := fun _ => by
    have hEq : {m : Euc 4 | ∃ h : m ∈ B_ex, (chartB_ex ⟨m, h⟩).1 ∈ Q4Int} =
        euc4HomeoProd22 ⁻¹' Q4Int := by
      ext m
      constructor
      · rintro ⟨_, hInt⟩; exact hInt
      · intro hInt
        have hle : supNorm4 (euc4HomeoProd22 m) ≤ 1 := le_of_lt hInt
        exact ⟨hle, hInt⟩
    rw [hEq]
    exact (isOpen_lt continuous_supNorm4 continuous_const).preimage euc4HomeoProd22.continuous
  extBaseIso := Homeomorph.refl _
  extBaseIso_on_bdry := fun _ _ _ _ => rfl
  attach2_in_B := fun _ _ _ => rfl
  attach3_south_on_belt2 := fun _ _ _ _ => rfl
  attach3_north_on_lower := fun _ q h3 hAtt => by
    change embedQ5 ⟨q, hAtt.1⟩ =
      (euc4HomeoProd22.symm (scaleHalfQ4 (gAttHomeo ⟨q, hAtt⟩)).1, ⟨1 / 3, by norm_num, by norm_num⟩)
    exact embedQ5_on_B4Att hAtt
  belt2_south_on_upper := fun _ q h2 hTop => by
    change embedQ5 ⟨q, hTop.1⟩ =
      (euc4HomeoProd22.symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1,
       ⟨hRoofEuc4 (euc4HomeoProd22.symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1) + (0 : ℝ) * _, _⟩)
    rw [embedQ5_on_B4Top hTop]
    refine Prod.ext rfl (Subtype.ext ?_)
    change hRoof (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1 =
      hRoof (euc4HomeoProd22 (euc4HomeoProd22.symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1)) + 0 * _
    rw [euc4HomeoProd22.apply_symm_apply]; ring
  belt3_on_upper := fun _ q h3 hTop => by
    change embedQ5 ⟨q, hTop.1⟩ =
      (euc4HomeoProd22.symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1,
       ⟨hRoofEuc4 (euc4HomeoProd22.symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1) + (0 : ℝ) * _, _⟩)
    rw [embedQ5_on_B4Top hTop]
    refine Prod.ext rfl (Subtype.ext ?_)
    change hRoof (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1 =
      hRoof (euc4HomeoProd22 (euc4HomeoProd22.symm (scaleHalfQ4 (gTopAligned ⟨q, hTop⟩)).1)) + 0 * _
    rw [euc4HomeoProd22.apply_symm_apply]; ring
  collar_glue_in_B := fun _ w hw => by
    refine Prod.ext rfl (Subtype.ext ?_)
    change hRoof (euc4HomeoProd22 (euc4HomeoProd22.symm w.1)) + (0 : ℝ) * _ = 1 / 3
    rw [euc4HomeoProd22.apply_symm_apply, hRoof_eq_third_of_ge_half hw]; ring
  collar_glue_ext := fun m => by
    refine Prod.ext rfl (Subtype.ext ?_)
    have hmGe : 1 / 2 ≤ supNorm4 (euc4HomeoProd22 m.1) := by
      have hmNotInt : ¬ supNorm4 (euc4HomeoProd22 m.1) < 1 := fun hlt =>
        m.2 (mem_iUnion.mpr ⟨(), le_of_lt hlt, hlt⟩)
      linarith [not_lt.mp hmNotInt]
    change hRoof (euc4HomeoProd22 m.1) + (0 : ℝ) * _ = 1 / 3
    rw [hRoof_eq_third_of_ge_half hmGe]; ring
  inter_lower_H2 := fun _ m t q hEq => by
    change (m, ⟨t.1, _⟩) = embedQ5 ⟨q.1, ModelH2_subset_Q5 q.2⟩ at hEq
    set u := eHandle ⟨q.1, ModelH2_subset_Q5 q.2⟩
    have ht_eq : t.1 = 1 / 3 + (1 / 3) * u.1.2.2 := congrArg (fun p => (p.2 : ℝ)) hEq
    have hu0 : u.1.2.2 = 0 := le_antisymm (by linarith [t.2.2]) u.2.1
    have hAtt : q.1 ∈ B4Att := (eHandle_snd_eq_zero_iff ⟨q.1, ModelH2_subset_Q5 q.2⟩).mp hu0
    refine ⟨hAtt, by linarith, ?_⟩
    have hEq' : (m, (⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩ : unitInterval)) =
        (euc4HomeoProd22.symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩)).1,
         ⟨1 / 3, by norm_num, by norm_num⟩) :=
      hEq.trans (embedQ5_on_B4Att hAtt)
    exact congrArg Prod.fst hEq'
  inter_lower_H3 := fun _ m t q hEq => by
    change (m, ⟨t.1, _⟩) = embedQ5 ⟨q.1, ModelH3_subset_Q5 q.2⟩ at hEq
    set u := eHandle ⟨q.1, ModelH3_subset_Q5 q.2⟩
    have ht_eq : t.1 = 1 / 3 + (1 / 3) * u.1.2.2 := congrArg (fun p => (p.2 : ℝ)) hEq
    have hu0 : u.1.2.2 = 0 := le_antisymm (by linarith [t.2.2]) u.2.1
    have hAtt : q.1 ∈ B4Att := (eHandle_snd_eq_zero_iff ⟨q.1, ModelH3_subset_Q5 q.2⟩).mp hu0
    refine ⟨hAtt, by linarith, ?_⟩
    have hEq' : (m, (⟨t.1, mem_Icc.mpr ⟨t.2.1, by linarith [t.2.2]⟩⟩ : unitInterval)) =
        (euc4HomeoProd22.symm (scaleHalfQ4 (gAttHomeo ⟨q.1, hAtt⟩)).1,
         ⟨1 / 3, by norm_num, by norm_num⟩) :=
      hEq.trans (embedQ5_on_B4Att hAtt)
    exact congrArg Prod.fst hEq'
  inter_H2_H3 := fun i k q₂ q₃ hEq => by
    exact ⟨Subsingleton.elim i k, congrArg Subtype.val (injective_embedQ5 hEq)⟩
  inter_upper_H2 := fun _ m₁ s q hEq => by
    change (m₁, ⟨hRoofEuc4 m₁ + (s : ℝ) * (1 - hRoofEuc4 m₁), _⟩) =
      embedQ5 ⟨q.1, ModelH2_subset_Q5 q.2⟩ at hEq
    set u := eHandle ⟨q.1, ModelH2_subset_Q5 q.2⟩
    have hm1 : m₁ = euc4HomeoProd22.symm ((1 / 2 : ℝ) • (u.1.1, u.1.2.1)) := congrArg Prod.fst hEq
    have hsn_u : supNorm4 (u.1.1, u.1.2.1) ≤ 1 := by linarith [u.2.1, u.2.2]
    have hroof_m1 : hRoofEuc4 m₁ = 1 / 3 + (1 / 3) * (1 - supNorm4 (u.1.1, u.1.2.1)) := by
      unfold hRoofEuc4; rw [hm1, euc4HomeoProd22.apply_symm_apply]
      exact hRoof_scaleHalf _ hsn_u
    have ht_eq : hRoofEuc4 m₁ + (s : ℝ) * (1 - hRoofEuc4 m₁) = 1 / 3 + (1 / 3) * u.1.2.2 :=
      congrArg (fun p => (p.2 : ℝ)) hEq
    have hden : 0 < 1 - hRoofEuc4 m₁ := by linarith [hRoof_le_two_thirds (euc4HomeoProd22 m₁)]
    have hle_roof : 1 / 3 + (1 / 3) * u.1.2.2 ≤ hRoofEuc4 m₁ := by
      rw [hroof_m1]; linarith [u.2.2]
    have hs0 : (s : ℝ) = 0 := by nlinarith [s.2.1]
    have hu_roof : u.1.2.2 = 1 - supNorm4 (u.1.1, u.1.2.1) := by
      rw [hs0, zero_mul, add_zero, hroof_m1] at ht_eq; linarith
    have hTop : q.1 ∈ B4Top := (eHandle_on_roof_iff ⟨q.1, ModelH2_subset_Q5 q.2⟩).mp hu_roof
    refine ⟨hTop, Subtype.ext hs0, ?_⟩
    exact congrArg Prod.fst (hEq.trans (embedQ5_on_B4Top hTop))
  inter_upper_H3 := fun _ m₁ s q hEq => by
    change (m₁, ⟨hRoofEuc4 m₁ + (s : ℝ) * (1 - hRoofEuc4 m₁), _⟩) =
      embedQ5 ⟨q.1, ModelH3_subset_Q5 q.2⟩ at hEq
    set u := eHandle ⟨q.1, ModelH3_subset_Q5 q.2⟩
    have hm1 : m₁ = euc4HomeoProd22.symm ((1 / 2 : ℝ) • (u.1.1, u.1.2.1)) := congrArg Prod.fst hEq
    have hsn_u : supNorm4 (u.1.1, u.1.2.1) ≤ 1 := by linarith [u.2.1, u.2.2]
    have hroof_m1 : hRoofEuc4 m₁ = 1 / 3 + (1 / 3) * (1 - supNorm4 (u.1.1, u.1.2.1)) := by
      unfold hRoofEuc4; rw [hm1, euc4HomeoProd22.apply_symm_apply]
      exact hRoof_scaleHalf _ hsn_u
    have ht_eq : hRoofEuc4 m₁ + (s : ℝ) * (1 - hRoofEuc4 m₁) = 1 / 3 + (1 / 3) * u.1.2.2 :=
      congrArg (fun p => (p.2 : ℝ)) hEq
    have hden : 0 < 1 - hRoofEuc4 m₁ := by linarith [hRoof_le_two_thirds (euc4HomeoProd22 m₁)]
    have hle_roof : 1 / 3 + (1 / 3) * u.1.2.2 ≤ hRoofEuc4 m₁ := by
      rw [hroof_m1]; linarith [u.2.2]
    have hs0 : (s : ℝ) = 0 := by nlinarith [s.2.1]
    have hu_roof : u.1.2.2 = 1 - supNorm4 (u.1.1, u.1.2.1) := by
      rw [hs0, zero_mul, add_zero, hroof_m1] at ht_eq; linarith
    have hTop : q.1 ∈ B4Top := (eHandle_on_roof_iff ⟨q.1, ModelH3_subset_Q5 q.2⟩).mp hu_roof
    refine ⟨hTop, Subtype.ext hs0, ?_⟩
    exact congrArg Prod.fst (hEq.trans (embedQ5_on_B4Top hTop))
  inter_lower_upper := fun m t m₁ s hEq => by
    have hm_eq : m = m₁ := congrArg Prod.fst hEq
    subst hm_eq
    have ht_eq : t.1 = hRoofEuc4 m + (s : ℝ) * (1 - hRoofEuc4 m) :=
      congrArg (fun p => (p.2 : ℝ)) hEq
    have h1 := hRoof_ge_third (euc4HomeoProd22 m)
    have h2 := hRoof_le_two_thirds (euc4HomeoProd22 m)
    have hden : 0 < 1 - hRoofEuc4 m := by linarith
    have ht3 : t.1 = 1 / 3 := le_antisymm t.2.2 (by nlinarith [s.2.1])
    have hs0 : (s : ℝ) = 0 := by nlinarith [s.2.1]
    have hr3 : hRoof (euc4HomeoProd22 m) = 1 / 3 := by
      change hRoofEuc4 m = 1 / 3; nlinarith [s.2.1]
    have hge : 1 / 2 ≤ supNorm4 (euc4HomeoProd22 m) := by
      by_contra hlt
      have hroof_eq : hRoof (euc4HomeoProd22 m) =
          1 / 3 + (1 / 3) * (1 - 2 * supNorm4 (euc4HomeoProd22 m)) := by
        unfold hRoof; rw [max_eq_right (by linarith [not_le.mp hlt])]
      linarith [not_le.mp hlt]
    refine ⟨ht3, Subtype.ext hs0,
      fun _ hm => ⟨hm, rfl, hge⟩,
      fun _ hm => ⟨hm, rfl, hge⟩,
      fun _ => rfl⟩

/-- **Part 4 Concrete Non-Vacuity Witness (`nonvacuity_topological_cancel_23_handles_euc4`)**:
Constructs an explicit, genuinely nontrivial 1-pair (`Unit`-indexed, NOT `Empty`!) cancelling
2-handle + 3-handle decomposition over `M₀ = Euc 4` (with surgered middle 4-manifold
`MMidEx ≅ ℝ⁴ # (S² × S²)`, nonempty 2-handle `H2 ()`, and nonempty 3-handle `H3 ()`), and
executes `topological_cancelling_2_3_handles_product_5d` to obtain a global homeomorphism
`W' ≃ₜ Euc 4 × unitInterval` fixing the bottom boundary `Euc 4 × {0}`! -/
theorem nonvacuity_topological_cancel_23_handles_euc4 :
    ∃ (M_mid : Type) (_ : TopologicalSpace M_mid)
      (H : Topological23HandleCobordism5D (Euc 4 × unitInterval) (Euc 4) M_mid (Euc 4) Unit Unit),
      (H.lo.H2 ()).Nonempty ∧
      (H.hi.H3 ()).Nonempty ∧
      (∃ e : (Euc 4 × unitInterval) ≃ₜ (Euc 4 × unitInterval),
        ∀ m : Euc 4, e (H.bottomEmb m) = (m, 0)) := by
  let q₂ : ModelH2 := ⟨((0 : Euc 2), (0 : Euc 2), (0 : ℝ)), by
    refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;> simp [supNorm_zero]⟩
  let q₃ : ModelH3 := ⟨((0 : Euc 2), (0 : Euc 2), (1 / 3 : ℝ)), by
    refine ⟨?_, ?_, le_rfl, by norm_num⟩ <;> simp [supNorm_zero]⟩
  refine ⟨MMidEx, inferInstance, HEx,
    ⟨((HEx.lo.h2Chart ()).symm q₂).1, ((HEx.lo.h2Chart ()).symm q₂).2⟩,
    ⟨((HEx.hi.h3Chart ()).symm q₃).1, ((HEx.hi.h3Chart ()).symm q₃).2⟩,
    topological_cancelling_2_3_handles_product_5d HEx⟩

end NonVacuityEuc4

end Poincare4DModern.Outer
