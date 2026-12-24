import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth Compact-Neighborhood Euclidean Embedding & Canonical `C^∞` Normal Tubular Retraction
(Hirsch *Differential Topology* Ch. 2 & Ch. 4; Milnor *Topology from the Differentiable Viewpoint*)

For **ANY** dimension `n : ℕ` (covering both 4-manifolds `M` and 5-manifolds `W`), **ANY** smooth
metrizable `n`-manifold `M`, and **ANY** compact subset `K ⊆ M`, this module unconditionally
constructs a `CompactSubmanifoldTube M K` consisting of:

1. **Part 1 — Gram Matrix & Smooth Intrinsic Orthogonal Projection `orthoProjOfInj`**:
   - For any injective linear map `A : Euc n →L[ℝ] Euc N`, proves `gramMatrix A` is positive
     definite hence invertible (`isUnit_det_gramMatrix`), and defines the explicit rational formula
     `orthoProjOfInj A = A ∘ (Aᵀ A)⁻¹ ∘ Aᵀ`.
   - Proves `orthoProjOfInj A` is the exact orthogonal projection onto `LinearMap.range A`,
     depends ONLY on `LinearMap.range A` (`orthoProjOfInj_eq_of_range_eq`, giving chart
     invariance), and depends **`C^∞`-smoothly** on `A` (`contDiffAt_orthoProjOfInj`) via Cramer's
     rule `det⁻¹ • adjugate`.

2. **Part 2 — Compact-Neighborhood Smooth Embedding `Φ : M → Euc N`**:
   - Covers compact `K ⊆ M` by finitely many smooth chart balls `(e_j, r_j)` with explicit
     `ContDiffBump` cutoffs `χ_j`, assembling a globally `C^∞` map `Φ : M → Euc (m * (n + 1))`
     that is an **injective `C^∞` immersion** on an open neighborhood `U₀ ⊇ K`!

3. **Part 3 — Canonical `C^∞` Normal Tubular Retraction `π : W ⊆ Euc N → M`
   (`exists_compactSubmanifoldTube`)**:
   - Applies the `C^∞` Inverse Function Theorem (`ContDiffAt.toOpenPartialHomeomorph`) to the
     normal-equation map `F_e(u, z) = (Dg(u)ᵀ (g(u) - z), z)` whose Jacobian at `(u₀, g u₀)` is
     block upper-triangular with invertible Gram diagonal block `G₀ = Dg(u₀)ᵀ Dg(u₀)`.
   - Combines local IFT uniqueness with nearest-point compactness on a compact neighborhood `K₁`
     of `K` inside `U₀` to glue a **SINGLE GLOBAL `C^∞` TUBULAR RETRACTION `π : W → M`** on an
     open neighborhood `W ⊇ Φ '' U₁` (`K ⊆ U₁ ⊆ U₀`) satisfying:
     - `π (Φ p) = p` for all `p ∈ U₁`,
     - `z - Φ (π z) ⊥ T_{π z} Φ(M)` for all `z ∈ W`,
     - `ContMDiffOn (𝓘(ℝ, Euc N)) (𝓘(ℝ, Euc n)) ∞ π W`,
     - smooth intrinsic tangent projection `P_tan : M → (Euc N →L[ℝ] Euc N)` (`ContMDiffOn` on `U₀`),
     - exact tangent derivative `tubular_exp_fderiv_tangent`: for any smooth chart `e` at `p ∈ U₁`,
       `fderiv ℝ (fun v => e (π (Φ p + v))) 0` maps `D(Φ ∘ e.symm)(e p) h ↦ h` and annihilates
       `(T_p Φ(M))ᗮ`!

This engine simultaneously powers:
- global `C^∞` normal 2-frames & `CInfFramedDisc` tubular neighborhoods on ANY smooth 4-manifold `M`,
- global relative `C^∞` perturbations & generic surface immersions on ANY smooth 4-manifold `M`, and
- normal framing & isotopy operations on smooth 4D/5D cobordism level sets.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Filter Function
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Part 1 — Gram Matrix & Smooth Intrinsic Orthogonal Projection -/

section GramAndOrthoProj

/-- Standard orthonormal basis vector `e_i` of `Euc k`. -/
def eucBasis (k : ℕ) (i : Fin k) : Euc k :=
  EuclideanSpace.single i (1 : ℝ)

lemma inner_eucBasis_right {k : ℕ} (v : Euc k) (i : Fin k) :
    ⟪v, eucBasis k i⟫ = v i := by
  simp [eucBasis, EuclideanSpace.inner_single_right]

lemma inner_eucBasis_left {k : ℕ} (i : Fin k) (v : Euc k) :
    ⟪eucBasis k i, v⟫ = v i := by
  simp [eucBasis, EuclideanSpace.inner_single_left]

lemma euc_eq_sum_eucBasis {k : ℕ} (v : Euc k) :
    v = ∑ i : Fin k, v i • eucBasis k i := by
  ext j
  simp [eucBasis, Pi.single_apply]

lemma euc_map_eq_sum {k N : ℕ} (A : Euc k →L[ℝ] Euc N) (v : Euc k) :
    A v = ∑ i : Fin k, v i • A (eucBasis k i) := by
  conv_lhs => rw [euc_eq_sum_eucBasis v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

/-- Gram matrix `(G A) i j = ⟪A e_i, A e_j⟫` of a linear map `A : Euc k →L[ℝ] Euc N`. -/
def gramMatrix {k N : ℕ} (A : Euc k →L[ℝ] Euc N) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => ⟪A (eucBasis k i), A (eucBasis k j)⟫

lemma gramMatrix_apply {k N : ℕ} (A : Euc k →L[ℝ] Euc N) (i j : Fin k) :
    gramMatrix A i j = ⟪A (eucBasis k i), A (eucBasis k j)⟫ := rfl

lemma gramMatrix_mulVec {k N : ℕ} (A : Euc k →L[ℝ] Euc N) (v : Euc k) (i : Fin k) :
    (gramMatrix A).mulVec v i = ⟪A (eucBasis k i), A v⟫ := by
  simp only [Matrix.mulVec, dotProduct, gramMatrix_apply]
  rw [euc_map_eq_sum A v, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_right, mul_comm]

lemma dotProduct_gramMatrix_mulVec {k N : ℕ} (A : Euc k →L[ℝ] Euc N) (v : Euc k) :
    dotProduct v ((gramMatrix A).mulVec v) = ‖A v‖ ^ 2 := by
  simp only [dotProduct, gramMatrix_mulVec]
  rw [← real_inner_self_eq_norm_sq]
  have hsplit : ⟪A v, A v⟫ = ⟪∑ i : Fin k, v i • A (eucBasis k i), A v⟫ := by
    rw [← euc_map_eq_sum A v]
  rw [hsplit, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left]

/-- If `A : Euc k →L[ℝ] Euc N` is injective, its Gram matrix `gramMatrix A` is invertible! -/
lemma isUnit_det_gramMatrix {k N : ℕ} {A : Euc k →L[ℝ] Euc N}
    (hA : Function.Injective A) : IsUnit (gramMatrix A).det := by
  have hinj : Function.Injective (Matrix.mulVecLin (gramMatrix A)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let ve : Euc k := WithLp.toLp 2 v
    have hnorm : ‖A ve‖ ^ 2 = 0 := by
      rw [← dotProduct_gramMatrix_mulVec A ve]
      change dotProduct v ((gramMatrix A).mulVec v) = 0
      rw [show (gramMatrix A).mulVec v = 0 from hv, dotProduct_zero]
    have hAv0 : A ve = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    have hve0 : ve = 0 := hA (hAv0.trans (map_zero A).symm)
    ext i
    exact congrArg (fun x : Euc k => x i) hve0
  have hbij : Function.Bijective (Matrix.mulVecLin (gramMatrix A)) :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let eqv := LinearEquiv.ofBijective (Matrix.mulVecLin (gramMatrix A)) hbij
  let B : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => eqv.symm (Pi.single j (1 : ℝ)) i
  have hmul : gramMatrix A * B = 1 := by
    ext i j
    have hcol : (gramMatrix A).mulVec (eqv.symm (Pi.single j (1 : ℝ))) = Pi.single j (1 : ℝ) :=
      eqv.apply_symm_apply (Pi.single j (1 : ℝ))
    have hi := congrFun hcol i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, Matrix.one_apply, Pi.single_apply,
      eq_comm] using hi
  have hdet_mul : (gramMatrix A).det * B.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (fun h0 => by rw [h0, zero_mul] at hdet_mul; exact zero_ne_one hdet_mul)

lemma det_gramMatrix_ne_zero {k N : ℕ} {A : Euc k →L[ℝ] Euc N}
    (hA : Function.Injective A) : (gramMatrix A).det ≠ 0 :=
  (isUnit_det_gramMatrix hA).ne_zero

/-- Explicit Gram-formula orthogonal projection `P(A) = A (Aᵀ A)⁻¹ Aᵀ : Euc N →L[ℝ] Euc N`
onto `LinearMap.range A`. -/
def orthoProjOfInj {k N : ℕ} (A : Euc k →L[ℝ] Euc N) : Euc N →L[ℝ] Euc N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w =>
        ∑ i : Fin k, ∑ j : Fin k,
          ((gramMatrix A)⁻¹ i j * ⟪A (eucBasis k j), w⟫) • A (eucBasis k i)
      map_add' := fun w₁ w₂ => by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by
        simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]; congr 1; ring }

lemma orthoProjOfInj_apply {k N : ℕ} (A : Euc k →L[ℝ] Euc N) (w : Euc N) :
    orthoProjOfInj A w =
      ∑ i : Fin k, ∑ j : Fin k,
        ((gramMatrix A)⁻¹ i j * ⟪A (eucBasis k j), w⟫) • A (eucBasis k i) := rfl

lemma orthoProjOfInj_mem_range {k N : ℕ} (A : Euc k →L[ℝ] Euc N) (w : Euc N) :
    orthoProjOfInj A w ∈ LinearMap.range A.toLinearMap := by
  refine ⟨∑ i : Fin k, ∑ j : Fin k,
      ((gramMatrix A)⁻¹ i j * ⟪A (eucBasis k j), w⟫) • eucBasis k i, ?_⟩
  simp only [ContinuousLinearMap.coe_coe, map_sum, map_smul, orthoProjOfInj_apply]

lemma orthoProjOfInj_apply_mem {k N : ℕ} {A : Euc k →L[ℝ] Euc N}
    (hA : Function.Injective A) (v : Euc k) :
    orthoProjOfInj A (A v) = A v := by
  rw [orthoProjOfInj_apply]
  have hinv : (gramMatrix A)⁻¹ * gramMatrix A = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_det_gramMatrix hA)
  have hinner : ∀ j : Fin k, ⟪A (eucBasis k j), A v⟫ =
      ∑ r : Fin k, gramMatrix A j r * v r := fun j => by
    rw [← gramMatrix_mulVec A v j, Matrix.mulVec, dotProduct]
  conv_lhs =>
    arg 2; ext i
    rw [← Finset.sum_smul]
  have hcoeff : ∀ i : Fin k,
      (∑ j : Fin k, (gramMatrix A)⁻¹ i j * ⟪A (eucBasis k j), A v⟫) = v i := by
    intro i
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ r : Fin k,
        (∑ j : Fin k, (gramMatrix A)⁻¹ i j * (gramMatrix A j r * v r)) =
          ((1 : Matrix (Fin k) (Fin k) ℝ) i r) * v r := by
      intro r
      have hmul_entry : ∑ j : Fin k, (gramMatrix A)⁻¹ i j * gramMatrix A j r =
          (1 : Matrix (Fin k) (Fin k) ℝ) i r := by
        have := congrFun (congrFun hinv i) r
        simpa [Matrix.mul_apply] using this
      calc ∑ j : Fin k, (gramMatrix A)⁻¹ i j * (gramMatrix A j r * v r)
          = ∑ j : Fin k, ((gramMatrix A)⁻¹ i j * gramMatrix A j r) * v r :=
            Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j : Fin k, (gramMatrix A)⁻¹ i j * gramMatrix A j r) * v r := by
            rw [Finset.sum_mul]
        _ = (1 : Matrix (Fin k) (Fin k) ℝ) i r * v r := by rw [hmul_entry]
    simp only [hterm, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp_rw [hcoeff]
  exact (euc_map_eq_sum A v).symm

lemma orthoProjOfInj_sub_orthog {k N : ℕ} {A : Euc k →L[ℝ] Euc N}
    (hA : Function.Injective A) (w : Euc N) (v : Euc k) :
    ⟪w - orthoProjOfInj A w, A v⟫ = 0 := by
  have hinv : gramMatrix A * (gramMatrix A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_det_gramMatrix hA)
  have hbasis : ∀ r : Fin k, ⟪orthoProjOfInj A w, A (eucBasis k r)⟫ =
      ⟪w, A (eucBasis k r)⟫ := by
    intro r
    rw [orthoProjOfInj_apply, sum_inner]
    have hstep : ∀ i : Fin k,
        ⟪∑ j : Fin k, ((gramMatrix A)⁻¹ i j * ⟪A (eucBasis k j), w⟫) • A (eucBasis k i),
          A (eucBasis k r)⟫ =
        ∑ j : Fin k, (gramMatrix A r i * (gramMatrix A)⁻¹ i j) * ⟪A (eucBasis k j), w⟫ := by
      intro i
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left]
      have hsym : ⟪A (eucBasis k i), A (eucBasis k r)⟫ = gramMatrix A r i :=
        real_inner_comm _ _
      rw [hsym]
      ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin k,
        (∑ i : Fin k, gramMatrix A r i * (gramMatrix A)⁻¹ i j * ⟪A (eucBasis k j), w⟫) =
          (1 : Matrix (Fin k) (Fin k) ℝ) r j * ⟪A (eucBasis k j), w⟫ := by
      intro j
      rw [← Finset.sum_mul]
      congr 1
      have := congrFun (congrFun hinv r) j
      simpa [Matrix.mul_apply] using this
    simp only [hterm, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    exact real_inner_comm _ _
  rw [inner_sub_left, euc_map_eq_sum A v, inner_sum, inner_sum]
  have hEq : (∑ r : Fin k, ⟪orthoProjOfInj A w, v r • A (eucBasis k r)⟫) =
      ∑ r : Fin k, ⟪w, v r • A (eucBasis k r)⟫ := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [real_inner_smul_right, real_inner_smul_right, hbasis r]
  rw [hEq, sub_self]

lemma orthoProjOfInj_eq_zero_of_orthog {k N : ℕ} {A : Euc k →L[ℝ] Euc N}
    {w : Euc N} (hw : ∀ v : Euc k, ⟪A v, w⟫ = 0) :
    orthoProjOfInj A w = 0 := by
  rw [orthoProjOfInj_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [hw (eucBasis k j), mul_zero, zero_smul]

lemma orthoProjOfInj_idempotent {k N : ℕ} {A : Euc k →L[ℝ] Euc N}
    (hA : Function.Injective A) (w : Euc N) :
    orthoProjOfInj A (orthoProjOfInj A w) = orthoProjOfInj A w := by
  rcases orthoProjOfInj_mem_range A w with ⟨v, hv⟩
  rw [← hv]
  exact orthoProjOfInj_apply_mem hA v

lemma orthoProjOfInj_symmetric {k N : ℕ} {A : Euc k →L[ℝ] Euc N}
    (hA : Function.Injective A) (w₁ w₂ : Euc N) :
    ⟪orthoProjOfInj A w₁, w₂⟫ = ⟪w₁, orthoProjOfInj A w₂⟫ := by
  rcases orthoProjOfInj_mem_range A w₁ with ⟨v₁, hv₁⟩
  rcases orthoProjOfInj_mem_range A w₂ with ⟨v₂, hv₂⟩
  have h1 : ⟪w₁ - orthoProjOfInj A w₁, orthoProjOfInj A w₂⟫ = 0 := by
    rw [← hv₂]; exact orthoProjOfInj_sub_orthog hA w₁ v₂
  have h2 : ⟪w₂ - orthoProjOfInj A w₂, orthoProjOfInj A w₁⟫ = 0 := by
    rw [← hv₁]; exact orthoProjOfInj_sub_orthog hA w₂ v₁
  rw [inner_sub_left, sub_eq_zero] at h1 h2
  calc ⟪orthoProjOfInj A w₁, w₂⟫
      = ⟪w₂, orthoProjOfInj A w₁⟫ := real_inner_comm _ _
    _ = ⟪orthoProjOfInj A w₂, orthoProjOfInj A w₁⟫ := h2
    _ = ⟪orthoProjOfInj A w₁, orthoProjOfInj A w₂⟫ := real_inner_comm _ _
    _ = ⟪w₁, orthoProjOfInj A w₂⟫ := h1.symm

lemma norm_orthoProjOfInj_le {k N : ℕ} {A : Euc k →L[ℝ] Euc N}
    (hA : Function.Injective A) (w : Euc N) :
    ‖orthoProjOfInj A w‖ ≤ ‖w‖ := by
  have hpyth : ‖w‖ ^ 2 = ‖orthoProjOfInj A w‖ ^ 2 + ‖w - orthoProjOfInj A w‖ ^ 2 := by
    have horth : ⟪orthoProjOfInj A w, w - orthoProjOfInj A w⟫ = 0 := by
      rcases orthoProjOfInj_mem_range A w with ⟨v, hv⟩
      rw [real_inner_comm]
      have h := orthoProjOfInj_sub_orthog hA w v
      have hv' : A v = orthoProjOfInj A w := hv
      rwa [hv'] at h
    have hsplit : w = orthoProjOfInj A w + (w - orthoProjOfInj A w) := by abel
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth]; ring
  nlinarith [norm_nonneg w, norm_nonneg (orthoProjOfInj A w), sq_nonneg ‖w - orthoProjOfInj A w‖]

/-- **Intrinsic Chart-Invariance of `orthoProjOfInj`**:
If two injective linear maps `A₁, A₂ : Euc k →L[ℝ] Euc N` have the same range, their orthogonal
projections are **IDENTICALLY EQUAL**! -/
theorem orthoProjOfInj_eq_of_range_eq {k N : ℕ} {A₁ A₂ : Euc k →L[ℝ] Euc N}
    (hA₁ : Function.Injective A₁) (hA₂ : Function.Injective A₂)
    (hrange : LinearMap.range A₁.toLinearMap = LinearMap.range A₂.toLinearMap) :
    orthoProjOfInj A₁ = orthoProjOfInj A₂ := by
  ext w i
  suffices h : orthoProjOfInj A₁ w = orthoProjOfInj A₂ w by rw [h]
  set d := orthoProjOfInj A₁ w - orthoProjOfInj A₂ w
  have hd_mem : d ∈ LinearMap.range A₁.toLinearMap := by
    refine Submodule.sub_mem _ (orthoProjOfInj_mem_range A₁ w) ?_
    rw [hrange]; exact orthoProjOfInj_mem_range A₂ w
  rcases hd_mem with ⟨v₁, hv₁⟩
  have hv₁_eq : A₁ v₁ = d := hv₁
  have hv₁_mem₂ : A₁ v₁ ∈ LinearMap.range A₂.toLinearMap := by
    rw [← hrange]; exact ⟨v₁, rfl⟩
  rcases hv₁_mem₂ with ⟨v₂, hv₂⟩
  have hv₂_eq : A₂ v₂ = d := hv₂.trans hv₁_eq
  have h1 : ⟪w - orthoProjOfInj A₁ w, d⟫ = 0 := by
    rw [← hv₁_eq]; exact orthoProjOfInj_sub_orthog hA₁ w v₁
  have h2 : ⟪w - orthoProjOfInj A₂ w, d⟫ = 0 := by
    rw [← hv₂_eq]; exact orthoProjOfInj_sub_orthog hA₂ w v₂
  have hdd : ⟪d, d⟫ = 0 := by
    have hsplit : d = (w - orthoProjOfInj A₂ w) - (w - orthoProjOfInj A₁ w) := by dsimp [d]; abel
    calc ⟪d, d⟫ = ⟪(w - orthoProjOfInj A₂ w) - (w - orthoProjOfInj A₁ w), d⟫ := by rw [← hsplit]
      _ = ⟪w - orthoProjOfInj A₂ w, d⟫ - ⟪w - orthoProjOfInj A₁ w, d⟫ := inner_sub_left _ _ _
      _ = 0 := by rw [h2, h1, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdd)

/-- **Pointwise `C^∞` Smoothness of `Matrix.det` at `x₀`**: the determinant of a `k × k` real
matrix is `ContDiffAt ℝ ∞` whenever its entries are! -/
lemma contDiffAt_matrix_det {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin k) (Fin k) ℝ} {x₀ : E}
    (hM : ∀ i j : Fin k, ContDiffAt ℝ ∞ (fun x => M x i j) x₀) :
    ContDiffAt ℝ ∞ (fun x => (M x).det) x₀ := by
  have hEq : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin k, M x (σ i) i := by
    ext x
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hEq]
  refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul ?_
  have hprod : ∀ (s : Finset (Fin k)), ContDiffAt ℝ ∞ (fun x => ∏ i ∈ s, M x (σ i) i) x₀ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (contDiffAt_const (c := (1 : ℝ)) (x := x₀))
    | insert a t ha ih =>
      have : (fun x => ∏ i ∈ insert a t, M x (σ i) i) =
          fun x => M x (σ a) a * ∏ i ∈ t, M x (σ i) i := by
        ext x; exact Finset.prod_insert ha
      rw [this]
      exact (hM (σ a) a).mul ih
  exact hprod Finset.univ

/-- **Pointwise `C^∞` Smoothness of `Matrix.adjugate` at `x₀`**: every entry of `adjugate (M x)`
is `ContDiffAt ℝ ∞` at `x₀` whenever the entries of `M` are! -/
lemma contDiffAt_matrix_adjugate_entry {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin k) (Fin k) ℝ} {x₀ : E}
    (hM : ∀ i j : Fin k, ContDiffAt ℝ ∞ (fun x => M x i j) x₀) (i j : Fin k) :
    ContDiffAt ℝ ∞ (fun x => (M x).adjugate i j) x₀ := by
  have hEq : (fun x => (M x).adjugate i j) =
      fun x => ((M x).updateRow j (Pi.single (M := fun _ => ℝ) i (1 : ℝ))).det := by
    ext x
    exact Matrix.adjugate_apply (M x) i j
  rw [hEq]
  refine contDiffAt_matrix_det fun r c => ?_
  by_cases hr : r = j
  · subst hr
    have : (fun x => ((M x).updateRow r (Pi.single (M := fun _ => ℝ) i (1 : ℝ))) r c) =
        fun _ => Pi.single (M := fun _ => ℝ) i (1 : ℝ) c := by
      ext x; simp [Matrix.updateRow_self]
    rw [this]
    exact contDiffAt_const
  · have : (fun x => ((M x).updateRow j (Pi.single (M := fun _ => ℝ) i (1 : ℝ))) r c) =
        fun x => M x r c := by
      ext x; simp [Matrix.updateRow_ne hr]
    rw [this]
    exact hM r c

/-- **Smoothness of `Matrix.inv` (`M⁻¹`) at any point where `(M x₀).det ≠ 0`**:
Every entry `(M x)⁻¹ i j` is `ContDiffAt ℝ ∞` at `x₀` via Cramer's rule `det⁻¹ • adjugate`. -/
lemma contDiffAt_matrix_inv_entry {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : E → Matrix (Fin k) (Fin k) ℝ} {x₀ : E}
    (hM : ∀ i j : Fin k, ContDiffAt ℝ ∞ (fun x => M x i j) x₀)
    (hdet : (M x₀).det ≠ 0) (i j : Fin k) :
    ContDiffAt ℝ ∞ (fun x => (M x)⁻¹ i j) x₀ := by
  have hdet_at : ContDiffAt ℝ ∞ (fun x => (M x).det) x₀ := contDiffAt_matrix_det hM
  have hadj_at : ContDiffAt ℝ ∞ (fun x => (M x).adjugate i j) x₀ :=
    contDiffAt_matrix_adjugate_entry hM i j
  have hinv_eq : (fun x => (M x)⁻¹ i j) = fun x => ((M x).det)⁻¹ * (M x).adjugate i j := by
    ext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hinv_eq]
  exact (hdet_at.inv hdet).mul hadj_at

private def rankOneCLM (N : ℕ) (p : Euc N × Euc N) : Euc N →L[ℝ] Euc N :=
  (innerSL ℝ p.1).smulRight p.2

private lemma contDiff_rankOneCLM (N : ℕ) : ContDiff ℝ ∞ (rankOneCLM N) := by
  have hbl : IsBoundedBilinearMap ℝ (rankOneCLM N) :=
    { add_left := fun u₁ u₂ v => ContinuousLinearMap.ext fun w => by simp [rankOneCLM, add_smul]
      smul_left := fun c u v => ContinuousLinearMap.ext fun w => by simp [rankOneCLM, smul_smul]
      add_right := fun u v₁ v₂ => ContinuousLinearMap.ext fun w => by simp [rankOneCLM, smul_add]
      smul_right := fun c u v => ContinuousLinearMap.ext fun w => by
        change ⟪u, w⟫ • (c • v) = c • (⟪u, w⟫ • v)
        exact smul_comm _ _ _
      bound := ⟨1, zero_lt_one, fun u v => by
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg u) (norm_nonneg v))
          fun w => ?_
        simp only [rankOneCLM, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, norm_smul,
          Real.norm_eq_abs]
        calc |⟪u, w⟫| * ‖v‖
            ≤ (‖u‖ * ‖w‖) * ‖v‖ := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm u w) (norm_nonneg v)
          _ = ‖u‖ * ‖v‖ * ‖w‖ := by ring⟩ }
  exact hbl.contDiff

/-- **`C^∞` Smoothness of `orthoProjOfInj` along any `C^∞` family of injective linear maps**:
If `A : E → (Euc k →L[ℝ] Euc N)` is `ContDiffAt ℝ ∞` at `x₀` and `A x₀` is injective, then
`x ↦ orthoProjOfInj (A x)` is `ContDiffAt ℝ ∞` at `x₀`! -/
theorem contDiffAt_orthoProjOfInj {k N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E → (Euc k →L[ℝ] Euc N)} {x₀ : E}
    (hA_cd : ContDiffAt ℝ ∞ A x₀)
    (hA_inj : Function.Injective (A x₀)) :
    ContDiffAt ℝ ∞ (fun x => orthoProjOfInj (A x)) x₀ := by
  have hcol : ∀ i : Fin k, ContDiffAt ℝ ∞ (fun x => A x (eucBasis k i)) x₀ := fun i =>
    (ContinuousLinearMap.apply ℝ (Euc N) (eucBasis k i)).contDiff.contDiffAt.comp x₀ hA_cd
  have hG : ∀ i j : Fin k, ContDiffAt ℝ ∞ (fun x => gramMatrix (A x) i j) x₀ := fun i j =>
    (hcol i).inner ℝ (hcol j)
  have hGinv : ∀ i j : Fin k, ContDiffAt ℝ ∞ (fun x => (gramMatrix (A x))⁻¹ i j) x₀ :=
    fun i j => contDiffAt_matrix_inv_entry hG (det_gramMatrix_ne_zero hA_inj) i j
  have hEq : (fun x => orthoProjOfInj (A x)) =
      fun x => ∑ i : Fin k, ∑ j : Fin k,
        ((gramMatrix (A x))⁻¹ i j) • rankOneCLM N (A x (eucBasis k j), A x (eucBasis k i)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro w
    simp only [orthoProjOfInj_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, rankOneCLM,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul]
  rw [hEq]
  refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
  have hpair : ContDiffAt ℝ ∞ (fun x => (A x (eucBasis k j), A x (eucBasis k i))) x₀ :=
    (hcol j).prodMk (hcol i)
  have hterm : ContDiffAt ℝ ∞
      (fun x => rankOneCLM N (A x (eucBasis k j), A x (eucBasis k i))) x₀ :=
    ((contDiff_rankOneCLM N).contDiffAt).comp x₀ hpair
  exact (hGinv i j).smul hterm

end GramAndOrthoProj

/-! ## Part 2 — Smooth Compact-Neighborhood Embedding into Euclidean Space -/

section CompactSmoothEmbedding

/-- Coordinates of `(y, s) ∈ (Fin m → Euc n × ℝ)` packed into `Euc (m * (n + 1))`. -/
def packChartBlocks (m n : ℕ) : (Fin m → Euc n × ℝ) →L[ℝ] Euc (m * (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => WithLp.toLp 2 (fun idx : Fin (m * (n + 1)) =>
        let j : Fin m := ⟨idx.1 / (n + 1), Nat.div_lt_of_lt_mul (by have := idx.2; nlinarith)⟩
        let r : ℕ := idx.1 % (n + 1)
        if hr : r < n then (f j).1 ⟨r, hr⟩ else (f j).2)
      map_add' := fun f g => by
        ext idx
        change (if hr : idx.1 % (n + 1) < n then
            ((f + g) ⟨idx.1 / (n + 1), _⟩).1 ⟨idx.1 % (n + 1), hr⟩
            else ((f + g) ⟨idx.1 / (n + 1), _⟩).2) =
          (if hr : idx.1 % (n + 1) < n then
            (f ⟨idx.1 / (n + 1), _⟩).1 ⟨idx.1 % (n + 1), hr⟩
            else (f ⟨idx.1 / (n + 1), _⟩).2) +
          (if hr : idx.1 % (n + 1) < n then
            (g ⟨idx.1 / (n + 1), _⟩).1 ⟨idx.1 % (n + 1), hr⟩
            else (g ⟨idx.1 / (n + 1), _⟩).2)
        by_cases hr : idx.1 % (n + 1) < n <;> simp [hr]
      map_smul' := fun c f => by
        ext idx
        change (if hr : idx.1 % (n + 1) < n then
            ((c • f) ⟨idx.1 / (n + 1), _⟩).1 ⟨idx.1 % (n + 1), hr⟩
            else ((c • f) ⟨idx.1 / (n + 1), _⟩).2) =
          c * (if hr : idx.1 % (n + 1) < n then
            (f ⟨idx.1 / (n + 1), _⟩).1 ⟨idx.1 % (n + 1), hr⟩
            else (f ⟨idx.1 / (n + 1), _⟩).2)
        by_cases hr : idx.1 % (n + 1) < n <;> simp [hr] }

/-- Pack a SINGLE `j`-th block `(v, s) ∈ Euc n × ℝ` into `Euc (m * (n + 1))` (zeros elsewhere). -/
def packSingleBlock (m n : ℕ) (j : Fin m) : (Euc n × ℝ) →L[ℝ] Euc (m * (n + 1)) :=
  (packChartBlocks m n).comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun p k => if k = j then p else 0
        map_add' := fun p₁ p₂ => by ext k <;> by_cases h : k = j <;> simp [h]
        map_smul' := fun c p => by ext k <;> by_cases h : k = j <;> simp [h] })

lemma packChartBlocks_eq_sum (m n : ℕ) (f : Fin m → Euc n × ℝ) :
    packChartBlocks m n f = ∑ j : Fin m, packSingleBlock m n j (f j) := by
  have hdecomp : f = ∑ j : Fin m, (fun k : Fin m => if k = j then f j else 0) := by
    funext k
    rw [Finset.sum_apply]
    simp
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  rfl

private lemma contMDiff_finset_sum {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {α : Type*} (s : Finset α) (f : α → M → Euc N)
    (hf : ∀ a ∈ s, ContMDiff (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ (f a)) :
    ContMDiff (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ (fun p => ∑ a ∈ s, f a p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contMDiff_const (I := 𝓘(ℝ, Euc n)) (I' := 𝓘(ℝ, Euc N)) (c := (0 : Euc N)))
  | insert a t ha ih =>
    have hEq : (fun p => ∑ b ∈ insert a t, f b p) = fun p => f a p + ∑ b ∈ t, f b p := by
      funext p; exact Finset.sum_insert ha
    rw [hEq]
    have h1 := hf a (Finset.mem_insert_self a t)
    have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
    exact contDiff_add.contMDiff.comp (h1.prodMk_space h2)

/-- Extract the `j`-th `Euc n` coordinate block from `Euc (m * (n + 1))`. -/
def unpackChartVec (m n : ℕ) (j : Fin m) : Euc (m * (n + 1)) →L[ℝ] Euc n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 (fun r : Fin n =>
        z ⟨j.1 * (n + 1) + r.1, by
          have hj : j.1 + 1 ≤ m := j.2
          have hr : r.1 < n + 1 := Nat.lt_succ_of_lt r.2
          calc j.1 * (n + 1) + r.1 < j.1 * (n + 1) + (n + 1) := Nat.add_lt_add_left hr _
            _ = (j.1 + 1) * (n + 1) := by ring
            _ ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hj⟩)
      map_add' := fun z₁ z₂ => by ext r; rfl
      map_smul' := fun c z => by ext r; rfl }

/-- Extract the `j`-th scalar bump coordinate from `Euc (m * (n + 1))`. -/
def unpackChartScalar (m n : ℕ) (j : Fin m) : Euc (m * (n + 1)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z =>
        z ⟨j.1 * (n + 1) + n, by
          have hj : j.1 + 1 ≤ m := j.2
          calc j.1 * (n + 1) + n < j.1 * (n + 1) + (n + 1) := Nat.add_lt_add_left (Nat.lt_succ_self n) _
            _ = (j.1 + 1) * (n + 1) := by ring
            _ ≤ m * (n + 1) := Nat.mul_le_mul_right (n + 1) hj⟩
      map_add' := fun z₁ z₂ => rfl
      map_smul' := fun c z => rfl }

lemma unpackChartVec_packChartBlocks (m n : ℕ) (j : Fin m) (f : Fin m → Euc n × ℝ) :
    unpackChartVec m n j (packChartBlocks m n f) = (f j).1 := by
  ext r
  have hdiv : (j.1 * (n + 1) + r.1) / (n + 1) = j.1 := by
    rw [mul_comm j.1 (n + 1), Nat.mul_add_div (Nat.succ_pos n),
      Nat.div_eq_of_lt (Nat.lt_succ_of_lt r.2), add_zero]
  have hmod : (j.1 * (n + 1) + r.1) % (n + 1) = r.1 := by
    rw [mul_comm j.1 (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt r.2)]
  change (if hr : (j.1 * (n + 1) + r.1) % (n + 1) < n then
    (f ⟨(j.1 * (n + 1) + r.1) / (n + 1), _⟩).1 ⟨(j.1 * (n + 1) + r.1) % (n + 1), hr⟩
    else (f ⟨(j.1 * (n + 1) + r.1) / (n + 1), _⟩).2) = (f j).1 r
  have hrlt : (j.1 * (n + 1) + r.1) % (n + 1) < n := by rw [hmod]; exact r.2
  rw [dite_eq_left hrlt]
  have hj_lt : (j.1 * (n + 1) + r.1) / (n + 1) < m := by rw [hdiv]; exact j.2
  have hj_eq : (⟨(j.1 * (n + 1) + r.1) / (n + 1), hj_lt⟩ : Fin m) = j := Fin.ext hdiv
  have hr_eq : (⟨(j.1 * (n + 1) + r.1) % (n + 1), hrlt⟩ : Fin n) = r := Fin.ext hmod
  simp only [hj_eq, hr_eq]

lemma unpackChartScalar_packChartBlocks (m n : ℕ) (j : Fin m) (f : Fin m → Euc n × ℝ) :
    unpackChartScalar m n j (packChartBlocks m n f) = (f j).2 := by
  have hdiv : (j.1 * (n + 1) + n) / (n + 1) = j.1 := by
    rw [mul_comm j.1 (n + 1), Nat.mul_add_div (Nat.succ_pos n),
      Nat.div_eq_of_lt (Nat.lt_succ_self n), add_zero]
  have hmod : (j.1 * (n + 1) + n) % (n + 1) = n := by
    rw [mul_comm j.1 (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
  change (if hr : (j.1 * (n + 1) + n) % (n + 1) < n then
    (f ⟨(j.1 * (n + 1) + n) / (n + 1), _⟩).1 ⟨(j.1 * (n + 1) + n) % (n + 1), hr⟩
    else (f ⟨(j.1 * (n + 1) + n) / (n + 1), _⟩).2) = (f j).2
  have hnot : ¬ (j.1 * (n + 1) + n) % (n + 1) < n := by rw [hmod]; exact lt_irrefl n
  rw [dite_eq_right hnot]
  have hj_lt : (j.1 * (n + 1) + n) / (n + 1) < m := by rw [hdiv]; exact j.2
  have hj_eq : (⟨(j.1 * (n + 1) + n) / (n + 1), hj_lt⟩ : Fin m) = j := Fin.ext hdiv
  simp only [hj_eq]

/-- Local chart bump datum around a point `x : M` in a smooth `n`-manifold `M`. -/
private lemma exists_chart_bump_block {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M] (x : M) :
    ∃ (e : OpenPartialHomeomorph M (Euc n)) (V : Set M) (χ : M → ℝ) (y : M → Euc n),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M ∧
      IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ χ ∧
      ContMDiff (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ y ∧
      (∀ p ∈ V, χ p = 1 ∧ y p = e p) ∧
      (∀ p : M, χ p ≠ 0 → p ∈ e.source ∧ y p = χ p • e p) := by
  classical
  let e : OpenPartialHomeomorph M (Euc n) := chartAt (Euc n) x
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas x
  have hx_tgt : e x ∈ e.target := e.map_source (mem_chart_source (Euc n) x)
  rcases Metric.isOpen_iff.mp e.open_target (e x) hx_tgt with ⟨R, hR_pos, hball⟩
  let r : ℝ := R / 3
  have hr_pos : 0 < r := by positivity
  have h2r_lt : 2 * r < R := by dsimp [r]; linarith
  let b : ContDiffBump (e x) :=
    { rIn := r
      rOut := 2 * r
      rIn_pos := hr_pos
      rIn_lt_rOut := by linarith }
  let V : Set M := e.source ∩ e ⁻¹' Metric.ball (e x) r
  have hV_open : IsOpen V := e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hxV : x ∈ V := ⟨mem_chart_source (Euc n) x, Metric.mem_ball_self hr_pos⟩
  have hV_src : V ⊆ e.source := inter_subset_left
  let χ : M → ℝ := fun p => if p ∈ e.source then b (e p) else 0
  let y : M → Euc n := fun p => if p ∈ e.source then b (e p) • e p else 0
  have hK_cpt : IsCompact (e.symm '' Metric.closedBall (e x) (2 * r)) := by
    refine (isCompact_closedBall (e x) (2 * r)).image_of_continuousOn ?_
    exact e.continuousOn_symm.mono (fun z hz => hball (Metric.closedBall_subset_ball h2r_lt hz))
  have hK_sub_src : e.symm '' Metric.closedBall (e x) (2 * r) ⊆ e.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_target (hball (Metric.closedBall_subset_ball h2r_lt hz))
  have hvanish_compl : ∀ p ∉ e.symm '' Metric.closedBall (e x) (2 * r), χ p = 0 ∧ y p = 0 := by
    intro p hp
    by_cases hps : p ∈ e.source
    · have hdist : 2 * r < dist (e p) (e x) := by
        by_contra hle
        push Not at hle
        exact hp ⟨e p, Metric.mem_closedBall.mpr hle, e.left_inv hps⟩
      have hb0 : b (e p) = 0 := b.zero_of_le_dist (le_of_lt hdist)
      simp [χ, y, hps, hb0]
    · simp [χ, y, hps]
  have hχ_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ χ := by
    intro p
    by_cases hps : p ∈ e.source
    · have hev : χ =ᶠ[𝓝 p] fun q => b (e q) := by
        filter_upwards [e.open_source.mem_nhds hps] with q hqs
        simp [χ, hqs]
      have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (fun q => b (e q)) p :=
        b.contDiff.contMDiff.contMDiffAt.comp p
          ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hps))
      exact h1.congr_of_eventuallyEq hev
    · have hpK : p ∉ e.symm '' Metric.closedBall (e x) (2 * r) := fun h => hps (hK_sub_src h)
      have hev : χ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hpK] with q hq
        exact (hvanish_compl q hq).1
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  have hy_sm : ContMDiff (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ y := by
    intro p
    by_cases hps : p ∈ e.source
    · have hev : y =ᶠ[𝓝 p] fun q => b (e q) • e q := by
        filter_upwards [e.open_source.mem_nhds hps] with q hqs
        simp [y, hqs]
      have he_at : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e p :=
        (contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hps)
      have hsm : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ (fun u : Euc n => b u • u) (e p) :=
        (b.contDiff.smul contDiff_id).contMDiff.contMDiffAt
      have hsmul : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ (fun q => b (e q) • e q) p :=
        hsm.comp p he_at
      exact hsmul.congr_of_eventuallyEq hev
    · have hpK : p ∉ e.symm '' Metric.closedBall (e x) (2 * r) := fun h => hps (hK_sub_src h)
      have hev : y =ᶠ[𝓝 p] fun _ => (0 : Euc n) := by
        filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hpK] with q hq
        exact (hvanish_compl q hq).2
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨e, V, χ, y, he_max, hV_open, hxV, hV_src, hχ_sm, hy_sm, ?_, ?_⟩
  · intro p hpV
    have h1 : b (e p) = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hpV.2)
    simp [χ, y, hpV.1, h1]
  · intro p hχne
    have hps : p ∈ e.source := by
      by_contra hnot
      exact hχne (by simp [χ, hnot])
    exact ⟨hps, by simp [χ, y, hps]⟩

/-- **Unconditional Smooth Compact-Neighborhood Embedding into Euclidean Space**:
For ANY compact set `K` in ANY smooth metrizable `n`-manifold `M`, there exist `N : ℕ`, an open
neighborhood `U₀ ⊇ K`, and a globally `C^∞` map `Φ : M → Euc N` that is:
1. globally injective on `U₀` (in fact `∀ p ∈ U₀, ∀ q : M, Φ p = Φ q → p = q`!), and
2. a `C^∞` immersion at every `p ∈ U₀` (with an explicit continuous linear left inverse in every
   smooth chart)! -/
theorem exists_compact_smooth_embedding_euc {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {K : Set M} (hK : IsCompact K) :
    ∃ (N : ℕ) (U₀ : Set M) (Φ : M → Euc N),
      IsOpen U₀ ∧ K ⊆ U₀ ∧
      ContMDiff (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ Φ ∧
      (∀ p ∈ U₀, ∀ q : M, Φ p = Φ q → p = q) ∧
      (∀ p ∈ U₀, ∀ (e : OpenPartialHomeomorph M (Euc n)),
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M → p ∈ e.source →
        Function.Injective (fderiv ℝ (Φ ∘ e.symm) (e p))) := by
  classical
  choose e_pt V_pt χ_pt y_pt he_pt_max hV_open hxV hV_src hχ_sm hy_sm hV_one hχ_nz using
    fun x : M => exists_chart_bump_block (n := n) x
  have hcov : K ⊆ ⋃ x ∈ K, V_pt x := fun x hx =>
    Set.mem_iUnion₂.mpr ⟨x, hx, hxV x⟩
  obtain ⟨t, -, ht_fin, hs_cov⟩ := hK.elim_finite_subcover_image (fun x _ => hV_open x) hcov
  let s : Finset M := ht_fin.toFinset
  let m : ℕ := s.card
  let eqv : Fin m ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let xs : Fin m → M := fun j => (eqv j).1
  let N : ℕ := m * (n + 1)
  let U₀ : Set M := ⋃ j : Fin m, V_pt (xs j)
  let Φ : M → Euc N := fun p => packChartBlocks m n (fun j => (y_pt (xs j) p, χ_pt (xs j) p))
  have hU₀_open : IsOpen U₀ := isOpen_iUnion fun j => hV_open (xs j)
  have hKU₀ : K ⊆ U₀ := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hs_cov hx) with ⟨a, ha_t, hxa⟩
    have ha_s : a ∈ s := ht_fin.mem_toFinset.mpr ha_t
    refine Set.mem_iUnion.mpr ⟨eqv.symm ⟨a, ha_s⟩, ?_⟩
    simpa [xs] using hxa
  have hΦ_sm : ContMDiff (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ Φ := by
    have hΦ_eq : Φ = fun p => ∑ j : Fin m, packSingleBlock m n j (y_pt (xs j) p, χ_pt (xs j) p) := by
      funext p; exact packChartBlocks_eq_sum m n _
    rw [hΦ_eq]
    refine contMDiff_finset_sum Finset.univ _ fun j _ => ?_
    exact (packSingleBlock m n j).contDiff.contMDiff.comp
      ((hy_sm (xs j)).prodMk_space (hχ_sm (xs j)))
  have hΦ_inj : ∀ p ∈ U₀, ∀ q : M, Φ p = Φ q → p = q := by
    intro p hpU q hEq
    rcases Set.mem_iUnion.mp hpU with ⟨j, hpV⟩
    have hsc : χ_pt (xs j) p = χ_pt (xs j) q := by
      have h := congrArg (unpackChartScalar m n j) hEq
      simpa [Φ, unpackChartScalar_packChartBlocks] using h
    have hvec : y_pt (xs j) p = y_pt (xs j) q := by
      have h := congrArg (unpackChartVec m n j) hEq
      simpa [Φ, unpackChartVec_packChartBlocks] using h
    have hp1 := hV_one (xs j) p hpV
    have hχq1 : χ_pt (xs j) q = 1 := by linarith [hp1.1]
    have hq_nz := hχ_nz (xs j) q (by linarith)
    have he_eq : e_pt (xs j) p = e_pt (xs j) q := by
      calc e_pt (xs j) p = y_pt (xs j) p := hp1.2.symm
        _ = y_pt (xs j) q := hvec
        _ = χ_pt (xs j) q • e_pt (xs j) q := hq_nz.2
        _ = e_pt (xs j) q := by rw [hχq1, one_smul]
    exact (e_pt (xs j)).injOn (hV_src (xs j) hpV) hq_nz.1 he_eq
  have hΦ_imm : ∀ p ∈ U₀, ∀ (e : OpenPartialHomeomorph M (Euc n)),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M → p ∈ e.source →
      Function.Injective (fderiv ℝ (Φ ∘ e.symm) (e p)) := by
    intro p hpU e he_max hp_src
    rcases Set.mem_iUnion.mp hpU with ⟨j, hpV⟩
    let ej := e_pt (xs j)
    have hcomp_ev : (unpackChartVec m n j ∘ (Φ ∘ e.symm)) =ᶠ[𝓝 (e p)] (ej ∘ e.symm) := by
      have hO_open : IsOpen (e.target ∩ e.symm ⁻¹' V_pt (xs j)) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (hV_open (xs j))
      have hep_mem : e p ∈ e.target ∩ e.symm ⁻¹' V_pt (xs j) :=
        ⟨e.map_source hp_src, by simpa [e.left_inv hp_src] using hpV⟩
      filter_upwards [hO_open.mem_nhds hep_mem] with u hu
      change unpackChartVec m n j (Φ (e.symm u)) = ej (e.symm u)
      rw [unpackChartVec_packChartBlocks]
      exact (hV_one (xs j) (e.symm u) hu.2).2
    -- Smoothness of `Φ ∘ e.symm` and `ej ∘ e.symm` at `e p`, and `e ∘ ej.symm` at `ej p`.
    have hΦe_diff : DifferentiableAt ℝ (Φ ∘ e.symm) (e p) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ (Φ ∘ e.symm) (e p) :=
        (hΦ_sm (e.symm (e p))).comp (e p)
          ((contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hp_src)))
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    have heje_diff : DifferentiableAt ℝ (ej ∘ e.symm) (e p) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ (ej ∘ e.symm) (e p) :=
        ((contMDiffOn_of_mem_maximalAtlas (he_pt_max (xs j))).contMDiffAt
          (ej.open_source.mem_nhds (by rw [e.left_inv hp_src]; exact hV_src (xs j) hpV))).comp
          (e p)
          ((contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hp_src)))
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    have heej_diff : DifferentiableAt ℝ (e ∘ ej.symm) (ej p) := by
      have hp_jsrc : p ∈ ej.source := hV_src (xs j) hpV
      have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ (e ∘ ej.symm) (ej p) :=
        ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
          (e.open_source.mem_nhds (by rw [ej.left_inv hp_jsrc]; exact hp_src))).comp
          (ej p)
          ((contMDiffOn_symm_of_mem_maximalAtlas (he_pt_max (xs j))).contMDiffAt
            (ej.open_target.mem_nhds (ej.map_source hp_jsrc)))
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    -- `(e ∘ ej.symm) ∘ (ej ∘ e.symm) = id` near `e p`!
    have hinv_ev : ((e ∘ ej.symm) ∘ (ej ∘ e.symm)) =ᶠ[𝓝 (e p)] id := by
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' ej.source) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target ej.open_source
      have hmem : e p ∈ e.target ∩ e.symm ⁻¹' ej.source :=
        ⟨e.map_source hp_src, by simpa [e.left_inv hp_src] using hV_src (xs j) hpV⟩
      filter_upwards [hO.mem_nhds hmem] with u hu
      change e (ej.symm (ej (e.symm u))) = u
      rw [ej.left_inv hu.2, e.right_inv hu.1]
    have hcomp_chain :
        (fderiv ℝ (e ∘ ej.symm) (ej p)).comp (fderiv ℝ (ej ∘ e.symm) (e p)) =
          ContinuousLinearMap.id ℝ (Euc n) := by
      have heej_at : HasFDerivAt (e ∘ ej.symm) (fderiv ℝ (e ∘ ej.symm) ((ej ∘ e.symm) (e p)))
          ((ej ∘ e.symm) (e p)) := by
        simpa [Function.comp_apply, e.left_inv hp_src] using heej_diff.hasFDerivAt
      have h1 : HasFDerivAt ((e ∘ ej.symm) ∘ (ej ∘ e.symm))
          ((fderiv ℝ (e ∘ ej.symm) ((ej ∘ e.symm) (e p))).comp (fderiv ℝ (ej ∘ e.symm) (e p)))
          (e p) :=
        heej_at.comp (e p) heje_diff.hasFDerivAt
      have h2 : HasFDerivAt ((e ∘ ej.symm) ∘ (ej ∘ e.symm))
          (ContinuousLinearMap.id ℝ (Euc n)) (e p) :=
        (hasFDerivAt_id (e p)).congr_of_eventuallyEq hinv_ev
      have hEq := h1.unique h2
      simpa [e.left_inv hp_src] using hEq
    have hleft : (unpackChartVec m n j).comp (fderiv ℝ (Φ ∘ e.symm) (e p)) =
        fderiv ℝ (ej ∘ e.symm) (e p) := by
      have h1 : HasFDerivAt (unpackChartVec m n j ∘ (Φ ∘ e.symm))
          ((unpackChartVec m n j).comp (fderiv ℝ (Φ ∘ e.symm) (e p))) (e p) :=
        (unpackChartVec m n j).hasFDerivAt.comp (e p) hΦe_diff.hasFDerivAt
      have h2 : HasFDerivAt (unpackChartVec m n j ∘ (Φ ∘ e.symm))
          (fderiv ℝ (ej ∘ e.symm) (e p)) (e p) :=
        heje_diff.hasFDerivAt.congr_of_eventuallyEq hcomp_ev
      exact h1.unique h2
    -- Now injectivity is immediate: `L ∘ unpack ∘ D(Φ ∘ e.symm) = id`!
    intro v₁ v₂ hv
    have h1 : (fderiv ℝ (e ∘ ej.symm) (ej p)) (unpackChartVec m n j (fderiv ℝ (Φ ∘ e.symm) (e p) v₁)) =
        (fderiv ℝ (e ∘ ej.symm) (ej p)) (unpackChartVec m n j (fderiv ℝ (Φ ∘ e.symm) (e p) v₂)) :=
      congrArg (fun w => (fderiv ℝ (e ∘ ej.symm) (ej p)) (unpackChartVec m n j w)) hv
    have hL : ∀ v : Euc n,
        (fderiv ℝ (e ∘ ej.symm) (ej p)) (unpackChartVec m n j (fderiv ℝ (Φ ∘ e.symm) (e p) v)) = v := by
      intro v
      have ha : unpackChartVec m n j (fderiv ℝ (Φ ∘ e.symm) (e p) v) = fderiv ℝ (ej ∘ e.symm) (e p) v :=
        congrArg (fun T : Euc n →L[ℝ] Euc n => T v) hleft
      rw [ha]
      exact congrArg (fun T : Euc n →L[ℝ] Euc n => T v) hcomp_chain
    rwa [hL v₁, hL v₂] at h1
  exact ⟨N, U₀, Φ, hU₀_open, hKU₀, hΦ_sm, hΦ_inj, hΦ_imm⟩

end CompactSmoothEmbedding

/-! ## Part 3 — Canonical `C^∞` Normal Tubular Retraction `π : W ⊆ Euc N → M` -/

section NormalTubularRetraction

/-- Tangent subspace `T_Φ(p) ⊆ Euc N` computed in any smooth chart `e` containing `p`. -/
def chartTangentSubspace {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    (Φ : M → Euc N) (e : OpenPartialHomeomorph M (Euc n)) (p : M) : Submodule ℝ (Euc N) :=
  LinearMap.range (fderiv ℝ (Φ ∘ e.symm) (e p)).toLinearMap

/-- `chartTangentSubspace Φ e p` is independent of the choice of maximal-atlas chart `e` at `p`! -/
lemma chartTangentSubspace_eq {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {Φ : M → Euc N} (hΦ : ContMDiff (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ Φ)
    {e₁ e₂ : OpenPartialHomeomorph M (Euc n)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    {p : M} (hp₁ : p ∈ e₁.source) (hp₂ : p ∈ e₂.source) :
    chartTangentSubspace Φ e₁ p = chartTangentSubspace Φ e₂ p := by
  have hsub : ∀ {a b : OpenPartialHomeomorph M (Euc n)},
      a ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M →
      b ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M →
      p ∈ a.source → p ∈ b.source →
      chartTangentSubspace Φ a p ≤ chartTangentSubspace Φ b p := by
    intro a b ha hb hpa hpb
    have hev : (Φ ∘ a.symm) =ᶠ[𝓝 (a p)] ((Φ ∘ b.symm) ∘ (b ∘ a.symm)) := by
      have hO : IsOpen (a.target ∩ a.symm ⁻¹' b.source) :=
        a.continuousOn_symm.isOpen_inter_preimage a.open_target b.open_source
      have hmem : a p ∈ a.target ∩ a.symm ⁻¹' b.source :=
        ⟨a.map_source hpa, by simpa [a.left_inv hpa] using hpb⟩
      filter_upwards [hO.mem_nhds hmem] with u hu
      change Φ (a.symm u) = Φ (b.symm (b (a.symm u)))
      rw [b.left_inv hu.2]
    have hΦb_diff : DifferentiableAt ℝ (Φ ∘ b.symm) (b p) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ (Φ ∘ b.symm) (b p) :=
        (hΦ (b.symm (b p))).comp (b p)
          ((contMDiffOn_symm_of_mem_maximalAtlas hb).contMDiffAt
            (b.open_target.mem_nhds (b.map_source hpb)))
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    have hba_diff : DifferentiableAt ℝ (b ∘ a.symm) (a p) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ (b ∘ a.symm) (a p) :=
        ((contMDiffOn_of_mem_maximalAtlas hb).contMDiffAt
          (b.open_source.mem_nhds (by rw [a.left_inv hpa]; exact hpb))).comp (a p)
          ((contMDiffOn_symm_of_mem_maximalAtlas ha).contMDiffAt
            (a.open_target.mem_nhds (a.map_source hpa)))
      exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
    have hchain : fderiv ℝ (Φ ∘ a.symm) (a p) =
        (fderiv ℝ (Φ ∘ b.symm) (b p)).comp (fderiv ℝ (b ∘ a.symm) (a p)) := by
      have hΦb_at : HasFDerivAt (Φ ∘ b.symm) (fderiv ℝ (Φ ∘ b.symm) (b p)) ((b ∘ a.symm) (a p)) := by
        simpa [Function.comp_apply, a.left_inv hpa] using hΦb_diff.hasFDerivAt
      have h1 : HasFDerivAt ((Φ ∘ b.symm) ∘ (b ∘ a.symm))
          ((fderiv ℝ (Φ ∘ b.symm) (b p)).comp (fderiv ℝ (b ∘ a.symm) (a p))) (a p) :=
        hΦb_at.comp (a p) hba_diff.hasFDerivAt
      exact (h1.congr_of_eventuallyEq hev).fderiv
    rintro w ⟨v, rfl⟩
    refine ⟨fderiv ℝ (b ∘ a.symm) (a p) v, ?_⟩
    change fderiv ℝ (Φ ∘ b.symm) (b p) (fderiv ℝ (b ∘ a.symm) (a p) v) =
      fderiv ℝ (Φ ∘ a.symm) (a p) v
    rw [hchain]; rfl
  exact le_antisymm (hsub he₁ he₂ hp₁ hp₂) (hsub he₂ he₁ hp₂ hp₁)

/-- Local `C^∞` normal-projection lemma in Euclidean space (`g : Euc n → Euc N` smooth on an open
set `O ∋ u₀` with injective `fderiv ℝ g u₀`): solves `(Dg(u))ᵀ (g(u) - z) = 0` uniquely near
`(u₀, g u₀)`! -/
private lemma exists_local_normal_proj_euc {n N : ℕ}
    {g : Euc n → Euc N} {O : Set (Euc n)} {u₀ : Euc n}
    (hO_open : IsOpen O) (hu₀ : u₀ ∈ O)
    (hg_cdOn : ContDiffOn ℝ ∞ g O)
    (hg_inj : Function.Injective (fderiv ℝ g u₀)) :
    ∃ (ρ δ : ℝ) (u_proj : Euc N → Euc n),
      0 < ρ ∧ 0 < δ ∧
      ContDiffOn ℝ ∞ u_proj (Metric.ball (g u₀) δ) ∧
      (∀ u ∈ Metric.ball u₀ ρ, g u ∈ Metric.ball (g u₀) δ → u_proj (g u) = u) ∧
      (∀ z ∈ Metric.ball (g u₀) δ,
        u_proj z ∈ Metric.ball u₀ ρ ∧
        ∀ v : Euc n, ⟪z - g (u_proj z), fderiv ℝ g (u_proj z) v⟫ = 0) ∧
      (∀ u ∈ Metric.ball u₀ ρ, ∀ z ∈ Metric.ball (g u₀) δ,
        (∀ v : Euc n, ⟪z - g u, fderiv ℝ g u v⟫ = 0) → u = u_proj z) := by
  -- Define `F : Euc n × Euc N → Euc n × Euc N`, `F(u, z) = (Dg(u)ᵀ (g(u) - z), z)`.
  let Gfun : Euc n × Euc N → Euc n := fun p =>
    WithLp.toLp 2 (fun i : Fin n => ⟪fderiv ℝ g p.1 (eucBasis n i), g p.1 - p.2⟫)
  let F : Euc n × Euc N → Euc n × Euc N := fun p => (Gfun p, p.2)
  let Ω : Set (Euc n × Euc N) := O ×ˢ Set.univ
  have hΩ_open : IsOpen Ω := hO_open.prod isOpen_univ
  let p₀ : Euc n × Euc N := (u₀, g u₀)
  have hp₀_Ω : p₀ ∈ Ω := ⟨hu₀, mem_univ _⟩
  have hg_cd : ContDiffAt ℝ ∞ g u₀ := hg_cdOn.contDiffAt (hO_open.mem_nhds hu₀)
  -- Smoothness of `F` on all of `Ω = O × univ`!
  have hF_cdOn : ContDiffOn ℝ ∞ F Ω := by
    have hfd_on : ContDiffOn ℝ ∞ (fun u => fderiv ℝ g u) O :=
      hg_cdOn.fderiv_of_isOpen hO_open (m := ∞) (by simp)
    have hG_on : ContDiffOn ℝ ∞ Gfun Ω := by
      have hcoord : ∀ i : Fin n, ContDiffOn ℝ ∞
          (fun p : Euc n × Euc N => ⟪fderiv ℝ g p.1 (eucBasis n i), g p.1 - p.2⟫) Ω := by
        intro i
        have h1 : ContDiffOn ℝ ∞ (fun p : Euc n × Euc N => fderiv ℝ g p.1 (eucBasis n i)) Ω :=
          ((ContinuousLinearMap.apply ℝ (Euc N) (eucBasis n i)).contDiff.comp_contDiffOn hfd_on).comp
            contDiffOn_fst (fun _ hp => hp.1)
        have h2 : ContDiffOn ℝ ∞ (fun p : Euc n × Euc N => g p.1 - p.2) Ω :=
          (hg_cdOn.comp contDiffOn_fst (fun _ hp => (by exact hp.1))).sub contDiffOn_snd
        exact h1.inner ℝ h2
      have hpi : ContDiffOn ℝ ∞ (fun p : Euc n × Euc N => fun i : Fin n =>
          ⟪fderiv ℝ g p.1 (eucBasis n i), g p.1 - p.2⟫) Ω :=
        contDiffOn_pi.mpr hcoord
      exact (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        hpi
    exact hG_on.prodMk contDiffOn_snd
  have hF_cd : ContDiffAt ℝ ∞ F p₀ := hF_cdOn.contDiffAt (hΩ_open.mem_nhds hp₀_Ω)
  -- Compute exact Fréchet derivative of `F` at `p₀ = (u₀, g u₀)`!
  let A₀ : Euc n →L[ℝ] Euc N := fderiv ℝ g u₀
  let G₀ : Matrix (Fin n) (Fin n) ℝ := gramMatrix A₀
  have hG₀_unit : IsUnit G₀.det := isUnit_det_gramMatrix hg_inj
  let G₀_clm : Euc n →L[ℝ] Euc n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun h => WithLp.toLp 2 (G₀.mulVec h)
        map_add' := fun h₁ h₂ => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c h => by ext i; simp [Matrix.mulVec_smul] }
  let A₀_adj : Euc N →L[ℝ] Euc n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun w => WithLp.toLp 2 (fun i : Fin n => ⟪A₀ (eucBasis n i), w⟫)
        map_add' := fun w₁ w₂ => by ext i; simp [inner_add_right]
        map_smul' := fun c w => by ext i; simp [real_inner_smul_right] }
  let G₀_inv_clm : Euc n →L[ℝ] Euc n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun h => WithLp.toLp 2 (G₀⁻¹.mulVec h)
        map_add' := fun h₁ h₂ => by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c h => by ext i; simp [Matrix.mulVec_smul] }
  let L : (Euc n × Euc N) ≃L[ℝ] (Euc n × Euc N) :=
    ContinuousLinearEquiv.equivOfInverse
      ((G₀_clm.comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc N)) -
        A₀_adj.comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc N))).prod
        (ContinuousLinearMap.snd ℝ (Euc n) (Euc N)))
      ((G₀_inv_clm.comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc N)) +
        (G₀_inv_clm.comp A₀_adj).comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc N))).prod
        (ContinuousLinearMap.snd ℝ (Euc n) (Euc N)))
      (fun ⟨h, w⟩ => by
        apply Prod.ext
        · ext i
          have h1 : G₀⁻¹.mulVec (G₀.mulVec h - fun j => ⟪A₀ (eucBasis n j), w⟫) +
              G₀⁻¹.mulVec (fun j => ⟪A₀ (eucBasis n j), w⟫) = h := by
            rw [Matrix.mulVec_sub, sub_add_cancel, Matrix.mulVec_mulVec,
              Matrix.nonsing_inv_mul _ hG₀_unit, Matrix.one_mulVec]
          exact congrFun h1 i
        · rfl)
      (fun ⟨h, w⟩ => by
        apply Prod.ext
        · ext i
          have h1 : G₀.mulVec (G₀⁻¹.mulVec h + G₀⁻¹.mulVec (fun j => ⟪A₀ (eucBasis n j), w⟫)) -
              (fun j => ⟪A₀ (eucBasis n j), w⟫) = h := by
            rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
              Matrix.mul_nonsing_inv _ hG₀_unit, Matrix.one_mulVec, Matrix.one_mulVec,
              add_sub_cancel_right]
          exact congrFun h1 i
        · rfl)
  -- Prove `HasFDerivAt F (L : _ →L[ℝ] _) p₀`!
  have hF_fd : HasFDerivAt F (L : (Euc n × Euc N) →L[ℝ] (Euc n × Euc N)) p₀ := by
    have hfd_cd : ContDiffAt ℝ ∞ (fun u => fderiv ℝ g u) u₀ :=
      hg_cd.fderiv_right (m := ∞) (by simp)
    have hfd_diff : DifferentiableAt ℝ (fun u => fderiv ℝ g u) u₀ :=
      hfd_cd.differentiableAt (by simp)
    have hg_diff : HasFDerivAt g A₀ u₀ := (hg_cd.differentiableAt (by simp)).hasFDerivAt
    have hG_fd : HasFDerivAt Gfun
        (G₀_clm.comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc N)) -
         A₀_adj.comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc N))) p₀ := by
      have hcoord_fd : ∀ i : Fin n, HasFDerivAt
          (fun p : Euc n × Euc N => ⟪fderiv ℝ g p.1 (eucBasis n i), g p.1 - p.2⟫)
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap |>.comp
            (G₀_clm.comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc N)) -
             A₀_adj.comp (ContinuousLinearMap.snd ℝ (Euc n) (Euc N)))) p₀ := by
        intro i
        have hfd_p : HasFDerivAt (fun p : Euc n × Euc N => fderiv ℝ g p.1)
            ((fderiv ℝ (fun u => fderiv ℝ g u) u₀).comp
              (ContinuousLinearMap.fst ℝ (Euc n) (Euc N))) p₀ :=
          hfd_diff.hasFDerivAt.comp p₀ hasFDerivAt_fst
        have h1 : HasFDerivAt (fun p : Euc n × Euc N => fderiv ℝ g p.1 (eucBasis n i))
            ((ContinuousLinearMap.apply ℝ (Euc N) (eucBasis n i)).comp
              ((fderiv ℝ (fun u => fderiv ℝ g u) u₀).comp
                (ContinuousLinearMap.fst ℝ (Euc n) (Euc N)))) p₀ :=
          (ContinuousLinearMap.apply ℝ (Euc N) (eucBasis n i)).hasFDerivAt.comp p₀ hfd_p
        have h2 : HasFDerivAt (fun p : Euc n × Euc N => g p.1 - p.2)
            (A₀.comp (ContinuousLinearMap.fst ℝ (Euc n) (Euc N)) -
             ContinuousLinearMap.snd ℝ (Euc n) (Euc N)) p₀ :=
          (hg_diff.comp p₀ hasFDerivAt_fst).sub hasFDerivAt_snd
        have h3 := h1.inner ℝ h2
        refine h3.congr_fderiv ?_
        apply ContinuousLinearMap.ext
        rintro ⟨h, w⟩
        simp only [fderivInnerCLM_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, sub_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, p₀, sub_self,
          inner_zero_right, add_zero, G₀_clm, A₀_adj, A₀, G₀]
        change ⟪fderiv ℝ g u₀ (eucBasis n i), fderiv ℝ g u₀ h - w⟫ =
          (gramMatrix (fderiv ℝ g u₀)).mulVec h i - ⟪fderiv ℝ g u₀ (eucBasis n i), w⟫
        rw [inner_sub_right, gramMatrix_mulVec]
      have hpi_fd := hasFDerivAt_pi.mpr hcoord_fd
      have hwrap := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt.comp
        p₀ hpi_fd
      refine hwrap.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨h, w⟩
      ext i
      simp
    exact hG_fd.prodMk hasFDerivAt_snd
  -- Apply `C^∞` Inverse Function Theorem (`ContDiffAt.toOpenPartialHomeomorph`) + restrict to
  -- the open regular neighborhood `U_reg ⊆ Ω` where `fderiv ℝ F` stays invertible!
  let ph₀ := hF_cd.toOpenPartialHomeomorph F hF_fd (by simp)
  have hp₀_src₀ : p₀ ∈ ph₀.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_fd (by simp)
  have hF_df_cont : ContinuousOn (fderiv ℝ F) Ω :=
    (hF_cdOn.fderiv_of_isOpen hΩ_open (m := 0) (by simp)).continuousOn
  let Lclm : (Euc n × Euc N) →L[ℝ] (Euc n × Euc N) := L.toContinuousLinearMap
  let Linv : (Euc n × Euc N) →L[ℝ] (Euc n × Euc N) := L.symm.toContinuousLinearMap
  let c_reg : ℝ := (2 * ‖Linv‖ + 1)⁻¹
  have hc_reg_pos : 0 < c_reg := by
    dsimp [c_reg]
    have hnn : 0 ≤ ‖Linv‖ := norm_nonneg _
    positivity
  let U_reg : Set (Euc n × Euc N) :=
    Ω ∩ {q | ‖fderiv ℝ F q - Lclm‖ < c_reg}
  have hU_reg_open : IsOpen U_reg := by
    have hcont : ContinuousOn (fun q => ‖fderiv ℝ F q - Lclm‖) Ω :=
      (hF_df_cont.sub continuousOn_const).norm
    exact hcont.isOpen_inter_preimage hΩ_open (isOpen_lt continuous_id continuous_const)
  have hp₀_reg : p₀ ∈ U_reg := ⟨hp₀_Ω, by
    change ‖fderiv ℝ F p₀ - Lclm‖ < c_reg
    rw [hF_fd.fderiv, sub_self, norm_zero]
    exact hc_reg_pos⟩
  have hreg_bij : ∀ q ∈ U_reg, Function.Bijective (fderiv ℝ F q) := by
    intro q hq
    have hinj : Function.Injective (fderiv ℝ F q) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hv0
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hLv : ‖v‖ ≤ ‖Linv‖ * ‖L v‖ := by
        simpa [Linv] using Linv.le_opNorm (L v)
      have hdiff : ‖L v‖ = ‖(fderiv ℝ F q - Lclm) v‖ := by
        rw [sub_apply, hv, zero_sub, norm_neg]
        rfl
      have hle1 : ‖L v‖ ≤ ‖fderiv ℝ F q - Lclm‖ * ‖v‖ := by
        rw [hdiff]; exact (fderiv ℝ F q - Lclm).le_opNorm v
      have hlt2 : ‖fderiv ℝ F q - Lclm‖ < c_reg := hq.2
      have hprod : ‖Linv‖ * c_reg < 1 := by
        dsimp [c_reg]
        have hnn : 0 ≤ ‖Linv‖ := norm_nonneg _
        have hden : 0 < 2 * ‖Linv‖ + 1 := by linarith
        rw [← div_eq_mul_inv, div_lt_one hden]
        linarith
      have hstrict : ‖Linv‖ * ‖L v‖ < ‖v‖ := by
        by_cases hL0 : ‖Linv‖ = 0
        · rw [hL0, zero_mul]; exact hv_pos
        · have hLpos : 0 < ‖Linv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hL0)
          calc ‖Linv‖ * ‖L v‖
              ≤ ‖Linv‖ * (‖fderiv ℝ F q - Lclm‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_left hle1 hLpos.le
            _ < ‖Linv‖ * (c_reg * ‖v‖) :=
                mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt2 hv_pos) hLpos
            _ = (‖Linv‖ * c_reg) * ‖v‖ := by ring
            _ < 1 * ‖v‖ := mul_lt_mul_of_pos_right hprod hv_pos
            _ = ‖v‖ := one_mul _
      linarith
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let V : Set (Euc n × Euc N) := ph₀.source ∩ U_reg
  have hV_open : IsOpen V := ph₀.open_source.inter hU_reg_open
  let ph : OpenPartialHomeomorph (Euc n × Euc N) (Euc n × Euc N) := ph₀.restrOpen V hV_open
  have hph_src : ph.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
  have hp₀_src : p₀ ∈ ph.source := by rw [hph_src]; exact ⟨hp₀_src₀, hp₀_reg⟩
  have hFp₀ : F p₀ = (0, g u₀) := by
    apply Prod.ext
    · ext i; simp [F, Gfun, p₀]
    · rfl
  have hph_tgt : (0, g u₀) ∈ ph.target := by
    rw [← hFp₀]
    exact ph.map_source hp₀_src
  have hph_symm_cdOn : ContDiffOn ℝ ∞ ph.symm ph.target := by
    intro y hy
    have hq_src : ph.symm y ∈ ph.source := ph.map_target hy
    rw [hph_src] at hq_src
    have hq_cd : ContDiffAt ℝ ∞ ph (ph.symm y) :=
      hF_cdOn.contDiffAt (hΩ_open.mem_nhds hq_src.2.1)
    let Lq : (Euc n × Euc N) ≃L[ℝ] (Euc n × Euc N) :=
      (LinearEquiv.ofBijective (fderiv ℝ F (ph.symm y)).toLinearMap
        (hreg_bij (ph.symm y) hq_src.2)).toContinuousLinearEquiv
    have hLq_fd : HasFDerivAt ph (Lq : _ →L[ℝ] _) (ph.symm y) := by
      have hLeq : (Lq : (Euc n × Euc N) →L[ℝ] (Euc n × Euc N)) = fderiv ℝ F (ph.symm y) :=
        ContinuousLinearMap.ext fun _ => rfl
      rw [hLeq]
      exact (hq_cd.differentiableAt (by simp)).hasFDerivAt
    exact (ph.contDiffAt_symm hy hLq_fd hq_cd).contDiffWithinAt
  -- Open neighborhoods in `ph.source` and `ph.target`!
  rcases Metric.isOpen_iff.mp ph.open_source p₀ hp₀_src with ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩
  rcases Metric.isOpen_iff.mp ph.open_target (0, g u₀) hph_tgt with ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
  let ρ : ℝ := ρ₀ / 2
  have hρ_pos : 0 < ρ := half_pos hρ₀_pos
  have hsymm_cont : ContinuousAt ph.symm (0, g u₀) :=
    ph.continuousOn_symm.continuousAt (ph.open_target.mem_nhds hph_tgt)
  have hsymm_p₀ : ph.symm (0, g u₀) = p₀ := by
    rw [← hFp₀]; exact ph.left_inv hp₀_src
  have hpre : ph.symm ⁻¹' Metric.ball p₀ ρ ∈ 𝓝 (0, g u₀) := by
    refine hsymm_cont.preimage_mem_nhds ?_
    rw [hsymm_p₀]
    exact Metric.ball_mem_nhds p₀ hρ_pos
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ₂, hδ₂_pos, hδ₂_sub⟩
  let δ : ℝ := min (min δ₁ δ₂) ρ₀
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) hρ₀_pos
  let u_proj : Euc N → Euc n := fun z => (ph.symm (0, z)).1
  have h0z_dist : ∀ z : Euc N, dist ((0 : Euc n), z) ((0 : Euc n), g u₀) = dist z (g u₀) := by
    intro z; simp [Prod.dist_eq]
  have h0z_good : ∀ z ∈ Metric.ball (g u₀) δ,
      ((0 : Euc n), z) ∈ ph.target ∧ ph.symm ((0 : Euc n), z) ∈ Metric.ball p₀ ρ := by
    intro z hz
    have h1 : dist ((0 : Euc n), z) ((0 : Euc n), g u₀) < δ₁ := by
      rw [h0z_dist]; exact lt_of_lt_of_le (Metric.mem_ball.mp hz) ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : dist ((0 : Euc n), z) ((0 : Euc n), g u₀) < δ₂ := by
      rw [h0z_dist]; exact lt_of_lt_of_le (Metric.mem_ball.mp hz) ((min_le_left _ _).trans (min_le_right _ _))
    exact ⟨hδ₁_sub h1, hδ₂_sub h2⟩
  have hu_mem_src : ∀ u ∈ Metric.ball u₀ ρ, ∀ z ∈ Metric.ball (g u₀) δ, (u, z) ∈ ph.source := by
    intro u hu z hz
    apply hρ₀_sub
    rw [Metric.mem_ball, Prod.dist_eq]
    have h1 : dist u u₀ < ρ₀ := lt_trans (Metric.mem_ball.mp hu) (half_lt_self hρ₀_pos)
    have h2 : dist z (g u₀) < ρ₀ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)
    exact max_lt h1 h2
  refine ⟨ρ, δ, u_proj, hρ_pos, hδ_pos, ?_, ?_, ?_, ?_⟩
  · -- Smoothness of `u_proj` on `Metric.ball (g u₀) δ`
    intro z hz
    have htgt := (h0z_good z hz).1
    have hcd : ContDiffAt ℝ ∞ ph.symm ((0 : Euc n), z) :=
      hph_symm_cdOn.contDiffAt (ph.open_target.mem_nhds htgt)
    have hpair : ContDiffAt ℝ ∞ (fun w : Euc N => ((0 : Euc n), w)) z :=
      contDiffAt_const.prodMk contDiffAt_id
    exact ((contDiffAt_fst.comp ((0 : Euc n), z) hcd).comp z hpair).contDiffWithinAt
  · -- `u_proj (g u) = u`
    intro u hu hgu
    have hmem : (u, g u) ∈ ph.source := hu_mem_src u hu (g u) hgu
    have hFug : F (u, g u) = (0, g u) := by
      apply Prod.ext
      · ext i; simp [F, Gfun]
      · rfl
    have hleft : ph.symm (0, g u) = (u, g u) := by
      rw [← hFug]; exact ph.left_inv hmem
    exact congrArg Prod.fst hleft
  · -- `u_proj z ∈ ball u₀ ρ` and orthogonality
    intro z hz
    have hg := h0z_good z hz
    have hru : u_proj z ∈ Metric.ball u₀ ρ := by
      have hd := Metric.mem_ball.mp hg.2
      rw [Prod.dist_eq] at hd
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) hd)
    have hFsymm : F (ph.symm (0, z)) = (0, z) := ph.right_inv hg.1
    have hsnd : (ph.symm (0, z)).2 = z := congrArg Prod.snd hFsymm
    have hfst : Gfun (ph.symm (0, z)) = 0 := congrArg Prod.fst hFsymm
    refine ⟨hru, fun v => ?_⟩
    rw [euc_map_eq_sum (fderiv ℝ g (u_proj z)) v, inner_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_right, real_inner_comm]
    have hi : ⟪fderiv ℝ g (u_proj z) (eucBasis n i), g (u_proj z) - z⟫ = 0 := by
      have h0 := congrArg (fun x : Euc n => x i) hfst
      simpa [Gfun, u_proj, hsnd] using h0
    have hi' : ⟪fderiv ℝ g (u_proj z) (eucBasis n i), z - g (u_proj z)⟫ = 0 := by
      rw [show z - g (u_proj z) = -(g (u_proj z) - z) by abel, inner_neg_right, hi, neg_zero]
    rw [hi', mul_zero]
  · -- Local uniqueness
    intro u hu z hz horth
    have hmem : (u, z) ∈ ph.source := hu_mem_src u hu z hz
    have hFuz : F (u, z) = (0, z) := by
      apply Prod.ext
      · ext i
        change ⟪fderiv ℝ g u (eucBasis n i), g u - z⟫ = 0
        have hi := horth (eucBasis n i)
        rw [real_inner_comm] at hi
        rw [show g u - z = -(z - g u) by abel, inner_neg_right, hi, neg_zero]
      · rfl
    have hleft : ph.symm (0, z) = (u, z) := by
      rw [← hFuz]; exact ph.left_inv hmem
    exact (congrArg Prod.fst hleft).symm

/-- **Complete Smooth Compact-Neighborhood Embedding & Canonical `C^∞` Normal Tubular Retraction**
around a compact subset `K` of a smooth metrizable `n`-manifold `M`. -/
structure CompactSubmanifoldTube (n : ℕ) (M : Type*) [MetricSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M] (K : Set M) where
  /-- Ambient Euclidean dimension `N`. -/
  N : ℕ
  /-- Global `C^∞` map `Φ : M → Euc N` embedding a neighborhood `U₀ ⊇ K`. -/
  Φ : M → Euc N
  /-- Larger open neighborhood `U₀ ⊇ K` on which `Φ` is an injective `C^∞` immersion. -/
  U₀ : Set M
  /-- Smaller open neighborhood `U₁` (`K ⊆ U₁ ⊆ U₀`) on which `π ∘ Φ = id`. -/
  U₁ : Set M
  /-- Open tubular neighborhood `W ⊆ Euc N` containing `Φ '' U₁`. -/
  W : Set (Euc N)
  /-- Canonical `C^∞` normal tubular retraction `π : Euc N → M` (smooth on `W`). -/
  π : Euc N → M
  /-- Intrinsic `C^∞` orthogonal projection `P_tan p : Euc N →L[ℝ] Euc N` onto `T_p Φ(M)`. -/
  P_tan : M → (Euc N →L[ℝ] Euc N)
  isOpen_U₀ : IsOpen U₀
  isOpen_U₁ : IsOpen U₁
  K_subset_U₁ : K ⊆ U₁
  U₁_subset_U₀ : U₁ ⊆ U₀
  isOpen_W : IsOpen W
  Φ_U₁_subset_W : Φ '' U₁ ⊆ W
  contMDiff_Φ : ContMDiff (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ Φ
  injOn_Φ : ∀ p ∈ U₀, ∀ q : M, Φ p = Φ q → p = q
  immersion_Φ : ∀ p ∈ U₀, ∀ (e : OpenPartialHomeomorph M (Euc n)),
    e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M → p ∈ e.source →
    Function.Injective (fderiv ℝ (Φ ∘ e.symm) (e p))
  contMDiffOn_π : ContMDiffOn (𝓘(ℝ, Euc N)) (𝓘(ℝ, Euc n)) ∞ π W
  π_mapsTo_U₀ : ∀ z ∈ W, π z ∈ U₀
  π_comp_Φ : ∀ p ∈ U₁, π (Φ p) = p
  π_normal_orthog : ∀ z ∈ W, ∀ (e : OpenPartialHomeomorph M (Euc n)),
    e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M → π z ∈ e.source →
    ∀ v : Euc n, ⟪z - Φ (π z), fderiv ℝ (Φ ∘ e.symm) (e (π z)) v⟫ = 0
  contMDiffOn_P_tan : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N →L[ℝ] Euc N)) ∞ P_tan U₀
  P_tan_eq_chart : ∀ p ∈ U₀, ∀ (e : OpenPartialHomeomorph M (Euc n)),
    e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M → p ∈ e.source →
    P_tan p = orthoProjOfInj (fderiv ℝ (Φ ∘ e.symm) (e p))
  π_add_normal_eq_self : ∀ p ∈ U₁, ∃ r > 0, ∀ w : Euc N, ‖w‖ < r →
    P_tan p w = 0 → Φ p + w ∈ W ∧ π (Φ p + w) = p

/-- Local normal-projection retraction around a single point `x ∈ U₀` of a smooth immersion `Φ`. -/
private lemma exists_local_normal_proj_manifold {n N : ℕ} {M : Type*} [MetricSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {U₀ : Set M} {Φ : M → Euc N} (hU₀_open : IsOpen U₀)
    (hΦ_sm : ContMDiff (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ Φ)
    (hΦ_imm : ∀ p ∈ U₀, ∀ (e : OpenPartialHomeomorph M (Euc n)),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M → p ∈ e.source →
      Function.Injective (fderiv ℝ (Φ ∘ e.symm) (e p)))
    {x : M} (hxU₀ : x ∈ U₀) :
    ∃ (e : OpenPartialHomeomorph M (Euc n)) (V_x : Set M) (δ_x : ℝ) (π_x : Euc N → M),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M ∧
      IsOpen V_x ∧ x ∈ V_x ∧ V_x ⊆ U₀ ∩ e.source ∧ 0 < δ_x ∧
      ContMDiffOn (𝓘(ℝ, Euc N)) (𝓘(ℝ, Euc n)) ∞ π_x (Metric.ball (Φ x) δ_x) ∧
      (∀ z ∈ Metric.ball (Φ x) δ_x,
        π_x z ∈ V_x ∧
        ∀ v : Euc n, ⟪z - Φ (π_x z), fderiv ℝ (Φ ∘ e.symm) (e (π_x z)) v⟫ = 0) ∧
      (∀ p ∈ V_x, ∀ z ∈ Metric.ball (Φ x) δ_x,
        (∀ v : Euc n, ⟪z - Φ p, fderiv ℝ (Φ ∘ e.symm) (e p) v⟫ = 0) → p = π_x z) := by
  let e := chartAt (Euc n) x
  have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc n)) (n := ∞) x
  have hx_src : x ∈ e.source := mem_chart_source (Euc n) x
  have hx_tgt : e x ∈ e.target := e.map_source hx_src
  have hg_cdOn : ContDiffOn ℝ ∞ (Φ ∘ e.symm) e.target := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ (Φ ∘ e.symm) e.target :=
      hΦ_sm.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he_max)
    exact contMDiffOn_iff_contDiffOn.mp h1
  obtain ⟨ρ₀, δ₀, u_proj, hρ₀_pos, hδ₀_pos, hu_cd, _, hu_orth, hu_uniq⟩ :=
    exists_local_normal_proj_euc e.open_target hx_tgt hg_cdOn (hΦ_imm x hxU₀ e he_max hx_src)
  have hO_tgt : IsOpen (e.target ∩ e.symm ⁻¹' U₀) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hU₀_open
  have hx_O : e x ∈ e.target ∩ e.symm ⁻¹' U₀ :=
    ⟨hx_tgt, by simpa [e.left_inv hx_src] using hxU₀⟩
  rcases Metric.isOpen_iff.mp hO_tgt (e x) hx_O with ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩
  let ρ : ℝ := min ρ₀ ρ₁
  have hρ_pos : 0 < ρ := lt_min hρ₀_pos hρ₁_pos
  have hΦex : (Φ ∘ e.symm) (e x) = Φ x := by simp [e.left_inv hx_src]
  have hu_at_x : u_proj (Φ x) = e x := by
    rw [← hΦex]
    have h0 : e x ∈ Metric.ball (e x) ρ₀ := Metric.mem_ball_self hρ₀_pos
    have h1 : (Φ ∘ e.symm) (e x) ∈ Metric.ball ((Φ ∘ e.symm) (e x)) δ₀ := Metric.mem_ball_self hδ₀_pos
    exact (hu_uniq (e x) h0 _ h1 (fun _ => by simp)).symm
  have hu_cont : ContinuousAt u_proj (Φ x) :=
    hu_cd.continuousOn.continuousAt
      (Metric.isOpen_ball.mem_nhds (by rw [← hΦex]; exact Metric.mem_ball_self hδ₀_pos))
  have hpre : u_proj ⁻¹' Metric.ball (e x) ρ ∈ 𝓝 (Φ x) := by
    refine hu_cont.preimage_mem_nhds ?_
    rw [hu_at_x]
    exact Metric.ball_mem_nhds (e x) hρ_pos
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ₁, hδ₁_pos, hδ₁_sub⟩
  let δ : ℝ := min δ₀ δ₁
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  let V_x : Set M := e.source ∩ e ⁻¹' Metric.ball (e x) ρ
  have hV_open : IsOpen V_x :=
    e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  let π_x : Euc N → M := fun z => e.symm (u_proj z)
  have hu_ball_δ₀ : Metric.ball (Φ x) δ ⊆ Metric.ball ((Φ ∘ e.symm) (e x)) δ₀ := by
    rw [hΦex]; exact Metric.ball_subset_ball (min_le_left _ _)
  have hu_maps : ∀ z ∈ Metric.ball (Φ x) δ, u_proj z ∈ Metric.ball (e x) ρ := fun z hz =>
    hδ₁_sub (Metric.ball_subset_ball (min_le_right _ _) hz)
  have hu_in_tgt : ∀ z ∈ Metric.ball (Φ x) δ, u_proj z ∈ e.target ∧ e.symm (u_proj z) ∈ U₀ :=
    fun z hz => hρ₁_sub (Metric.ball_subset_ball (min_le_right _ _) (hu_maps z hz))
  have hπ_sm : ContMDiffOn (𝓘(ℝ, Euc N)) (𝓘(ℝ, Euc n)) ∞ π_x (Metric.ball (Φ x) δ) := by
    refine (contMDiffOn_symm_of_mem_maximalAtlas he_max).comp
      (hu_cd.mono hu_ball_δ₀).contMDiffOn fun z hz => (hu_in_tgt z hz).1
  refine ⟨e, V_x, δ, π_x, he_max, hV_open, ⟨hx_src, Metric.mem_ball_self hρ_pos⟩,
    fun p hp => ⟨(hρ₁_sub (Metric.ball_subset_ball (min_le_right _ _) hp.2)).2 |>
      fun h => by simpa [e.left_inv hp.1] using h, hp.1⟩,
    hδ_pos, hπ_sm, ?_, ?_⟩
  · intro z hz
    have h1 := hu_maps z hz
    have htgt := (hu_in_tgt z hz).1
    have hVmem : π_x z ∈ V_x :=
      ⟨e.map_target htgt, by simpa [π_x, e.right_inv htgt] using h1⟩
    have horth := (hu_orth z (hu_ball_δ₀ hz)).2
    refine ⟨hVmem, fun v => ?_⟩
    simpa [π_x, e.right_inv htgt] using horth v
  · intro p hpV z hz horth
    have hu_mem : e p ∈ Metric.ball (e x) ρ₀ :=
      Metric.ball_subset_ball (min_le_left _ _) hpV.2
    have hEq := hu_uniq (e p) hu_mem z (hu_ball_δ₀ hz) (fun v => by
      simpa [e.left_inv hpV.1] using horth v)
    calc p = e.symm (e p) := (e.left_inv hpV.1).symm
      _ = e.symm (u_proj z) := congrArg e.symm hEq

/-- First-order optimality: any interior minimizer `p ∈ interior K₁` of `q ↦ ‖z - Φ q‖` satisfies
normal orthogonality `z - Φ p ⊥ T_p Φ(M)` in every smooth chart! -/
private lemma minimizer_normal_orthog {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {Φ : M → Euc N} (hΦ_sm : ContMDiff (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ Φ)
    {K₁ : Set M} {z : Euc N} {p : M} (hp_int : p ∈ interior K₁)
    (hmin : ∀ q ∈ K₁, ‖z - Φ p‖ ≤ ‖z - Φ q‖)
    (e : OpenPartialHomeomorph M (Euc n))
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (hp_src : p ∈ e.source) (v : Euc n) :
    ⟪z - Φ p, fderiv ℝ (Φ ∘ e.symm) (e p) v⟫ = 0 := by
  let γ : ℝ → Euc n := fun t => e p + t • v
  let ψ : ℝ → ℝ := fun t => ‖z - (Φ ∘ e.symm) (γ t)‖ ^ 2
  have hΦe_diff : DifferentiableAt ℝ (Φ ∘ e.symm) (e p) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ (Φ ∘ e.symm) (e p) :=
      (hΦ_sm (e.symm (e p))).comp (e p)
        ((contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hp_src)))
    exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
  have hγ_deriv : HasDerivAt γ v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact h1.const_add (e p)
  have hcomp_deriv : HasDerivAt (fun t => z - (Φ ∘ e.symm) (γ t))
      (-(fderiv ℝ (Φ ∘ e.symm) (e p) v)) 0 := by
    have h1 : HasDerivAt (fun t => (Φ ∘ e.symm) (γ t)) (fderiv ℝ (Φ ∘ e.symm) (e p) v) 0 := by
      have hγ0 : γ 0 = e p := by simp [γ]
      have hfd : HasFDerivAt (Φ ∘ e.symm) (fderiv ℝ (Φ ∘ e.symm) (e p)) (γ 0) :=
        hγ0.symm ▸ hΦe_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγ_deriv
    exact ((hasDerivAt_const (0 : ℝ) z).fun_sub h1).congr_deriv (zero_sub _)
  have hψ_deriv : HasDerivAt ψ (-2 * ⟪z - Φ p, fderiv ℝ (Φ ∘ e.symm) (e p) v⟫) 0 := by
    have hsq : HasDerivAt (fun t => ⟪z - (Φ ∘ e.symm) (γ t), z - (Φ ∘ e.symm) (γ t)⟫)
        (⟪z - (Φ ∘ e.symm) (γ 0), -(fderiv ℝ (Φ ∘ e.symm) (e p) v)⟫ +
         ⟪-(fderiv ℝ (Φ ∘ e.symm) (e p) v), z - (Φ ∘ e.symm) (γ 0)⟫) 0 :=
      hcomp_deriv.inner ℝ hcomp_deriv
    have hEq : ψ = fun t => ⟪z - (Φ ∘ e.symm) (γ t), z - (Φ ∘ e.symm) (γ t)⟫ := by
      ext t; exact (real_inner_self_eq_norm_sq _).symm
    rw [hEq]
    refine hsq.congr_deriv ?_
    simp only [γ, zero_smul, add_zero, Function.comp_apply, e.left_inv hp_src,
      inner_neg_right, inner_neg_left, real_inner_comm (fderiv ℝ (Φ ∘ e.symm) (e p) v)]
    ring
  have hlocal_min : IsLocalMin ψ 0 := by
    have hO : IsOpen (e.target ∩ e.symm ⁻¹' interior K₁) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target isOpen_interior
    have hmem0 : γ 0 ∈ e.target ∩ e.symm ⁻¹' interior K₁ := by
      simp [γ, e.map_source hp_src, e.left_inv hp_src, hp_int]
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [(hO.preimage hγ_cont).mem_nhds hmem0] with t ht
    change ‖z - (Φ ∘ e.symm) (γ 0)‖ ^ 2 ≤ ‖z - (Φ ∘ e.symm) (γ t)‖ ^ 2
    have h0 : (Φ ∘ e.symm) (γ 0) = Φ p := by simp [γ, e.left_inv hp_src]
    rw [h0]
    have hq : e.symm (γ t) ∈ K₁ := interior_subset ht.2
    have hle := hmin (e.symm (γ t)) hq
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hle)
  have h0 : (-2 * ⟪z - Φ p, fderiv ℝ (Φ ∘ e.symm) (e p) v⟫) = 0 :=
    IsLocalMin.hasDerivAt_eq_zero hlocal_min hψ_deriv
  linarith

/-- Uniform positive reach / tube-radius lemma around compact `Φ '' K` inside compact neighborhood
`K₁ ⊆ U₀` via compactness contradiction! -/
private lemma exists_tube_radius_of_local_proj {N : ℕ} {M : Type*} [MetricSpace M]
    {K K₁ U₀ : Set M} {Φ : M → Euc N}
    (hK : IsCompact K) (hK₁_cpt : IsCompact K₁) (hK_int₁ : K ⊆ interior K₁) (hK₁_U₀ : K₁ ⊆ U₀)
    (hΦ_cont : Continuous Φ) (hΦ_inj : ∀ p ∈ U₀, ∀ q : M, Φ p = Φ q → p = q)
    (V_x : ∀ x ∈ K₁, Set M) (δ_x : ∀ x ∈ K₁, ℝ)
    (hVx_open : ∀ x hx, IsOpen (V_x x hx))
    (hxVx : ∀ x hx, x ∈ V_x x hx)
    (hδx_pos : ∀ x hx, 0 < δ_x x hx) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (p₀ : M), p₀ ∈ K → ∀ (z : Euc N), ‖z - Φ p₀‖ < ε →
        ∃ (x : M) (hx : x ∈ K₁),
          z ∈ Metric.ball (Φ x) (δ_x x hx) ∧
          (∀ p ∈ K₁, (∀ q ∈ K₁, ‖z - Φ p‖ ≤ ‖z - Φ q‖) →
            p ∈ interior K₁ ∧ p ∈ V_x x hx) := by
  by_contra hno
  push Not at hno
  choose p₀ hp₀ z hz_close hfail using fun k : ℕ =>
    hno (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨x, hxK, φ, hφ_mono, hφ_tend⟩ := hK.tendsto_subseq hp₀
  have hxK₁ : x ∈ K₁ := interior_subset (hK_int₁ hxK)
  have hΦp_tend : Tendsto (fun k => Φ (p₀ (φ k))) atTop (𝓝 (Φ x)) :=
    (hΦ_cont.tendsto x).comp hφ_tend
  have hz_tend : Tendsto (fun k => z (φ k)) atTop (𝓝 (Φ x)) := by
    rw [Metric.tendsto_atTop] at hΦp_tend ⊢
    intro r hr
    obtain ⟨N₁, hN₁⟩ := hΦp_tend (r / 2) (half_pos hr)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hr)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have h1 : dist (z (φ k)) (Φ (p₀ (φ k))) < r / 2 := by
      rw [dist_eq_norm]
      have hlt := hz_close (φ k)
      have hle : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((N₂ : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : N₂ ≤ φ k := le_trans (le_trans (le_max_right N₁ N₂) hk) (hφ_mono.id_le k)
        exact_mod_cast Nat.add_le_add_right this 1
      linarith
    have h2 : dist (Φ (p₀ (φ k))) (Φ x) < r / 2 := hN₁ k (le_trans (le_max_left _ _) hk)
    calc dist (z (φ k)) (Φ x) ≤ dist (z (φ k)) (Φ (p₀ (φ k))) + dist (Φ (p₀ (φ k))) (Φ x) :=
          dist_triangle _ _ _
      _ < r / 2 + r / 2 := add_lt_add h1 h2
      _ = r := add_halves r
  have hev_ball : ∀ᶠ k in atTop, z (φ k) ∈ Metric.ball (Φ x) (δ_x x hxK₁) :=
    hz_tend.eventually (Metric.ball_mem_nhds (Φ x) (hδx_pos x hxK₁))
  rcases Filter.eventually_atTop.mp hev_ball with ⟨K₀, hK₀⟩
  have hex_bad : ∀ k : ℕ, ∃ p ∈ K₁,
      (∀ q ∈ K₁, ‖z (φ (k + K₀)) - Φ p‖ ≤ ‖z (φ (k + K₀)) - Φ q‖) ∧
      (p ∉ interior K₁ ∨ p ∉ V_x x hxK₁) := by
    intro k
    have hk := hfail (φ (k + K₀)) x hxK₁ (hK₀ (k + K₀) (Nat.le_add_left K₀ k))
    rcases hk with ⟨p, hpK₁, hpmin, hnot⟩
    refine ⟨p, hpK₁, hpmin, ?_⟩
    by_contra hboth
    push Not at hboth
    exact hnot hboth.1 hboth.2
  choose p hpK₁ hpmin hpbad using hex_bad
  obtain ⟨y, hyK₁, ψ, hψ_mono, hψ_tend⟩ := hK₁_cpt.tendsto_subseq hpK₁
  have hΦy_eq : Φ y = Φ x := by
    have hz_sub : Tendsto (fun k => z (φ (ψ k + K₀))) atTop (𝓝 (Φ x)) :=
      hz_tend.comp (StrictMono.tendsto_atTop fun a b hab => Nat.add_lt_add_right (hψ_mono hab) K₀)
    have hΦp_sub : Tendsto (fun k => Φ (p (ψ k))) atTop (𝓝 (Φ y)) :=
      (hΦ_cont.tendsto y).comp hψ_tend
    have hnorm_lim : Tendsto (fun k => ‖z (φ (ψ k + K₀)) - Φ (p (ψ k))‖) atTop (𝓝 ‖Φ x - Φ y‖) :=
      (hz_sub.sub hΦp_sub).norm
    have hzero_lim : Tendsto (fun k => ‖z (φ (ψ k + K₀)) - Φ x‖) atTop (𝓝 0) := by
      simpa using (hz_sub.sub (tendsto_const_nhds (x := Φ x))).norm
    have hle0 : ‖Φ x - Φ y‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' hnorm_lim hzero_lim fun k => hpmin (ψ k) x hxK₁
    have h0 : ‖Φ x - Φ y‖ = 0 := le_antisymm hle0 (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  have hyx : y = x := hΦ_inj y (hK₁_U₀ hyK₁) x hΦy_eq
  rw [hyx] at hψ_tend
  have hopen : IsOpen (interior K₁ ∩ V_x x hxK₁) := isOpen_interior.inter (hVx_open x hxK₁)
  have hx_in : x ∈ interior K₁ ∩ V_x x hxK₁ := ⟨hK_int₁ hxK, hxVx x hxK₁⟩
  rcases Filter.eventually_atTop.mp (hψ_tend.eventually (hopen.mem_nhds hx_in)) with ⟨k, hk⟩
  have hmem := hk k le_rfl
  rcases hpbad (ψ k) with h1 | h2
  · exact h1 hmem.1
  · exact h2 hmem.2

private lemma exists_compact_nhd_subset {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Euc n) M] {K U₀ : Set M} (hK : IsCompact K) (hU₀_open : IsOpen U₀)
    (hKU₀ : K ⊆ U₀) :
    ∃ K₁ : Set M, IsCompact K₁ ∧ K ⊆ interior K₁ ∧ K₁ ⊆ U₀ := by
  classical
  have hex : ∀ x : M, ∃ C : Set M, x ∈ K → IsCompact C ∧ x ∈ interior C ∧ C ⊆ U₀ := by
    intro x
    by_cases hx : x ∈ K
    · let e := chartAt (Euc n) x
      have hx_src : x ∈ e.source := mem_chart_source (Euc n) x
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' U₀) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hU₀_open
      have hx_O : e x ∈ e.target ∩ e.symm ⁻¹' U₀ :=
        ⟨e.map_source hx_src, by simpa [e.left_inv hx_src] using hKU₀ hx⟩
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hO (e x) hx_O
      have hcb_sub : Metric.closedBall (e x) (r / 2) ⊆ e.target ∩ e.symm ⁻¹' U₀ :=
        (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
      let C : Set M := e.symm '' Metric.closedBall (e x) (r / 2)
      refine ⟨C, fun _ => ⟨?_, ?_, ?_⟩⟩
      · exact (isCompact_closedBall (e x) (r / 2)).image_of_continuousOn
          (e.continuousOn_symm.mono (hcb_sub.trans Set.inter_subset_left))
      · refine mem_interior.mpr ⟨e.source ∩ e ⁻¹' Metric.ball (e x) (r / 2), ?_,
          e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball,
          ⟨hx_src, Metric.mem_ball_self (half_pos hr_pos)⟩⟩
        intro q hq
        exact ⟨e q, Metric.ball_subset_closedBall hq.2, e.left_inv hq.1⟩
      · rintro _ ⟨u, hu, rfl⟩
        exact (hcb_sub hu).2
    · exact ⟨∅, fun h => False.elim (hx h)⟩
  choose C_x hC_x using hex
  have hcov : K ⊆ ⋃ x ∈ K, interior (C_x x) := fun x hx =>
    Set.mem_iUnion₂.mpr ⟨x, hx, (hC_x x hx).2.1⟩
  obtain ⟨t, ht_K, ht_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun x _ => isOpen_interior (s := C_x x)) hcov
  let s : Finset M := ht_fin.toFinset
  refine ⟨⋃ x ∈ s, C_x x, s.isCompact_biUnion fun x hx =>
      (hC_x x (ht_K (ht_fin.mem_toFinset.mp hx))).1, ?_, ?_⟩
  · intro y hy
    rcases Set.mem_iUnion₂.mp (hs_cov hy) with ⟨x, hx_t, hy_int⟩
    exact interior_mono (Set.subset_biUnion_of_mem (ht_fin.mem_toFinset.mpr hx_t)) hy_int
  · exact Set.iUnion₂_subset fun x hx => (hC_x x (ht_K (ht_fin.mem_toFinset.mp hx))).2.2

set_option maxHeartbeats 800000 in
/-- **Unconditional Existence of `CompactSubmanifoldTube n M K`** for ANY compact subset `K` of ANY
nonempty smooth metrizable `n`-manifold `M`! -/
theorem exists_compactSubmanifoldTube {n : ℕ} {M : Type*} [MetricSpace M] [Nonempty M]
    [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {K : Set M} (hK : IsCompact K) :
    Nonempty (CompactSubmanifoldTube n M K) := by
  classical
  -- Step 1: Compact-neighborhood smooth Euclidean embedding `Φ : M → Euc N` on `U₀ ⊇ K`.
  obtain ⟨N, U₀, Φ, hU₀_open, hKU₀, hΦ_sm, hΦ_inj, hΦ_imm⟩ :=
    exists_compact_smooth_embedding_euc (n := n) hK
  -- Step 2: Intrinsic smooth orthogonal projection `P_tan p` onto `T_p Φ(M)` on `U₀`.
  let P_tan : M → (Euc N →L[ℝ] Euc N) := fun p =>
    orthoProjOfInj (fderiv ℝ (Φ ∘ (chartAt (Euc n) p).symm) ((chartAt (Euc n) p) p))
  have hP_eq : ∀ p ∈ U₀, ∀ (e : OpenPartialHomeomorph M (Euc n)),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M → p ∈ e.source →
      P_tan p = orthoProjOfInj (fderiv ℝ (Φ ∘ e.symm) (e p)) := by
    intro p hpU e he_max hp_src
    have hch := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc n)) (n := ∞) p
    exact orthoProjOfInj_eq_of_range_eq
      (hΦ_imm p hpU _ hch (mem_chart_source (Euc n) p))
      (hΦ_imm p hpU e he_max hp_src)
      (chartTangentSubspace_eq hΦ_sm hch he_max (mem_chart_source (Euc n) p) hp_src)
  have hP_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N →L[ℝ] Euc N)) ∞ P_tan U₀ := by
    intro p hpU
    let e := chartAt (Euc n) p
    have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc n)) (n := ∞) p
    have hp_src : p ∈ e.source := mem_chart_source (Euc n) p
    have hO : IsOpen (U₀ ∩ e.source) := hU₀_open.inter e.open_source
    have hev : P_tan =ᶠ[𝓝 p] fun q => orthoProjOfInj (fderiv ℝ (Φ ∘ e.symm) (e q)) := by
      filter_upwards [hO.mem_nhds ⟨hpU, hp_src⟩] with q hq
      exact hP_eq q hq.1 e he_max hq.2
    have hΦe_cd : ContDiffAt ℝ ∞ (Φ ∘ e.symm) (e p) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N)) ∞ (Φ ∘ e.symm) (e p) :=
        (hΦ_sm (e.symm (e p))).comp (e p)
          ((contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hp_src)))
      exact contMDiffAt_iff_contDiffAt.mp h1
    have hproj_cd : ContDiffAt ℝ ∞ (fun u => orthoProjOfInj (fderiv ℝ (Φ ∘ e.symm) u)) (e p) :=
      contDiffAt_orthoProjOfInj (hΦe_cd.fderiv_right (m := ∞) (by simp)) (hΦ_imm p hpU e he_max hp_src)
    have hcomp_at : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc N →L[ℝ] Euc N)) ∞
        (fun q => orthoProjOfInj (fderiv ℝ (Φ ∘ e.symm) (e q))) p :=
      hproj_cd.contMDiffAt.comp p
        ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hp_src))
    exact (hcomp_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  -- Step 3: Build compact neighborhood `K₁` of `K` inside `U₀`.
  obtain ⟨K₁, hK₁_cpt, hK_int₁, hK₁_U₀⟩ :=
    exists_compact_nhd_subset (n := n) hK hU₀_open hKU₀
  -- Step 4: At every `x ∈ K₁`, extract local normal-projection retraction!
  choose e_x V_x δ_x π_x he_x hVx_open hxVx hVx_sub hδx_pos hπx_sm hπx_orth hπx_uniq using
    fun x (hx : x ∈ K₁) => exists_local_normal_proj_manifold hU₀_open hΦ_sm hΦ_imm (hK₁_U₀ hx)
  -- Step 5: Nearest-point uniqueness & interiority on `K₁` for `z` near `Φ '' K`!
  have hmin_orth : ∀ (z : Euc N) (p : M), p ∈ interior K₁ →
      (∀ q ∈ K₁, ‖z - Φ p‖ ≤ ‖z - Φ q‖) →
      ∀ (e : OpenPartialHomeomorph M (Euc n)),
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M → p ∈ e.source →
        ∀ v : Euc n, ⟪z - Φ p, fderiv ℝ (Φ ∘ e.symm) (e p) v⟫ = 0 :=
    fun _ _ hp_int hmin e he_max hp_src v =>
      minimizer_normal_orthog hΦ_sm hp_int hmin e he_max hp_src v
  -- Now obtain uniform tube radius `ε > 0` around `Φ '' K` via `exists_tube_radius_of_local_proj`!
  obtain ⟨ε, hε_pos, htube⟩ :=
    exists_tube_radius_of_local_proj hK hK₁_cpt hK_int₁ hK₁_U₀ hΦ_sm.continuous hΦ_inj
      V_x δ_x hVx_open hxVx hδx_pos
  -- Step 6: Build `W`, `U₁`, and canonical global `π : Euc N → M`!
  let W : Set (Euc N) := ⋃ p₀ ∈ K, Metric.ball (Φ p₀) ε
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  let U₁ : Set M := interior K₁ ∩ Φ ⁻¹' W
  have hU₁_open : IsOpen U₁ := isOpen_interior.inter (hW_open.preimage hΦ_sm.continuous)
  have hKU₁ : K ⊆ U₁ := fun p hp =>
    ⟨hK_int₁ hp, Set.mem_iUnion₂.mpr ⟨p, hp, Metric.mem_ball_self hε_pos⟩⟩
  have hU₁_U₀ : U₁ ⊆ U₀ := fun p hp => hK₁_U₀ (interior_subset hp.1)
  have hΦU₁_W : Φ '' U₁ ⊆ W := by rintro _ ⟨p, hp, rfl⟩; exact hp.2
  -- For every `z ∈ W`, `p ↦ ‖z - Φ p‖` attains its minimum on compact `K₁`.
  have hmin_ex : ∀ z : Euc N, z ∈ W → ∃ p ∈ K₁, ∀ q ∈ K₁, ‖z - Φ p‖ ≤ ‖z - Φ q‖ := by
    intro z hzW
    rcases Set.mem_iUnion₂.mp hzW with ⟨p₀, hp₀K, _⟩
    have hK₁_ne : K₁.Nonempty := ⟨p₀, interior_subset (hK_int₁ hp₀K)⟩
    have hcont : ContinuousOn (fun q : M => ‖z - Φ q‖) K₁ :=
      (continuous_const.sub hΦ_sm.continuous).norm.continuousOn
    exact hK₁_cpt.exists_isMinOn hK₁_ne hcont
  let π : Euc N → M := fun z =>
    if hz : z ∈ W then (hmin_ex z hz).choose
    else if hK_ne : K.Nonempty then hK_ne.some else Classical.arbitrary M
  have hπ_min_spec : ∀ z (hzW : z ∈ W), π z ∈ K₁ ∧ ∀ q ∈ K₁, ‖z - Φ (π z)‖ ≤ ‖z - Φ q‖ := by
    intro z hzW
    dsimp only [π]
    simp only [hzW, ↓reduceDIte]
    exact (hmin_ex z hzW).choose_spec
  -- Key property 1: for EVERY `z ∈ W`, there exists `x ∈ K₁` with `z ∈ ball (Φ x) (δ_x x)` such that
  -- EVERY minimizer `p ∈ K₁` of `‖z - Φ ·‖` lies in `interior K₁ ∩ V_x x` and equals `π_x x z`!
  have hmin_unique : ∀ z ∈ W, ∃ (x : M) (hx : x ∈ K₁),
      z ∈ Metric.ball (Φ x) (δ_x x hx) ∧
      π z ∈ interior K₁ ∧
      π z ∈ V_x x hx ∧
      ∀ p ∈ K₁, (∀ q ∈ K₁, ‖z - Φ p‖ ≤ ‖z - Φ q‖) → p = π_x x hx z := by
    intro z hzW
    rcases Set.mem_iUnion₂.mp hzW with ⟨p₀, hp₀K, hz_ball⟩
    obtain ⟨x, hxK₁, hz_bx, hmin_prop⟩ :=
      htube p₀ hp₀K z (by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball)
    have hπz := hπ_min_spec z hzW
    have hπz_in := hmin_prop (π z) hπz.1 hπz.2
    refine ⟨x, hxK₁, hz_bx, hπz_in.1, hπz_in.2, fun p hpK₁ hpmin => ?_⟩
    have hp_in := hmin_prop p hpK₁ hpmin
    have horth := hmin_orth z p hp_in.1 hpmin (e_x x hxK₁) (he_x x hxK₁) (hVx_sub x hxK₁ hp_in.2).2
    exact hπx_uniq x hxK₁ p hp_in.2 z hz_bx horth
  -- Key property 2: `π` is continuous on `W` (unique minimizer on compact `K₁`!).
  have hπ_contOn : ContinuousOn π W := by
    intro z hzW
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro r hr
    by_contra hno
    push Not at hno
    choose zseq hzW_seq hz_close hπ_far using fun k : ℕ =>
      hno (1 / ((k : ℝ) + 1)) (by positivity)
    have hz_tend : Tendsto zseq atTop (𝓝 z) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hη
      refine ⟨N₀, fun k hk => ?_⟩
      have hle : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hk 1
      linarith [hz_close k]
    obtain ⟨q, hqK₁, φ, hφ_mono, hφ_tend⟩ :=
      hK₁_cpt.tendsto_subseq (fun k => (hπ_min_spec (zseq k) (hzW_seq k)).1)
    have hq_min : ∀ y ∈ K₁, ‖z - Φ q‖ ≤ ‖z - Φ y‖ := by
      intro y hyK₁
      have hl : Tendsto (fun k => ‖zseq (φ k) - Φ (π (zseq (φ k)))‖) atTop (𝓝 ‖z - Φ q‖) :=
        ((hz_tend.comp hφ_mono.tendsto_atTop).sub ((hΦ_sm.continuous.tendsto q).comp hφ_tend)).norm
      have hr' : Tendsto (fun k => ‖zseq (φ k) - Φ y‖) atTop (𝓝 ‖z - Φ y‖) :=
        ((hz_tend.comp hφ_mono.tendsto_atTop).sub tendsto_const_nhds).norm
      exact le_of_tendsto_of_tendsto' hl hr' fun k =>
        (hπ_min_spec (zseq (φ k)) (hzW_seq (φ k))).2 y hyK₁
    obtain ⟨x, hxK₁, _, _, _, huniq⟩ := hmin_unique z hzW
    have hq_eq : q = π z := by
      have h1 := huniq q hqK₁ hq_min
      have h2 := huniq (π z) (hπ_min_spec z hzW).1 (hπ_min_spec z hzW).2
      exact h1.trans h2.symm
    subst hq_eq
    rcases Filter.eventually_atTop.mp (hφ_tend.eventually (Metric.ball_mem_nhds (π z) hr)) with ⟨k, hk⟩
    have hlt : dist (π (zseq (φ k))) (π z) < r := Metric.mem_ball.mp (hk k le_rfl)
    linarith [hπ_far (φ k)]
  -- Key property 3: `π` agrees locally near every `z ∈ W` with `π_x x hx`, hence `π` is `C^∞` on `W`!
  have hπ_sm : ContMDiffOn (𝓘(ℝ, Euc N)) (𝓘(ℝ, Euc n)) ∞ π W := by
    intro z hzW
    obtain ⟨x, hxK₁, hz_bx, hπz_int, hπz_Vx, _⟩ := hmin_unique z hzW
    have hO_M : IsOpen (interior K₁ ∩ V_x x hxK₁) := isOpen_interior.inter (hVx_open x hxK₁)
    have hπ_at : ContinuousAt π z := hπ_contOn.continuousAt (hW_open.mem_nhds hzW)
    have hN_nhds : W ∩ Metric.ball (Φ x) (δ_x x hxK₁) ∩ π ⁻¹' (interior K₁ ∩ V_x x hxK₁) ∈ 𝓝 z :=
      Filter.inter_mem
        (Filter.inter_mem (hW_open.mem_nhds hzW) (Metric.isOpen_ball.mem_nhds hz_bx))
        (hπ_at.preimage_mem_nhds (hO_M.mem_nhds ⟨hπz_int, hπz_Vx⟩))
    have hev : π =ᶠ[𝓝 z] π_x x hxK₁ := by
      filter_upwards [hN_nhds] with z' hz'
      have horth := hmin_orth z' (π z') hz'.2.1 (hπ_min_spec z' hz'.1.1).2
        (e_x x hxK₁) (he_x x hxK₁) (hVx_sub x hxK₁ hz'.2.2).2
      exact hπx_uniq x hxK₁ (π z') hz'.2.2 z' hz'.1.2 horth
    have hπx_at : ContMDiffAt (𝓘(ℝ, Euc N)) (𝓘(ℝ, Euc n)) ∞ (π_x x hxK₁) z :=
      (hπx_sm x hxK₁).contMDiffAt (Metric.isOpen_ball.mem_nhds hz_bx)
    exact (hπx_at.congr_of_eventuallyEq hev).contMDiffWithinAt
  -- Key property 4: `π z ∈ U₀`, `π (Φ p) = p`, global normal orthogonality, and `π (Φ p + w) = p`!
  have hπ_U₀ : ∀ z ∈ W, π z ∈ U₀ := fun z hzW => hK₁_U₀ (hπ_min_spec z hzW).1
  have hπ_comp : ∀ p ∈ U₁, π (Φ p) = p := by
    intro p hpU₁
    have hmin := (hπ_min_spec (Φ p) hpU₁.2).2 p (interior_subset hpU₁.1)
    rw [sub_self, norm_zero] at hmin
    have h0 : ‖Φ p - Φ (π (Φ p))‖ = 0 := le_antisymm hmin (norm_nonneg _)
    have hΦeq : Φ (π (Φ p)) = Φ p := (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
    exact hΦ_inj (π (Φ p)) (hπ_U₀ (Φ p) hpU₁.2) p hΦeq
  have hπ_orth_all : ∀ z ∈ W, ∀ (e : OpenPartialHomeomorph M (Euc n)),
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M → π z ∈ e.source →
      ∀ v : Euc n, ⟪z - Φ (π z), fderiv ℝ (Φ ∘ e.symm) (e (π z)) v⟫ = 0 := by
    intro z hzW e he_max hπ_src v
    obtain ⟨_, _, _, hπz_int, _, _⟩ := hmin_unique z hzW
    exact hmin_orth z (π z) hπz_int (hπ_min_spec z hzW).2 e he_max hπ_src v
  have hπ_add_normal : ∀ p ∈ U₁, ∃ r > 0, ∀ w : Euc N, ‖w‖ < r →
      P_tan p w = 0 → Φ p + w ∈ W ∧ π (Φ p + w) = p := by
    intro p hpU₁
    have hzW : Φ p ∈ W := hpU₁.2
    obtain ⟨x, hxK₁, hΦp_bx, hπp_int, hπp_Vx, _⟩ := hmin_unique (Φ p) hzW
    rw [hπ_comp p hpU₁] at hπp_int hπp_Vx
    have hO_M : IsOpen (interior K₁ ∩ V_x x hxK₁) := isOpen_interior.inter (hVx_open x hxK₁)
    have hπ_at : ContinuousAt π (Φ p) := hπ_contOn.continuousAt (hW_open.mem_nhds hzW)
    have hN_nhds : W ∩ Metric.ball (Φ x) (δ_x x hxK₁) ∩ π ⁻¹' (interior K₁ ∩ V_x x hxK₁) ∈ 𝓝 (Φ p) :=
      Filter.inter_mem
        (Filter.inter_mem (hW_open.mem_nhds hzW) (Metric.isOpen_ball.mem_nhds hΦp_bx))
        (hπ_at.preimage_mem_nhds (by rw [hπ_comp p hpU₁]; exact hO_M.mem_nhds ⟨hπp_int, hπp_Vx⟩))
    rcases Metric.mem_nhds_iff.mp hN_nhds with ⟨r, hr_pos, hr_sub⟩
    refine ⟨r, hr_pos, fun w hw_norm hPw0 => ?_⟩
    have hmem : Φ p + w ∈ W ∩ Metric.ball (Φ x) (δ_x x hxK₁) ∩ π ⁻¹' (interior K₁ ∩ V_x x hxK₁) := by
      apply hr_sub
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw_norm
    refine ⟨hmem.1.1, ?_⟩
    -- Both `π (Φ p + w)` and `p` lie in `V_x x hxK₁` and satisfy normal orthogonality at `Φ p + w`!
    have hπ_eq1 : π (Φ p + w) = π_x x hxK₁ (Φ p + w) := by
      have horth := hmin_orth (Φ p + w) (π (Φ p + w)) hmem.2.1 (hπ_min_spec _ hmem.1.1).2
        (e_x x hxK₁) (he_x x hxK₁) (hVx_sub x hxK₁ hmem.2.2).2
      exact hπx_uniq x hxK₁ (π (Φ p + w)) hmem.2.2 (Φ p + w) hmem.1.2 horth
    have hp_eq2 : p = π_x x hxK₁ (Φ p + w) := by
      have hp_src : p ∈ (e_x x hxK₁).source := (hVx_sub x hxK₁ hπp_Vx).2
      have hpU₀ : p ∈ U₀ := hU₁_U₀ hpU₁
      have hP_ch := hP_eq p hpU₀ (e_x x hxK₁) (he_x x hxK₁) hp_src
      have himm := hΦ_imm p hpU₀ (e_x x hxK₁) (he_x x hxK₁) hp_src
      refine hπx_uniq x hxK₁ p hπp_Vx (Φ p + w) hmem.1.2 fun v => ?_
      rw [add_sub_cancel_left]
      have hsub := orthoProjOfInj_sub_orthog himm w v
      rw [← hP_ch, hPw0, sub_zero] at hsub
      exact hsub
    exact hπ_eq1.trans hp_eq2.symm
  exact ⟨{
    N := N
    Φ := Φ
    U₀ := U₀
    U₁ := U₁
    W := W
    π := π
    P_tan := P_tan
    isOpen_U₀ := hU₀_open
    isOpen_U₁ := hU₁_open
    K_subset_U₁ := hKU₁
    U₁_subset_U₀ := hU₁_U₀
    isOpen_W := hW_open
    Φ_U₁_subset_W := hΦU₁_W
    contMDiff_Φ := hΦ_sm
    injOn_Φ := hΦ_inj
    immersion_Φ := hΦ_imm
    contMDiffOn_π := hπ_sm
    π_mapsTo_U₀ := hπ_U₀
    π_comp_Φ := hπ_comp
    π_normal_orthog := hπ_orth_all
    contMDiffOn_P_tan := hP_sm
    P_tan_eq_chart := hP_eq
    π_add_normal_eq_self := hπ_add_normal }⟩

/-- **Exact Tangent Derivative of the Normal Tubular Exponential Map**:
For ANY `T : CompactSubmanifoldTube M K`, ANY `p ∈ T.U₁`, and ANY maximal-atlas chart `e` at `p`,
the map `E(v) := e (T.π (T.Φ p + v))` is `C^∞` near `0 : Euc N`, and its Fréchet derivative at `0`
1. sends every tangent vector `D(T.Φ ∘ e.symm)(e p) h ↦ h` (left inverse of `DΦ_p`!), AND
2. annihilates every normal vector `w` with `T.P_tan p w = 0`! -/
theorem CompactSubmanifoldTube.tubular_exp_fderiv
    {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓘(ℝ, Euc n)) ∞ M] {K : Set M}
    (T : CompactSubmanifoldTube n M K)
    {p : M} (hp : p ∈ T.U₁)
    {e : OpenPartialHomeomorph M (Euc n)}
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (hp_src : p ∈ e.source) :
    ContDiffAt ℝ ∞ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0 ∧
    (∀ h : Euc n,
      fderiv ℝ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0
        (fderiv ℝ (T.Φ ∘ e.symm) (e p) h) = h) ∧
    (∀ w : Euc T.N, T.P_tan p w = 0 →
      fderiv ℝ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0 w = 0) := by
  have hΦp_W : T.Φ p ∈ T.W := T.Φ_U₁_subset_W ⟨p, hp, rfl⟩
  have hπ_at : ContMDiffAt (𝓘(ℝ, Euc T.N)) (𝓘(ℝ, Euc n)) ∞ T.π (T.Φ p) :=
    T.contMDiffOn_π.contMDiffAt (T.isOpen_W.mem_nhds hΦp_W)
  have he_at : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e (T.π (T.Φ p)) := by
    rw [T.π_comp_Φ p hp]
    exact (contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hp_src)
  have hcomp_at : ContDiffAt ℝ ∞ (fun z : Euc T.N => e (T.π z)) (T.Φ p) :=
    contMDiffAt_iff_contDiffAt.mp (he_at.comp (T.Φ p) hπ_at)
  have hE_cd : ContDiffAt ℝ ∞ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0 := by
    have htr : ContDiffAt ℝ ∞ (fun v : Euc T.N => T.Φ p + v) 0 := contDiffAt_const.add contDiffAt_id
    have hcomp_at0 : ContDiffAt ℝ ∞ (fun z : Euc T.N => e (T.π z)) (T.Φ p + 0) := by
      simpa [add_zero] using hcomp_at
    exact hcomp_at0.comp (0 : Euc T.N) htr
  have hE_diff : DifferentiableAt ℝ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0 :=
    hE_cd.differentiableAt (by simp)
  refine ⟨hE_cd, ?_, ?_⟩
  · -- Tangent direction: `(e ∘ π ∘ Φ ∘ e.symm) = id` near `e p`!
    intro h
    have hΦe_cd : ContDiffAt ℝ ∞ (T.Φ ∘ e.symm) (e p) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc T.N)) ∞ (T.Φ ∘ e.symm) (e p) :=
        (T.contMDiff_Φ (e.symm (e p))).comp (e p)
          ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hp_src)))
      exact contMDiffAt_iff_contDiffAt.mp h1
    have hΦe_diff : DifferentiableAt ℝ (T.Φ ∘ e.symm) (e p) := hΦe_cd.differentiableAt (by simp)
    have hsub_fd : HasFDerivAt (fun u : Euc n => (T.Φ ∘ e.symm) u - T.Φ p)
        (fderiv ℝ (T.Φ ∘ e.symm) (e p)) (e p) :=
      hΦe_diff.hasFDerivAt.sub_const (T.Φ p)
    have h0_eq : (T.Φ ∘ e.symm) (e p) - T.Φ p = 0 := by
      simp [Function.comp_apply, e.left_inv hp_src]
    have hE_at : HasFDerivAt (fun v : Euc T.N => e (T.π (T.Φ p + v)))
        (fderiv ℝ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0) ((T.Φ ∘ e.symm) (e p) - T.Φ p) :=
      h0_eq.symm ▸ hE_diff.hasFDerivAt
    have hchain : HasFDerivAt
        ((fun v : Euc T.N => e (T.π (T.Φ p + v))) ∘ (fun u : Euc n => (T.Φ ∘ e.symm) u - T.Φ p))
        ((fderiv ℝ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0).comp
          (fderiv ℝ (T.Φ ∘ e.symm) (e p))) (e p) :=
      hE_at.comp (e p) hsub_fd
    have hev_id : (fun u : Euc n => e (T.π (T.Φ p + ((T.Φ ∘ e.symm) u - T.Φ p)))) =ᶠ[𝓝 (e p)] id := by
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' T.U₁) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target T.isOpen_U₁
      have hmem : e p ∈ e.target ∩ e.symm ⁻¹' T.U₁ :=
        ⟨e.map_source hp_src, by simpa [e.left_inv hp_src] using hp⟩
      filter_upwards [hO.mem_nhds hmem] with u hu
      change e (T.π (T.Φ p + (T.Φ (e.symm u) - T.Φ p))) = u
      rw [add_sub_cancel, T.π_comp_Φ (e.symm u) hu.2, e.right_inv hu.1]
    have hEq := hchain.unique ((hasFDerivAt_id (e p)).congr_of_eventuallyEq hev_id)
    exact congrArg (fun L : Euc n →L[ℝ] Euc n => L h) hEq
  · -- Normal direction: `π (Φ p + t • w) = p` identically for small `t`!
    intro w hPw0
    obtain ⟨r, hr_pos, hr_eq⟩ := T.π_add_normal_eq_self p hp
    have hray_deriv : HasDerivAt (fun t : ℝ => e (T.π (T.Φ p + t • w)))
        (fderiv ℝ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0 w) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
      have h2 : HasFDerivAt (fun v : Euc T.N => e (T.π (T.Φ p + v)))
          (fderiv ℝ (fun v : Euc T.N => e (T.π (T.Φ p + v))) 0) ((0 : ℝ) • w) := by
        simpa using hE_diff.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hray_const : (fun t : ℝ => e (T.π (T.Φ p + t • w))) =ᶠ[𝓝 (0 : ℝ)] fun _ => e p := by
      have hcont : Continuous (fun t : ℝ => ‖t • w‖) := (continuous_id.smul continuous_const).norm
      have hopen : IsOpen {t : ℝ | ‖t • w‖ < r} := isOpen_lt hcont continuous_const
      have h0 : (0 : ℝ) ∈ {t : ℝ | ‖t • w‖ < r} := by simp [hr_pos]
      filter_upwards [hopen.mem_nhds h0] with t ht
      have hPtw : T.P_tan p (t • w) = 0 := by rw [map_smul, hPw0, smul_zero]
      rw [(hr_eq (t • w) ht hPtw).2]
    have h0_deriv : HasDerivAt (fun t : ℝ => e (T.π (T.Φ p + t • w))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (e p)).congr_of_eventuallyEq hray_const
    exact hray_deriv.unique h0_deriv

end NormalTubularRetraction

/-! ## Part 4 — Concrete Non-Vacuity Witness on Compact Ball in `Euc 4` -/

section NonVacuityTube

/-- Concrete non-vacuity sanity check: `exists_compactSubmanifoldTube` inhabits a genuine
`CompactSubmanifoldTube (Euc 4) (Metric.closedBall 0 1)` with nontrivial tubular retraction and
exact tangent derivative! -/
theorem nonvacuity_compactSubmanifoldTube_euc4 :
    ∃ T : CompactSubmanifoldTube 4 (Euc 4) (Metric.closedBall (0 : Euc 4) 1),
      (∀ p ∈ Metric.closedBall (0 : Euc 4) 1, T.π (T.Φ p) = p) ∧
      (∀ h : Euc 4,
        fderiv ℝ (fun v : Euc T.N => T.π (T.Φ 0 + v)) 0
          (fderiv ℝ T.Φ 0 h) = h) := by
  obtain ⟨T⟩ := exists_compactSubmanifoldTube (n := 4) (M := Euc 4)
    (isCompact_closedBall (0 : Euc 4) 1)
  have h0_mem : (0 : Euc 4) ∈ T.U₁ := T.K_subset_U₁ (Metric.mem_closedBall_self zero_le_one)
  have hchart := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc 4)) (n := ∞) (0 : Euc 4)
  have hfd := (T.tubular_exp_fderiv h0_mem hchart (mem_chart_source (Euc 4) (0 : Euc 4))).2.1
  refine ⟨T, fun p hp => T.π_comp_Φ p (T.K_subset_U₁ hp), fun h => ?_⟩
  simpa using hfd h

end NonVacuityTube

end Poincare4DModern.DiffTop

