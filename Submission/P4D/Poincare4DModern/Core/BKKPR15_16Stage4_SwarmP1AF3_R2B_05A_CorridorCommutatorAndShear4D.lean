import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_04A_FingerSlitDiffeo4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module R2B_05A: Vertical-Corridor Commutator/Annulus Caps & 2D Shear/Rotation Engines
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_05A_CorridorCommutatorAndShear4D`)

Provides the exact elementary geometric engines needed to discharge `03D2B2`'s `c = 0` vertical-corridor
condition (`hVert : ∀ p ∈ parabLens2D, f_core p ∈ K_MB → ∀ τ ∈ Icc 0 1, f_core (γ₀ p τ) ∉ K_bB`) in
ONE simultaneous cut-and-cap pass from a `K_bB`-clear raw Whitney disc `W_raw`:

1. **`r2b_exists_distinct_x_shear_parabLens2D`**:
   For ANY finite set `P ⊆ parabLensInt2D`, constructs a global `SmoothEucDiffeo 2` fixing a
   neighborhood of `parabLensBdry2D` and all of `parabLens2Dᶜ` (hence mapping `parabLens2D` onto
   `parabLens2D`) such that `fun p => (ψ.toEquiv p) 0` is injective on `P` (pairwise distinct
   `x`-coordinates!).
2. **`r2b_exists_local_rot_diffeo_2d`**:
   Explicit closed-form norm-preserving `SmoothEucDiffeo 2` supported in `ball p₀ (2 * r₀)` that
   rigidly rotates `closedBall p₀ r₀` around `p₀` by any angle `θ` (aligning the `K_bB`-clear arc
   of a punctured-torus meridian circle to the bottom edge of a cut-out square!).
3. **`r2b_corridor_cylinder_commutator_cap_sq`**:
   Zero-singularity closed-form commutator cap `G` on `r2bUnitSq = [-1, 1]²` built from `F_cyl`
   (disjoint from `K_MB`, avoiding `K_bB` on `|x| ≤ δ_x ∨ x = π`) and `D_μ` (disjoint from `K_bB`),
   matching `F_cyl ∘ p_in` on `∂([-1, 1]²)` and satisfying internal `hVert` on ALL vertical lines
   of `[-1, 1]²`!
4. **`r2b_corridor_annulus_cap_sq`**:
   Closed-form annulus-plus-meridian cap `G` on `r2bUnitSq` built from `H_slide` (disjoint from
   `K_MB`, avoiding `K_bB` along the bottom segment `[-δ_bot, δ_bot] × {-1}`) and `D_base`
   (disjoint from `K_bB`), satisfying internal `hVert` on ALL vertical lines of `[-1, 1]²`!
5. **`r2b_parabLens_sq_cut_and_cap_vert_corridor`**:
   Simultaneous square cut-and-cap on `parabLens2D` along pairwise-disjoint vertical strips,
   turning a `K_bB`-clear background map `f` + per-hit internal-`hVert` square caps `G a` directly
   into a continuous `f'` on `parabLens2D` satisfying literal `03D2B2` `hVert`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: 2D `parabLens2D` Distinct-`x` Shear & Local Rigid Rotation Diffeomorphisms -/

section PlanarDiffeos

/-- **Distinct-`x` Interior Shear on `parabLens2D` (`r2b_exists_distinct_x_shear_parabLens2D`)**:
Given ANY finite set `P ⊆ parabLensInt2D`, constructs a smooth `ψ : SmoothEucDiffeo 2` and a
collar margin `δ_bdry > 0` such that:
- `ψ` fixes `Metric.thickening δ_bdry parabLensBdry2D` and `parabLens2Dᶜ` pointwise,
- `ψ` maps `parabLens2D` onto `parabLens2D` and `parabLensInt2D` onto `parabLensInt2D`, and
- all points of `ψ.toEquiv '' P` have pairwise distinct `x`-coordinates! -/
theorem r2b_exists_distinct_x_shear_parabLens2D
    {P : Set (Euc 2)} (hP_fin : P.Finite) (hP_int : P ⊆ parabLensInt2D) :
    ∃ (δ_bdry : ℝ) (ψ : SmoothEucDiffeo 2),
      0 < δ_bdry ∧
      (∀ z : Euc 2, z ∈ Metric.thickening δ_bdry parabLensBdry2D ∨ z ∉ parabLens2D → ψ.toEquiv z = z) ∧
      (∀ z : Euc 2, z ∈ parabLens2D ↔ ψ.toEquiv z ∈ parabLens2D) ∧
      (∀ z : Euc 2, z ∈ parabLensInt2D ↔ ψ.toEquiv z ∈ parabLensInt2D) ∧
      Set.InjOn (fun p : Euc 2 => (ψ.toEquiv p) 0) P := by
  classical
  let margins : Finset ℝ := insert 1 (hP_fin.toFinset.image fun p : Euc 2 =>
    min (p 1 - (p 0 ^ 2 - 1)) ((1 - p 0 ^ 2) - p 1))
  let m0 : ℝ := margins.min' (Finset.insert_nonempty _ _)
  have hm0_pos : 0 < m0 := by
    dsimp only [m0]; rw [Finset.lt_min'_iff]; intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hv' with ⟨p, hp, rfl⟩
      have hpi := hP_int (hP_fin.mem_toFinset.mp hp)
      exact lt_min (by linarith [hpi.2.1]) (by linarith [hpi.2.2])
  have hm0_le : ∀ p ∈ P, m0 ≤ p 1 - (p 0 ^ 2 - 1) ∧ m0 ≤ (1 - p 0 ^ 2) - p 1 := fun p hp => by
    have hle : m0 ≤ min (p 1 - (p 0 ^ 2 - 1)) ((1 - p 0 ^ 2) - p 1) :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨p, hP_fin.mem_toFinset.mpr hp, rfl⟩))
    exact ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩
  let hLo : Euc 2 → ℝ := fun z => z 1 - (z 0 ^ 2 - 1)
  let hHi : Euc 2 → ℝ := fun z => (1 - z 0 ^ 2) - z 1
  let χ : Euc 2 → ℝ := fun z =>
    v0Bump1D (m0 / 4) (m0 / 2) (hLo z) * v0Bump1D (m0 / 4) (m0 / 2) (hHi z)
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let V : Euc 2 → Euc 2 := fun z => (χ z * z 1) • e0
  have hhLo_cd : ContDiff ℝ ∞ hLo :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).sub contDiff_const)
  have hhHi_cd : ContDiff ℝ ∞ hHi :=
    (contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hχ_cd : ContDiff ℝ ∞ χ :=
    ((contDiff_v0Bump1D _ _).comp hhLo_cd).mul ((contDiff_v0Bump1D _ _).comp hhHi_cd)
  have hV_cd : ContDiff ℝ ∞ V :=
    (hχ_cd.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).smul contDiff_const
  let U_act : Set (Euc 2) := {z : Euc 2 | m0 / 4 < hLo z ∧ m0 / 4 < hHi z}
  have hUact_sub_int : U_act ⊆ parabLensInt2D := fun z hz => by
    have h1 : z 0 ^ 2 - 1 < z 1 := by dsimp only [U_act, hLo] at hz; linarith [hz.1, hm0_pos]
    have h2 : z 1 < 1 - z 0 ^ 2 := by dsimp only [U_act, hHi] at hz; linarith [hz.2, hm0_pos]
    have hsq : z 0 ^ 2 < 1 := by linarith
    have habs : |z 0| < 1 := by rw [← sq_abs] at hsq; nlinarith [abs_nonneg (z 0)]
    exact ⟨habs, h1, h2⟩
  have hV_zero_out : ∀ z : Euc 2, z ∉ U_act → V z = 0 := fun z hz => by
    have hor : hLo z ≤ m0 / 4 ∨ hHi z ≤ m0 / 4 := by
      by_cases h1 : m0 / 4 < hLo z
      · right; exact not_lt.mp fun h2 => hz ⟨h1, h2⟩
      · left; exact not_lt.mp h1
    have hχ0 : χ z = 0 := by
      dsimp only [χ]
      rcases hor with h1 | h2
      · rw [v0Bump1D_zero (by linarith) h1, zero_mul]
      · rw [v0Bump1D_zero (by linarith) h2, mul_zero]
    dsimp only [V]; rw [hχ0, zero_mul, zero_smul]
  have hV_zero_4 : ∀ z : Euc 2, (4 : ℝ) ≤ ‖z‖ → V z = 0 := fun z hz => by
    apply hV_zero_out
    intro hU
    have hmem := hUact_sub_int hU
    have hsq : ‖z‖ ^ 2 ≤ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hz0 : z 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hmem.1, abs_nonneg (z 0)]
      have hz1 : |z 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [hmem.2.1, sq_nonneg (z 0)],
        by nlinarith [hmem.2.2, sq_nonneg (z 0)]⟩
      have hz1sq : z 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
      linarith
    nlinarith [norm_nonneg z]
  obtain ⟨c₀, hc₀_pos, hmk⟩ := v0_exists_compact_step_diffeo V hV_cd (by norm_num : (0 : ℝ) < 4) hV_zero_4
  -- Avoid the finitely many slopes `-(p 0 - q 0) / (p 1 - q 1)` for distinct `p, q ∈ P`:
  let P_fs := hP_fin.toFinset
  let badC : Finset ℝ :=
    (P_fs ×ˢ P_fs).image fun pq : Euc 2 × Euc 2 => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)
  obtain ⟨c, hc_Ioo, hc_not_bad⟩ := ((Set.Ioo_infinite hc₀_pos).sdiff badC.finite_toSet).nonempty
  obtain ⟨ψ, hψ⟩ := hmk c hc_Ioo.1.le hc_Ioo.2.le
  -- Find `δ_bdry > 0` keeping `thickening δ_bdry parabLensBdry2D` disjoint from `U_act`:
  have hU_compl_open : IsOpen ({z : Euc 2 | hLo z < m0 / 4 ∨ hHi z < m0 / 4}) :=
    (isOpen_lt hhLo_cd.continuous continuous_const).union (isOpen_lt hhHi_cd.continuous continuous_const)
  have hBdry_sub : parabLensBdry2D ⊆ {z : Euc 2 | hLo z < m0 / 4 ∨ hHi z < m0 / 4} := fun z hz => by
    rcases hz.2 with hlo | hhi
    · left; dsimp only [hLo]; linarith
    · right; dsimp only [hHi]; linarith
  have hBdry_sub_lens : parabLensBdry2D ⊆ parabLens2D := fun z hz => by
    have hsq : z 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hz.1, abs_nonneg (z 0)]
    refine ⟨hz.1, ?_, ?_⟩ <;> rcases hz.2 with h | h <;> linarith
  have hBdry_cl : IsClosed parabLensBdry2D :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      ((isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2).sub continuous_const)).union
        (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
          (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.pow 2))))
  have hBdry_cpt : IsCompact parabLensBdry2D :=
    isCompact_parabLens2D.of_isClosed_subset hBdry_cl hBdry_sub_lens
  obtain ⟨δ_bdry, hδ0, hδ_sub⟩ := hBdry_cpt.exists_thickening_subset_open hU_compl_open hBdry_sub
  have hψ_fix_out : ∀ z : Euc 2, z ∉ U_act → ψ.toEquiv z = z := fun z hz => by
    rw [hψ z, hV_zero_out z hz, smul_zero, add_zero]
  have hψ_fix_cond : ∀ z : Euc 2,
      z ∈ Metric.thickening δ_bdry parabLensBdry2D ∨ z ∉ parabLens2D → ψ.toEquiv z = z := fun z hz => by
    apply hψ_fix_out
    intro hU
    rcases hz with hth | hout
    · rcases hδ_sub hth with h1 | h2
      · linarith [hU.1]
      · linarith [hU.2]
    · exact hout (parabLensInt2D_subset_parabLens2D (hUact_sub_int hU))
  have hψ_mem_U : ∀ z : Euc 2, z ∈ U_act ↔ ψ.toEquiv z ∈ U_act := fun z => by
    constructor
    · intro hz
      by_contra hnot
      have hfix := hψ_fix_out (ψ.toEquiv z) hnot
      exact hnot (by rw [ψ.toEquiv.injective hfix]; exact hz)
    · intro hz
      by_contra hnot
      rw [hψ_fix_out z hnot] at hz
      exact hnot hz
  refine ⟨δ_bdry, ψ, hδ0, hψ_fix_cond, ?_, ?_, ?_⟩
  · intro z; constructor
    · intro hz
      by_cases hU : z ∈ U_act
      · exact parabLensInt2D_subset_parabLens2D (hUact_sub_int ((hψ_mem_U z).mp hU))
      · rwa [hψ_fix_out z hU]
    · intro hz
      by_cases hU : z ∈ U_act
      · exact parabLensInt2D_subset_parabLens2D (hUact_sub_int hU)
      · rwa [hψ_fix_out z hU] at hz
  · intro z; constructor
    · intro hz
      by_cases hU : z ∈ U_act
      · exact hUact_sub_int ((hψ_mem_U z).mp hU)
      · rwa [hψ_fix_out z hU]
    · intro hz
      by_cases hU : z ∈ U_act
      · exact hUact_sub_int hU
      · rwa [hψ_fix_out z hU] at hz
  · intro p hp q hq hEq
    have hχ_one : ∀ r ∈ P, χ r = 1 := fun r hr => by
      dsimp only [χ]
      rw [v0Bump1D_one (by linarith) (by linarith [(hm0_le r hr).1]),
          v0Bump1D_one (by linarith) (by linarith [(hm0_le r hr).2]), mul_one]
    have hcoord : ∀ r ∈ P, (ψ.toEquiv r) 0 = r 0 + c * r 1 := fun r hr => by
      rw [hψ r]; dsimp only [V, e0]; rw [hχ_one r hr, one_mul]; simp
    have hlin : p 0 + c * p 1 = q 0 + c * q 1 := by rw [← hcoord p hp, ← hcoord q hq]; exact hEq
    by_cases hy : p 1 = q 1
    · have hx : p 0 = q 0 := by rw [hy] at hlin; linarith
      ext i; fin_cases i <;> assumption
    · exfalso
      have hne : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr hy
      have hc_eq : c = -(p 0 - q 0) / (p 1 - q 1) := by
        rw [eq_div_iff hne]; linarith
      exact hc_not_bad (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(p, q), Finset.mem_product.mpr ⟨hP_fin.mem_toFinset.mpr hp, hP_fin.mem_toFinset.mpr hq⟩, hc_eq.symm⟩))

/-- Explicit 2D counter-clockwise rotation by angle `φ`. -/
def r2bRot2D (φ : ℝ) (v : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1]

lemma r2bRot2D_norm_sq (φ : ℝ) (v : Euc 2) : ‖r2bRot2D φ v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [r2bRot2D, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have hcs := Real.cos_sq_add_sin_sq φ
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

lemma r2bRot2D_add (φ₁ φ₂ : ℝ) (v : Euc 2) :
    r2bRot2D φ₁ (r2bRot2D φ₂ v) = r2bRot2D (φ₁ + φ₂) v := by
  ext i; fin_cases i <;> simp [r2bRot2D, Real.cos_add, Real.sin_add] <;> ring

lemma r2bRot2D_zero (v : Euc 2) : r2bRot2D 0 v = v := by
  ext i; fin_cases i <;> simp [r2bRot2D]

/-- **Local Rigid Rotation Diffeomorphism in `ℝ²` (`r2b_exists_local_rot_diffeo_2d`)**:
Constructs an explicit closed-form norm-preserving `SmoothEucDiffeo 2` supported in `ball p₀ (2 * r₀)`
that acts as rigid rotation by `θ` around `p₀` on `closedBall p₀ r₀`! -/
theorem r2b_exists_local_rot_diffeo_2d (p₀ : Euc 2) {r₀ : ℝ} (hr₀ : 0 < r₀) (θ : ℝ) :
    ∃ R : SmoothEucDiffeo 2,
      (∀ z : Euc 2, ‖z - p₀‖ ≤ r₀ → R.toEquiv z = p₀ + r2bRot2D θ (z - p₀)) ∧
      (∀ z : Euc 2, 2 * r₀ ≤ ‖z - p₀‖ → R.toEquiv z = z) ∧
      (∀ z : Euc 2, ‖R.toEquiv z - p₀‖ = ‖z - p₀‖) := by
  let β : Euc 2 → ℝ := fun z => 1 - v0Bump1D (r₀ ^ 2) ((2 * r₀) ^ 2) (‖z - p₀‖ ^ 2)
  let mkRot : ℝ → Euc 2 → Euc 2 := fun α z => p₀ + r2bRot2D (α * β z) (z - p₀)
  have hmk_norm : ∀ α z, ‖mkRot α z - p₀‖ = ‖z - p₀‖ := fun α z => by
    dsimp only [mkRot]
    rw [add_sub_cancel_left]
    have hsq := r2bRot2D_norm_sq (α * β z) (z - p₀)
    nlinarith [norm_nonneg (r2bRot2D (α * β z) (z - p₀)), norm_nonneg (z - p₀)]
  have hmk_inv : ∀ α z, mkRot (-α) (mkRot α z) = z := fun α z => by
    have hβ_eq : β (mkRot α z) = β z := by dsimp only [β]; rw [hmk_norm α z]
    dsimp only [mkRot]
    rw [hβ_eq, add_sub_cancel_left, r2bRot2D_add]
    have h0 : -α * β z + α * β z = 0 := by ring
    rw [h0, r2bRot2D_zero, add_sub_cancel]
  have hβ_cd : ContDiff ℝ ∞ β :=
    contDiff_const.sub ((contDiff_v0Bump1D _ _).comp
      ((contDiff_norm_sq_euc 2).comp (contDiff_id.sub contDiff_const)))
  have hmk_cd : ∀ α : ℝ, ContDiff ℝ ∞ (mkRot α) := fun α => by
    have hφ : ContDiff ℝ ∞ (fun z : Euc 2 => α * β z) := contDiff_const.mul hβ_cd
    have hv0 : ContDiff ℝ ∞ (fun z : Euc 2 => (z - p₀) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_id.sub contDiff_const)
    have hv1 : ContDiff ℝ ∞ (fun z : Euc 2 => (z - p₀) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_id.sub contDiff_const)
    have hrot : ContDiff ℝ ∞ (fun z : Euc 2 => r2bRot2D (α * β z) (z - p₀)) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact ((Real.contDiff_cos.comp hφ).mul hv0).sub ((Real.contDiff_sin.comp hφ).mul hv1)
      · exact ((Real.contDiff_sin.comp hφ).mul hv0).add ((Real.contDiff_cos.comp hφ).mul hv1)
    exact contDiff_const.add hrot
  let e : Euc 2 ≃ Euc 2 :=
    { toFun := mkRot θ
      invFun := mkRot (-θ)
      left_inv := hmk_inv θ
      right_inv := fun z => by simpa using hmk_inv (-θ) z }
  refine ⟨⟨e, hmk_cd θ, hmk_cd (-θ)⟩, ?_, ?_, hmk_norm θ⟩
  · intro z hz
    have hsq : ‖z - p₀‖ ^ 2 ≤ r₀ ^ 2 := by nlinarith [norm_nonneg (z - p₀)]
    have hβ1 : β z = 1 := by
      dsimp only [β]; rw [v0Bump1D_zero (by nlinarith) hsq, sub_zero]
    change p₀ + r2bRot2D (θ * β z) (z - p₀) = p₀ + r2bRot2D θ (z - p₀)
    rw [hβ1, mul_one]
  · intro z hz
    have hsq : (2 * r₀) ^ 2 ≤ ‖z - p₀‖ ^ 2 := by nlinarith [norm_nonneg (z - p₀)]
    have hβ0 : β z = 0 := by
      dsimp only [β]; rw [v0Bump1D_one (by nlinarith) hsq, sub_self]
    change p₀ + r2bRot2D (θ * β z) (z - p₀) = z
    rw [hβ0, mul_zero, r2bRot2D_zero, add_sub_cancel]

end PlanarDiffeos

/-! ## Section 2: Closed Unit Square `[-1, 1]²` Vertical-Corridor Commutator & Annulus Caps -/

section UnitSquareCorridorCaps

/-- Closed unit square `[-1, 1]² ⊆ Euc 2`. -/
def r2bUnitSq : Set (Euc 2) := {u : Euc 2 | |u 0| ≤ 1 ∧ |u 1| ≤ 1}

/-- Boundary of `r2bUnitSq`: `max |u 0| |u 1| = 1`. -/
def r2bUnitSqBdry : Set (Euc 2) := {u : Euc 2 | max |u 0| |u 1| = 1}

lemma r2bUnitSqBdry_subset : r2bUnitSqBdry ⊆ r2bUnitSq := fun _ hu =>
  ⟨(le_max_left _ _).trans hu.le, (le_max_right _ _).trans hu.le⟩

/-- Radial projection of any nonzero point `u ∈ Euc 2` onto `BoundaryS1`. -/
def r2bProjS1 (u : Euc 2) : BoundaryS1 :=
  if h : u = 0 then basePointS1
  else ⟨(‖u‖⁻¹) • u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

lemma r2bProjS1_continuousOn_ne_zero : ContinuousOn r2bProjS1 {u : Euc 2 | u ≠ 0} := by
  have h1 : ContinuousOn (fun u : Euc 2 => (‖u‖⁻¹) • u) {u : Euc 2 | u ≠ 0} :=
    (continuous_norm.continuousOn.inv₀ fun u hu => norm_ne_zero_iff.mpr hu).smul continuousOn_id
  have hsub : ContinuousOn (fun u : Euc 2 => (r2bProjS1 u : Euc 2)) {u : Euc 2 | u ≠ 0} :=
    h1.congr fun u hu => by dsimp only [r2bProjS1]; rw [dif_neg hu]
  exact continuousOn_iff_continuous_domRestrict.mpr
    (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hsub) _)

private lemma r2b_max_abs_continuous : Continuous (fun u : Euc 2 => max |u 0| |u 1|) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).max
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)

private lemma r2b_ne_zero_of_max_pos {u : Euc 2} (h : 0 < max |u 0| |u 1|) : u ≠ 0 := by
  intro h0; subst h0; simp at h

variable {M : Type} [MetricSpace M]

set_option maxHeartbeats 800000 in
/-- **Vertical-Corridor Cylinder Commutator Cap on `[-1, 1]²` (`r2b_corridor_cylinder_commutator_cap_sq`)**:
Given `F_cyl : C(BoundaryS1 × ℝ, M)` with `F_cyl (z, ±π) = D_μ (boundaryS1ToD2 z)` (disjoint from
`K_MB` and avoiding `K_bB` on `|x| ≤ δ_x ∨ x = π`), `D_μ : C(ClosedD2, M)` (disjoint from `K_bB`),
and a small boundary loop `p_in : C(BoundaryS1, Euc 2)` inside `[-δ_x/2, δ_x/2]²`, constructs a
continuous map `G : Euc 2 → M` on `r2bUnitSq` matching `F_cyl (r2bUnitCircle ((p_in (r2bProjS1 u)) 0), (p_in (r2bProjS1 u)) 1)`
on `r2bUnitSqBdry`, mapping into `Set.range F_cyl ∪ Set.range D_μ`, and satisfying the **exact
internal vertical corridor condition**:
`∀ u ∈ r2bUnitSq, G u ∈ K_MB → ∀ v' ∈ Icc (-1) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB`! -/
theorem r2b_corridor_cylinder_commutator_cap_sq
    (F_cyl : C(BoundaryS1 × ℝ, M)) (D_μ : C(ClosedD2, M))
    (hTop : ∀ z : BoundaryS1, F_cyl (z, Real.pi) = D_μ (boundaryS1ToD2 z))
    (hBot : ∀ z : BoundaryS1, F_cyl (z, -Real.pi) = D_μ (boundaryS1ToD2 z))
    {K_bB K_MB : Set M}
    (hCyl_noMB : Disjoint (Set.range F_cyl) K_MB)
    (hDμ_nobB : Disjoint (Set.range D_μ) K_bB)
    {δ_x : ℝ} (hδx0 : 0 < δ_x) (hδx_lt : δ_x < Real.pi / 2)
    (hCor : ∀ x y : ℝ, (|x| ≤ δ_x ∨ x = Real.pi) → F_cyl (r2bUnitCircle x, y) ∉ K_bB)
    (p_in : C(BoundaryS1, Euc 2))
    (hpin_box : ∀ z : BoundaryS1, |(p_in z) 0| ≤ δ_x / 2 ∧ |(p_in z) 1| ≤ δ_x / 2) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry,
        G u = F_cyl (r2bUnitCircle ((p_in (r2bProjS1 u)) 0), (p_in (r2bProjS1 u)) 1)) ∧
      G '' r2bUnitSq ⊆ Set.range F_cyl ∪ Set.range D_μ ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  let c0 : Euc 2 := torusAntiE0
  have hc0_norm : ‖c0‖ = 1 := by
    have hsq : ‖c0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [c0, torusAntiE0]
    nlinarith [norm_nonneg c0]
  let yEdge : ℝ → ℝ := fun v => max (-Real.pi) (min Real.pi (4 * Real.pi * v))
  have hyEdge_cont : Continuous yEdge :=
    continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))
  -- Safe convex interpolation `c0` ↔ `r2bUnitCircle (2π u)` for `s ∈ [0, 1]`:
  let dMix : ℝ → ℝ → ClosedD2 := fun s u0 =>
    let sc : ℝ := max 0 (min 1 s)
    ⟨(1 - sc) • c0 + sc • (r2bUnitCircle (2 * Real.pi * u0) : Euc 2), by
      rw [mem_closedBall_zero_iff]
      have hsc0 : 0 ≤ sc := le_max_left _ _
      have hsc1 : sc ≤ 1 := max_le zero_le_one (min_le_left _ _)
      calc ‖(1 - sc) • c0 + sc • (r2bUnitCircle (2 * Real.pi * u0) : Euc 2)‖
          ≤ ‖(1 - sc) • c0‖ + ‖sc • (r2bUnitCircle (2 * Real.pi * u0) : Euc 2)‖ := norm_add_le _ _
        _ = (1 - sc) * 1 + sc * 1 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hsc0,
              hc0_norm, norm_eq_one_of_boundaryS1]
        _ = 1 := by ring⟩
  have hdMix_cont : Continuous (fun p : ℝ × ℝ => dMix p.1 p.2) := by
    refine Continuous.subtype_mk ?_ _
    have hsc : Continuous (fun p : ℝ × ℝ => max (0 : ℝ) (min (1 : ℝ) p.1)) :=
      continuous_const.max (continuous_const.min continuous_fst)
    exact ((continuous_const.sub hsc).smul continuous_const).add
      (hsc.smul (continuous_subtype_val.comp (r2bUnitCircle_continuous.comp (continuous_const.mul continuous_snd))))
  -- Region 1 (`max |u 0| |u 1| ≤ 1/2`): three horizontal bands of `Q = [-1/2, 1/2]²`!
  let G1 : Euc 2 → M := fun u =>
    if (1 / 4 : ℝ) ≤ u 1 then D_μ (dMix (4 * u 1 - 1) (u 0))
    else if u 1 ≤ -(1 / 4 : ℝ) then D_μ (dMix (-4 * u 1 - 1) (u 0))
    else F_cyl (r2bUnitCircle Real.pi, 4 * Real.pi * u 1)
  have hG1_cont : ContinuousOn G1 {u : Euc 2 | max |u 0| |u 1| ≤ 1 / 2} := by
    let S_top : Set (Euc 2) := {u | max |u 0| |u 1| ≤ 1 / 2 ∧ (1 / 4 : ℝ) ≤ u 1}
    let S_mid : Set (Euc 2) := {u | max |u 0| |u 1| ≤ 1 / 2 ∧ -(1 / 4 : ℝ) ≤ u 1 ∧ u 1 ≤ (1 / 4 : ℝ)}
    let S_bot : Set (Euc 2) := {u | max |u 0| |u 1| ≤ 1 / 2 ∧ u 1 ≤ -(1 / 4 : ℝ)}
    have hcl_Q : IsClosed {u : Euc 2 | max |u 0| |u 1| ≤ 1 / 2} :=
      isClosed_le r2b_max_abs_continuous continuous_const
    have hcl_top : IsClosed S_top := hcl_Q.inter (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    have hcl_mid : IsClosed S_mid := hcl_Q.inter ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const))
    have hcl_bot : IsClosed S_bot := hcl_Q.inter (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)
    have h_dMix0 : ∀ u0, D_μ (dMix 0 u0) = F_cyl (r2bUnitCircle Real.pi, Real.pi) := fun u0 => by
      have heq : dMix 0 u0 = boundaryS1ToD2 (r2bUnitCircle Real.pi) := by
        apply Subtype.ext; change (1 - max 0 (min 1 0)) • c0 + max 0 (min 1 0) • _ = (r2bUnitCircle Real.pi : Euc 2)
        rw [r2bUnitCircle_pi]; simp [c0]
      rw [heq, hTop]
    have h_dMix0_bot : ∀ u0, D_μ (dMix 0 u0) = F_cyl (r2bUnitCircle Real.pi, -Real.pi) := fun u0 => by
      have heq : dMix 0 u0 = boundaryS1ToD2 (r2bUnitCircle Real.pi) := by
        apply Subtype.ext; change (1 - max 0 (min 1 0)) • c0 + max 0 (min 1 0) • _ = (r2bUnitCircle Real.pi : Euc 2)
        rw [r2bUnitCircle_pi]; simp [c0]
      rw [heq, hBot]
    have hc_top : ContinuousOn G1 S_top := by
      have hct : Continuous (fun u : Euc 2 => D_μ (dMix (4 * u 1 - 1) (u 0))) :=
        D_μ.continuous.comp (hdMix_cont.comp
          (((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub continuous_const).prodMk
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous))
      exact hct.continuousOn.congr fun u hu => by dsimp only [G1]; rw [if_pos hu.2]
    have hc_bot : ContinuousOn G1 S_bot := by
      have hcb : Continuous (fun u : Euc 2 => D_μ (dMix (-4 * u 1 - 1) (u 0))) :=
        D_μ.continuous.comp (hdMix_cont.comp
          (((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub continuous_const).prodMk
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous))
      exact hcb.continuousOn.congr fun u hu => by
        have hnot : ¬ (1 / 4 : ℝ) ≤ u 1 := by linarith [hu.2]
        dsimp only [G1]; rw [if_neg hnot, if_pos hu.2]
    have hc_mid : ContinuousOn G1 S_mid := by
      have hcm : Continuous (fun u : Euc 2 => F_cyl (r2bUnitCircle Real.pi, 4 * Real.pi * u 1)) :=
        F_cyl.continuous.comp (continuous_const.prodMk
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
      refine hcm.continuousOn.congr fun u hu => ?_
      dsimp only [G1]
      by_cases h1 : (1 / 4 : ℝ) ≤ u 1
      · have heq : u 1 = 1 / 4 := le_antisymm hu.2.2 h1
        rw [if_pos h1, heq]
        have h4 : (4 : ℝ) * (1 / 4) - 1 = 0 := by norm_num
        have h4p : (4 : ℝ) * Real.pi * (1 / 4) = Real.pi := by ring
        rw [h4, h4p, h_dMix0]
      · rw [if_neg h1]
        by_cases h2 : u 1 ≤ -(1 / 4 : ℝ)
        · have heq : u 1 = -(1 / 4) := le_antisymm h2 hu.2.1
          rw [if_pos h2, heq]
          have h4 : -(4 : ℝ) * (-(1 / 4)) - 1 = 0 := by norm_num
          have h4p : (4 : ℝ) * Real.pi * (-(1 / 4)) = -Real.pi := by ring
          rw [h4, h4p, h_dMix0_bot]
        · rw [if_neg h2]
    have hcov : {u : Euc 2 | max |u 0| |u 1| ≤ 1 / 2} = (S_top ∪ S_mid) ∪ S_bot := by
      ext u; constructor
      · intro hu
        by_cases h1 : (1 / 4 : ℝ) ≤ u 1
        · exact Or.inl (Or.inl ⟨hu, h1⟩)
        · by_cases h2 : u 1 ≤ -(1 / 4 : ℝ)
          · exact Or.inr ⟨hu, h2⟩
          · exact Or.inl (Or.inr ⟨hu, le_of_not_ge h2, le_of_not_ge h1⟩)
      · rintro ((h | h) | h) <;> exact h.1
    rw [hcov]
    exact (hc_top.union_of_isClosed hc_mid hcl_top hcl_mid).union_of_isClosed hc_bot (hcl_top.union hcl_mid) hcl_bot
  -- Exact boundary formula of `G1` on `max |u 0| |u 1| = 1/2`:
  have hG1_bdry : ∀ u : Euc 2, max |u 0| |u 1| = 1 / 2 →
      G1 u = F_cyl (r2bUnitCircle (2 * Real.pi * u 0), yEdge (u 1)) := fun u hu => by
    have hu0 : |u 0| ≤ 1 / 2 := (le_max_left _ _).trans hu.le
    have hu1 : |u 1| ≤ 1 / 2 := (le_max_right _ _).trans hu.le
    have hor : |u 0| = 1 / 2 ∨ |u 1| = 1 / 2 := by
      rcases max_choice |u 0| |u 1| with h | h <;> [left; right] <;> linarith
    dsimp only [G1]
    by_cases htop : (1 / 4 : ℝ) ≤ u 1
    · rw [if_pos htop]
      have hyE : yEdge (u 1) = Real.pi := by
        dsimp only [yEdge]; rw [min_eq_left (by nlinarith [Real.pi_pos]), max_eq_right (by linarith [Real.pi_pos])]
      rw [hyE, hTop]
      rcases hor with hx | hy
      · have hpi : r2bUnitCircle (2 * Real.pi * u 0) = r2bUnitCircle Real.pi := by
          rcases eq_or_eq_neg_of_abs_eq hx with hx1 | hx2
          · rw [hx1]; congr 1; ring
          · apply Subtype.ext
            rw [hx2, show 2 * Real.pi * (-(1 / 2 : ℝ)) = -Real.pi by ring, r2bUnitCircle_neg_pi, r2bUnitCircle_pi]
        congr 1; apply Subtype.ext
        change (1 - max 0 (min 1 (4 * u 1 - 1))) • c0 + max 0 (min 1 (4 * u 1 - 1)) • (r2bUnitCircle (2 * Real.pi * u 0) : Euc 2) =
          (r2bUnitCircle (2 * Real.pi * u 0) : Euc 2)
        rw [hpi, r2bUnitCircle_pi]; dsimp only [c0]
        rw [← add_smul]; norm_num
      · have hy1 : u 1 = 1 / 2 := by rcases eq_or_eq_neg_of_abs_eq hy with h | h <;> linarith
        congr 1; apply Subtype.ext
        rw [hy1]; change (1 - max 0 (min 1 (4 * (1 / 2 : ℝ) - 1))) • c0 +
          max 0 (min 1 (4 * (1 / 2 : ℝ) - 1)) • (r2bUnitCircle (2 * Real.pi * u 0) : Euc 2) = _
        have h1 : max (0 : ℝ) (min (1 : ℝ) (4 * (1 / 2 : ℝ) - 1)) = 1 := by norm_num
        rw [h1, sub_self, zero_smul, zero_add, one_smul]; rfl
    · rw [if_neg htop]
      by_cases hbot : u 1 ≤ -(1 / 4 : ℝ)
      · rw [if_pos hbot]
        have hyE : yEdge (u 1) = -Real.pi := by
          dsimp only [yEdge]
          rw [min_eq_right (by nlinarith [Real.pi_pos]), max_eq_left (by nlinarith [Real.pi_pos])]
        rw [hyE, hBot]
        rcases hor with hx | hy
        · have hpi : r2bUnitCircle (2 * Real.pi * u 0) = r2bUnitCircle Real.pi := by
            rcases eq_or_eq_neg_of_abs_eq hx with hx1 | hx2
            · rw [hx1]; congr 1; ring
            · apply Subtype.ext
              rw [hx2, show 2 * Real.pi * (-(1 / 2 : ℝ)) = -Real.pi by ring, r2bUnitCircle_neg_pi, r2bUnitCircle_pi]
          congr 1; apply Subtype.ext
          change (1 - max 0 (min 1 (-4 * u 1 - 1))) • c0 + max 0 (min 1 (-4 * u 1 - 1)) • (r2bUnitCircle (2 * Real.pi * u 0) : Euc 2) =
            (r2bUnitCircle (2 * Real.pi * u 0) : Euc 2)
          rw [hpi, r2bUnitCircle_pi]; dsimp only [c0]
          rw [← add_smul]; norm_num
        · have hy1 : u 1 = -(1 / 2) := by rcases eq_or_eq_neg_of_abs_eq hy with h | h <;> linarith
          congr 1; apply Subtype.ext
          rw [hy1]; change (1 - max 0 (min 1 (-4 * (-(1 / 2 : ℝ)) - 1))) • c0 +
            max 0 (min 1 (-4 * (-(1 / 2 : ℝ)) - 1)) • (r2bUnitCircle (2 * Real.pi * u 0) : Euc 2) = _
          have h1 : max (0 : ℝ) (min (1 : ℝ) (-4 * (-(1 / 2 : ℝ)) - 1)) = 1 := by norm_num
          rw [h1, sub_self, zero_smul, zero_add, one_smul]; rfl
      · rw [if_neg hbot]
        have hx : |u 0| = 1 / 2 := by
          rcases hor with h | h
          · exact h
          · exfalso; rcases eq_or_eq_neg_of_abs_eq h with h' | h' <;> linarith
        have hpi : r2bUnitCircle (2 * Real.pi * u 0) = r2bUnitCircle Real.pi := by
          rcases eq_or_eq_neg_of_abs_eq hx with hx1 | hx2
          · rw [hx1]; congr 1; ring
          · apply Subtype.ext
            rw [hx2, show 2 * Real.pi * (-(1 / 2 : ℝ)) = -Real.pi by ring, r2bUnitCircle_neg_pi, r2bUnitCircle_pi]
        have hyE : yEdge (u 1) = 4 * Real.pi * u 1 := by
          dsimp only [yEdge]
          rw [min_eq_right (by nlinarith [Real.pi_pos]), max_eq_right (by nlinarith [Real.pi_pos])]
        rw [hpi, hyE]
  -- Region 2 (`1/2 ≤ M ≤ 3/4`): two-stage `α_y` then `α_x` interpolation!
  let G2 : Euc 2 → M := fun u =>
    let M := max |u 0| |u 1|
    let un := u 0 / M
    let vn := u 1 / M
    let t := 3 - 4 * M
    let αx := max 0 (2 * t - 1)
    let αy := min 1 (2 * t)
    let x := ((1 - αx) * δ_x + αx * Real.pi) * un
    let y := (1 - αy) * (δ_x * vn) + αy * yEdge (vn / 2)
    F_cyl (r2bUnitCircle x, y)
  -- Region 3 (`3/4 ≤ M ≤ 1`): linear interpolation from `δ_x • (u / M)` to `p_in (r2bProjS1 u)`!
  let G3 : Euc 2 → M := fun u =>
    let M := max |u 0| |u 1|
    let s := 4 * M - 3
    let q := p_in (r2bProjS1 u)
    let x := (1 - s) * (δ_x * (u 0 / M)) + s * q 0
    let y := (1 - s) * (δ_x * (u 1 / M)) + s * q 1
    F_cyl (r2bUnitCircle x, y)
  have hG2_cont : ContinuousOn G2 {u : Euc 2 | 1 / 2 ≤ max |u 0| |u 1| ∧ max |u 0| |u 1| ≤ 3 / 4} := by
    let R2_dom : Set (Euc 2) := {u : Euc 2 | 1 / 2 ≤ max |u 0| |u 1| ∧ max |u 0| |u 1| ≤ 3 / 4}
    have hM_ne : ∀ u ∈ R2_dom, max |u 0| |u 1| ≠ 0 := fun _ hu => by linarith [hu.1]
    have hun : ContinuousOn (fun u : Euc 2 => u 0 / max |u 0| |u 1|) R2_dom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn.div r2b_max_abs_continuous.continuousOn hM_ne
    have hvn : ContinuousOn (fun u : Euc 2 => u 1 / max |u 0| |u 1|) R2_dom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn.div r2b_max_abs_continuous.continuousOn hM_ne
    have ht_g : Continuous (fun u : Euc 2 => (3 : ℝ) - 4 * max |u 0| |u 1|) :=
      continuous_const.sub (continuous_const.mul r2b_max_abs_continuous)
    have hαx : ContinuousOn (fun u : Euc 2 => max (0 : ℝ) (2 * ((3 : ℝ) - 4 * max |u 0| |u 1|) - 1)) R2_dom :=
      (continuous_const.max ((continuous_const.mul ht_g).sub continuous_const)).continuousOn
    have hαy : ContinuousOn (fun u : Euc 2 => min (1 : ℝ) (2 * ((3 : ℝ) - 4 * max |u 0| |u 1|))) R2_dom :=
      (continuous_const.min (continuous_const.mul ht_g)).continuousOn
    have hx : ContinuousOn (fun u : Euc 2 =>
        ((1 - max (0 : ℝ) (2 * ((3 : ℝ) - 4 * max |u 0| |u 1|) - 1)) * δ_x +
          max (0 : ℝ) (2 * ((3 : ℝ) - 4 * max |u 0| |u 1|) - 1) * Real.pi) * (u 0 / max |u 0| |u 1|)) R2_dom :=
      (((continuousOn_const.sub hαx).mul continuousOn_const).add (hαx.mul continuousOn_const)).mul hun
    have hy : ContinuousOn (fun u : Euc 2 =>
        (1 - min (1 : ℝ) (2 * ((3 : ℝ) - 4 * max |u 0| |u 1|))) * (δ_x * (u 1 / max |u 0| |u 1|)) +
          min (1 : ℝ) (2 * ((3 : ℝ) - 4 * max |u 0| |u 1|)) * yEdge ((u 1 / max |u 0| |u 1|) / 2)) R2_dom :=
      ((continuousOn_const.sub hαy).mul (continuousOn_const.mul hvn)).add
        (hαy.mul (hyEdge_cont.comp_continuousOn (hvn.div_const 2)))
    exact F_cyl.continuous.comp_continuousOn ((r2bUnitCircle_continuous.comp_continuousOn hx).prodMk hy)
  have hG3_cont : ContinuousOn G3 {u : Euc 2 | 3 / 4 ≤ max |u 0| |u 1| ∧ max |u 0| |u 1| ≤ 1} := by
    let R3_dom : Set (Euc 2) := {u : Euc 2 | 3 / 4 ≤ max |u 0| |u 1| ∧ max |u 0| |u 1| ≤ 1}
    have hM_ne : ∀ u ∈ R3_dom, max |u 0| |u 1| ≠ 0 := fun _ hu => by linarith [hu.1]
    have hsub_ne : R3_dom ⊆ {u : Euc 2 | u ≠ 0} :=
      fun _ hu => r2b_ne_zero_of_max_pos (by linarith [hu.1])
    have hq : ContinuousOn (fun u : Euc 2 => p_in (r2bProjS1 u)) R3_dom :=
      p_in.continuous.comp_continuousOn (r2bProjS1_continuousOn_ne_zero.mono hsub_ne)
    have hs : ContinuousOn (fun u : Euc 2 => (4 : ℝ) * max |u 0| |u 1| - 3) R3_dom :=
      ((continuous_const.mul r2b_max_abs_continuous).sub continuous_const).continuousOn
    have hun : ContinuousOn (fun u : Euc 2 => u 0 / max |u 0| |u 1|) _ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousOn.div r2b_max_abs_continuous.continuousOn hM_ne
    have hvn : ContinuousOn (fun u : Euc 2 => u 1 / max |u 0| |u 1|) _ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousOn.div r2b_max_abs_continuous.continuousOn hM_ne
    have hx : ContinuousOn (fun u : Euc 2 =>
        (1 - (4 * max |u 0| |u 1| - 3)) * (δ_x * (u 0 / max |u 0| |u 1|)) +
          (4 * max |u 0| |u 1| - 3) * (p_in (r2bProjS1 u)) 0) _ :=
      ((continuousOn_const.sub hs).mul (continuousOn_const.mul hun)).add
        (hs.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hq))
    have hy : ContinuousOn (fun u : Euc 2 =>
        (1 - (4 * max |u 0| |u 1| - 3)) * (δ_x * (u 1 / max |u 0| |u 1|)) +
          (4 * max |u 0| |u 1| - 3) * (p_in (r2bProjS1 u)) 1) _ :=
      ((continuousOn_const.sub hs).mul (continuousOn_const.mul hvn)).add
        (hs.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hq))
    exact F_cyl.continuous.comp_continuousOn ((r2bUnitCircle_continuous.comp_continuousOn hx).prodMk hy)
  -- Seam equalities:
  have hSeam12 : ∀ u : Euc 2, max |u 0| |u 1| = 1 / 2 → G1 u = G2 u := fun u hu => by
    rw [hG1_bdry u hu]
    dsimp only [G2]; rw [hu]
    have h1 : (3 : ℝ) - 4 * (1 / 2) = 1 := by norm_num
    rw [h1]
    have h2 : max (0 : ℝ) (2 * 1 - 1) = 1 := by norm_num
    have h3 : min (1 : ℝ) (2 * 1) = 1 := by norm_num
    rw [h2, h3]
    have hy2 : u 1 / (1 / 2 : ℝ) / 2 = u 1 := by ring
    rw [hy2]
    congr 1; apply Prod.ext
    · congr 1; ring
    · ring
  have hSeam23 : ∀ u : Euc 2, max |u 0| |u 1| = 3 / 4 → G2 u = G3 u := fun u hu => by
    dsimp only [G2, G3]; rw [hu]
    have h1 : (3 : ℝ) - 4 * (3 / 4) = 0 := by norm_num
    have h2 : (4 : ℝ) * (3 / 4) - 3 = 0 := by norm_num
    rw [h1, h2]
    have h3 : max (0 : ℝ) (2 * 0 - 1) = 0 := by norm_num
    have h4 : min (1 : ℝ) (2 * 0) = 0 := by norm_num
    rw [h3, h4]
    congr 1; apply Prod.ext
    · congr 1; ring
    · ring
  -- Assemble `G` on `r2bUnitSq`:
  let G : Euc 2 → M := fun u =>
    if max |u 0| |u 1| ≤ 1 / 2 then G1 u
    else if max |u 0| |u 1| ≤ 3 / 4 then G2 u
    else G3 u
  have hG_cont : ContinuousOn G r2bUnitSq := by
    let R1 : Set (Euc 2) := {u | max |u 0| |u 1| ≤ 1 / 2}
    let R2 : Set (Euc 2) := {u | 1 / 2 ≤ max |u 0| |u 1| ∧ max |u 0| |u 1| ≤ 3 / 4}
    let R3 : Set (Euc 2) := {u | 3 / 4 ≤ max |u 0| |u 1| ∧ max |u 0| |u 1| ≤ 1}
    have hcl1 : IsClosed R1 := isClosed_le r2b_max_abs_continuous continuous_const
    have hcl2 : IsClosed R2 := (isClosed_le continuous_const r2b_max_abs_continuous).inter
      (isClosed_le r2b_max_abs_continuous continuous_const)
    have hcl3 : IsClosed R3 := (isClosed_le continuous_const r2b_max_abs_continuous).inter
      (isClosed_le r2b_max_abs_continuous continuous_const)
    have hc1 : ContinuousOn G R1 := hG1_cont.congr fun u hu => by
      change max |u 0| |u 1| ≤ 1 / 2 at hu; dsimp only [G]; rw [if_pos hu]
    have hc2 : ContinuousOn G R2 := hG2_cont.congr fun u hu => by
      dsimp only [G]
      by_cases h1 : max |u 0| |u 1| ≤ 1 / 2
      · rw [if_pos h1, hSeam12 u (le_antisymm h1 hu.1)]
      · rw [if_neg h1, if_pos hu.2]
    have hc3 : ContinuousOn G R3 := hG3_cont.congr fun u hu => by
      dsimp only [G]
      have hnot1 : ¬ max |u 0| |u 1| ≤ 1 / 2 := by linarith [hu.1]
      rw [if_neg hnot1]
      by_cases h2 : max |u 0| |u 1| ≤ 3 / 4
      · rw [if_pos h2, hSeam23 u (le_antisymm h2 hu.1)]
      · rw [if_neg h2]
    have hcov : r2bUnitSq = (R1 ∪ R2) ∪ R3 := by
      ext u; constructor
      · intro hu
        have hm : max |u 0| |u 1| ≤ 1 := max_le hu.1 hu.2
        by_cases h1 : max |u 0| |u 1| ≤ 1 / 2
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : max |u 0| |u 1| ≤ 3 / 4
          · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
          · exact Or.inr ⟨le_of_not_ge h2, hm⟩
      · rintro ((h | h) | h)
        · exact ⟨(le_max_left _ _).trans (h.trans (by norm_num)), (le_max_right _ _).trans (h.trans (by norm_num))⟩
        · exact ⟨(le_max_left _ _).trans (h.2.trans (by norm_num)), (le_max_right _ _).trans (h.2.trans (by norm_num))⟩
        · exact ⟨(le_max_left _ _).trans h.2, (le_max_right _ _).trans h.2⟩
    rw [hcov]
    exact (hc1.union_of_isClosed hc2 hcl1 hcl2).union_of_isClosed hc3 (hcl1.union hcl2) hcl3
  refine ⟨G, hG_cont, ?_, ?_, ?_⟩
  · intro u hu
    change max |u 0| |u 1| = 1 at hu
    dsimp only [G]
    rw [if_neg (by linarith), if_neg (by linarith)]
    dsimp only [G3]; rw [hu]
    have h4 : (4 : ℝ) * 1 - 3 = 1 := by norm_num
    rw [h4]; simp
  · rintro _ ⟨u, -, rfl⟩
    dsimp only [G]
    split_ifs with h1 h2
    · dsimp only [G1]; split_ifs
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
  · -- Verify exact internal vertical corridor `hVert`!
    intro u hu huMB v' hv'
    -- Step A: `u` MUST lie in `Q = {max |u 0| |u 1| ≤ 1/2}` (outside `Q`, `G u ∈ Set.range F_cyl`, disjoint from `K_MB`!):
    have huQ : max |u 0| |u 1| ≤ 1 / 2 := by
      by_contra hnot
      dsimp only [G] at huMB
      rw [if_neg hnot] at huMB
      split_ifs at huMB
      · exact Set.disjoint_left.mp hCyl_noMB ⟨_, rfl⟩ huMB
      · exact Set.disjoint_left.mp hCyl_noMB ⟨_, rfl⟩ huMB
    have hu0 : |u 0| ≤ 1 / 2 := (le_max_left _ _).trans huQ
    have hu1 : u 1 ≤ 1 / 2 := (abs_le.mp ((le_max_right _ _).trans huQ)).2
    let p' : Euc 2 := WithLp.toLp 2 ![u 0, v']
    change G p' ∉ K_bB
    have hp'0 : p' 0 = u 0 := rfl
    have hp'1 : p' 1 = v' := rfl
    have hv'le : v' ≤ 1 / 2 := hv'.2.trans hu1
    -- Step B: Split on `-(1/2) ≤ v'` (inside `Q`) vs `v' < -(1/2)` (directly below `Q`!):
    by_cases hv_inQ : -(1 / 2 : ℝ) ≤ v'
    · have hM' : max |p' 0| |p' 1| ≤ 1 / 2 :=
        max_le (by rwa [hp'0]) (by rw [hp'1]; exact abs_le.mpr ⟨hv_inQ, hv'le⟩)
      dsimp only [G]; rw [if_pos hM']
      dsimp only [G1]; split_ifs
      · exact Set.disjoint_left.mp hDμ_nobB ⟨_, rfl⟩
      · exact Set.disjoint_left.mp hDμ_nobB ⟨_, rfl⟩
      · exact hCor Real.pi _ (Or.inr rfl)
    · push Not at hv_inQ
      have hM'_eq : max |p' 0| |p' 1| = -v' := by
        rw [hp'0, hp'1, abs_of_neg (a := v') (by linarith only [hv_inQ])]
        exact max_eq_right (by linarith only [hu0, hv_inQ])
      have hnotQ : ¬ max |p' 0| |p' 1| ≤ 1 / 2 := by rw [hM'_eq]; linarith
      dsimp only [G]; rw [if_neg hnotQ]
      by_cases hmid : max |p' 0| |p' 1| ≤ 3 / 4
      · -- Inner ring (`1/2 < -v' ≤ 3/4`): either `α_x = 0` (`|x| ≤ δ_x`) OR `α_y = 1` (`y = -π`, `D_μ`!)!
        rw [if_pos hmid]
        dsimp only [G2]
        rw [hM'_eq, hp'0, hp'1]
        have hvn : v' / (-v') = -1 := by rw [div_eq_iff (by linarith)]; ring
        have hun_abs : |u 0 / (-v')| ≤ 1 := by
          rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < -v')]
          rw [div_le_one (by linarith)]; linarith
        by_cases ht : 3 - 4 * (-v') ≤ 1 / 2
        · have hαx0 : max (0 : ℝ) (2 * (3 - 4 * (-v')) - 1) = 0 := max_eq_left (by linarith)
          rw [hαx0]
          apply hCor _ _ (Or.inl ?_)
          have hrew : ((1 - (0 : ℝ)) * δ_x + 0 * Real.pi) * (u 0 / (-v')) = δ_x * (u 0 / (-v')) := by ring
          rw [hrew, abs_mul, abs_of_pos hδx0]
          nlinarith
        · push Not at ht
          have hαy1 : min (1 : ℝ) (2 * (3 - 4 * (-v'))) = 1 := min_eq_left (by linarith)
          have hyE : yEdge (v' / (-v') / 2) = -Real.pi := by
            rw [hvn]; dsimp only [yEdge]
            have h4 : (4 : ℝ) * Real.pi * (-1 / 2) = -2 * Real.pi := by ring
            rw [h4, min_eq_right (by linarith [Real.pi_pos]), max_eq_left (by linarith [Real.pi_pos])]
          rw [hαy1, hyE]
          have hrew : (1 - (1 : ℝ)) * (δ_x * (v' / (-v'))) + 1 * (-Real.pi) = -Real.pi := by ring
          rw [hrew, hBot]
          exact Set.disjoint_left.mp hDμ_nobB ⟨_, rfl⟩
      · -- Outer ring (`3/4 < -v' ≤ 1`): convex combination of `|x| ≤ δ_x` and `|q 0| ≤ δ_x / 2` gives `|x| ≤ δ_x`!
        rw [if_neg hmid]
        dsimp only [G3]
        rw [hM'_eq, hp'0]
        have hM_ge : (3 / 4 : ℝ) < -v' := by rw [hM'_eq] at hmid; exact lt_of_not_ge hmid
        have hM_le : -v' ≤ 1 := by linarith [hv'.1]
        have hs0 : 0 ≤ 4 * (-v') - 3 := by linarith
        have hs1 : 4 * (-v') - 3 ≤ 1 := by linarith
        have hun_abs : |u 0 / (-v')| ≤ 1 := by
          rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < -v')]
          rw [div_le_one (by linarith)]; linarith
        have hq0 : |(p_in (r2bProjS1 p')) 0| ≤ δ_x := (hpin_box _).1.trans (by linarith)
        apply hCor _ _ (Or.inl ?_)
        calc |(1 - (4 * (-v') - 3)) * (δ_x * (u 0 / (-v'))) + (4 * (-v') - 3) * (p_in (r2bProjS1 p')) 0|
            ≤ |(1 - (4 * (-v') - 3)) * (δ_x * (u 0 / (-v')))| + |(4 * (-v') - 3) * (p_in (r2bProjS1 p')) 0| :=
              abs_add_le _ _
          _ = (1 - (4 * (-v') - 3)) * (δ_x * |u 0 / (-v')|) + (4 * (-v') - 3) * |(p_in (r2bProjS1 p')) 0| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hδx0, abs_of_nonneg hs0]
          _ ≤ (1 - (4 * (-v') - 3)) * δ_x + (4 * (-v') - 3) * δ_x := by
              have h1 : δ_x * |u 0 / (-v')| ≤ δ_x := by nlinarith only [hδx0, hun_abs]
              nlinarith only [h1, hq0, hs0, hs1]
          _ = δ_x := by ring

set_option maxHeartbeats 600000 in
/-- **Vertical-Corridor Annulus-Plus-Meridian Cap on `[-1, 1]²` (`r2b_corridor_annulus_cap_sq`)**:
Given a slide homotopy `H_slide : C(unitInterval × BoundaryS1, M)` ending on `D_base : C(ClosedD2, M)`
(with `H_slide` disjoint from `K_MB`, `D_base` disjoint from `K_bB`), and a continuous boundary
direction map `w_bdry : Euc 2 → BoundaryS1` on `r2bUnitSqBdry` that avoids `K_bB` along the bottom
segment `[-δ_bot, δ_bot] × {-1}` (`0 < δ_bot ≤ 1/2`), constructs a continuous `G : Euc 2 → M` on
`r2bUnitSq` matching `H_slide (0, w_bdry u)` on `r2bUnitSqBdry`, mapping into `Set.range H_slide ∪ Set.range D_base`,
and satisfying the **exact internal vertical corridor condition**:
`∀ u ∈ r2bUnitSq, G u ∈ K_MB → ∀ v' ∈ Icc (-1) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB`! -/
theorem r2b_corridor_annulus_cap_sq
    (H_slide : C(unitInterval × BoundaryS1, M)) (D_base : C(ClosedD2, M))
    (hEnd : ∀ w : BoundaryS1, H_slide (1, w) = D_base (boundaryS1ToD2 w))
    {K_bB K_MB : Set M}
    (hSlide_noMB : Disjoint (Set.range H_slide) K_MB)
    (hDbase_nobB : Disjoint (Set.range D_base) K_bB)
    (w_bdry : Euc 2 → BoundaryS1) (hw_cont : ContinuousOn w_bdry r2bUnitSqBdry)
    {δ_bot : ℝ} (hδb0 : 0 < δ_bot) (hδb_le : δ_bot ≤ 1 / 2)
    (hBot_clear : ∀ x ∈ Set.Icc (-δ_bot) δ_bot, ∀ s : unitInterval,
      H_slide (s, w_bdry (WithLp.toLp 2 ![x, -1])) ∉ K_bB) :
    ∃ G : Euc 2 → M,
      ContinuousOn G r2bUnitSq ∧
      (∀ u ∈ r2bUnitSqBdry, G u = H_slide (0, w_bdry u)) ∧
      G '' r2bUnitSq ⊆ Set.range H_slide ∪ Set.range D_base ∧
      (∀ u ∈ r2bUnitSq, G u ∈ K_MB →
        ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) := by
  let Nrect : Euc 2 → ℝ := fun u => max (2 * |u 0| / δ_bot) (2 * |u 1|)
  let Msq : Euc 2 → ℝ := fun u => max |u 0| |u 1|
  have hNrect_cont : Continuous Nrect :=
    (((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).div_const δ_bot).max
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs))
  have hMsq_cont : Continuous Msq := r2b_max_abs_continuous
  have hN_ge_2M : ∀ u : Euc 2, 2 * Msq u ≤ Nrect u := fun u => by
    have h1 : 2 * |u 0| ≤ 2 * |u 0| / δ_bot := by
      rw [le_div_iff₀ hδb0]; nlinarith [abs_nonneg (u 0)]
    dsimp only [Msq, Nrect]
    rcases max_choice |u 0| |u 1| with h | h <;> rw [h]
    · exact h1.trans (le_max_left _ _)
    · exact le_max_right _ _
  have hMsq_pos_of_ne : ∀ u : Euc 2, u ≠ 0 → 0 < Msq u := fun u hu => by
    by_contra hle; push Not at hle
    have h0 : |u 0| ≤ 0 := (le_max_left _ _).trans hle
    have h1 : |u 1| ≤ 0 := (le_max_right _ _).trans hle
    exact hu (by ext i; fin_cases i <;> [exact abs_nonpos_iff.mp h0; exact abs_nonpos_iff.mp h1])
  have hProj_bdry : ∀ u : Euc 2, u ≠ 0 → (Msq u)⁻¹ • u ∈ r2bUnitSqBdry := fun u hu => by
    have hpos : 0 < Msq u := hMsq_pos_of_ne u hu
    dsimp only [r2bUnitSqBdry]
    change max |(Msq u)⁻¹ * u 0| |(Msq u)⁻¹ * u 1| = 1
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos), ← mul_max_of_nonneg _ _ (inv_pos.mpr hpos).le]
    exact inv_mul_cancel₀ hpos.ne'
  -- Inner disc map `zD : Euc 2 → ClosedD2` on `Q_rect := {u | Nrect u ≤ 1}`:
  let zD : Euc 2 → ClosedD2 := fun u =>
    if h : u = 0 then ⟨0, mem_closedBall_self zero_le_one⟩
    else ⟨(min 1 (Nrect u)) • (w_bdry ((Msq u)⁻¹ • u) : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (le_min zero_le_one
        (le_trans (mul_nonneg zero_le_two (abs_nonneg (u 1))) (le_max_right _ _))),
        norm_eq_one_of_boundaryS1, mul_one]
      exact min_le_left _ _⟩
  have hzD_cont : ContinuousOn zD {u : Euc 2 | Nrect u ≤ 1} := by
    have hzD_val : ContinuousOn (fun x : Euc 2 => (zD x : Euc 2)) {u : Euc 2 | Nrect u ≤ 1} := by
      intro u _
      by_cases hu0 : u = 0
      · subst hu0
        refine ContinuousAt.continuousWithinAt ?_
        rw [Metric.continuousAt_iff]
        intro ε hε
        refine ⟨ε * δ_bot / 4, by positivity, fun x hx => ?_⟩
        have hz0 : (zD 0 : Euc 2) = 0 := by simp [zD]
        rw [hz0, dist_zero_right]
        by_cases hx0 : x = 0
        · subst hx0; simpa [zD] using hε
        · have hnorm : ‖(zD x : Euc 2)‖ = min 1 (Nrect x) := by
            dsimp only [zD]; rw [dif_neg hx0, norm_smul,
              Real.norm_of_nonneg (le_min zero_le_one
                (le_trans (mul_nonneg zero_le_two (abs_nonneg (x 1))) (le_max_right _ _))),
              norm_eq_one_of_boundaryS1, mul_one]
          rw [hnorm]
          have hxlt : ‖x‖ < ε * δ_bot / 4 := by simpa [dist_zero_right] using hx
          have hsqx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          have hx0_le : |x 0| ≤ ‖x‖ := by
            nlinarith [hsqx, sq_abs (x 0), sq_nonneg (x 1), norm_nonneg x, abs_nonneg (x 0)]
          have hx1_le : |x 1| ≤ ‖x‖ := by
            nlinarith [hsqx, sq_abs (x 1), sq_nonneg (x 0), norm_nonneg x, abs_nonneg (x 1)]
          have hN_lt : Nrect x < ε := by
            dsimp only [Nrect]
            refine max_lt ?_ (by nlinarith)
            rw [div_lt_iff₀ hδb0]; nlinarith
          exact (min_le_right _ _).trans_lt hN_lt
      · have hopen_ne : IsOpen ({x : Euc 2 | x ≠ 0}) := isOpen_ne
        have hcont_ne : ContinuousOn (fun x : Euc 2 =>
            (min 1 (Nrect x)) • (w_bdry ((Msq x)⁻¹ • x) : Euc 2)) {x : Euc 2 | x ≠ 0} := by
          have hproj : ContinuousOn (fun x : Euc 2 => (Msq x)⁻¹ • x) {x : Euc 2 | x ≠ 0} :=
            (hMsq_cont.continuousOn.inv₀ fun x hx => (hMsq_pos_of_ne x hx).ne').smul continuousOn_id
          have hw : ContinuousOn (fun x : Euc 2 => (w_bdry ((Msq x)⁻¹ • x) : Euc 2)) {x : Euc 2 | x ≠ 0} :=
            continuous_subtype_val.comp_continuousOn (hw_cont.comp hproj fun x hx => hProj_bdry x hx)
          exact ((continuous_const.min hNrect_cont).continuousOn).smul hw
        have hcat : ContinuousAt (fun x : Euc 2 => (zD x : Euc 2)) u := by
          have hev : (fun x : Euc 2 => (zD x : Euc 2)) =ᶠ[𝓝 u]
              (fun x : Euc 2 => (min 1 (Nrect x)) • (w_bdry ((Msq x)⁻¹ • x) : Euc 2)) :=
            Filter.eventually_of_mem (hopen_ne.mem_nhds hu0) fun x hx => by dsimp only [zD]; rw [dif_neg hx]
          exact (hcont_ne.continuousAt (hopen_ne.mem_nhds hu0)).congr hev.symm
        exact hcat.continuousWithinAt
    exact continuousOn_iff_continuous_domRestrict.mpr
      (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hzD_val) _)
  -- Outer annulus slide map on `R_out := {u | 1 ≤ Nrect u ∧ Msq u ≤ 1}`:
  let sParam : Euc 2 → unitInterval := fun u =>
    ⟨max 0 (min 1 (Nrect u * (1 - Msq u) / (Nrect u - Msq u))),
      le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let G_out : Euc 2 → M := fun u => H_slide (sParam u, w_bdry ((Msq u)⁻¹ • u))
  have hGout_cont : ContinuousOn G_out {u : Euc 2 | 1 ≤ Nrect u ∧ Msq u ≤ 1} := by
    have hM_pos : ∀ u ∈ ({u : Euc 2 | 1 ≤ Nrect u ∧ Msq u ≤ 1}), 0 < Msq u := fun u hu => by
      by_contra hle; push Not at hle
      have hu0 : u = 0 := by
        by_contra hne; exact absurd (hMsq_pos_of_ne u hne) (not_lt.mpr hle)
      subst hu0; have : Nrect 0 = 0 := by simp [Nrect]
      linarith [hu.1]
    have hden_ne : ∀ u ∈ ({u : Euc 2 | 1 ≤ Nrect u ∧ Msq u ≤ 1}), Nrect u - Msq u ≠ 0 := fun u hu => by
      have h2 := hN_ge_2M u; linarith [hM_pos u hu]
    have hs_c : ContinuousOn sParam {u : Euc 2 | 1 ≤ Nrect u ∧ Msq u ≤ 1} := by
      have hval : ContinuousOn (fun u : Euc 2 => (sParam u : ℝ)) {u : Euc 2 | 1 ≤ Nrect u ∧ Msq u ≤ 1} := by
        change ContinuousOn (fun u : Euc 2 => max 0 (min 1 (Nrect u * (1 - Msq u) / (Nrect u - Msq u)))) _
        exact (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn
          ((hNrect_cont.continuousOn.mul (continuousOn_const.sub hMsq_cont.continuousOn)).div
            (hNrect_cont.continuousOn.sub hMsq_cont.continuousOn) hden_ne)
      exact continuousOn_iff_continuous_domRestrict.mpr
        (Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hval) _)
    have hproj : ContinuousOn (fun u : Euc 2 => (Msq u)⁻¹ • u) {u : Euc 2 | 1 ≤ Nrect u ∧ Msq u ≤ 1} :=
      (hMsq_cont.continuousOn.inv₀ fun u hu => (hM_pos u hu).ne').smul continuousOn_id
    have hw_c : ContinuousOn (fun u : Euc 2 => w_bdry ((Msq u)⁻¹ • u)) {u : Euc 2 | 1 ≤ Nrect u ∧ Msq u ≤ 1} :=
      hw_cont.comp hproj fun u hu => hProj_bdry u (r2b_ne_zero_of_max_pos (hM_pos u hu))
    exact H_slide.continuous.comp_continuousOn (hs_c.prodMk hw_c)
  -- Seam equality on `Nrect u = 1`:
  have hSeam : ∀ u : Euc 2, Nrect u = 1 → Msq u ≤ 1 → D_base (zD u) = G_out u := fun u hN hM => by
    have hu_ne : u ≠ 0 := by intro h0; subst h0; simp [Nrect] at hN
    have hM_pos : 0 < Msq u := hMsq_pos_of_ne u hu_ne
    have hM_lt1 : Msq u < 1 := by have h2 := hN_ge_2M u; linarith
    have hs1 : sParam u = 1 := by
      apply Subtype.ext; dsimp only [sParam]; rw [hN, one_mul, div_self (by linarith : 1 - Msq u ≠ 0)]
      norm_num
    have hz_eq : zD u = boundaryS1ToD2 (w_bdry ((Msq u)⁻¹ • u)) := by
      apply Subtype.ext; simp only [zD, dif_neg hu_ne, hN, min_self, one_smul]; rfl
    dsimp only [G_out]; rw [hs1, hz_eq, hEnd]
  -- Assemble `G` on `r2bUnitSq`:
  let G : Euc 2 → M := fun u => if Nrect u ≤ 1 then D_base (zD u) else G_out u
  have hG_cont : ContinuousOn G r2bUnitSq := by
    let R_in : Set (Euc 2) := {u | Nrect u ≤ 1}
    let R_out : Set (Euc 2) := {u | 1 ≤ Nrect u ∧ Msq u ≤ 1}
    have hcl_in : IsClosed R_in := isClosed_le hNrect_cont continuous_const
    have hcl_out : IsClosed R_out :=
      (isClosed_le continuous_const hNrect_cont).inter (isClosed_le hMsq_cont continuous_const)
    have hc_in : ContinuousOn G R_in :=
      (D_base.continuous.comp_continuousOn hzD_cont).congr fun u hu => by
        change Nrect u ≤ 1 at hu; dsimp only [G]; rw [if_pos hu]; rfl
    have hc_out : ContinuousOn G R_out := hGout_cont.congr fun u hu => by
      dsimp only [G]
      by_cases h1 : Nrect u ≤ 1
      · rw [if_pos h1, hSeam u (le_antisymm h1 hu.1) hu.2]
      · rw [if_neg h1]
    have hcov : r2bUnitSq = R_in ∪ R_out := by
      ext u; constructor
      · intro hu
        by_cases h1 : Nrect u ≤ 1
        · exact Or.inl h1
        · exact Or.inr ⟨le_of_not_ge h1, max_le hu.1 hu.2⟩
      · rintro (h | h)
        · change Nrect u ≤ 1 at h
          have h2 := hN_ge_2M u
          have hm : Msq u ≤ 1 := by linarith
          exact ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hm⟩
        · exact ⟨(le_max_left _ _).trans h.2, (le_max_right _ _).trans h.2⟩
    rw [hcov]
    exact hc_in.union_of_isClosed hc_out hcl_in hcl_out
  refine ⟨G, hG_cont, ?_, ?_, ?_⟩
  · intro u hu
    have hM1 : Msq u = 1 := hu
    have hN2 : 2 ≤ Nrect u := by have h2 := hN_ge_2M u; linarith
    dsimp only [G]; rw [if_neg (by linarith)]
    dsimp only [G_out]
    have hs0 : sParam u = 0 := by
      apply Subtype.ext; dsimp only [sParam]; rw [hM1, sub_self, mul_zero, zero_div]; norm_num
    rw [hs0, hM1, inv_one, one_smul]
  · rintro _ ⟨u, -, rfl⟩
    dsimp only [G]; split_ifs
    · exact Or.inr ⟨_, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
  · -- Verify exact internal vertical corridor `hVert`!
    intro u hu huMB v' hv'
    have huQ : Nrect u ≤ 1 := by
      by_contra hnot
      dsimp only [G] at huMB; rw [if_neg hnot] at huMB
      exact Set.disjoint_left.mp hSlide_noMB ⟨_, rfl⟩ huMB
    have hu0_le : |u 0| ≤ δ_bot / 2 := by
      have h1 : 2 * |u 0| / δ_bot ≤ 1 := (le_max_left _ _).trans huQ
      rw [div_le_one hδb0] at h1; linarith
    have hu1_le : u 1 ≤ 1 / 2 := by
      have h1 : 2 * |u 1| ≤ 1 := (le_max_right _ _).trans huQ
      linarith [(abs_le.mp (by linarith : |u 1| ≤ 1 / 2)).2]
    let p' : Euc 2 := WithLp.toLp 2 ![u 0, v']
    change G p' ∉ K_bB
    by_cases hv_in : -(1 / 2 : ℝ) ≤ v'
    · have hN' : Nrect p' ≤ 1 := by
        dsimp only [Nrect, p']
        refine max_le ?_ ?_
        · change 2 * |u 0| / δ_bot ≤ 1; rw [div_le_one hδb0]; linarith
        · change 2 * |v'| ≤ 1
          have : |v'| ≤ 1 / 2 := abs_le.mpr ⟨hv_in, hv'.2.trans hu1_le⟩
          linarith
      dsimp only [G]; rw [if_pos hN']
      exact Set.disjoint_left.mp hDbase_nobB ⟨_, rfl⟩
    · push Not at hv_in
      have hN'_gt : ¬ Nrect p' ≤ 1 := by
        intro hle
        have h2 : 2 * |v'| ≤ 1 := (le_max_right _ _).trans hle
        rw [abs_of_neg (by linarith only [hv_in])] at h2; linarith only [hv_in, h2]
      dsimp only [G]; rw [if_neg hN'_gt]
      dsimp only [G_out]
      have hM'_eq : Msq p' = -v' := by
        change max |u 0| |v'| = -v'
        rw [abs_of_neg (a := v') (by linarith only [hv_in])]
        exact max_eq_right (by linarith only [hu0_le, hδb_le, hv_in])
      have hproj_eq : (Msq p')⁻¹ • p' = WithLp.toLp 2 ![u 0 / (-v'), -1] := by
        rw [hM'_eq]
        ext i; fin_cases i
        · simp [p', div_eq_inv_mul]
        · simp [p']; field_simp [show v' ≠ 0 by linarith only [hv_in]]
      rw [hproj_eq]
      have hx_mem : u 0 / (-v') ∈ Set.Icc (-δ_bot) δ_bot := by
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos (by linarith only [hv_in] : (0 : ℝ) < -v'),
          div_le_iff₀ (by linarith only [hv_in])]
        nlinarith only [hu0_le, hv_in, hδb0]
      exact hBot_clear (u 0 / (-v')) hx_mem (sParam p')

end UnitSquareCorridorCaps

/-! ## Section 3: Simultaneous Vertical-Corridor Square Cut-and-Cap on `parabLens2D` -/

section SimultaneousSquareCutCap

variable {M : Type} [MetricSpace M]

/-- Closed square `p₀ + [-r, r]²` around `p₀ : Euc 2`. -/
def r2bClosedSq (p₀ : Euc 2) (r : ℝ) : Set (Euc 2) :=
  {q : Euc 2 | |q 0 - p₀ 0| ≤ r ∧ |q 1 - p₀ 1| ≤ r}

/-- Open square `p₀ + (-r, r)²` around `p₀ : Euc 2`. -/
def r2bOpenSq (p₀ : Euc 2) (r : ℝ) : Set (Euc 2) :=
  {q : Euc 2 | |q 0 - p₀ 0| < r ∧ |q 1 - p₀ 1| < r}

/-- **Simultaneous Square Cut-and-Cap Preserving `03D2B2`'s `c = 0` Vertical Corridor
(`r2b_parabLens_sq_cut_and_cap_vert_corridor`)**:
Given a continuous map `f` on `parabLens2D` with ZERO `K_bB` hits outside the open squares
`⋃ a, r2bOpenSq (p a) (r_sq a)` (whose vertical strips `[p a 0 - r_sq a, p a 0 + r_sq a]` are
pairwise disjoint and whose closed squares lie inside `parabLensInt2D`), together with replacement
maps `G a` on `r2bUnitSq` matching `f (p a + r_sq a • u)` on `r2bUnitSqBdry` and satisfying
internal `hVert`, produces a continuous `f'` on `parabLens2D` matching `f` outside `⋃ a, r2bOpenSq`,
mapping into `f '' (parabLens2D \ ⋃ a, r2bOpenSq) ∪ ⋃ a, G a '' r2bUnitSq`, and satisfying the
**literal `03D2B2` `c = 0` vertical corridor condition**:
`∀ q ∈ parabLens2D, f' q ∈ K_MB → ∀ τ ∈ Icc 0 1, f' (parabGuidingArcDiffeo (q 0) (q 1) 0 (0, τ)) ∉ K_bB`! -/
theorem r2b_parabLens_sq_cut_and_cap_vert_corridor
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    {N : ℕ} {p : Fin N → Euc 2} {r_sq : Fin N → ℝ}
    (hr0 : ∀ a, 0 < r_sq a)
    (hSq_int : ∀ a, r2bClosedSq (p a) (r_sq a) ⊆ parabLensInt2D)
    (hStrip_pw : Pairwise fun a b : Fin N =>
      Disjoint (Set.Icc (p a 0 - r_sq a) (p a 0 + r_sq a))
        (Set.Icc (p b 0 - r_sq b) (p b 0 + r_sq b)))
    {K_bB K_MB : Set M}
    (hf_nobB_out : ∀ q ∈ parabLens2D, (∀ a, q ∉ r2bOpenSq (p a) (r_sq a)) → f q ∉ K_bB)
    (hf_noMB_strips : ∀ a, ∀ q ∈ parabLens2D,
      |q 0 - p a 0| ≤ r_sq a → q ∉ r2bOpenSq (p a) (r_sq a) → f q ∉ K_MB)
    (G : Fin N → Euc 2 → M)
    (hG_cont : ∀ a, ContinuousOn (G a) r2bUnitSq)
    (hG_bdry : ∀ a, ∀ u ∈ r2bUnitSqBdry, G a u = f (p a + r_sq a • u))
    (hG_vert : ∀ a, ∀ u ∈ r2bUnitSq, G a u ∈ K_MB →
      ∀ v' ∈ Set.Icc (-1 : ℝ) (u 1), G a (WithLp.toLp 2 ![u 0, v']) ∉ K_bB) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ q ∈ parabLens2D, (∀ a, q ∉ r2bOpenSq (p a) (r_sq a)) → f' q = f q) ∧
      (∀ q ∈ parabLensBdry2D, f' q = f q) ∧
      f' '' parabLens2D ⊆
        f '' (parabLens2D \ ⋃ a, r2bOpenSq (p a) (r_sq a)) ∪ ⋃ a, G a '' r2bUnitSq ∧
      (∀ q ∈ parabLens2D, f' q ∈ K_MB →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f' (parabGuidingArcDiffeo (q 0) (q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) := by
  classical
  have hSq_pw : Pairwise fun a b : Fin N => Disjoint (r2bClosedSq (p a) (r_sq a)) (r2bClosedSq (p b) (r_sq b)) := by
    intro a b hab
    rw [Set.disjoint_left]; intro q hqa hqb
    have h1a := abs_le.mp hqa.1
    have h1b := abs_le.mp hqb.1
    exact Set.disjoint_left.mp (hStrip_pw hab)
      (show q 0 ∈ Set.Icc (p a 0 - r_sq a) (p a 0 + r_sq a) from ⟨by linarith, by linarith⟩)
      (show q 0 ∈ Set.Icc (p b 0 - r_sq b) (p b 0 + r_sq b) from ⟨by linarith, by linarith⟩)
  let scaleA (a : Fin N) (q : Euc 2) : Euc 2 := (r_sq a)⁻¹ • (q - p a)
  have hscale_mem : ∀ a q, q ∈ r2bClosedSq (p a) (r_sq a) → scaleA a q ∈ r2bUnitSq := fun a q hq => by
    constructor
    · change |(r_sq a)⁻¹ * (q 0 - p a 0)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a)), inv_mul_le_iff₀ (hr0 a), mul_one]; exact hq.1
    · change |(r_sq a)⁻¹ * (q 1 - p a 1)| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a)), inv_mul_le_iff₀ (hr0 a), mul_one]; exact hq.2
  have hscale_inv : ∀ a q, p a + r_sq a • scaleA a q = q := fun a q => by
    dsimp only [scaleA]
    rw [smul_smul, mul_inv_cancel₀ (hr0 a).ne', one_smul, add_sub_cancel]
  let f' : Euc 2 → M := fun q =>
    if h : ∃ a : Fin N, q ∈ r2bClosedSq (p a) (r_sq a) then
      G (Classical.choose h) (scaleA (Classical.choose h) q)
    else f q
  have hf'_on_sq : ∀ a q, q ∈ r2bClosedSq (p a) (r_sq a) → f' q = G a (scaleA a q) := fun a q hq => by
    have hex : ∃ b : Fin N, q ∈ r2bClosedSq (p b) (r_sq b) := ⟨a, hq⟩
    dsimp only [f']; rw [dif_pos hex]
    have hch_eq : Classical.choose hex = a := by
      by_contra hne
      exact Set.disjoint_left.mp (hSq_pw hne) (Classical.choose_spec hex) hq
    rw [hch_eq]
  have hf'_out : ∀ q, (∀ a, q ∉ r2bOpenSq (p a) (r_sq a)) → f' q = f q := fun q hq => by
    by_cases hex : ∃ a : Fin N, q ∈ r2bClosedSq (p a) (r_sq a)
    · rcases hex with ⟨a, hqa⟩
      rw [hf'_on_sq a q hqa]
      have hbdry : scaleA a q ∈ r2bUnitSqBdry := by
        have hnot_open := hq a
        have hsc := hscale_mem a q hqa
        have hor : |q 0 - p a 0| = r_sq a ∨ |q 1 - p a 1| = r_sq a := by
          by_cases h1 : |q 0 - p a 0| < r_sq a
          · right; exact le_antisymm hqa.2 (not_lt.mp fun h2 => hnot_open ⟨h1, h2⟩)
          · left; exact le_antisymm hqa.1 (not_lt.mp h1)
        dsimp only [r2bUnitSqBdry]
        refine le_antisymm (max_le hsc.1 hsc.2) ?_
        rcases hor with h1 | h2
        · refine le_trans ?_ (le_max_left _ _)
          change 1 ≤ |(r_sq a)⁻¹ * (q 0 - p a 0)|
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a)), h1, inv_mul_cancel₀ (hr0 a).ne']
        · refine le_trans ?_ (le_max_right _ _)
          change 1 ≤ |(r_sq a)⁻¹ * (q 1 - p a 1)|
          rw [abs_mul, abs_of_pos (inv_pos.mpr (hr0 a)), h2, inv_mul_cancel₀ (hr0 a).ne']
      rw [hG_bdry a _ hbdry, hscale_inv a q]
    · dsimp only [f']; rw [dif_neg hex]
  -- Continuity via closed cover `K_rem ∪ ⋃ a, r2bClosedSq (p a) (r_sq a)`:
  let K_rem : Set (Euc 2) := parabLens2D \ ⋃ a : Fin N, r2bOpenSq (p a) (r_sq a)
  have hOpenSq (a : Fin N) : IsOpen (r2bOpenSq (p a) (r_sq a)) :=
    (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)
  have hClosedSq (a : Fin N) : IsClosed (r2bClosedSq (p a) (r_sq a)) :=
    (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const).inter
      (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)
  have hKrem_cl : IsClosed K_rem :=
    isCompact_parabLens2D.isClosed.inter (isOpen_iUnion hOpenSq).isClosed_compl
  have hf'_cont_rem : ContinuousOn f' K_rem :=
    (hf_cont.mono Set.sdiff_subset).congr fun q hq =>
      hf'_out q fun a ha => hq.2 (Set.mem_iUnion.mpr ⟨a, ha⟩)
  have hf'_cont_sq (a : Fin N) : ContinuousOn f' (r2bClosedSq (p a) (r_sq a)) := by
    have hsc_c : Continuous (scaleA a) := (continuous_id.sub continuous_const).const_smul (r_sq a)⁻¹
    exact ((hG_cont a).comp hsc_c.continuousOn fun q hq => hscale_mem a q hq).congr fun q hq => hf'_on_sq a q hq
  have hf'_cont : ContinuousOn f' parabLens2D := by
    have hcov : parabLens2D = K_rem ∪ ⋃ a : Fin N, r2bClosedSq (p a) (r_sq a) := by
      ext q; constructor
      · intro hq
        by_cases h : ∃ a, q ∈ r2bOpenSq (p a) (r_sq a)
        · rcases h with ⟨a, ha⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨a, ha.1.le, ha.2.le⟩)
        · exact Or.inl ⟨hq, fun hu => by rcases Set.mem_iUnion.mp hu with ⟨a, ha⟩; exact h ⟨a, ha⟩⟩
      · rintro (h | h)
        · exact h.1
        · rcases Set.mem_iUnion.mp h with ⟨a, ha⟩
          exact parabLensInt2D_subset_parabLens2D (hSq_int a ha)
    rw [hcov]
    have hU_cl : IsClosed (⋃ a : Fin N, r2bClosedSq (p a) (r_sq a)) := isClosed_iUnion_of_finite hClosedSq
    have hU_cont : ContinuousOn f' (⋃ a : Fin N, r2bClosedSq (p a) (r_sq a)) := by
      have hfin : ∀ s : Finset (Fin N), ContinuousOn f' (⋃ a ∈ s, r2bClosedSq (p a) (r_sq a)) := fun s => by
        induction s using Finset.induction with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.set_biUnion_insert]
          exact (hf'_cont_sq a).union_of_isClosed ih (hClosedSq a)
            (isClosed_biUnion_finset fun b _ => hClosedSq b)
      simpa using hfin Finset.univ
    exact hf'_cont_rem.union_of_isClosed hU_cont hKrem_cl hU_cl
  refine ⟨f', hf'_cont, fun q _ hq => hf'_out q hq, ?_, ?_, ?_⟩
  · intro q hqb
    refine hf'_out q fun a ha => ?_
    have hint := hSq_int a ⟨ha.1.le, ha.2.le⟩
    rcases hqb.2 with hlo | hhi
    · linarith [hint.2.1]
    · linarith [hint.2.2]
  · rintro _ ⟨q, hq, rfl⟩
    by_cases hex : ∃ a : Fin N, q ∈ r2bClosedSq (p a) (r_sq a)
    · rcases hex with ⟨a, hqa⟩
      rw [hf'_on_sq a q hqa]
      exact Or.inr (Set.mem_iUnion.mpr ⟨a, scaleA a q, hscale_mem a q hqa, rfl⟩)
    · rw [hf'_out q fun a ha => hex ⟨a, ha.1.le, ha.2.le⟩]
      exact Or.inl ⟨q, ⟨hq, fun hu => by rcases Set.mem_iUnion.mp hu with ⟨a, ha⟩; exact hex ⟨a, ha.1.le, ha.2.le⟩⟩, rfl⟩
  · -- Verify literal `03D2B2` `c = 0` vertical corridor condition!
    intro q hq hqMB τ hτ
    let q' : Euc 2 := parabGuidingArcDiffeo (q 0) (q 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])
    have hq'0 : q' 0 = q 0 := by simp [q', parabGuidingArcDiffeo]
    have hq'1 : q' 1 = q 0 ^ 2 - 1 + τ * (q 1 - (q 0 ^ 2 - 1)) := by simp [q', parabGuidingArcDiffeo]
    have hq'_lens : q' ∈ parabLens2D :=
      ⟨by rw [hq'0]; exact hq.1,
       by rw [hq'0, hq'1]; nlinarith [hτ.1, hq.2.1],
       by rw [hq'0, hq'1]; nlinarith [hτ.1, hτ.2, hq.2.1, hq.2.2]⟩
    have hq'1_le : q' 1 ≤ q 1 := by
      rw [hq'1]; nlinarith [hτ.2, hq.2.1]
    by_cases hq'_in : ∃ a : Fin N, q' ∈ r2bOpenSq (p a) (r_sq a)
    · rcases hq'_in with ⟨a, ha_open⟩
      have hq_x_le : |q 0 - p a 0| ≤ r_sq a := by rw [← hq'0]; exact ha_open.1.le
      have hq_x_mem : q 0 ∈ Set.Icc (p a 0 - r_sq a) (p a 0 + r_sq a) := by
        have h1 := abs_le.mp hq_x_le; exact ⟨by linarith, by linarith⟩
      -- No OTHER square `b ≠ a` can contain `q` (by `hStrip_pw`)!
      have hq_not_other : ∀ b : Fin N, b ≠ a → q ∉ r2bOpenSq (p b) (r_sq b) := fun b hba hqb => by
        have hbx : q 0 ∈ Set.Icc (p b 0 - r_sq b) (p b 0 + r_sq b) := by
          have h1 := abs_lt.mp hqb.1; exact ⟨by linarith, by linarith⟩
        exact Set.disjoint_left.mp (hStrip_pw hba) hbx hq_x_mem
      -- Therefore `q` MUST lie in `r2bOpenSq (p a) (r_sq a)` (otherwise `f' q = f q ∉ K_MB` by `hf_noMB_strips`)!
      have hq_in_a : q ∈ r2bOpenSq (p a) (r_sq a) := by
        by_contra hnot
        have hnot_all : ∀ b : Fin N, q ∉ r2bOpenSq (p b) (r_sq b) := fun b => by
          by_cases hba : b = a
          · subst hba; exact hnot
          · exact hq_not_other b hba
        rw [hf'_out q hnot_all] at hqMB
        exact hf_noMB_strips a q hq hq_x_le hnot hqMB
      have hq_cl : q ∈ r2bClosedSq (p a) (r_sq a) := ⟨hq_in_a.1.le, hq_in_a.2.le⟩
      have hq'_cl : q' ∈ r2bClosedSq (p a) (r_sq a) := ⟨ha_open.1.le, ha_open.2.le⟩
      rw [hf'_on_sq a q hq_cl] at hqMB
      rw [hf'_on_sq a q' hq'_cl]
      have hsc_q := hscale_mem a q hq_cl
      have hsc_q' := hscale_mem a q' hq'_cl
      have hv'_mem : (scaleA a q') 1 ∈ Set.Icc (-1 : ℝ) ((scaleA a q) 1) := by
        refine ⟨(abs_le.mp hsc_q'.2).1, ?_⟩
        change (r_sq a)⁻¹ * (q' 1 - p a 1) ≤ (r_sq a)⁻¹ * (q 1 - p a 1)
        exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (hr0 a).le)
      have hsc_eq : scaleA a q' = WithLp.toLp 2 ![(scaleA a q) 0, (scaleA a q') 1] := by
        ext i; fin_cases i
        · change (r_sq a)⁻¹ * (q' 0 - p a 0) = (r_sq a)⁻¹ * (q 0 - p a 0)
          rw [hq'0]
        · rfl
      rw [hsc_eq]
      exact hG_vert a (scaleA a q) hsc_q hqMB ((scaleA a q') 1) hv'_mem
    · push Not at hq'_in
      rw [hf'_out q' hq'_in]
      exact hf_nobB_out q' hq'_lens hq'_in

end SimultaneousSquareCutCap

#print axioms r2b_exists_distinct_x_shear_parabLens2D
#print axioms r2b_exists_local_rot_diffeo_2d
#print axioms r2b_corridor_cylinder_commutator_cap_sq
#print axioms r2b_corridor_annulus_cap_sq
#print axioms r2b_parabLens_sq_cut_and_cap_vert_corridor

end Poincare4DModern.Core
