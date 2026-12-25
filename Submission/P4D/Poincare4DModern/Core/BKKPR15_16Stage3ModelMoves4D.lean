import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3Helpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 3 Model Moves: Sphere Guiding Arcs & Explicit Parabola-Lens 4D Whitney Move
(Behrens–Kalmár–Kim–Powell–Ray 2021, Lemma 15.3)

This module provides the exact Euclidean / `S²` building blocks for BKKPR Lemma 15.3:

1. **Part A — Pairwise Disjoint Smooth Embedded Arcs in `SphereS2 \ Z`**:
   - `exists_pairwiseDisjoint_arcs_in_sphereS2`: stereographic lift of
     `exists_pairwiseDisjoint_arcs_in_openD2` avoiding a finite set `Z ⊂ SphereS2`.
2. **Part B — Explicit Polynomial Parabola-Lens 4D Whitney Move Model**:
   - `parabSheetF (s t) = (0, s, s² - 1, t)` and `parabSheetG (t s) = (t, s, 1 - s², 0)`:
     intersect transversely at EXACTLY `(0, ±1, 0, 0)` with exact opposite signs (`det = ±4`),
     bounding the flat Whitney lens `W_lens = {(0, s, y, 0) | s² - 1 ≤ y ≤ 1 - s²}` with
     global constant Whitney normal frame `(e₀, e₃)` (`ω = 0`).
   - `whitneyMovedHeight δ ε t s` and `whitneyMovedFramed4D δ ε η z`:
     explicit `C^∞` framed moved sheet agreeing identically with `parabSheetG` outside
     `{|t| < ε, s² < 1 + δ}`, triangular Jacobian determinant `η² ≠ 0` everywhere, staying
     inside the arbitrarily thin `δ`-neighborhood of `W_lens`, and 100% disjoint from
     `parabSheetF`.
   - `exists_exact_pair_roots_1d` and `exists_exact_quad_roots_2d`:
     elementary `C¹` contraction / IVT exact root counting theorems showing that for all
     sufficiently small `ε > 0`:
     * any smooth transverse surface meeting `int(W_lens)` meets `whitneyMovedFramed4D` in
       EXACTLY TWO opposite-sign transverse points (near `t = ±ε * τ*`), and
     * any self-intersection of `int(W_lens)` produces EXACTLY FOUR transverse points
       (near `(±ε * τ₁*, ±ε * τ₂*)`), TWO of sign `+1` and TWO of sign `-1`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology unitInterval Manifold ContDiff BigOperators RealInnerProductSpace

/-! ## Part A — Pairwise Disjoint Smooth Embedded Arcs in `SphereS2 \ Z` -/

section SphereArcs

/-- `sphereS2HemispherePlus : Euc 2 → Euc 3` is globally injective. -/
lemma sphereS2HemispherePlus_injective : Function.Injective sphereS2HemispherePlus := by
  intro u v hEq
  have h0 : 2 * u 0 / stereoDenom u = 2 * v 0 / stereoDenom v := by
    simpa [sphereS2HemispherePlus] using congrArg (fun w : Euc 3 => w 0) hEq
  have h1 : 2 * u 1 / stereoDenom u = 2 * v 1 / stereoDenom v := by
    simpa [sphereS2HemispherePlus] using congrArg (fun w : Euc 3 => w 1) hEq
  have h2 : (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = (1 - v 0 ^ 2 - v 1 ^ 2) / stereoDenom v := by
    simpa [sphereS2HemispherePlus] using congrArg (fun w : Euc 3 => w 2) hEq
  have hdu : 0 < stereoDenom u := stereoDenom_pos u
  have hdv : 0 < stereoDenom v := stereoDenom_pos v
  have h1p : ∀ w : Euc 2, 1 + (1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w = 2 / stereoDenom w := fun w => by
    have hd := (stereoDenom_pos w).ne'
    unfold stereoDenom at hd ⊢
    field_simp [hd]; ring
  have hden_eq : stereoDenom u = stereoDenom v := by
    have hsum : 2 / stereoDenom u = 2 / stereoDenom v := by
      rw [← h1p u, ← h1p v, h2]
    have hmul : 2 * stereoDenom v = 2 * stereoDenom u := by
      field_simp [hdu.ne', hdv.ne'] at hsum; linarith
    linarith
  rw [hden_eq] at h0 h1
  have hu0 : u 0 = v 0 := by
    have := (div_left_inj' hdv.ne').mp h0; linarith
  have hu1 : u 1 = v 1 := by
    have := (div_left_inj' hdv.ne').mp h1; linarith
  ext i; fin_cases i <;> assumption

/-- `sphereReflectTo p_north` maps `p_south = -p_north` to the south pole `(0, 0, -1)`. -/
lemma sphereReflectTo_neg_self (p : SphereS2) :
    sphereReflectTo p (-p.1) = WithLp.toLp 2 ![(0 : ℝ), 0, -1] := by
  have h1 := sphereReflectTo_smul p (-1 : ℝ) p.1
  rw [neg_one_smul] at h1
  have h2 : sphereReflectTo p p.1 = WithLp.toLp 2 ![(0 : ℝ), 0, 1] := by
    have h := congrArg (sphereReflectTo p) (sphereReflectTo_northPole p)
    rw [sphereReflectTo_involutive p] at h
    exact h.symm
  rw [h1, h2]
  ext i; fin_cases i <;> simp

/-- For any `y : SphereS2` with `y.1 ≠ -p.1`, the reflected vector `sphereReflectTo p y.1`
has third coordinate strictly greater than `-1`. -/
lemma sphereReflectTo_coord2_gt_neg_one {p y : SphereS2} (hne : y.1 ≠ -p.1) :
    -(1 : ℝ) < (sphereReflectTo p y.1) 2 := by
  let w : SphereS2 := ⟨sphereReflectTo p y.1, sphereReflectTo_mem_sphere p y.2⟩
  have hsq := sphereS2_norm_sq_coords w
  have hge : -(1 : ℝ) ≤ w.1 2 := by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact hlt
  · exfalso
    have hw0 : w.1 0 = 0 := by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    have hw1 : w.1 1 = 0 := by nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
    have hw_south : sphereReflectTo p y.1 = WithLp.toLp 2 ![(0 : ℝ), 0, -1] := by
      ext i; fin_cases i
      · exact hw0
      · exact hw1
      · exact heq.symm
    have hinv := congrArg (sphereReflectTo p) hw_south
    rw [sphereReflectTo_involutive p, ← sphereReflectTo_neg_self p, sphereReflectTo_involutive p] at hinv
    exact hne hinv

/-- `SphereS2` is infinite. -/
lemma infinite_sphereS2 : (Set.univ : Set SphereS2).Infinite := by
  refine Set.infinite_univ_iff.mpr (Infinite.of_injective
    (fun t : ℝ => (⟨sphereS2HemispherePlus (WithLp.toLp 2 ![t, (0 : ℝ)]),
      sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2)) ?_)
  intro t₁ t₂ hEq
  have h1 := sphereS2HemispherePlus_injective (congrArg Subtype.val hEq)
  simpa using congrArg (fun u : Euc 2 => u 0) h1

/-- **Pairwise Disjoint Smooth Embedded Arcs with Disjoint Collars in `SphereS2 \ Z`**:
Given `m : ℕ` pairs `(a k, b k)` of `2m` distinct points in `SphereS2 \ Z` (`Z` finite), produces
a smooth injective chart `Ψ_S : Euc 2 → SphereS2`, heights `y_arc : Fin m → ℝ`, and a margin `δ > 0`
such that `Ψ_S` is a global `C^∞` stereographic immersion (`fderiv` injective everywhere), maps
`(-1/4, y_arc k) ↦ a k` and `(1/4, y_arc k) ↦ b k`, keeps all pairwise disjoint closed rectangles
`[-1/4 - δ, 1/4 + δ] × [y_arc k - δ, y_arc k + δ]` inside `SphereS2 \ Z`, and agrees with a fixed
stereographic chart outside `OpenD2`! -/
theorem exists_pairwiseDisjoint_arcs_in_sphereS2 {m : ℕ}
    (a b : Fin m → SphereS2) {Z : Set SphereS2} (hZ : Z.Finite)
    (ha_Z : ∀ k, a k ∉ Z) (hb_Z : ∀ k, b k ∉ Z)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ k₁ k₂, a k₁ ≠ b k₂) :
    ∃ (p_north : SphereS2) (R : ℝ) (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc : Fin m → ℝ) (δ : ℝ),
      0 < R ∧ 0 < δ ∧
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      (∀ k, sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc k]))) = (a k).1) ∧
      (∀ k, sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc k]))) = (b k).1) ∧
      (∀ k (u : Euc 2), |u 0| ≤ 1 / 4 + δ → |u 1 - y_arc k| ≤ δ →
        (⟨sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u)),
          sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) ∉ Z) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → 2 * δ < |y_arc k₁ - y_arc k₂|) := by
  classical
  let AllBad : Set SphereS2 := Z ∪ Set.range a ∪ Set.range b
  have hAll_fin : AllBad.Finite := (hZ.union (Set.finite_range a)).union (Set.finite_range b)
  obtain ⟨p_south, _, hp_south_not⟩ := (infinite_sphereS2.sdiff hAll_fin).nonempty
  let p_north : SphereS2 := ⟨-p_south.1, by
    show -p_south.1 ∈ Metric.sphere (0 : Euc 3) 1
    rw [mem_sphere_zero_iff_norm, norm_neg]
    exact mem_sphere_zero_iff_norm.mp p_south.2⟩
  have hp_neg : -p_north.1 = p_south.1 := neg_neg p_south.1
  let toU : SphereS2 → Euc 2 := fun y =>
    sphereUPlus ⟨sphereReflectTo p_north y.1, sphereReflectTo_mem_sphere p_north y.2⟩
  have htoU_inv : ∀ y : SphereS2, y ∈ AllBad →
      sphereReflectTo p_north (sphereS2HemispherePlus (toU y)) = y.1 := fun y hy => by
    have hne : y.1 ≠ -p_north.1 := fun h => hp_south_not (by
      have hy_eq : y = p_south := Subtype.ext (h.trans hp_neg)
      exact hy_eq ▸ hy)
    have hgt := sphereReflectTo_coord2_gt_neg_one hne
    have hplus := sphereS2HemispherePlus_uPlus
      (y := ⟨sphereReflectTo p_north y.1, sphereReflectTo_mem_sphere p_north y.2⟩) hgt
    change sphereReflectTo p_north (sphereS2HemispherePlus (sphereUPlus _)) = y.1
    rw [hplus, sphereReflectTo_involutive p_north]
  -- Pick `R > 0` strictly larger than `‖toU y‖` for all `y ∈ AllBad`!
  let S_fin : Finset SphereS2 := hAll_fin.toFinset
  let R : ℝ := 1 + ∑ y ∈ S_fin, ‖toU y‖
  have hR_pos : 0 < R := by
    dsimp only [R]
    have hnn : 0 ≤ ∑ y ∈ S_fin, ‖toU y‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have htoU_lt : ∀ y ∈ AllBad, ‖toU y‖ < R := fun y hy => by
    have hyS : y ∈ S_fin := hAll_fin.mem_toFinset.mpr hy
    have hle : ‖toU y‖ ≤ ∑ w ∈ S_fin, ‖toU w‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) hyS
    dsimp only [R]; linarith
  let a2 : Fin m → Euc 2 := fun k => R⁻¹ • toU (a k)
  let b2 : Fin m → Euc 2 := fun k => R⁻¹ • toU (b k)
  let Z2 : Set (Euc 2) := (fun y : SphereS2 => R⁻¹ • toU y) '' Z
  have hZ2_fin : Z2.Finite := hZ.image _
  have ha2_open : ∀ k, a2 k ∈ OpenD2 := fun k => by
    rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    rw [inv_mul_lt_iff₀ hR_pos, mul_one]
    exact htoU_lt (a k) (Or.inl (Or.inr ⟨k, rfl⟩))
  have hb2_open : ∀ k, b2 k ∈ OpenD2 := fun k => by
    rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR_pos)]
    rw [inv_mul_lt_iff₀ hR_pos, mul_one]
    exact htoU_lt (b k) (Or.inr ⟨k, rfl⟩)
  have htoU_inj : Set.InjOn toU AllBad := fun y₁ hy₁ y₂ hy₂ hEq => by
    apply Subtype.ext
    rw [← htoU_inv y₁ hy₁, ← htoU_inv y₂ hy₂, hEq]
  have ha2_Z : ∀ k, a2 k ∉ Z2 := by
    rintro k ⟨z, hzZ, hEq⟩
    have h1 : toU z = toU (a k) := smul_right_injective (Euc 2) (inv_ne_zero hR_pos.ne') hEq
    have h2 : z = a k := htoU_inj (Or.inl (Or.inl hzZ)) (Or.inl (Or.inr ⟨k, rfl⟩)) h1
    exact ha_Z k (h2 ▸ hzZ)
  have hb2_Z : ∀ k, b2 k ∉ Z2 := by
    rintro k ⟨z, hzZ, hEq⟩
    have h1 : toU z = toU (b k) := smul_right_injective (Euc 2) (inv_ne_zero hR_pos.ne') hEq
    have h2 : z = b k := htoU_inj (Or.inl (Or.inl hzZ)) (Or.inr ⟨k, rfl⟩) h1
    exact hb_Z k (h2 ▸ hzZ)
  have ha2_inj : Function.Injective a2 := fun k₁ k₂ hEq => by
    have h1 : toU (a k₁) = toU (a k₂) := smul_right_injective (Euc 2) (inv_ne_zero hR_pos.ne') hEq
    exact ha_inj (htoU_inj (Or.inl (Or.inr ⟨k₁, rfl⟩)) (Or.inl (Or.inr ⟨k₂, rfl⟩)) h1)
  have hb2_inj : Function.Injective b2 := fun k₁ k₂ hEq => by
    have h1 : toU (b k₁) = toU (b k₂) := smul_right_injective (Euc 2) (inv_ne_zero hR_pos.ne') hEq
    exact hb_inj (htoU_inj (Or.inr ⟨k₁, rfl⟩) (Or.inr ⟨k₂, rfl⟩) h1)
  have hab2_disj : ∀ k₁ k₂, a2 k₁ ≠ b2 k₂ := fun k₁ k₂ hEq => by
    have h1 : toU (a k₁) = toU (b k₂) := smul_right_injective (Euc 2) (inv_ne_zero hR_pos.ne') hEq
    exact hab_disj k₁ k₂ (htoU_inj (Or.inl (Or.inr ⟨k₁, rfl⟩)) (Or.inr ⟨k₂, rfl⟩) h1)
  obtain ⟨Ψ, y_arc, δ, hδ_pos, hΨ_cd, hΨ_scd, hΨ_out, hΨ_a, hΨ_b, hΨ_rect, hΨ_sep⟩ :=
    exists_pairwiseDisjoint_arcs_in_openD2 a2 b2 hZ2_fin ha2_open hb2_open ha2_Z hb2_Z ha2_inj hb2_inj hab2_disj
  refine ⟨p_north, R, Ψ, y_arc, δ, hR_pos, hδ_pos, hΨ_cd, hΨ_scd, hΨ_out, ?_, ?_, ?_, hΨ_sep⟩
  · intro k
    rw [hΨ_a k]
    change sphereReflectTo p_north (sphereS2HemispherePlus (R • (R⁻¹ • toU (a k)))) = (a k).1
    rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    exact htoU_inv (a k) (Or.inl (Or.inr ⟨k, rfl⟩))
  · intro k
    rw [hΨ_b k]
    change sphereReflectTo p_north (sphereS2HemispherePlus (R • (R⁻¹ • toU (b k)))) = (b k).1
    rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    exact htoU_inv (b k) (Or.inr ⟨k, rfl⟩)
  · intro k u hu0 hu1 hmemZ
    set z : SphereS2 := ⟨sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u)),
      sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩
    have hz_eq : sphereReflectTo p_north (sphereS2HemispherePlus (toU z)) =
        sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u)) := htoU_inv z (Or.inl (Or.inl hmemZ))
    have hplus_eq : sphereS2HemispherePlus (toU z) = sphereS2HemispherePlus (R • Ψ u) := by
      have h := congrArg (sphereReflectTo p_north) hz_eq
      rwa [sphereReflectTo_involutive, sphereReflectTo_involutive] at h
    have htoU_z : toU z = R • Ψ u := sphereS2HemispherePlus_injective hplus_eq
    have hΨu_Z2 : Ψ u ∈ Z2 := by
      refine ⟨z, hmemZ, ?_⟩
      dsimp only
      rw [htoU_z, smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul]
    exact (hΨ_rect k u hu0 hu1).2 hΨu_Z2

end SphereArcs

/-! ## Part B — Explicit Polynomial Parabola-Lens 4D Whitney Move Model -/

section ParabolaWhitneyMove4D

/-- Stationary sheet `Σ_F(s, t) = (0, s, s² - 1, t)` (bottom arc of the parabola lens). -/
def parabSheetF (p : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![(0 : ℝ), p 0, p 0 ^ 2 - 1, p 1]

/-- Moving sheet `Σ_G(t, s) = (t, s, 1 - s², 0)` (top arc of the parabola lens). -/
def parabSheetG (p : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![p 0, p 1, 1 - p 1 ^ 2, (0 : ℝ)]

lemma parabSheetF_contDiff : ContDiff ℝ ∞ parabSheetF := by
  have h0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 => fun i : Fin 4 =>
      (![(0 : ℝ), p 0, p 0 ^ 2 - 1, p 1] : Fin 4 → ℝ) i) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact contDiff_const
    · exact h0
    · exact (h0.pow 2).sub contDiff_const
    · exact h1
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma parabSheetG_contDiff : ContDiff ℝ ∞ parabSheetG := by
  have h0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 => fun i : Fin 4 =>
      (![p 0, p 1, 1 - p 1 ^ 2, (0 : ℝ)] : Fin 4 → ℝ) i) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact h0
    · exact h1
    · exact contDiff_const.sub (h1.pow 2)
    · exact contDiff_const
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

/-- Exact coincidence set of `parabSheetF` and `parabSheetG`: ONLY `s = ±1, t = 0`! -/
lemma parabSheetF_eq_parabSheetG_iff (p q : Euc 2) :
    parabSheetF p = parabSheetG q ↔
      (p = WithLp.toLp 2 ![(1 : ℝ), 0] ∧ q = WithLp.toLp 2 ![(0 : ℝ), 1]) ∨
      (p = WithLp.toLp 2 ![-(1 : ℝ), 0] ∧ q = WithLp.toLp 2 ![(0 : ℝ), -1]) := by
  constructor
  · intro hEq
    have h0 : (0 : ℝ) = q 0 := by simpa [parabSheetF, parabSheetG] using congrArg (fun v : Euc4 => v 0) hEq
    have h1 : p 0 = q 1 := by simpa [parabSheetF, parabSheetG] using congrArg (fun v : Euc4 => v 1) hEq
    have h2 : p 0 ^ 2 - 1 = 1 - q 1 ^ 2 := by simpa [parabSheetF, parabSheetG] using congrArg (fun v : Euc4 => v 2) hEq
    have h3 : p 1 = 0 := by simpa [parabSheetF, parabSheetG] using congrArg (fun v : Euc4 => v 3) hEq
    rw [← h1] at h2
    have hsq : p 0 ^ 2 = 1 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hp
    · left
      constructor
      · ext i; fin_cases i <;> simp [hp, h3]
      · ext i; fin_cases i <;> simp [← h0, ← h1, hp]
    · right
      constructor
      · ext i; fin_cases i <;> simp [hp, h3]
      · ext i; fin_cases i <;> simp [← h0, ← h1, hp]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> (ext i; fin_cases i <;> norm_num [parabSheetF, parabSheetG])

/-- Explicit smooth height function `h_{δ,ε}(t, s)` of the moved sheet `Σ_G` across the parabola lens
`W_lens = {s² - 1 ≤ y ≤ 1 - s²}`:
- `= 1 - s²` outside `{|t| < ε ∧ s² < 1 + δ}`,
- `= s² - 1 - 2δ < s² - 1` at `t = 0, |s| ≤ 1`,
- strictly increasing in `t` on `(0, ε)` and strictly decreasing in `t` on `(-ε, 0)` for `s² < 1 + δ`! -/
def whitneyMovedHeight (δ ε t s : ℝ) : ℝ :=
  (1 - s ^ 2) - 2 * (1 + δ - s ^ 2) * Real.smoothTransition (1 - (t / ε) ^ 2) *
    Real.smoothTransition ((1 + δ - s ^ 2) / δ)

/-- Explicit framed 4D moved sheet `G_moved(t, s, v₀, v₁) = (t, s, whitneyMovedHeight δ ε t s + η v₀, η v₁)`. -/
def whitneyMovedFramed4D (δ ε η : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, z 1, whitneyMovedHeight δ ε (z 0) (z 1) + η * z 2, η * z 3]

/-- Core 2D map `(t, s) ↦ whitneyMovedFramed4D δ ε η (t, s, 0, 0)`. -/
def whitneyMovedCore (δ ε : ℝ) (p : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![p 0, p 1, whitneyMovedHeight δ ε (p 0) (p 1), (0 : ℝ)]

lemma whitneyMovedHeight_contDiff (δ ε : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => whitneyMovedHeight δ ε p.1 p.2) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 : ℝ) - p.2 ^ 2) := contDiff_const.sub (contDiff_snd.pow 2)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (2 : ℝ) * (1 + δ - p.2 ^ 2)) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_snd.pow 2))
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition (1 - (p.1 / ε) ^ 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_fst.div_const ε).pow 2))
  have h4 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.smoothTransition ((1 + δ - p.2 ^ 2) / δ)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_snd.pow 2)).div_const δ)
  exact h1.sub ((h2.mul h3).mul h4)

lemma whitneyMovedFramed4D_contDiff (δ ε η : ℝ) : ContDiff ℝ ∞ (whitneyMovedFramed4D δ ε η) := by
  have hz : ∀ k : Fin 4, ContDiff ℝ ∞ (fun z : Euc4 => z k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hh : ContDiff ℝ ∞ (fun z : Euc4 => whitneyMovedHeight δ ε (z 0) (z 1)) :=
    (whitneyMovedHeight_contDiff δ ε).comp ((hz 0).prodMk (hz 1))
  have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 4 =>
      (![z 0, z 1, whitneyMovedHeight δ ε (z 0) (z 1) + η * z 2, η * z 3] : Fin 4 → ℝ) i) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact hz 0
    · exact hz 1
    · exact hh.add (contDiff_const.mul (hz 2))
    · exact contDiff_const.mul (hz 3)
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

lemma whitneyMovedCore_contDiff (δ ε : ℝ) : ContDiff ℝ ∞ (whitneyMovedCore δ ε) := by
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hh : ContDiff ℝ ∞ (fun p : Euc 2 => whitneyMovedHeight δ ε (p 0) (p 1)) :=
    (whitneyMovedHeight_contDiff δ ε).comp (hp0.prodMk hp1)
  have hpi : ContDiff ℝ ∞ (fun p : Euc 2 => fun i : Fin 4 =>
      (![p 0, p 1, whitneyMovedHeight δ ε (p 0) (p 1), (0 : ℝ)] : Fin 4 → ℝ) i) := by
    rw [contDiff_pi]; intro i; fin_cases i
    · exact hp0
    · exact hp1
    · exact hh
    · exact contDiff_const
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi

/-- Outside `{|t| < ε ∧ s² < 1 + δ}`, `whitneyMovedHeight δ ε t s = 1 - s²` identically! -/
lemma whitneyMovedHeight_outside {δ ε t s : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hout : ε ≤ |t| ∨ 1 + δ ≤ s ^ 2) :
    whitneyMovedHeight δ ε t s = 1 - s ^ 2 := by
  unfold whitneyMovedHeight
  rcases hout with ht | hs
  · have hge : 1 ≤ (t / ε) ^ 2 := by
      have h1 : 1 ≤ |t / ε| := by rw [abs_div, abs_of_pos hε, one_le_div hε]; exact ht
      rw [← sq_abs (t / ε)]; nlinarith [abs_nonneg (t / ε)]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul, sub_zero]
  · have hle : (1 + δ - s ^ 2) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, sub_zero]

lemma whitneyMovedFramed4D_outside {δ ε η : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {z : Euc4}
    (hout : ε ≤ |z 0| ∨ 1 + δ ≤ z 1 ^ 2) :
    whitneyMovedFramed4D δ ε η z = WithLp.toLp 2 ![z 0, z 1, (1 - z 1 ^ 2) + η * z 2, η * z 3] := by
  ext i; fin_cases i <;> simp [whitneyMovedFramed4D, whitneyMovedHeight_outside hδ hε hout]

/-- Exact height enclosure: for ALL `(t, s) ∈ ℝ²`,
`min (1 - s²) (s² - 1 - 2δ) ≤ whitneyMovedHeight δ ε t s ≤ 1 - s²`! -/
lemma whitneyMovedHeight_bounds {δ ε : ℝ} (hδ : 0 < δ) (t s : ℝ) :
    (s ^ 2 ≤ 1 + δ → s ^ 2 - 1 - 2 * δ ≤ whitneyMovedHeight δ ε t s ∧ whitneyMovedHeight δ ε t s ≤ 1 - s ^ 2) := by
  intro hs
  unfold whitneyMovedHeight
  have h1 := Real.smoothTransition.nonneg (1 - (t / ε) ^ 2)
  have h2 := Real.smoothTransition.le_one (1 - (t / ε) ^ 2)
  have h3 := Real.smoothTransition.nonneg ((1 + δ - s ^ 2) / δ)
  have h4 := Real.smoothTransition.le_one ((1 + δ - s ^ 2) / δ)
  have hprod0 : 0 ≤ Real.smoothTransition (1 - (t / ε) ^ 2) * Real.smoothTransition ((1 + δ - s ^ 2) / δ) :=
    mul_nonneg h1 h3
  have hprod1 : Real.smoothTransition (1 - (t / ε) ^ 2) * Real.smoothTransition ((1 + δ - s ^ 2) / δ) ≤ 1 := by
    calc Real.smoothTransition (1 - (t / ε) ^ 2) * Real.smoothTransition ((1 + δ - s ^ 2) / δ)
        ≤ 1 * 1 := mul_le_mul h2 h4 h3 zero_le_one
      _ = 1 := one_mul 1
  have hcoeff : 0 ≤ 2 * (1 + δ - s ^ 2) := by linarith
  have hmul_nn : 0 ≤ 2 * (1 + δ - s ^ 2) *
      Real.smoothTransition (1 - (t / ε) ^ 2) * Real.smoothTransition ((1 + δ - s ^ 2) / δ) := by
    rw [mul_assoc]; exact mul_nonneg hcoeff hprod0
  have hmul_le : 2 * (1 + δ - s ^ 2) *
      Real.smoothTransition (1 - (t / ε) ^ 2) * Real.smoothTransition ((1 + δ - s ^ 2) / δ) ≤
      2 * (1 + δ - s ^ 2) := by
    rw [mul_assoc]; exact mul_le_of_le_one_right hcoeff hprod1
  constructor <;> linarith

/-- **Complete Disjointness from `parabSheetF`**:
For ALL `δ > 0, ε > 0`, `whitneyMovedCore δ ε` is 100% DISJOINT from `parabSheetF`! -/
lemma whitneyMovedCore_disjoint_parabSheetF {δ ε : ℝ} (hδ : 0 < δ) (_hε : 0 < ε) :
    Disjoint (Set.range (whitneyMovedCore δ ε)) (Set.range parabSheetF) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨p, hEq⟩
  have h0 : q 0 = 0 := by simpa [whitneyMovedCore, parabSheetF] using congrArg (fun v : Euc4 => v 0) hEq.symm
  have h1 : q 1 = p 0 := by simpa [whitneyMovedCore, parabSheetF] using congrArg (fun v : Euc4 => v 1) hEq.symm
  have h2 : whitneyMovedHeight δ ε (q 0) (q 1) = p 0 ^ 2 - 1 := by
    simpa [whitneyMovedCore, parabSheetF] using congrArg (fun v : Euc4 => v 2) hEq.symm
  rw [h0, h1] at h2
  unfold whitneyMovedHeight at h2
  have hst0 : Real.smoothTransition (1 - (0 / ε) ^ 2) = 1 := by
    rw [zero_div, zero_pow (by norm_num), sub_zero]
    exact Real.smoothTransition.one_of_one_le le_rfl
  rw [hst0, mul_one] at h2
  by_cases hs1 : p 0 ^ 2 ≤ 1
  · have hge : 1 ≤ (1 + δ - p 0 ^ 2) / δ := by rw [one_le_div hδ]; linarith
    rw [Real.smoothTransition.one_of_one_le hge, mul_one] at h2
    linarith
  · push Not at hs1
    by_cases hs2 : p 0 ^ 2 ≤ 1 + δ
    · have hnn : 0 ≤ 2 * (1 + δ - p 0 ^ 2) * Real.smoothTransition ((1 + δ - p 0 ^ 2) / δ) :=
        mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
      linarith
    · push Not at hs2
      have hle : (1 + δ - p 0 ^ 2) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, sub_zero] at h2
      linarith

/-- **Global Bijective Differential of `whitneyMovedFramed4D`**:
For ANY `δ, ε` and ANY `η ≠ 0`, `fderiv ℝ (whitneyMovedFramed4D δ ε η) z` is bijective at EVERY
`z : Euc4` (lower-triangular Jacobian with diagonal `(1, 1, η, η)`!). -/
lemma whitneyMovedFramed4D_bijective_fderiv (δ ε : ℝ) {η : ℝ} (hη : η ≠ 0) (z : Euc4) :
    Function.Bijective (fderiv ℝ (whitneyMovedFramed4D δ ε η) z) := by
  have hdiff := (whitneyMovedFramed4D_contDiff δ ε η).differentiable (by simp) z
  have hinj : Function.Injective (fderiv ℝ (whitneyMovedFramed4D δ ε η) z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hproj0 : (fderiv ℝ (whitneyMovedFramed4D δ ε η) z v) 0 = v 0 := by
      have hEq : (fun w : Euc4 => whitneyMovedFramed4D δ ε η w 0) = fun w => w 0 := funext fun _ => rfl
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun w : Euc4 => whitneyMovedFramed4D δ ε η w 0) z = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) := by
        rw [hEq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.fderiv
      simpa using congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h1.symm.trans h2)
    have hproj1 : (fderiv ℝ (whitneyMovedFramed4D δ ε η) z v) 1 = v 1 := by
      have hEq : (fun w : Euc4 => whitneyMovedFramed4D δ ε η w 1) = fun w => w 1 := funext fun _ => rfl
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun w : Euc4 => whitneyMovedFramed4D δ ε η w 1) z = EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) := by
        rw [hEq]; exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.fderiv
      simpa using congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h1.symm.trans h2)
    have hproj3 : (fderiv ℝ (whitneyMovedFramed4D δ ε η) z v) 3 = η * v 3 := by
      have hEq : (fun w : Euc4 => whitneyMovedFramed4D δ ε η w 3) = fun w => η * w 3 := funext fun _ => rfl
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
      have h2 : fderiv ℝ (fun w : Euc4 => whitneyMovedFramed4D δ ε η w 3) z =
          η • EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4) := by
        rw [hEq]; exact ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.const_mul η).fderiv
      simpa using congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) (h1.symm.trans h2)
    have hv0 : v 0 = 0 := by rw [← hproj0, hv]; rfl
    have hv1 : v 1 = 0 := by rw [← hproj1, hv]; rfl
    have hv3 : v 3 = 0 := by
      have h : η * v 3 = 0 := by rw [← hproj3, hv]; rfl
      exact (mul_eq_zero.mp h).resolve_left hη
    have hv_eq : v = v 2 • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) := by
      ext k; fin_cases k <;> simp [EuclideanSpace.single, hv0, hv1, hv3]
    have hd2 : HasDerivAt (fun t : ℝ => whitneyMovedFramed4D δ ε η (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2) η 0 := by
      have hEq : (fun t : ℝ => whitneyMovedFramed4D δ ε η (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2) =
          fun t => (whitneyMovedHeight δ ε (z 0) (z 1) + η * z 2) + η * t := by
        funext t; simp [whitneyMovedFramed4D, EuclideanSpace.single]; ring
      rw [hEq]
      have h1 := (hasDerivAt_const (0 : ℝ) (whitneyMovedHeight δ ε (z 0) (z 1) + η * z 2)).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul η)
      simpa using h1
    have hline2 : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
        (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) z).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))
    have h0' : z + (0 : ℝ) • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = z := by simp
    have hfd2 := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt).comp z hdiff.hasFDerivAt
    rw [← h0'] at hfd2
    have hcomp2 := hfd2.comp_hasDerivAt 0 hline2
    rw [h0'] at hcomp2
    have hcomp2' : HasDerivAt (fun t : ℝ => whitneyMovedFramed4D δ ε η (z + t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2)
        ((fderiv ℝ (whitneyMovedFramed4D δ ε η) z (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2) 0 :=
      hcomp2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have he2_2 : (fderiv ℝ (whitneyMovedFramed4D δ ε η) z (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))) 2 = η :=
      hcomp2'.unique hd2
    have hv2 : v 2 = 0 := by
      have h := congrArg (fun a : Euc4 => a 2) hv
      rw [hv_eq, map_smul] at h
      have hmul : v 2 * η = 0 := by simpa [he2_2] using h
      exact (mul_eq_zero.mp hmul).resolve_right hη
    ext k; fin_cases k <;> assumption
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Strict positivity of `deriv Real.smoothTransition` on any compact subinterval `[a, b] ⊂ (0, 1)`. -/
lemma exists_pos_lower_bound_deriv_smoothTransition {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Set.Icc a b, c ≤ deriv Real.smoothTransition x := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 2)).continuous_deriv (by simp)
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  exact ⟨deriv Real.smoothTransition x₀, deriv_smoothTransition_pos (lt_of_lt_of_le ha hx₀.1)
    (lt_of_le_of_lt hx₀.2 hb), fun x hx => hmin hx⟩

/-- Any continuous function on `[a, b]` whose derivative is strictly positive at EVERY zero in `(a, b)`
can have at most ONE zero in `(a, b)`! -/
private lemma unique_root_of_pos_deriv_at_roots {F : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hF_cont : ContinuousOn F (Set.Icc a₀ b₀))
    (hpos_d : ∀ t ∈ Set.Ioo a₀ b₀, F t = 0 → ∃ d : ℝ, 0 < d ∧ HasDerivAt F d t)
    {a b : ℝ} (ha : a₀ < a) (hab : a < b) (hb : b < b₀)
    (hFa : F a = 0) (hFb : F b = 0) : False := by
  obtain ⟨da, hda_pos, hFa_hd⟩ := hpos_d a ⟨ha, lt_trans hab hb⟩ hFa
  obtain ⟨db, hdb_pos, hFb_hd⟩ := hpos_d b ⟨lt_trans ha hab, hb⟩ hFb
  have hex_c : ∃ c ∈ Set.Ioo a b, 0 < F c := by
    have hev := (tendsto_order.mp hFa_hd.tendsto_slope_zero_right).1 0 hda_pos
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
    let h := min (r / 2) ((b - a) / 2)
    have hh_pos : 0 < h := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hab))
    have hh_lt_r : dist h 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have hslope : 0 < h⁻¹ * (F (a + h) - F a) := by simpa [smul_eq_mul] using hr hh_lt_r hh_pos
    rw [hFa, sub_zero] at hslope
    have hFc : 0 < F (a + h) := (mul_pos_iff_of_pos_left (inv_pos.mpr hh_pos)).mp hslope
    refine ⟨a + h, ⟨by linarith only [hh_pos], ?_⟩, hFc⟩
    have : h ≤ (b - a) / 2 := min_le_right _ _; linarith only [this, hab]
  obtain ⟨c, ⟨hac, hcb⟩, hFc_pos⟩ := hex_c
  have hex_d : ∃ d ∈ Set.Ioo c b, F d < 0 := by
    have hev := (tendsto_order.mp hFb_hd.tendsto_slope_zero_left).1 0 hdb_pos
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
    let h := min (r / 2) ((b - c) / 2)
    have hh_pos : 0 < h := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hcb))
    have hnh_lt_r : dist (-h) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    have hslope : 0 < (-h)⁻¹ * (F (b + -h) - F b) := by
      simpa [smul_eq_mul] using hr hnh_lt_r (neg_lt_zero.mpr hh_pos)
    rw [hFb, sub_zero, inv_neg, neg_mul, neg_pos] at hslope
    have hFd : F (b - h) < 0 := by
      have h1 : F (b + -h) < 0 := by
        by_contra hge; push Not at hge
        linarith only [hslope, mul_nonneg (inv_pos.mpr hh_pos).le hge]
      simpa [sub_eq_add_neg] using h1
    refine ⟨b - h, ⟨?_, by linarith only [hh_pos]⟩, hFd⟩
    have : h ≤ (b - c) / 2 := min_le_right _ _; linarith only [this, hcb]
  obtain ⟨d, ⟨hcd, hdb'⟩, hFd_neg⟩ := hex_d
  let S : Set ℝ := {t ∈ Set.Icc c d | F t ≤ 0}
  have hS_ne : S.Nonempty := ⟨d, ⟨hcd.le, le_rfl⟩, hFd_neg.le⟩
  have hS_bdd : BddBelow S := ⟨c, fun _ hx => hx.1.1⟩
  have hsub_ab : Set.Icc c d ⊆ Set.Icc a₀ b₀ := fun t ht =>
    ⟨by linarith only [ha, hac, ht.1], by linarith only [hdb', hb, ht.2]⟩
  have hS_cl : IsClosed S :=
    (hF_cont.mono hsub_ab).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t_star := sInf S
  have ht_star_mem : t_star ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
  have ht_star_gt : c < t_star := by
    rcases eq_or_lt_of_le ht_star_mem.1.1 with h | h
    · exfalso; have := ht_star_mem.2; rw [← h] at this; linarith only [hFc_pos, this]
    · exact h
  have ht_star_lt : t_star < d := by
    rcases eq_or_lt_of_le ht_star_mem.1.2 with h | h
    · exfalso
      have hc_at : ContinuousAt F d := hF_cont.continuousAt (Icc_mem_nhds (by linarith only [ha, hac, hcd]) (by linarith only [hdb', hb]))
      have hev := (tendsto_order.mp hc_at).2 0 hFd_neg
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
      let u := max c (d - r / 2)
      have hu_lt_d : u < d := max_lt hcd (by linarith only [hr_pos])
      have hu_mem : u ∈ S := by
        refine ⟨⟨le_max_left _ _, hu_lt_d.le⟩, (hr ?_).le⟩
        rw [Real.dist_eq, abs_lt]
        have h1 : d - r / 2 ≤ u := le_max_right _ _
        exact ⟨by linarith only [h1, hr_pos], by linarith only [hu_lt_d, hr_pos]⟩
      linarith only [csInf_le hS_bdd hu_mem, h, hu_lt_d]
    · exact h
  have hF_tstar : F t_star = 0 := by
    rcases lt_or_eq_of_le ht_star_mem.2 with hlt | heq
    · exfalso
      have hc_at : ContinuousAt F t_star :=
        hF_cont.continuousAt (Icc_mem_nhds (by linarith only [ha, hac, ht_star_gt]) (by linarith only [ht_star_lt, hdb', hb]))
      have hev := (tendsto_order.mp hc_at).2 0 hlt
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
      let u := max c (t_star - r / 2)
      have hu_lt : u < t_star := max_lt ht_star_gt (by linarith only [hr_pos])
      have hu_mem : u ∈ S := by
        refine ⟨⟨le_max_left _ _, (hu_lt.trans ht_star_lt).le⟩, (hr ?_).le⟩
        rw [Real.dist_eq, abs_lt]
        have h1 : t_star - r / 2 ≤ u := le_max_right _ _
        exact ⟨by linarith only [h1, hr_pos], by linarith only [hu_lt, hr_pos]⟩
      linarith only [csInf_le hS_bdd hu_mem, hu_lt]
    · exact heq
  obtain ⟨dt, hdt_pos, hF_hd⟩ := hpos_d t_star ⟨by linarith only [ha, hac, ht_star_gt], by linarith only [ht_star_lt, hdb', hb]⟩ hF_tstar
  have hev := (tendsto_order.mp hF_hd.tendsto_slope_zero_left).1 0 hdt_pos
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
  let h := min (r / 2) ((t_star - c) / 2)
  have hh_pos : 0 < h := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr ht_star_gt))
  have hslope : 0 < (-h)⁻¹ * (F (t_star + -h) - F t_star) := by
    have hnh : dist (-h) 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
    simpa [smul_eq_mul] using hr hnh (neg_lt_zero.mpr hh_pos)
  rw [hF_tstar, sub_zero, inv_neg, neg_mul, neg_pos] at hslope
  have hu_lt : t_star + -h < t_star := by linarith only [hh_pos]
  have hu_ge : c ≤ t_star + -h := by
    have h1 : h ≤ (t_star - c) / 2 := min_le_right _ _
    linarith only [h1, ht_star_gt]
  have hu_notS : t_star + -h ∉ S := fun hm => not_lt_of_ge (csInf_le hS_bdd hm) hu_lt
  have hFu_pos : 0 < F (t_star + -h) := by
    by_contra hle; push Not at hle
    exact hu_notS ⟨⟨hu_ge, (hu_lt.trans ht_star_lt).le⟩, hle⟩
  linarith only [hslope, mul_pos (inv_pos.mpr hh_pos) hFu_pos]

/-- **Exact 1D Opposite-Sign Pair Theorem (`exists_exact_pair_roots_1d`)**:
Given `0 < δ`, `0 < ε₀`, `C¹` functions `h₁, h₂ : ℝ → ℝ` on `[-ε₀, ε₀]` representing a smooth
transverse surface meeting `int(W_lens)` at `(0, h₁ 0, h₂ 0, 0)` (so `h₁ 0 ^ 2 < 1` and
`h₁ 0 ^ 2 - 1 < h₂ 0 < 1 - h₁ 0 ^ 2`), for all sufficiently small `0 < ε ≤ ε₀`, the equation
`whitneyMovedHeight δ ε t (h₁ t) = h₂ t` on `[-ε, ε]` has:
- **EXACTLY ONE** root `t⁺ ∈ (0, ε)` with strictly positive derivative `> 0`,
- **EXACTLY ONE** root `t⁻ ∈ (-ε, 0)` with strictly negative derivative `< 0`,
- and **NO OTHER ROOTS** in `[-ε, ε]`! -/
theorem exists_exact_pair_roots_1d {δ ε₀ M : ℝ} (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hM : 0 ≤ M)
    {h₁ h₂ : ℝ → ℝ}
    (hh₁_diff : ∀ t ∈ Set.Icc (-ε₀) ε₀, DifferentiableAt ℝ h₁ t)
    (hh₂_diff : ∀ t ∈ Set.Icc (-ε₀) ε₀, DifferentiableAt ℝ h₂ t)
    (hh₁_bd : ∀ t ∈ Set.Icc (-ε₀) ε₀, |deriv h₁ t| ≤ M)
    (hh₂_bd : ∀ t ∈ Set.Icc (-ε₀) ε₀, |deriv h₂ t| ≤ M)
    (hs_int : h₁ 0 ^ 2 < 1)
    (hy_lo : h₁ 0 ^ 2 - 1 < h₂ 0)
    (hy_hi : h₂ 0 < 1 - h₁ 0 ^ 2) :
    ∃ ε_max : ℝ, 0 < ε_max ∧ ε_max ≤ ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε_max →
        ∃ t_pos t_neg : ℝ,
          0 < t_pos ∧ t_pos < ε ∧
          -ε < t_neg ∧ t_neg < 0 ∧
          {t ∈ Set.Icc (-ε) ε | whitneyMovedHeight δ ε t (h₁ t) = h₂ t} = {t_pos, t_neg} ∧
          0 < deriv (fun t => whitneyMovedHeight δ ε t (h₁ t) - h₂ t) t_pos ∧
          deriv (fun t => whitneyMovedHeight δ ε t (h₁ t) - h₂ t) t_neg < 0 := by
  let s₀ := h₁ 0
  let y₀ := h₂ 0
  have hA₀_pos : 0 < 2 * (1 + δ - s₀ ^ 2) := by nlinarith
  let c₀ : ℝ := (1 - s₀ ^ 2 - y₀) / (2 * (1 + δ - s₀ ^ 2))
  have hc₀_pos : 0 < c₀ := div_pos (by linarith) hA₀_pos
  have hc₀_lt1 : c₀ < 1 := by
    dsimp only [c₀]; rw [div_lt_one hA₀_pos]; linarith
  -- Choose a strict margin `μ > 0` around `c₀` inside `(0, 1)`.
  let μ : ℝ := min (c₀ / 2) ((1 - c₀) / 2)
  have hμ_pos : 0 < μ := lt_min (half_pos hc₀_pos) (half_pos (sub_pos.mpr hc₀_lt1))
  have hc_lo_pos : 0 < c₀ - μ := by have : μ ≤ c₀ / 2 := min_le_left _ _; linarith
  have hc_hi_lt1 : c₀ + μ < 1 := by have : μ ≤ (1 - c₀) / 2 := min_le_right _ _; linarith
  -- By strict monotonicity of `Real.smoothTransition` on `[0, 1]`, find `[u_lo, u_hi] ⊂ (0, 1)`
  -- such that `smoothTransition u ∈ [c₀ - μ, c₀ + μ]` implies `u ∈ [u_lo, u_hi]`.
  have hst_cont : Continuous Real.smoothTransition := (Real.smoothTransition.contDiff (n := 1)).continuous
  have hst_0 : Real.smoothTransition 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hst_1 : Real.smoothTransition 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  obtain ⟨u_lo, hu_lo_Icc, hu_lo_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hst_cont.continuousOn (show c₀ - μ ∈ Set.Icc (Real.smoothTransition 0) (Real.smoothTransition 1) by
      rw [hst_0, hst_1]; exact ⟨hc_lo_pos.le, by linarith⟩)
  obtain ⟨u_hi, hu_hi_Icc, hu_hi_eq⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    hst_cont.continuousOn (show c₀ + μ ∈ Set.Icc (Real.smoothTransition 0) (Real.smoothTransition 1) by
      rw [hst_0, hst_1]; exact ⟨by linarith, hc_hi_lt1.le⟩)
  have hu_lo_pos : 0 < u_lo := by
    rcases eq_or_lt_of_le hu_lo_Icc.1 with h | h
    · exfalso; rw [← h, hst_0] at hu_lo_eq; linarith
    · exact h
  have hu_hi_lt1 : u_hi < 1 := by
    rcases eq_or_lt_of_le hu_hi_Icc.2 with h | h
    · exfalso; rw [h, hst_1] at hu_hi_eq; linarith
    · exact h
  have hu_le : u_lo ≤ u_hi := by
    by_contra hlt; push Not at hlt
    have := strictMonoOn_smoothTransition hu_hi_Icc hu_lo_Icc hlt
    linarith
  obtain ⟨d_min, hd_min_pos, hd_min⟩ :=
    exists_pos_lower_bound_deriv_smoothTransition hu_lo_pos hu_le hu_hi_lt1
  -- Set Lipschitz/displacement budget so on `[-ε, ε]`:
  -- (1) `|h₁ t| < 1` (so `b_s(h₁ t) = 1` identically!),
  -- (2) `2 * (1 + δ - h₁ t ^ 2) ≥ A₀ / 2`,
  -- (3) `(1 - h₁ t ^ 2 - h₂ t) / (2 * (1 + δ - h₁ t ^ 2)) ∈ [c₀ - μ, c₀ + μ]`,
  -- (4) at every root `t ∈ [-ε, ε]`, `1 - (t / ε)² ∈ [u_lo, u_hi]`, so `|t| / ε ≥ √(1 - u_hi) > 0`,
  -- (5) the `t`-derivative of `-2 A smoothTransition(1 - (t/ε)²)` dominates all `h₁', h₂'` terms!
  have hs_abs_lt1 : |s₀| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; exact hs_int
  let η_s : ℝ := (1 - |s₀|) / 2
  have hη_s_pos : 0 < η_s := by dsimp [η_s]; linarith
  -- Mean Value Theorem Lipschitz bound on `[-ε₀, ε₀]` for `h₁, h₂`:
  have hh_lip : ∀ {f : ℝ → ℝ}, (∀ t ∈ Set.Icc (-ε₀) ε₀, DifferentiableAt ℝ f t) →
      (∀ t ∈ Set.Icc (-ε₀) ε₀, |deriv f t| ≤ M) →
      ∀ t ∈ Set.Icc (-ε₀) ε₀, |f t - f 0| ≤ M * |t| := by
    intro f hfd hfb t ht
    have hcvx : Convex ℝ (Set.Icc (-ε₀) ε₀) := convex_Icc _ _
    have hdiffOn : DifferentiableOn ℝ f (Set.Icc (-ε₀) ε₀) := fun x hx => (hfd x hx).differentiableWithinAt
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-ε₀) ε₀ := ⟨by linarith, hε₀.le⟩
    have hnb : ∀ x ∈ Set.Icc (-ε₀) ε₀, ‖derivWithin f (Set.Icc (-ε₀) ε₀) x‖ ≤ M := fun x hx => by
      have hud : UniqueDiffWithinAt ℝ (Set.Icc (-ε₀) ε₀) x := uniqueDiffOn_Icc (by linarith) x hx
      rw [(hfd x hx).hasDerivAt.hasDerivWithinAt.derivWithin hud, Real.norm_eq_abs]
      exact hfb x hx
    have hmv := hcvx.norm_image_sub_le_of_norm_derivWithin_le hdiffOn hnb h0_mem ht
    simpa [Real.norm_eq_abs, sub_zero] using hmv
  have h1_lip : ∀ t ∈ Set.Icc (-ε₀) ε₀, |h₁ t - s₀| ≤ M * |t| := hh_lip hh₁_diff hh₁_bd
  have h2_lip : ∀ t ∈ Set.Icc (-ε₀) ε₀, |h₂ t - y₀| ≤ M * |t| := hh_lip hh₂_diff hh₂_bd
  -- Continuous auxiliary ratio `q(t) = (1 - h₁ t ^ 2 - h₂ t) / (2 * (1 + δ - h₁ t ^ 2))` near `0`.
  let qfun : ℝ → ℝ := fun t => (1 - h₁ t ^ 2 - h₂ t) / (2 * (1 + δ - h₁ t ^ 2))
  have hq_contAt : ContinuousAt qfun 0 := by
    have hc1 : ContinuousAt h₁ 0 := (hh₁_diff 0 ⟨by linarith, hε₀.le⟩).continuousAt
    have hc2 : ContinuousAt h₂ 0 := (hh₂_diff 0 ⟨by linarith, hε₀.le⟩).continuousAt
    exact ((continuousAt_const.sub (hc1.pow 2)).sub hc2).div
      (continuousAt_const.mul (continuousAt_const.sub (hc1.pow 2))) hA₀_pos.ne'
  obtain ⟨ε_q, hε_q_pos, hε_q⟩ := Metric.continuousAt_iff.mp hq_contAt μ hμ_pos
  -- Slope lower bound constant: `B_slope := 2 * δ * √(1 - u_hi) * d_min > 0`
  let τ_min : ℝ := Real.sqrt (1 - u_hi)
  have hτ_min_pos : 0 < τ_min := Real.sqrt_pos.mpr (sub_pos.mpr hu_hi_lt1)
  let B_slope : ℝ := 4 * δ * τ_min * d_min
  have hB_slope_pos : 0 < B_slope := by positivity
  -- Upper bound on `|h₁'(t) * (2 s - 4 s * st) + h₂'(t)|` when `|s| ≤ 1`: `≤ 6 * M + M = 7 * M`!
  let ε_max : ℝ := min ε₀ (min (ε_q / 2) (min (η_s / (M + 1)) (B_slope / (16 * (M + 1)))))
  have hε_max_pos : 0 < ε_max := by
    refine lt_min hε₀ (lt_min (half_pos hε_q_pos) (lt_min (div_pos hη_s_pos (by linarith))
      (div_pos hB_slope_pos (by linarith))))
  refine ⟨ε_max, hε_max_pos, min_le_left _ _, fun ε hε_pos hε_le => ?_⟩
  have hε_le_ε₀ : ε ≤ ε₀ := hε_le.trans (min_le_left _ _)
  have hε_lt_εq : ε < ε_q := by
    have h1 : ε_max ≤ ε_q / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε_le_s : ε ≤ η_s / (M + 1) := hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_le_sl : ε ≤ B_slope / (16 * (M + 1)) :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- Key properties on `Icc (-ε) ε`:
  have hsub_ε₀ : Set.Icc (-ε) ε ⊆ Set.Icc (-ε₀) ε₀ := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hh₁_lt1 : ∀ t ∈ Set.Icc (-ε) ε, |h₁ t| < 1 := fun t ht => by
    have habs : |t| ≤ ε := abs_le.mpr ht
    have hdiff := h1_lip t (hsub_ε₀ ht)
    have hMε : M * |t| < η_s := by
      have h1 : M * |t| ≤ M * ε := mul_le_mul_of_nonneg_left habs hM
      have h2 : (M + 1) * ε ≤ η_s := by
        have := (le_div_iff₀ (by linarith : 0 < M + 1)).mp hε_le_s
        linarith
      nlinarith
    have htri := abs_add_le (h₁ t - s₀) s₀
    rw [sub_add_cancel] at htri
    dsimp only [η_s] at hMε; linarith
  have hh₁_sq_lt1 : ∀ t ∈ Set.Icc (-ε) ε, h₁ t ^ 2 < 1 := fun t ht => by
    rw [← sq_abs (h₁ t)]; nlinarith [abs_nonneg (h₁ t), hh₁_lt1 t ht]
  have hF_simp : ∀ t ∈ Set.Icc (-ε) ε,
      whitneyMovedHeight δ ε t (h₁ t) - h₂ t =
        (1 - h₁ t ^ 2 - h₂ t) - 2 * (1 + δ - h₁ t ^ 2) * Real.smoothTransition (1 - (t / ε) ^ 2) := fun t ht => by
    unfold whitneyMovedHeight
    have hs1 : h₁ t ^ 2 < 1 := hh₁_sq_lt1 t ht
    have hge : 1 ≤ (1 + δ - h₁ t ^ 2) / δ := by rw [one_le_div hδ]; linarith
    rw [Real.smoothTransition.one_of_one_le hge, mul_one]; ring
  have hq_in : ∀ t ∈ Set.Icc (-ε) ε, c₀ - μ < qfun t ∧ qfun t < c₀ + μ := fun t ht => by
    have hdist : dist t 0 < ε_q := by
      rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (abs_le.mpr ht) hε_lt_εq
    have hqd := hε_q hdist
    rw [Real.dist_eq] at hqd
    have hq0 : qfun 0 = c₀ := rfl
    rw [hq0, abs_lt] at hqd
    exact ⟨by linarith, by linarith⟩
  let F : ℝ → ℝ := fun t => whitneyMovedHeight δ ε t (h₁ t) - h₂ t
  -- Endpoint signs: `F(±ε) > 0`, `F(0) < 0`!
  have hF_pos_end : ∀ t : ℝ, t = ε ∨ t = -ε → 0 < F t := by
    intro t ht
    have htI : t ∈ Set.Icc (-ε) ε := by rcases ht with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    rw [show F t = whitneyMovedHeight δ ε t (h₁ t) - h₂ t from rfl, hF_simp t htI]
    have ht1 : (t / ε) ^ 2 = 1 := by rcases ht with rfl | rfl <;> field_simp [hε_pos.ne']
    rw [ht1, sub_self, hst_0, mul_zero, sub_zero]
    have hA_pos : 0 < 2 * (1 + δ - h₁ t ^ 2) := by linarith [hh₁_sq_lt1 t htI]
    have hq_pos : 0 < qfun t := lt_trans hc_lo_pos (hq_in t htI).1
    exact (div_pos_iff_of_pos_right hA_pos).mp hq_pos
  have hF_neg_zero : F 0 < 0 := by
    have h0I : (0 : ℝ) ∈ Set.Icc (-ε) ε := ⟨by linarith, hε_pos.le⟩
    rw [show F 0 = whitneyMovedHeight δ ε 0 (h₁ 0) - h₂ 0 from rfl, hF_simp 0 h0I]
    rw [zero_div, zero_pow (by norm_num), sub_zero, hst_1, mul_one]
    linarith [hy_lo, hδ]
  -- Derivative formula for `F` on `(-ε, ε)` (note: `s = h₁ t` satisfies `s² < 1`, so `b_s(s) = 1` on a nhd of `t`!).
  have hF_hasDeriv : ∀ t ∈ Set.Ioo (-ε) ε,
      HasDerivAt F
        ((-2 * h₁ t * deriv h₁ t - deriv h₂ t) +
          4 * h₁ t * deriv h₁ t * Real.smoothTransition (1 - (t / ε) ^ 2) +
          4 * (1 + δ - h₁ t ^ 2) * (t / ε ^ 2) * deriv Real.smoothTransition (1 - (t / ε) ^ 2)) t := by
    intro t ht
    have htI : t ∈ Set.Icc (-ε) ε := ⟨ht.1.le, ht.2.le⟩
    have hev : F =ᶠ[𝓝 t] fun s =>
        (1 - h₁ s ^ 2 - h₂ s) - 2 * (1 + δ - h₁ s ^ 2) * Real.smoothTransition (1 - (s / ε) ^ 2) := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hF_simp s ⟨hs.1.le, hs.2.le⟩
    have hd1 : HasDerivAt h₁ (deriv h₁ t) t := (hh₁_diff t (hsub_ε₀ htI)).hasDerivAt
    have hd2 : HasDerivAt h₂ (deriv h₂ t) t := (hh₂_diff t (hsub_ε₀ htI)).hasDerivAt
    have hd_sq : HasDerivAt (fun s => h₁ s ^ 2) (2 * h₁ t * deriv h₁ t) t := by
      have h := hd1.pow 2
      convert h using 1; ring
    have hd_st : HasDerivAt (fun s => Real.smoothTransition (1 - (s / ε) ^ 2))
        (deriv Real.smoothTransition (1 - (t / ε) ^ 2) * (-2 * (t / ε ^ 2))) t := by
      have h_in : HasDerivAt (fun s : ℝ => 1 - (s / ε) ^ 2) (-2 * (t / ε ^ 2)) t := by
        have h_div := (hasDerivAt_id t).div_const ε
        have h_pow := h_div.pow 2
        have h_sub := (hasDerivAt_const t (1 : ℝ)).fun_sub h_pow
        convert h_sub using 1
        · funext s; rfl
        · have hsub21 : (2 : ℕ) - 1 = 1 := rfl
          simp only [id_eq, Nat.cast_ofNat, hsub21, pow_one, one_div]
          field_simp [hε_pos.ne']
          ring
      have h_outer := ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (1 - (t / ε) ^ 2)).hasDerivAt
      have h_comp := h_outer.comp t h_in
      convert h_comp using 1; funext s; rfl
    have h_part1 : HasDerivAt (fun s => 1 - h₁ s ^ 2 - h₂ s) (-2 * h₁ t * deriv h₁ t - deriv h₂ t) t := by
      have h := ((hasDerivAt_const t (1 : ℝ)).fun_sub hd_sq).fun_sub hd2
      convert h using 1; ring
    have h_part2 : HasDerivAt (fun s => 2 * (1 + δ - h₁ s ^ 2)) (-4 * h₁ t * deriv h₁ t) t := by
      have h := ((hasDerivAt_const t (1 + δ)).fun_sub hd_sq).const_mul 2
      convert h using 1; ring
    have h_prod := h_part2.fun_mul hd_st
    have h_all := h_part1.fun_sub h_prod
    refine (h_all.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  -- Continuity of `F` on `[-ε, ε]`:
  have hF_contOn : ContinuousOn F (Set.Icc (-ε) ε) :=
    ((whitneyMovedHeight_contDiff δ ε).continuous.continuousOn.comp
      (continuousOn_id.prodMk (fun t ht => (hh₁_diff t (hsub_ε₀ ht)).continuousAt.continuousWithinAt))
      (fun _ _ => Set.mem_univ _)).sub
      (fun t ht => (hh₂_diff t (hsub_ε₀ ht)).continuousAt.continuousWithinAt)
  -- Key derivative sign property AT ANY ROOT `t ∈ (-ε, ε)`:
  have hroot_deriv : ∀ t ∈ Set.Ioo (-ε) ε, F t = 0 →
      (0 < t → 0 < deriv F t) ∧ (t < 0 → deriv F t < 0) := by
    intro t ht hFt
    have htI : t ∈ Set.Icc (-ε) ε := ⟨ht.1.le, ht.2.le⟩
    have hA_pos : 0 < 2 * (1 + δ - h₁ t ^ 2) := by linarith [hh₁_sq_lt1 t htI]
    have hst_eq : Real.smoothTransition (1 - (t / ε) ^ 2) = qfun t := by
      rw [show F t = whitneyMovedHeight δ ε t (h₁ t) - h₂ t from rfl, hF_simp t htI] at hFt
      dsimp only [qfun]
      rw [eq_div_iff hA_pos.ne']; linarith
    have hq_bds := hq_in t htI
    -- Deduce `1 - (t / ε)² ∈ [u_lo, u_hi]` by `strictMonoOn_smoothTransition`!
    have hu_in_01 : 1 - (t / ε) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 : (t / ε) ^ 2 ≤ 1 := by
        have : |t / ε| ≤ 1 := by rw [abs_div, abs_of_pos hε_pos, div_le_one hε_pos]; exact abs_le.mpr htI
        rw [← sq_abs (t / ε)]; nlinarith [abs_nonneg (t / ε)]
      exact ⟨by linarith, by linarith [sq_nonneg (t / ε)]⟩
    have hu_ge_lo : u_lo ≤ 1 - (t / ε) ^ 2 := by
      by_contra hlt; push Not at hlt
      have := strictMonoOn_smoothTransition hu_in_01 hu_lo_Icc hlt
      linarith
    have hu_le_hi : 1 - (t / ε) ^ 2 ≤ u_hi := by
      by_contra hlt; push Not at hlt
      have := strictMonoOn_smoothTransition hu_hi_Icc hu_in_01 hlt
      linarith
    have hd_st_ge : d_min ≤ deriv Real.smoothTransition (1 - (t / ε) ^ 2) :=
      hd_min _ ⟨hu_ge_lo, hu_le_hi⟩
    have htau_ge : τ_min ≤ |t| / ε := by
      have hsq : 1 - u_hi ≤ (|t| / ε) ^ 2 := by
        rw [div_pow, sq_abs, ← div_pow]; linarith
      calc τ_min = Real.sqrt (1 - u_hi) := rfl
        _ ≤ Real.sqrt ((|t| / ε) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = |t| / ε := Real.sqrt_sq (div_nonneg (abs_nonneg t) hε_pos.le)
    -- Bound the non-dominant perturbation term by `7 * M`:
    have hpert_le : |(-2 * h₁ t * deriv h₁ t - deriv h₂ t) +
        4 * h₁ t * deriv h₁ t * Real.smoothTransition (1 - (t / ε) ^ 2)| ≤ 7 * M := by
      have hh1_abs : |h₁ t| ≤ 1 := (hh₁_lt1 t htI).le
      have hd1_abs : |deriv h₁ t| ≤ M := hh₁_bd t (hsub_ε₀ htI)
      have hd2_abs : |deriv h₂ t| ≤ M := hh₂_bd t (hsub_ε₀ htI)
      have hst_abs : |Real.smoothTransition (1 - (t / ε) ^ 2)| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
      have htri1 := abs_add_le (-2 * h₁ t * deriv h₁ t - deriv h₂ t)
        (4 * h₁ t * deriv h₁ t * Real.smoothTransition (1 - (t / ε) ^ 2))
      have htri2 := abs_sub (-2 * h₁ t * deriv h₁ t) (deriv h₂ t)
      have ht1 : |-2 * h₁ t * deriv h₁ t| ≤ 2 * M := by
        rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
        have : |h₁ t| * |deriv h₁ t| ≤ 1 * M := mul_le_mul hh1_abs hd1_abs (abs_nonneg _) zero_le_one
        linarith
      have ht2 : |4 * h₁ t * deriv h₁ t * Real.smoothTransition (1 - (t / ε) ^ 2)| ≤ 4 * M := by
        rw [abs_mul, abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num]
        have h1' : |h₁ t| * |deriv h₁ t| ≤ 1 * M := mul_le_mul hh1_abs hd1_abs (abs_nonneg _) zero_le_one
        have h2' : |h₁ t| * |deriv h₁ t| * |Real.smoothTransition (1 - (t / ε) ^ 2)| ≤ (1 * M) * 1 :=
          mul_le_mul h1' hst_abs (abs_nonneg _) (by linarith)
        linarith
      linarith
    have hmain_ge : B_slope / ε ≤ 4 * (1 + δ - h₁ t ^ 2) * (|t| / ε ^ 2) *
        deriv Real.smoothTransition (1 - (t / ε) ^ 2) := by
      have h1 : δ ≤ 1 + δ - h₁ t ^ 2 := by linarith [hh₁_sq_lt1 t htI]
      have h2 : τ_min / ε ≤ |t| / ε ^ 2 := by
        have := div_le_div_of_nonneg_right htau_ge hε_pos.le
        simpa [div_div, sq] using this
      have h3 : 4 * δ * (τ_min / ε) ≤ 4 * (1 + δ - h₁ t ^ 2) * (|t| / ε ^ 2) :=
        mul_le_mul (by linarith) h2 (by positivity) (by linarith)
      have h4 : (4 * δ * (τ_min / ε)) * d_min ≤
          (4 * (1 + δ - h₁ t ^ 2) * (|t| / ε ^ 2)) * deriv Real.smoothTransition (1 - (t / ε) ^ 2) :=
        mul_le_mul h3 hd_st_ge hd_min_pos.le (mul_nonneg (by linarith only [h1, hδ]) (div_nonneg (abs_nonneg t) (sq_nonneg ε)))
      have hB_eq : B_slope / ε = (4 * δ * (τ_min / ε)) * d_min := by dsimp [B_slope]; ring
      linarith only [h4, hB_eq]
    have hdom : 7 * M < B_slope / ε := by
      rw [lt_div_iff₀ hε_pos]
      have h16 : ε * (16 * (M + 1)) ≤ B_slope := by
        have := (le_div_iff₀ (by linarith only [hM] : (0 : ℝ) < 16 * (M + 1))).mp hε_le_sl
        linarith only [this]
      nlinarith only [h16, hM, hε_pos]
    rw [(hF_hasDeriv t ht).deriv]
    have hpert_bds := abs_le.mp hpert_le
    constructor
    · intro ht_pos
      rw [abs_of_pos ht_pos] at hmain_ge
      linarith only [hmain_ge, hdom, hpert_bds.1]
    · intro ht_neg
      rw [abs_of_neg ht_neg, neg_div] at hmain_ge
      linarith only [hmain_ge, hdom, hpert_bds.2]
  -- Existence of `t_pos ∈ (0, ε)` by IVT on `[0, ε]`:
  obtain ⟨t_pos, htpos_Icc, hFtpos⟩ := intermediate_value_Icc hε_pos.le
    (hF_contOn.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩)
    (show (0 : ℝ) ∈ Set.Icc (F 0) (F ε) from ⟨hF_neg_zero.le, (hF_pos_end ε (Or.inl rfl)).le⟩)
  have htpos_pos : 0 < t_pos := by
    rcases eq_or_lt_of_le htpos_Icc.1 with h | h
    · exfalso; rw [← h] at hFtpos; linarith [hF_neg_zero]
    · exact h
  have htpos_lt : t_pos < ε := by
    rcases eq_or_lt_of_le htpos_Icc.2 with h | h
    · exfalso; rw [h] at hFtpos; linarith [hF_pos_end ε (Or.inl rfl)]
    · exact h
  -- Existence of `t_neg ∈ (-ε, 0)` by IVT on `[-ε, 0]`:
  obtain ⟨t_neg, htneg_Icc, hFtneg⟩ := intermediate_value_Icc' (by linarith : -ε ≤ 0)
    (hF_contOn.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
    (show (0 : ℝ) ∈ Set.Icc (F 0) (F (-ε)) from ⟨hF_neg_zero.le, (hF_pos_end (-ε) (Or.inr rfl)).le⟩)
  have htneg_gt : -ε < t_neg := by
    rcases eq_or_lt_of_le htneg_Icc.1 with h | h
    · exfalso; rw [← h] at hFtneg; linarith [hF_pos_end (-ε) (Or.inr rfl)]
    · exact h
  have htneg_neg : t_neg < 0 := by
    rcases eq_or_lt_of_le htneg_Icc.2 with h | h
    · exfalso; rw [h] at hFtneg; linarith [hF_neg_zero]
    · exact h
  have huniq_pos : ∀ a b : ℝ, 0 < a → a < b → b < ε → F a = 0 → F b = 0 → False := fun a b ha hab hb hFa hFb =>
    unique_root_of_pos_deriv_at_roots
      (hF_contOn.mono fun t ht => ⟨by linarith only [hε_pos, ht.1], ht.2⟩)
      (fun t ht hFt => ⟨deriv F t, (hroot_deriv t ⟨by linarith only [hε_pos, ht.1], ht.2⟩ hFt).1 ht.1,
        (hF_hasDeriv t ⟨by linarith only [hε_pos, ht.1], ht.2⟩).congr_deriv
          (hF_hasDeriv t ⟨by linarith only [hε_pos, ht.1], ht.2⟩).deriv.symm⟩)
      ha hab hb hFa hFb
  have huniq_neg : ∀ a b : ℝ, -ε < a → a < b → b < 0 → F a = 0 → F b = 0 → False := fun a b ha hab hb hFa hFb =>
    unique_root_of_pos_deriv_at_roots (F := fun t => -F t)
      ((hF_contOn.mono fun t ht => ⟨(by exact ht.1), by linarith only [hε_pos, ht.2]⟩).neg)
      (fun t ht hFt => by
        have hFt0 : F t = 0 := neg_eq_zero.mp hFt
        have hd := hF_hasDeriv t ⟨ht.1, by linarith only [hε_pos, ht.2]⟩
        exact ⟨-deriv F t, neg_pos.mpr ((hroot_deriv t ⟨ht.1, by linarith only [hε_pos, ht.2]⟩ hFt0).2 ht.2),
          (hd.congr_deriv hd.deriv.symm).neg⟩)
      ha hab hb (by simp [hFa]) (by simp [hFb])
  refine ⟨t_pos, t_neg, htpos_pos, htpos_lt, htneg_gt, htneg_neg, ?_,
    (hroot_deriv t_pos ⟨by linarith, htpos_lt⟩ hFtpos).1 htpos_pos,
    (hroot_deriv t_neg ⟨htneg_gt, by linarith⟩ hFtneg).2 htneg_neg⟩
  ext t; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨htI, hFt⟩
    have hF0 : F t = 0 := sub_eq_zero.mpr hFt
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · right
      have hgt' : -ε < t := by
        rcases eq_or_lt_of_le htI.1 with h | h
        · exfalso; rw [← h] at hF0; linarith [hF_pos_end (-ε) (Or.inr rfl)]
        · exact h
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact huniq_neg t t_neg hgt' h1 htneg_neg hF0 hFtneg
      · exact huniq_neg t_neg t htneg_gt h1 hlt hFtneg hF0
    · exfalso; linarith [hF_neg_zero]
    · left
      have hlt' : t < ε := by
        rcases eq_or_lt_of_le htI.2 with h | h
        · exfalso; rw [h] at hF0; linarith [hF_pos_end ε (Or.inl rfl)]
        · exact h
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact huniq_pos t t_pos hgt h1 htpos_lt hF0 hFtpos
      · exact huniq_pos t_pos t htpos_pos h1 hlt' hFtpos hF0
  · rintro (rfl | rfl)
    · exact ⟨⟨by linarith, htpos_lt.le⟩, sub_eq_zero.mp hFtpos⟩
    · exact ⟨⟨htneg_gt.le, by linarith⟩, sub_eq_zero.mp hFtneg⟩

/-- **Exact 4×4 Transverse Sign Formula for `whitneyMovedCore` vs ANY Transverse Graph `Γ(t, w) = (t, h₁(t, w), h₂(t, w), w)`**:
At any intersection point `(t, s) = (t, h₁(t, 0))` (`w = 0`), the 4×4 transverse Jacobian determinant of
`(whitneyMovedCore δ ε, Γ)` equals `-(deriv (fun τ => whitneyMovedHeight δ ε τ (h₁(τ, 0)) - h₂(τ, 0)) t)`!
Hence `t_pos` (where `deriv > 0`) and `t_neg` (where `deriv < 0`) have **EXACT OPPOSITE** `transverseSign`s! -/
theorem transverseSign_whitneyMovedCore_graph {δ ε : ℝ}
    {h₁ h₂ : Euc 2 → ℝ} (hh₁ : ContDiff ℝ ∞ h₁) (hh₂ : ContDiff ℝ ∞ h₂)
    (t : ℝ) :
    let Γ : Euc 2 → Euc4 := fun q => WithLp.toLp 2 ![q 0, h₁ q, h₂ q, q 1]
    let p_G : Euc 2 := WithLp.toLp 2 ![t, h₁ (WithLp.toLp 2 ![t, (0 : ℝ)])]
    let p_Γ : Euc 2 := WithLp.toLp 2 ![t, (0 : ℝ)]
    let d := deriv (fun τ : ℝ => whitneyMovedHeight δ ε τ (h₁ (WithLp.toLp 2 ![τ, (0 : ℝ)])) -
        h₂ (WithLp.toLp 2 ![τ, (0 : ℝ)])) t
    transverseSign (show 2 + 2 = 4 by norm_num) (whitneyMovedCore δ ε) Γ p_G p_Γ =
      if 0 < d then -1 else if d < 0 then 1 else 0 := by
  intro Γ p_G p_Γ d
  -- Compute the 4×4 matrix `M` of `(fderiv (whitneyMovedCore δ ε) p_G, fderiv Γ p_Γ)` explicitly!
  have hG_diff : DifferentiableAt ℝ (whitneyMovedCore δ ε) p_G :=
    (whitneyMovedCore_contDiff δ ε).differentiable (by simp) p_G
  have hΓ_cd : ContDiff ℝ ∞ Γ := by
    have hq0 : ContDiff ℝ ∞ (fun q : Euc 2 => q 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hq1 : ContDiff ℝ ∞ (fun q : Euc 2 => q 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hpi : ContDiff ℝ ∞ (fun q : Euc 2 => fun i : Fin 4 => (![q 0, h₁ q, h₂ q, q 1] : Fin 4 → ℝ) i) := by
      rw [contDiff_pi]; intro i; fin_cases i
      · exact hq0
      · exact hh₁
      · exact hh₂
      · exact hq1
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi
  have hΓ_diff : DifferentiableAt ℝ Γ p_Γ := hΓ_cd.differentiable (by simp) p_Γ
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hwh_diff : DifferentiableAt ℝ (fun p : Euc 2 => whitneyMovedHeight δ ε (p 0) (p 1)) p_G :=
    ((whitneyMovedHeight_contDiff δ ε).comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff))).differentiable (by simp) p_G
  -- Partial derivatives of `whitneyMovedHeight`, `h₁`, `h₂`:
  let a_t : ℝ := fderiv ℝ (fun p : Euc 2 => whitneyMovedHeight δ ε (p 0) (p 1)) p_G e0
  let a_s : ℝ := fderiv ℝ (fun p : Euc 2 => whitneyMovedHeight δ ε (p 0) (p 1)) p_G e1
  let b1_t : ℝ := fderiv ℝ h₁ p_Γ e0
  let b1_w : ℝ := fderiv ℝ h₁ p_Γ e1
  let b2_t : ℝ := fderiv ℝ h₂ p_Γ e0
  let b2_w : ℝ := fderiv ℝ h₂ p_Γ e1
  -- Chain rule shows `d = a_t + a_s * b1_t - b2_t`!
  have hd_eq : d = a_t + a_s * b1_t - b2_t := by
    have hγ : HasDerivAt (fun τ : ℝ => WithLp.toLp 2 ![τ, (0 : ℝ)]) e0 t := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have hpi : HasFDerivAt (fun τ : ℝ => fun i : Fin 2 => (![τ, (0 : ℝ)] : Fin 2 → ℝ) i)
          (ContinuousLinearMap.pi fun i : Fin 2 =>
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((![(1 : ℝ), 0] : Fin 2 → ℝ) i)) t := by
        rw [hasFDerivAt_pi]; intro i; fin_cases i
        · exact (hasDerivAt_id t).hasFDerivAt
        · exact (hasDerivAt_const t (0 : ℝ)).hasFDerivAt
      have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp t hpi
      convert hcomp using 1
      · funext τ; ext i; rfl
      · apply ContinuousLinearMap.ext; intro u; ext i; fin_cases i <;> simp [e0, EuclideanSpace.single]
    have hd_h1 : HasDerivAt (fun τ : ℝ => h₁ (WithLp.toLp 2 ![τ, (0 : ℝ)])) b1_t t :=
      ((hh₁.differentiable (by simp) p_Γ).hasFDerivAt.comp_hasDerivAt t hγ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hd_h2 : HasDerivAt (fun τ : ℝ => h₂ (WithLp.toLp 2 ![τ, (0 : ℝ)])) b2_t t :=
      ((hh₂.differentiable (by simp) p_Γ).hasFDerivAt.comp_hasDerivAt t hγ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ => rfl)
    have hpair : HasDerivAt (fun τ : ℝ => (WithLp.toLp 2 ![τ, h₁ (WithLp.toLp 2 ![τ, (0 : ℝ)])] : Euc 2))
        (e0 + b1_t • e1) t := by
      rw [hasDerivAt_iff_hasFDerivAt]
      have hpi : HasFDerivAt (fun τ : ℝ => fun i : Fin 2 => (![τ, h₁ (WithLp.toLp 2 ![τ, (0 : ℝ)])] : Fin 2 → ℝ) i)
          (ContinuousLinearMap.pi fun i : Fin 2 =>
            ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) ((![(1 : ℝ), b1_t] : Fin 2 → ℝ) i)) t := by
        rw [hasFDerivAt_pi]; intro i; fin_cases i
        · exact (hasDerivAt_id t).hasFDerivAt
        · exact hd_h1.hasFDerivAt
      have hcomp := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.hasFDerivAt.comp t hpi
      convert hcomp using 1
      · funext τ; ext i; rfl
      · apply ContinuousLinearMap.ext; intro u; ext i; fin_cases i <;> simp [e0, e1, EuclideanSpace.single]
    have hd_wh : HasDerivAt (fun τ : ℝ => whitneyMovedHeight δ ε τ (h₁ (WithLp.toLp 2 ![τ, (0 : ℝ)])))
        (a_t + a_s * b1_t) t := by
      have hcomp := hwh_diff.hasFDerivAt.comp_hasDerivAt t hpair
      have hval : fderiv ℝ (fun p : Euc 2 => whitneyMovedHeight δ ε (p 0) (p 1)) p_G (e0 + b1_t • e1) =
          a_t + a_s * b1_t := by
        rw [map_add, map_smul, smul_eq_mul]; dsimp [a_t, a_s]; ring
      rw [hval] at hcomp
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    exact (hd_wh.fun_sub hd_h2).deriv
  -- Evaluate the 4 columns of the transverse Jacobian matrix directly!
  have hcol : ∀ {f : Euc 2 → Euc4} (hf : DifferentiableAt ℝ f p_G) (k : Fin 4) (v : Euc 2),
      (fderiv ℝ f p_G v) k = fderiv ℝ (fun p => f p k) p_G v := fun {f} hf k v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p_G hf.hasFDerivAt).fderiv
    exact (congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) h1).symm
  have hcolΓ : ∀ (k : Fin 4) (v : Euc 2),
      (fderiv ℝ Γ p_Γ v) k = fderiv ℝ (fun q => Γ q k) p_Γ v := fun k v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p_Γ hΓ_diff.hasFDerivAt).fderiv
    exact (congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) h1).symm
  have hG0 : ∀ v : Euc 2, (fderiv ℝ (whitneyMovedCore δ ε) p_G v) 0 = v 0 := fun v => by
    rw [hcol hG_diff 0 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p_G v = v 0
    rw [ContinuousLinearMap.fderiv]; rfl
  have hG1 : ∀ v : Euc 2, (fderiv ℝ (whitneyMovedCore δ ε) p_G v) 1 = v 1 := fun v => by
    rw [hcol hG_diff 1 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p_G v = v 1
    rw [ContinuousLinearMap.fderiv]; rfl
  have hG2 : ∀ v : Euc 2, (fderiv ℝ (whitneyMovedCore δ ε) p_G v) 2 =
      fderiv ℝ (fun p : Euc 2 => whitneyMovedHeight δ ε (p 0) (p 1)) p_G v := fun v => hcol hG_diff 2 v
  have hG3 : ∀ v : Euc 2, (fderiv ℝ (whitneyMovedCore δ ε) p_G v) 3 = 0 := fun v => by
    rw [hcol hG_diff 3 v]; change fderiv ℝ (fun _ : Euc 2 => (0 : ℝ)) p_G v = 0
    simp
  have hΓ0 : ∀ v : Euc 2, (fderiv ℝ Γ p_Γ v) 0 = v 0 := fun v => by
    rw [hcolΓ 0 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p_Γ v = v 0
    rw [ContinuousLinearMap.fderiv]; rfl
  have hΓ1 : ∀ v : Euc 2, (fderiv ℝ Γ p_Γ v) 1 = fderiv ℝ h₁ p_Γ v := fun v => hcolΓ 1 v
  have hΓ2 : ∀ v : Euc 2, (fderiv ℝ Γ p_Γ v) 2 = fderiv ℝ h₂ p_Γ v := fun v => hcolΓ 2 v
  have hΓ3 : ∀ v : Euc 2, (fderiv ℝ Γ p_Γ v) 3 = v 1 := fun v => by
    rw [hcolΓ 3 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p_Γ v = v 1
    rw [ContinuousLinearMap.fderiv]; rfl
  -- Compute `det` of `transverseDiffMap` in standard basis `b4 := EuclideanSpace.basisFun (Fin 4) ℝ`!
  unfold transverseSign
  let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let L_tr := (transverseDiffMap (show 2 + 2 = 4 by norm_num) (whitneyMovedCore δ ε) Γ p_G p_Γ).toLinearMap
  have hdet : LinearMap.det L_tr = -d := by
    rw [← LinearMap.det_toMatrix b4.toBasis L_tr]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![(1 : ℝ), 0, 1, 0], ![0, 1, b1_t, b1_w], ![a_t, a_s, b2_t, b2_w], ![0, 0, 0, 1]]
    have hM_eq : LinearMap.toMatrix b4.toBasis b4.toBasis L_tr = M4 := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have hrepr : ∀ v : Euc4, b4.toBasis.repr v i = v i := fun v => rfl
      rw [hrepr]
      have hbj : ∀ k : Fin 4, b4.toBasis k = EuclideanSpace.single k (1 : ℝ) := fun k => by
        ext m; simp [b4, EuclideanSpace.single]
      rw [hbj j]
      have hprojL : ∀ k : Fin 4, projLeft (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single k (1 : ℝ)) =
          if k = 0 then e0 else if k = 1 then e1 else 0 := fun k => by
        fin_cases k <;> (ext m; fin_cases m <;> simp [projLeft, prodEucEquiv, e0, e1, EuclideanSpace.single])
      have hprojR : ∀ k : Fin 4, projRight (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single k (1 : ℝ)) =
          if k = 2 then e0 else if k = 3 then e1 else 0 := fun k => by
        fin_cases k <;> (ext m; fin_cases m <;> simp [projRight, prodEucEquiv, e0, e1, EuclideanSpace.single])
      have hL_apply : L_tr (EuclideanSpace.single j (1 : ℝ)) i =
          (fderiv ℝ (whitneyMovedCore δ ε) p_G (projLeft (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single j (1 : ℝ)))) i +
          (fderiv ℝ Γ p_Γ (projRight (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single j (1 : ℝ)))) i := by
        simp [L_tr, transverseDiffMap]
      rw [hL_apply, hprojL j, hprojR j]
      fin_cases i <;> fin_cases j <;>
        simp [M4, hG0, hG1, hG2, hG3, hΓ0, hΓ1, hΓ2, hΓ3, a_t, a_s, b1_t, b1_w, b2_t, b2_w, e0, e1, EuclideanSpace.single]
    rw [hM_eq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [M4, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    linarith only [hd_eq]
  change (if 0 < LinearMap.det L_tr then 1 else if LinearMap.det L_tr < 0 then -1 else 0) = _
  rw [hdet]
  by_cases hpos : 0 < d
  · have h1 : ¬ (0 < -d) := by linarith
    have h2 : -d < 0 := by linarith
    simp [hpos, h1, h2]
  · by_cases hneg : d < 0
    · have h1 : 0 < -d := by linarith
      simp [hpos, hneg, h1]
    · have h0 : d = 0 := by linarith
      simp [h0]

/-- Exact opposite transverse signs of `parabSheetF` and `parabSheetG` at `s = +1` (`+1`) and
`s = -1` (`-1`) (`det = +4s`). -/
theorem transverseSign_parabSheetF_parabSheetG (s : ℝ) :
    transverseSign (show 2 + 2 = 4 by norm_num) parabSheetF parabSheetG
      (WithLp.toLp 2 ![s, (0 : ℝ)]) (WithLp.toLp 2 ![(0 : ℝ), s]) =
      if 0 < s then 1 else if s < 0 then -1 else 0 := by
  let p_F : Euc 2 := WithLp.toLp 2 ![s, (0 : ℝ)]
  let p_G : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), s]
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hF_diff : DifferentiableAt ℝ parabSheetF p_F := parabSheetF_contDiff.differentiable (by simp) p_F
  have hG_diff : DifferentiableAt ℝ parabSheetG p_G := parabSheetG_contDiff.differentiable (by simp) p_G
  have hcolF : ∀ (k : Fin 4) (v : Euc 2), (fderiv ℝ parabSheetF p_F v) k = fderiv ℝ (fun p => parabSheetF p k) p_F v := fun k v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p_F hF_diff.hasFDerivAt).fderiv
    exact (congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) h1).symm
  have hcolG : ∀ (k : Fin 4) (v : Euc 2), (fderiv ℝ parabSheetG p_G v) k = fderiv ℝ (fun p => parabSheetG p k) p_G v := fun k v => by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p_G hG_diff.hasFDerivAt).fderiv
    exact (congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) h1).symm
  have hF0 : ∀ v : Euc 2, (fderiv ℝ parabSheetF p_F v) 0 = 0 := fun v => by
    rw [hcolF 0 v]; change fderiv ℝ (fun _ : Euc 2 => (0 : ℝ)) p_F v = 0; simp
  have hF1 : ∀ v : Euc 2, (fderiv ℝ parabSheetF p_F v) 1 = v 0 := fun v => by
    rw [hcolF 1 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p_F v = v 0
    rw [ContinuousLinearMap.fderiv]; rfl
  have hF2 : ∀ v : Euc 2, (fderiv ℝ parabSheetF p_F v) 2 = 2 * s * v 0 := fun v => by
    rw [hcolF 2 v]
    have hsq : HasFDerivAt (fun p : Euc 2 => p 0 ^ 2 - 1) ((2 * s) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p_F := by
      have h0 : HasFDerivAt (fun p : Euc 2 => p 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p_F :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
      have h1 := (h0.pow 2).sub_const (1 : ℝ)
      convert h1 using 1
      apply ContinuousLinearMap.ext; intro w; simp [p_F]
    have hfd : fderiv ℝ (fun p : Euc 2 => parabSheetF p 2) p_F = (2 * s) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
      hsq.fderiv
    rw [hfd]; rfl
  have hF3 : ∀ v : Euc 2, (fderiv ℝ parabSheetF p_F v) 3 = v 1 := fun v => by
    rw [hcolF 3 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p_F v = v 1
    rw [ContinuousLinearMap.fderiv]; rfl
  have hG0 : ∀ v : Euc 2, (fderiv ℝ parabSheetG p_G v) 0 = v 0 := fun v => by
    rw [hcolG 0 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p_G v = v 0
    rw [ContinuousLinearMap.fderiv]; rfl
  have hG1 : ∀ v : Euc 2, (fderiv ℝ parabSheetG p_G v) 1 = v 1 := fun v => by
    rw [hcolG 1 v]; change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p_G v = v 1
    rw [ContinuousLinearMap.fderiv]; rfl
  have hG2 : ∀ v : Euc 2, (fderiv ℝ parabSheetG p_G v) 2 = -(2 * s) * v 1 := fun v => by
    rw [hcolG 2 v]
    have hsq : HasFDerivAt (fun p : Euc 2 => 1 - p 1 ^ 2) ((-(2 * s)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p_G := by
      have h1 : HasFDerivAt (fun p : Euc 2 => p 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) p_G :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      have h2 := (hasFDerivAt_const (1 : ℝ) p_G).fun_sub (h1.pow 2)
      convert h2 using 1
      apply ContinuousLinearMap.ext; intro w; simp [p_G]
    have hfd : fderiv ℝ (fun p : Euc 2 => parabSheetG p 2) p_G = (-(2 * s)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
      hsq.fderiv
    rw [hfd]; rfl
  have hG3 : ∀ v : Euc 2, (fderiv ℝ parabSheetG p_G v) 3 = 0 := fun v => by
    rw [hcolG 3 v]; change fderiv ℝ (fun _ : Euc 2 => (0 : ℝ)) p_G v = 0; simp
  unfold transverseSign
  let b4 := EuclideanSpace.basisFun (Fin 4) ℝ
  let L_tr := (transverseDiffMap (show 2 + 2 = 4 by norm_num) parabSheetF parabSheetG p_F p_G).toLinearMap
  have hdet : LinearMap.det L_tr = 4 * s := by
    rw [← LinearMap.det_toMatrix b4.toBasis L_tr]
    let M4 : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![(0 : ℝ), 0, 1, 0], ![1, 0, 0, 1], ![2 * s, 0, 0, -(2 * s)], ![0, 1, 0, 0]]
    have hM_eq : LinearMap.toMatrix b4.toBasis b4.toBasis L_tr = M4 := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have hrepr : ∀ v : Euc4, b4.toBasis.repr v i = v i := fun v => rfl
      rw [hrepr]
      have hbj : ∀ k : Fin 4, b4.toBasis k = EuclideanSpace.single k (1 : ℝ) := fun k => by
        ext m; simp [b4, EuclideanSpace.single]
      rw [hbj j]
      have hprojL : ∀ k : Fin 4, projLeft (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single k (1 : ℝ)) =
          if k = 0 then e0 else if k = 1 then e1 else 0 := fun k => by
        fin_cases k <;> (ext m; fin_cases m <;> simp [projLeft, prodEucEquiv, e0, e1, EuclideanSpace.single])
      have hprojR : ∀ k : Fin 4, projRight (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single k (1 : ℝ)) =
          if k = 2 then e0 else if k = 3 then e1 else 0 := fun k => by
        fin_cases k <;> (ext m; fin_cases m <;> simp [projRight, prodEucEquiv, e0, e1, EuclideanSpace.single])
      have hL_apply : L_tr (EuclideanSpace.single j (1 : ℝ)) i =
          (fderiv ℝ parabSheetF p_F (projLeft (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single j (1 : ℝ)))) i +
          (fderiv ℝ parabSheetG p_G (projRight (show 2 + 2 = 4 by norm_num) (EuclideanSpace.single j (1 : ℝ)))) i := by
        simp [L_tr, transverseDiffMap]
      rw [hL_apply, hprojL j, hprojR j]
      fin_cases i <;> fin_cases j <;>
        simp [M4, hF0, hF1, hF2, hF3, hG0, hG1, hG2, hG3, e0, e1, EuclideanSpace.single]
    rw [hM_eq, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [M4, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    ring
  change (if 0 < LinearMap.det L_tr then 1 else if LinearMap.det L_tr < 0 then -1 else 0) = _
  rw [hdet]
  by_cases hpos : 0 < s
  · have h1 : 0 < 4 * s := by linarith
    simp [hpos, h1]
  · by_cases hneg : s < 0
    · have h1 : ¬ (0 < 4 * s) := by linarith
      have h2 : 4 * s < 0 := by linarith
      simp [hpos, hneg, h1, h2]
    · have h0 : s = 0 := by linarith
      simp [h0]

end ParabolaWhitneyMove4D

end Poincare4DModern.Core
