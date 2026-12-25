import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_02_TightWhitneySmooth4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# CLI_F3_SUB3_2 — Module 03A: Continuous Meridian Cap, Torus Contraction & Seam-Taylor Primitives
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_03A_MeridianCapPrimitives4D`)

Provides the self-contained continuous 4D tubing, meridian-capping, punctured-torus contraction,
and first-order seam/boundary collar primitives powering Frontier #3 Stage-4 `Sub3.2`:

1. **Circle Homotopies & Punctured-Square / Torus Contraction**:
   - `r2b_homotopy_trans`: concatenation of continuous `BoundaryS1` homotopies.
   - `r2b_gl2_circle_homotopy`: explicit continuous homotopy in `BoundaryS1` from `id` or `r2bReflS1`
     to `z ↦ ‖L z‖⁻¹ • L z` for any bijective linear map `L : Euc 2 →L[ℝ] Euc 2`.
   - `r2b_punctured_square_cap`: caps ANY nonvanishing loop `p_in : BoundaryS1 → [-π, π]² \ {0}`
     through the punctured square `[-π, π]²` using capping discs `D₁, D₂` for the horizontal and
     vertical boundary edges — simultaneously handling BOTH the Stage-1 punctured-torus commutator
     cap `P_A ∪ D_B ∪ D_μ` AND Stage-2 grope contraction on `torusPunctured2D`!
2. **Immersion Local Injectivity, `torusThickMap` Smooth Inverse & First-Order Seam Taylor**:
   - `r2b_injOn_open_nhds_of_compact`: any smooth immersion injective on a compact subset of an
     open domain extends injectively to an open `Metric.thickening`.
   - `r2bTorusUnpackV`, `r2bTorusUnpackTheta`, `r2bTorusUnpackPhi`: explicit `C^∞` algebraic
     inverse of `torusThickMap` on `{z | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0}`.
   - `r2b_seam_normal_taylor`: first-order Taylor seam-crossing homotopy connecting
     `w ↦ G (torusThickMap θ_s φ_s ((1 + ε) • w))` to `w ↦ F (u_s, (1 + ε) • w)` strictly at
     normal radius `> 1` in BOTH `F`- and `G`-coordinates.
3. **Transverse Sphere Exit Meridian Cap (`r2b_meridian_cap_of_transverse_sphere_exit`)**:
   - Caps any normal meridian circle `z ↦ F (x₀, (1 + ε) • z)` using `puncturedSphereCap u₀ r_mid`
     + `r2b_gl2_circle_homotopy`, strictly avoiding `F (K_base)` and external obstacles `K_ext`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Circle Homotopies, `GL(2, ℝ)` Circle Path & Punctured-Square Cap -/

section CircleHomotopiesAndSquareCap

/-- Reflection `(x, y) ↦ (x, -y)` on `BoundaryS1`. -/
def r2bReflS1 (z : BoundaryS1) : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![(z.1 : Euc 2) 0, -(z.1 : Euc 2) 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![(z.1 : Euc 2) 0, -(z.1 : Euc 2) 1] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hz := congrArg (· ^ 2) (norm_eq_one_of_boundaryS1 z)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hz
      simpa [Real.norm_eq_abs, sq_abs] using hz
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(z.1 : Euc 2) 0, -(z.1 : Euc 2) 1] : Euc 2)]⟩

lemma r2bReflS1_continuous : Continuous r2bReflS1 := by
  refine Continuous.subtype_mk ?_ _
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).neg)

@[simp] lemma r2bReflS1_involutive (z : BoundaryS1) : r2bReflS1 (r2bReflS1 z) = z := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [r2bReflS1]

/-- Reflection `(x, y) ↦ (x, -y)` on `ClosedD2`. -/
def r2bReflD2 (w : ClosedD2) : ClosedD2 :=
  ⟨WithLp.toLp 2 ![(w.1 : Euc 2) 0, -(w.1 : Euc 2) 1], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(w.1 : Euc 2) 0, -(w.1 : Euc 2) 1] : Euc 2)‖ ^ 2 = ‖(w.1 : Euc 2)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Real.norm_eq_abs]
    have hw := mem_closedBall_zero_iff.mp w.2
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(w.1 : Euc 2) 0, -(w.1 : Euc 2) 1] : Euc 2),
      norm_nonneg (w.1 : Euc 2)]⟩

lemma r2bReflD2_continuous : Continuous r2bReflD2 := by
  refine Continuous.subtype_mk ?_ _
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).neg)

lemma r2bReflD2_boundary (z : BoundaryS1) :
    r2bReflD2 (boundaryS1ToD2 z) = boundaryS1ToD2 (r2bReflS1 z) := by
  apply Subtype.ext; rfl

/-- Concatenation of two continuous `BoundaryS1` homotopies. -/
theorem r2b_homotopy_trans {X : Type*} [TopologicalSpace X]
    (H₁ H₂ : C(unitInterval × BoundaryS1, X))
    (hmatch : ∀ z : BoundaryS1, H₁ (1, z) = H₂ (0, z)) :
    ∃ H : C(unitInterval × BoundaryS1, X),
      (∀ z, H (0, z) = H₁ (0, z)) ∧
      (∀ z, H (1, z) = H₂ (1, z)) ∧
      Set.range H ⊆ Set.range H₁ ∪ Set.range H₂ := by
  let t1 : unitInterval → unitInterval := fun s =>
    ⟨min 1 (2 * (s : ℝ)), le_min zero_le_one (by linarith [s.2.1]), min_le_left _ _⟩
  let t2 : unitInterval → unitInterval := fun s =>
    ⟨max 0 (2 * (s : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [s.2.2])⟩
  have ht1_c : Continuous t1 :=
    (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have ht2_c : Continuous t2 :=
    (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _
  let F : unitInterval × BoundaryS1 → X := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then H₁ (t1 p.1, p.2) else H₂ (t2 p.1, p.2)
  have hF_c : Continuous F := by
    let S₁ : Set (unitInterval × BoundaryS1) := {p | (p.1 : ℝ) ≤ 1 / 2}
    let S₂ : Set (unitInterval × BoundaryS1) := {p | 1 / 2 ≤ (p.1 : ℝ)}
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst))
    · exact (H₁.continuous.comp ((ht1_c.comp continuous_fst).prodMk continuous_snd)).continuousOn.congr
        fun p hp => by dsimp only [F]; exact ite_eq_left hp
    · exact (H₂.continuous.comp ((ht2_c.comp continuous_fst).prodMk continuous_snd)).continuousOn.congr
        fun p hp => by
          dsimp only [F]
          by_cases h : (p.1 : ℝ) ≤ 1 / 2
          · rw [ite_eq_left h]
            have heq : (p.1 : ℝ) = 1 / 2 := le_antisymm h hp
            have h1 : t1 p.1 = 1 := Subtype.ext (by simp [t1, heq])
            have h2 : t2 p.1 = 0 := Subtype.ext (by simp [t2, heq])
            change H₁ (t1 p.1, p.2) = H₂ (t2 p.1, p.2)
            rw [h1, h2]; exact hmatch p.2
          · exact ite_eq_right h
  refine ⟨⟨F, hF_c⟩, fun z => ?_, fun z => ?_, ?_⟩
  · change F (0, z) = H₁ (0, z)
    dsimp only [F]; simp only [Set.Icc.coe_zero]; rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1; exact Prod.ext (Subtype.ext (by simp [t1])) rfl
  · change F (1, z) = H₂ (1, z)
    dsimp only [F]; simp only [Set.Icc.coe_one]; rw [ite_eq_right (by norm_num : ¬ ((1 : ℝ) ≤ 1 / 2))]
    congr 1; exact Prod.ext (Subtype.ext (by simp [t2]; norm_num)) rfl
  · rintro _ ⟨p, rfl⟩
    change F p ∈ Set.range H₁ ∪ Set.range H₂
    dsimp only [F]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

/-- Explicit angle `α` such that `rotAngle2D (-α) u = (‖u‖, 0)` for any nonzero `u : Euc 2`. -/
private lemma r2b_exists_angle_to_posX (u : Euc 2) (hu : u ≠ 0) :
    ∃ α : ℝ, rotAngle2D (-α) u = WithLp.toLp 2 ![‖u‖, 0] := by
  have hn_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hn_ne : ‖u‖ ≠ 0 := hn_pos.ne'
  let x : ℝ := u 0 / ‖u‖
  let y : ℝ := u 1 / ‖u‖
  have hsq : x ^ 2 + y ^ 2 = 1 := by
    have hnsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    dsimp only [x, y]; field_simp [hn_ne]; linarith
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  let α : ℝ := if 0 ≤ y then Real.arccos x else -Real.arccos x
  have hcos : Real.cos α = x := by
    dsimp only [α]; split_ifs
    · exact Real.cos_arccos hx1 hx2
    · rw [Real.cos_neg]; exact Real.cos_arccos hx1 hx2
  have hsin : Real.sin α = y := by
    have h1mx : 1 - x ^ 2 = y ^ 2 := by linarith
    dsimp only [α]; split_ifs with hy
    · rw [Real.sin_arccos, h1mx, Real.sqrt_sq hy]
    · push Not at hy
      rw [Real.sin_neg, Real.sin_arccos, h1mx, Real.sqrt_sq_eq_abs, abs_of_neg hy, neg_neg]
  refine ⟨α, ?_⟩
  ext i; fin_cases i
  · change Real.cos (-α) * u 0 - Real.sin (-α) * u 1 = ‖u‖
    rw [Real.cos_neg, Real.sin_neg, hcos, hsin]
    dsimp only [x, y]; field_simp [hn_ne]
    have hnsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
    linarith
  · change Real.sin (-α) * u 0 + Real.cos (-α) * u 1 = 0
    rw [Real.cos_neg, Real.sin_neg, hcos, hsin]
    dsimp only [x, y]; field_simp [hn_ne]; ring

/-- **`GL(2, ℝ)` Circle Homotopy (`r2b_gl2_circle_homotopy`)**:
For ANY bijective linear map `L : Euc 2 →L[ℝ] Euc 2`, there exists `sgn : Bool` and a continuous
homotopy `H : C(unitInterval × BoundaryS1, BoundaryS1)` from `(if sgn then id else r2bReflS1)`
to the normalized circle map `z ↦ ‖L z‖⁻¹ • L z`. -/
theorem r2b_gl2_circle_homotopy (L : Euc 2 →L[ℝ] Euc 2) (hL : Function.Bijective L) :
    ∃ (sgn : Bool) (H : C(unitInterval × BoundaryS1, BoundaryS1)),
      (∀ z : BoundaryS1, H (0, z) = if sgn then z else r2bReflS1 z) ∧
      (∀ z : BoundaryS1, (H (1, z) : Euc 2) = ‖L z.1‖⁻¹ • L z.1) := by
  let e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  have he0_ne : e0 ≠ 0 := fun h => by
    have := congrArg (fun v : Euc 2 => v 0) h; norm_num [e0] at this
  have hLv0_ne : L e0 ≠ 0 := fun h => he0_ne (hL.1 (h.trans (map_zero L).symm))
  obtain ⟨α, hα⟩ := r2b_exists_angle_to_posX (L e0) hLv0_ne
  let w1 : Euc 2 := rotAngle2D (-α) (L e1)
  have hw1_1_ne : w1 1 ≠ 0 := by
    intro h0
    have hnorm0 : 0 < ‖L e0‖ := norm_pos_iff.mpr hLv0_ne
    let c : ℝ := w1 0 / ‖L e0‖
    have hcomb : rotAngle2D (-α) (L (e1 - c • e0)) = 0 := by
      have hrot_lin : ∀ a b : Euc 2, ∀ t : ℝ,
          rotAngle2D (-α) (a - t • b) = rotAngle2D (-α) a - t • rotAngle2D (-α) b := fun a b t => by
        ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
      rw [map_sub, map_smul, hrot_lin, hα]
      ext i; fin_cases i
      · change w1 0 - c * ‖L e0‖ = 0; dsimp only [c]; field_simp [hnorm0.ne']; ring
      · change w1 1 - c * 0 = 0; simp [h0]
    have hL0 : L (e1 - c • e0) = 0 := by
      have hn := norm_rotAngle2D (-α) (L (e1 - c • e0))
      rw [hcomb, norm_zero] at hn; exact norm_eq_zero.mp hn.symm
    have he10 : e1 - c • e0 = 0 := hL.1 (hL0.trans (map_zero L).symm)
    have h1 := congrArg (fun v : Euc 2 => v 1) he10
    norm_num [e0, e1] at h1
  let sgn : Bool := decide (0 < w1 1)
  let b_t : ℝ := if sgn then 1 else -1
  have hb_same : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → (1 - τ) * w1 1 + τ * b_t ≠ 0 := fun τ h0 h1 => by
    dsimp only [b_t, sgn]
    by_cases hw : 0 < w1 1
    · simp only [decide_eq_true_eq.mpr hw, ↓reduceIte]
      by_cases hτ : τ = 0
      · rw [hτ]; linarith
      · have : 0 < τ := lt_of_le_of_ne h0 (Ne.symm hτ); nlinarith
    · simp only [decide_eq_false_iff_not.mpr hw, Bool.false_eq_true, ↓reduceIte]
      have hw_lt : w1 1 < 0 := lt_of_le_of_ne (not_lt.mp hw) hw1_1_ne
      by_cases hτ : τ = 0
      · rw [hτ]; linarith
      · have : 0 < τ := lt_of_le_of_ne h0 (Ne.symm hτ); nlinarith
  have hu_decomp : ∀ u : Euc 2, u = u 0 • e0 + u 1 • e1 := fun u => by
    ext i; fin_cases i <;> simp [e0, e1]
  have hL1_eq : ∀ u : Euc 2, rotAngle2D (-α) (L u) =
      WithLp.toLp 2 ![u 0 * ‖L e0‖ + u 1 * w1 0, u 1 * w1 1] := fun u => by
    have hrot_lin : ∀ a b : Euc 2, ∀ s t : ℝ,
        rotAngle2D (-α) (s • a + t • b) = s • rotAngle2D (-α) a + t • rotAngle2D (-α) b := fun a b s t => by
      ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
    conv_lhs => rw [hu_decomp u, map_add, map_smul, map_smul, hrot_lin, hα]
    ext i; fin_cases i <;> simp [w1]
  let P1 : unitInterval × BoundaryS1 → Euc 2 := fun p => rotAngle2D (-(p.1 : ℝ) * α) (L p.2.1)
  have hP1_ne : ∀ p, P1 p ≠ 0 := fun p h => by
    have hn := norm_rotAngle2D (-(p.1 : ℝ) * α) (L p.2.1)
    dsimp only [P1] at h
    rw [h, norm_zero] at hn
    have hz0 : (p.2 : Euc 2) = 0 := hL.1 ((norm_eq_zero.mp hn.symm).trans (map_zero L).symm)
    have := norm_eq_one_of_boundaryS1 p.2; rw [hz0, norm_zero] at this; norm_num at this
  have hP1_c : Continuous P1 := by
    have hL0 : Continuous (fun p : unitInterval × BoundaryS1 => L p.2.1) :=
      L.continuous.comp (continuous_subtype_val.comp continuous_snd)
    have ht : Continuous (fun p : unitInterval × BoundaryS1 => -(p.1 : ℝ) * α) :=
      ((continuous_subtype_val.comp continuous_fst).neg).mul continuous_const
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i
        · exact ((Real.continuous_cos.comp ht).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hL0)).sub
            ((Real.continuous_sin.comp ht).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hL0))
        · exact ((Real.continuous_sin.comp ht).mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hL0)).add
            ((Real.continuous_cos.comp ht).mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hL0)))
  let P2 : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    let τ : ℝ := p.1
    WithLp.toLp 2 ![
      (p.2.1 : Euc 2) 0 * ((1 - τ) * ‖L e0‖ + τ) + (p.2.1 : Euc 2) 1 * ((1 - τ) * w1 0),
      (p.2.1 : Euc 2) 1 * ((1 - τ) * w1 1 + τ * b_t)]
  have hP2_ne : ∀ p, P2 p ≠ 0 := fun p h => by
    have h1 := congrArg (fun v : Euc 2 => v 1) h
    have h0 := congrArg (fun v : Euc 2 => v 0) h
    dsimp only [P2] at h1 h0; simp only [Matrix.cons_val_one, Matrix.cons_val_zero,
      PiLp.zero_apply] at h1 h0
    have hz1 : (p.2.1 : Euc 2) 1 = 0 := (mul_eq_zero.mp h1).resolve_right (hb_same p.1 p.1.2.1 p.1.2.2)
    rw [hz1, zero_mul, add_zero] at h0
    have hpos : 0 < (1 - (p.1 : ℝ)) * ‖L e0‖ + (p.1 : ℝ) := by
      have hln : 0 < ‖L e0‖ := norm_pos_iff.mpr hLv0_ne
      by_cases hτ : (p.1 : ℝ) = 0
      · rw [hτ]; linarith
      · have : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm hτ); nlinarith [p.1.2.2]
    have hz0 : (p.2.1 : Euc 2) 0 = 0 := (mul_eq_zero.mp h0).resolve_right hpos.ne'
    have hzero : (p.2.1 : Euc 2) = 0 := by ext i; fin_cases i <;> assumption
    have := norm_eq_one_of_boundaryS1 p.2; rw [hzero, norm_zero] at this; norm_num at this
  have hP2_c : Continuous P2 := by
    have hτ : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hz0 : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hz1 : Continuous (fun p : unitInterval × BoundaryS1 => (p.2.1 : Euc 2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i
        · exact (hz0.mul (((continuous_const.sub hτ).mul continuous_const).add hτ)).add
            (hz1.mul ((continuous_const.sub hτ).mul continuous_const))
        · exact hz1.mul (((continuous_const.sub hτ).mul continuous_const).add (hτ.mul continuous_const)))
  let rev : unitInterval → unitInterval := fun s => ⟨1 - (s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩
  have hrev_c : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
  have hHa_mem : ∀ p : unitInterval × BoundaryS1,
      ‖P2 (rev p.1, p.2)‖⁻¹ • P2 (rev p.1, p.2) ∈ Metric.sphere (0 : Euc 2) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hP2_ne _))]
  have hHb_mem : ∀ p : unitInterval × BoundaryS1,
      ‖P1 (rev p.1, p.2)‖⁻¹ • P1 (rev p.1, p.2) ∈ Metric.sphere (0 : Euc 2) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hP1_ne _))]
  let H_a : C(unitInterval × BoundaryS1, BoundaryS1) :=
    ⟨fun p => ⟨‖P2 (rev p.1, p.2)‖⁻¹ • P2 (rev p.1, p.2), hHa_mem p⟩,
     Continuous.subtype_mk
       (((hP2_c.comp ((hrev_c.comp continuous_fst).prodMk continuous_snd)).norm.inv₀
         fun p => norm_ne_zero_iff.mpr (hP2_ne _)).smul
         (hP2_c.comp ((hrev_c.comp continuous_fst).prodMk continuous_snd))) hHa_mem⟩
  let H_b : C(unitInterval × BoundaryS1, BoundaryS1) :=
    ⟨fun p => ⟨‖P1 (rev p.1, p.2)‖⁻¹ • P1 (rev p.1, p.2), hHb_mem p⟩,
     Continuous.subtype_mk
       (((hP1_c.comp ((hrev_c.comp continuous_fst).prodMk continuous_snd)).norm.inv₀
         fun p => norm_ne_zero_iff.mpr (hP1_ne _)).smul
         (hP1_c.comp ((hrev_c.comp continuous_fst).prodMk continuous_snd))) hHb_mem⟩
  have hmatch : ∀ z : BoundaryS1, H_a (1, z) = H_b (0, z) := fun z => by
    apply Subtype.ext
    have heq : P2 (rev 1, z) = P1 (rev 0, z) := by
      have hr1 : (rev 1 : ℝ) = 0 := by simp [rev]
      have hr0 : (rev 0 : ℝ) = 1 := by simp [rev]
      dsimp only [P2, P1]; rw [hr1, hr0]
      simp only [sub_zero, one_mul, add_zero, zero_mul, neg_mul, one_mul]
      exact (hL1_eq z.1).symm
    change ‖P2 (rev 1, z)‖⁻¹ • P2 (rev 1, z) = ‖P1 (rev 0, z)‖⁻¹ • P1 (rev 0, z)
    rw [heq]
  obtain ⟨H, hH0, hH1, -⟩ := r2b_homotopy_trans H_a H_b hmatch
  refine ⟨sgn, H, fun z => ?_, fun z => ?_⟩
  · rw [hH0 z]; apply Subtype.ext
    have hP2_1 : P2 (rev 0, z) = (if sgn then z else r2bReflS1 z).1 := by
      have hr0 : (rev 0 : ℝ) = 1 := by simp [rev]
      dsimp only [P2]; rw [hr0]; simp only [sub_self, zero_mul, zero_add, mul_one, one_mul]
      dsimp only [b_t]; cases sgn <;> (ext i; fin_cases i <;> simp [r2bReflS1])
    change ‖P2 (rev 0, z)‖⁻¹ • P2 (rev 0, z) = _
    rw [hP2_1, norm_eq_one_of_boundaryS1 (if sgn then z else r2bReflS1 z), inv_one, one_smul]
  · rw [hH1 z]
    have hP1_0 : P1 (rev 1, z) = L z.1 := by
      have hr1 : (rev 1 : ℝ) = 0 := by simp [rev]
      dsimp only [P1]; rw [hr1]; simp [rotAngle2D_zero]
    change ‖P1 (rev 1, z)‖⁻¹ • P1 (rev 1, z) = ‖L z.1‖⁻¹ • L z.1
    rw [hP1_0]

/-- Unit-circle angle map `t ↦ (cos t, sin t) ∈ BoundaryS1`. -/
def r2bUnitCircle (t : ℝ) : BoundaryS1 :=
  ⟨rotAngle2D t torusBaseE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D]
    have h1 : ‖torusBaseE0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [torusBaseE0]
    nlinarith [norm_nonneg torusBaseE0]⟩

lemma r2bUnitCircle_continuous : Continuous r2bUnitCircle := by
  refine Continuous.subtype_mk ?_ _
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by
      fin_cases i
      · exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
      · exact (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const))

@[simp] lemma r2bUnitCircle_pi : (r2bUnitCircle Real.pi : Euc 2) = torusAntiE0 := by
  ext i; fin_cases i <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0, torusAntiE0]

@[simp] lemma r2bUnitCircle_neg_pi : (r2bUnitCircle (-Real.pi) : Euc 2) = torusAntiE0 := by
  ext i; fin_cases i <;> simp [r2bUnitCircle, rotAngle2D, torusBaseE0, torusAntiE0]

/-- **Universal Punctured-Square Commutator & Torus Contraction Cap (`r2b_punctured_square_cap`)**:
Given a continuous map `F : Euc 2 → X` on `[-π, π]²` whose top/bottom edges `y = ±π` agree with
`D₁ ∘ boundaryS1ToD2 ∘ r2bUnitCircle` and left/right edges `x = ±π` agree with
`D₂ ∘ boundaryS1ToD2 ∘ r2bUnitCircle`, and ANY continuous nonvanishing loop
`p_in : C(BoundaryS1, Euc 2)` inside `[-π, π]² \ {0}`, constructs a continuous disc
`D_out : C(ClosedD2, X)` bounding `z ↦ F (p_in z)` whose range lies inside
`F '' {((1 - t) + t * (π / max |(p_in z) 0| |(p_in z) 1|)) • p_in z | t ∈ [0,1], z} ∪ range D₁ ∪ range D₂`! -/
theorem r2b_punctured_square_cap {X : Type*} [TopologicalSpace X]
    (F : C(Euc 2, X)) (D₁ D₂ : C(ClosedD2, X))
    (hTop : ∀ x : ℝ, |x| ≤ Real.pi →
      F (WithLp.toLp 2 ![x, Real.pi]) = D₁ (boundaryS1ToD2 (r2bUnitCircle x)))
    (hBot : ∀ x : ℝ, |x| ≤ Real.pi →
      F (WithLp.toLp 2 ![x, -Real.pi]) = D₁ (boundaryS1ToD2 (r2bUnitCircle x)))
    (hRight : ∀ y : ℝ, |y| ≤ Real.pi →
      F (WithLp.toLp 2 ![Real.pi, y]) = D₂ (boundaryS1ToD2 (r2bUnitCircle y)))
    (hLeft : ∀ y : ℝ, |y| ≤ Real.pi →
      F (WithLp.toLp 2 ![-Real.pi, y]) = D₂ (boundaryS1ToD2 (r2bUnitCircle y)))
    (p_in : C(BoundaryS1, Euc 2))
    (hp_ne : ∀ z : BoundaryS1, p_in z ≠ 0) :
    ∃ D_out : C(ClosedD2, X),
      (∀ z : BoundaryS1, D_out (boundaryS1ToD2 z) = F (p_in z)) ∧
      Set.range D_out ⊆
        (F '' {q : Euc 2 | ∃ (z : BoundaryS1) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
          q = ((1 - t) + t * (Real.pi / max |(p_in z) 0| |(p_in z) 1|)) • p_in z}) ∪
        Set.range D₁ ∪ Set.range D₂ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmax_pos : ∀ z : BoundaryS1, 0 < max |(p_in z) 0| |(p_in z) 1| := fun z => by
    by_contra hle; push Not at hle
    have h0 : (p_in z) 0 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
    have h1 : (p_in z) 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
    exact hp_ne z (by ext i; fin_cases i <;> assumption)
  let lam : BoundaryS1 → ℝ := fun z => Real.pi / max |(p_in z) 0| |(p_in z) 1|
  have hlam_c : Continuous lam :=
    continuous_const.div
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp p_in.continuous).abs).max
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp p_in.continuous).abs))
      (fun z => (hmax_pos z).ne')
  let Psq : BoundaryS1 → Euc 2 := fun z => lam z • p_in z
  have hPsq_c : Continuous Psq := hlam_c.smul p_in.continuous
  have hPsq_abs : ∀ z : BoundaryS1, |(Psq z) 0| ≤ Real.pi ∧ |(Psq z) 1| ≤ Real.pi := fun z => by
    have hlp : 0 < lam z := div_pos hpi (hmax_pos z)
    constructor
    · change |lam z * (p_in z) 0| ≤ Real.pi
      rw [abs_mul, abs_of_pos hlp, div_mul_eq_mul_div, div_le_iff₀ (hmax_pos z)]
      nlinarith [le_max_left |(p_in z) 0| |(p_in z) 1|]
    · change |lam z * (p_in z) 1| ≤ Real.pi
      rw [abs_mul, abs_of_pos hlp, div_mul_eq_mul_div, div_le_iff₀ (hmax_pos z)]
      nlinarith [le_max_right |(p_in z) 0| |(p_in z) 1|]
  have hPsq_max : ∀ z : BoundaryS1, max |(Psq z) 0| |(Psq z) 1| = Real.pi := fun z => by
    have hlp : 0 < lam z := div_pos hpi (hmax_pos z)
    have h0 : |(Psq z) 0| = lam z * |(p_in z) 0| := by
      simp only [Psq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlp]
    have h1 : |(Psq z) 1| = lam z * |(p_in z) 1| := by
      simp only [Psq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlp]
    rw [h0, h1, ← mul_max_of_nonneg _ _ hlp.le]
    dsimp only [lam]; exact div_mul_cancel₀ Real.pi (hmax_pos z).ne'
  let H₁ : C(unitInterval × BoundaryS1, X) :=
    ⟨fun p => F (((1 - (p.1 : ℝ)) + (p.1 : ℝ) * lam p.2) • p_in p.2),
     F.continuous.comp
       ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
         ((continuous_subtype_val.comp continuous_fst).mul (hlam_c.comp continuous_snd))).smul
         (p_in.continuous.comp continuous_snd)))⟩
  let antiD2 : ClosedD2 := boundaryS1ToD2 (r2bUnitCircle Real.pi)
  have hcorner : D₁ antiD2 = D₂ antiD2 := by
    have h1 := hTop Real.pi (by rw [abs_of_pos hpi])
    have h2 := hRight Real.pi (by rw [abs_of_pos hpi])
    exact h1.symm.trans h2
  let segD2 : unitInterval × ℝ → ClosedD2 := fun p =>
    ⟨(1 - (p.1 : ℝ)) • (r2bUnitCircle p.2 : Euc 2) + (p.1 : ℝ) • (antiD2 : Euc 2), by
      rw [mem_closedBall_zero_iff]
      calc ‖(1 - (p.1 : ℝ)) • (r2bUnitCircle p.2 : Euc 2) + (p.1 : ℝ) • (antiD2 : Euc 2)‖
          ≤ ‖(1 - (p.1 : ℝ)) • (r2bUnitCircle p.2 : Euc 2)‖ + ‖(p.1 : ℝ) • (antiD2 : Euc 2)‖ := norm_add_le _ _
        _ = (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * 1 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [p.1.2.2]),
              Real.norm_of_nonneg p.1.2.1, norm_eq_one_of_boundaryS1 (r2bUnitCircle p.2),
              show ‖(antiD2 : Euc 2)‖ = 1 from norm_eq_one_of_boundaryS1 (r2bUnitCircle Real.pi)]
        _ = 1 := by ring⟩
  have hseg_c : Continuous segD2 :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)).subtype_mk _
  have hseg_corner : ∀ (t : unitInterval) (θ : ℝ), |θ| = Real.pi → segD2 (t, θ) = antiD2 := fun t θ hθ => by
    apply Subtype.ext
    have huc : (r2bUnitCircle θ : Euc 2) = (antiD2 : Euc 2) := by
      rcases (abs_eq hpi.le).mp hθ with rfl | rfl
      · rfl
      · change (r2bUnitCircle (-Real.pi) : Euc 2) = (r2bUnitCircle Real.pi : Euc 2)
        rw [r2bUnitCircle_neg_pi, r2bUnitCircle_pi]
    change (1 - (t : ℝ)) • (r2bUnitCircle θ : Euc 2) + (t : ℝ) • (antiD2 : Euc 2) = (antiD2 : Euc 2)
    rw [huc, ← add_smul, sub_add_cancel, one_smul]
  let H₂_fun : unitInterval × BoundaryS1 → X := fun p =>
    if |(Psq p.2) 1| = Real.pi then D₁ (segD2 (p.1, (Psq p.2) 0)) else D₂ (segD2 (p.1, (Psq p.2) 1))
  have hH₂_c : Continuous H₂_fun := by
    let S₁ : Set (unitInterval × BoundaryS1) := {p | |(Psq p.2) 1| = Real.pi}
    let S₂ : Set (unitInterval × BoundaryS1) := {p | |(Psq p.2) 0| = Real.pi}
    have hcov : S₁ ∪ S₂ = Set.univ := by
      ext p; simp only [S₁, S₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      rcases max_choice |(Psq p.2) 0| |(Psq p.2) 1| with hm | hm
      · exact Or.inr (hm.symm.trans (hPsq_max p.2))
      · exact Or.inl (hm.symm.trans (hPsq_max p.2))
    rw [← continuousOn_univ, ← hcov]
    have hP0_c : Continuous (fun p : unitInterval × BoundaryS1 => (Psq p.2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (hPsq_c.comp continuous_snd)
    have hP1_c : Continuous (fun p : unitInterval × BoundaryS1 => (Psq p.2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (hPsq_c.comp continuous_snd)
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_eq hP1_c.abs continuous_const) (isClosed_eq hP0_c.abs continuous_const)
    · exact (D₁.continuous.comp (hseg_c.comp (continuous_fst.prodMk hP0_c))).continuousOn.congr
        fun p hp => by dsimp only [H₂_fun]; exact ite_eq_left hp
    · exact (D₂.continuous.comp (hseg_c.comp (continuous_fst.prodMk hP1_c))).continuousOn.congr
        fun p hp => by
          dsimp only [H₂_fun]
          by_cases h1 : |(Psq p.2) 1| = Real.pi
          · rw [ite_eq_left h1]
            change D₁ (segD2 (p.1, (Psq p.2) 0)) = D₂ (segD2 (p.1, (Psq p.2) 1))
            rw [hseg_corner p.1 _ hp, hseg_corner p.1 _ h1, hcorner]
          · exact ite_eq_right h1
  let H₂ : C(unitInterval × BoundaryS1, X) := ⟨H₂_fun, hH₂_c⟩
  have h12 : ∀ z : BoundaryS1, H₁ (1, z) = H₂ (0, z) := fun z => by
    change F (((1 - (1 : ℝ)) + 1 * lam z) • p_in z) = H₂_fun (0, z)
    simp only [sub_self, one_mul, zero_add]
    have hseg0 : ∀ θ : ℝ, segD2 (0, θ) = boundaryS1ToD2 (r2bUnitCircle θ) := fun θ => by
      apply Subtype.ext; simp [segD2, boundaryS1ToD2]
    dsimp only [H₂_fun]
    by_cases h1 : |(Psq z) 1| = Real.pi
    · rw [ite_eq_left h1, hseg0]
      rcases (abs_eq hpi.le).mp h1 with hpos | hneg
      · have hvec : lam z • p_in z = WithLp.toLp 2 ![(Psq z) 0, Real.pi] := by
          ext i; fin_cases i; rfl; exact hpos
        rw [hvec]; exact hTop _ (hPsq_abs z).1
      · have hvec : lam z • p_in z = WithLp.toLp 2 ![(Psq z) 0, -Real.pi] := by
          ext i; fin_cases i; rfl; exact hneg
        rw [hvec]; exact hBot _ (hPsq_abs z).1
    · rw [ite_eq_right h1, hseg0]
      have h0 : |(Psq z) 0| = Real.pi := by
        rcases max_choice |(Psq z) 0| |(Psq z) 1| with hm | hm
        · exact hm.symm.trans (hPsq_max z)
        · exact (h1 (hm.symm.trans (hPsq_max z))).elim
      rcases (abs_eq hpi.le).mp h0 with hpos | hneg
      · have hvec : lam z • p_in z = WithLp.toLp 2 ![Real.pi, (Psq z) 1] := by
          ext i; fin_cases i; exact hpos; rfl
        rw [hvec]; exact hRight _ (hPsq_abs z).2
      · have hvec : lam z • p_in z = WithLp.toLp 2 ![-Real.pi, (Psq z) 1] := by
          ext i; fin_cases i; exact hneg; rfl
        rw [hvec]; exact hLeft _ (hPsq_abs z).2
  obtain ⟨H, hH0, hH1, hH_sub⟩ := r2b_homotopy_trans H₁ H₂ h12
  let D_const : C(ClosedD2, X) := ContinuousMap.const ClosedD2 (D₁ antiD2)
  have hH1_const : ∀ z : BoundaryS1, H (1, z) = D_const (boundaryS1ToD2 z) := fun z => by
    rw [hH1 z]
    change H₂_fun (1, z) = D₁ antiD2
    have hseg1 : ∀ θ : ℝ, segD2 (1, θ) = antiD2 := fun θ => by
      apply Subtype.ext; simp [segD2]
    dsimp only [H₂_fun]; split_ifs
    · rw [hseg1]
    · rw [hseg1, hcorner]
  obtain ⟨D_out, hDout_bdry, hDout_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_const (F.comp p_in) H
      (fun z => by
        rw [hH0 z]
        change F (((1 - (0 : ℝ)) + 0 * lam z) • p_in z) = F (p_in z)
        simp)
      hH1_const
  refine ⟨D_out, hDout_bdry, ?_⟩
  rintro _ ⟨w, rfl⟩
  rcases hDout_sub w with ⟨w', hw'⟩ | hHmem
  · rw [← hw']; exact Or.inl (Or.inr ⟨antiD2, rfl⟩)
  · rcases hH_sub hHmem with ⟨⟨t, z⟩, h1⟩ | ⟨⟨t, z⟩, h2⟩
    · rw [← h1]; exact Or.inl (Or.inl ⟨_, ⟨z, t.1, t.2.1, t.2.2, rfl⟩, rfl⟩)
    · rw [← h2]; dsimp only [H₂, H₂_fun, ContinuousMap.coe_mk]
      split_ifs
      · exact Or.inl (Or.inr ⟨_, rfl⟩)
      · exact Or.inr ⟨_, rfl⟩

end CircleHomotopiesAndSquareCap

/-! ## Section 2: Immersion Local Injectivity, `torusThickMap` Smooth Inverse & Seam Taylor -/

section ImmersionInjAndTorusUnpack

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Immersion Local Injectivity Extension (`r2b_injOn_open_nhds_of_compact`)**:
Any `C^∞` immersion `F : Euc4 → M` on open `UF` that is injective on compact `K_c ⊆ UF` extends
injectively to an open `Metric.thickening r₀ K_c ⊆ UF`. -/
theorem r2b_injOn_open_nhds_of_compact
    {F : Euc4 → M} {UF K_c : Set Euc4}
    (hUF_open : IsOpen UF) (hKc_cpt : IsCompact K_c) (hKc_sub : K_c ⊆ UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hF_inj : Set.InjOn F K_c) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ Metric.thickening r₀ K_c ⊆ UF ∧ Set.InjOn F (Metric.thickening r₀ K_c) := by
  by_cases hne : K_c.Nonempty
  · obtain ⟨r_dom, hr_dom, hr_dom_sub⟩ := hKc_cpt.exists_thickening_subset_open hUF_open hKc_sub
    by_contra hnot; push Not at hnot
    have hfail : ∀ n : ℕ, ∃ x y : Euc4,
        x ∈ Metric.thickening (r_dom / (n + 2 : ℝ)) K_c ∧
        y ∈ Metric.thickening (r_dom / (n + 2 : ℝ)) K_c ∧
        F x = F y ∧ x ≠ y := fun n => by
      have hrn : 0 < r_dom / (n + 2 : ℝ) := div_pos hr_dom (by positivity)
      have hsub : Metric.thickening (r_dom / (n + 2 : ℝ)) K_c ⊆ UF := fun z hz => by
        obtain ⟨k, hk, hd⟩ := Metric.mem_thickening_iff.mp hz
        exact hr_dom_sub (Metric.mem_thickening_iff.mpr
          ⟨k, hk, hd.trans_le (div_le_self hr_dom.le (by linarith : (1 : ℝ) ≤ n + 2))⟩)
      have hni := hnot (r_dom / (n + 2 : ℝ)) hrn hsub
      unfold Set.InjOn at hni; push Not at hni
      rcases hni with ⟨x₁, hx₁, x₂, hx₂, hEq, hne⟩
      exact ⟨x₁, x₂, hx₁, hx₂, hEq, hne⟩
    choose x y hx_th hy_th hFxy hxy_ne using hfail
    choose a ha_mem hxa using fun n => Metric.mem_thickening_iff.mp (hx_th n)
    choose b hb_mem hyb using fun n => Metric.mem_thickening_iff.mp (hy_th n)
    obtain ⟨a₀, ha₀_mem, φ₁, hφ₁_mono, ha_lim⟩ := hKc_cpt.tendsto_subseq ha_mem
    obtain ⟨b₀, hb₀_mem, φ₂, hφ₂_mono, hb_lim⟩ := hKc_cpt.tendsto_subseq (fun n => hb_mem (φ₁ n))
    let φ : ℕ → ℕ := φ₁ ∘ φ₂
    have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
    have ha_lim' : Tendsto (a ∘ φ) atTop (𝓝 a₀) := ha_lim.comp hφ₂_mono.tendsto_atTop
    have hdiv_lim : Tendsto (fun n : ℕ => r_dom / (φ n + 2 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (φ n : ℝ) + 2) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.div_atTop h1
    have hx_lim : Tendsto (x ∘ φ) atTop (𝓝 a₀) := by
      rw [Metric.tendsto_atTop] at ha_lim' hdiv_lim ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := ha_lim' (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := hdiv_lim (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have h1 := hN₁ n (le_of_max_le_left hn)
      have h2 := hN₂ n (le_of_max_le_right hn)
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hr_dom (by positivity))] at h2
      calc dist (x (φ n)) a₀ ≤ dist (x (φ n)) (a (φ n)) + dist (a (φ n)) a₀ := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add ((hxa (φ n)).trans h2) h1
        _ = ε := add_halves ε
    have hy_lim : Tendsto (y ∘ φ) atTop (𝓝 b₀) := by
      rw [Metric.tendsto_atTop] at hb_lim hdiv_lim ⊢
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := hb_lim (ε / 2) (half_pos hε)
      obtain ⟨N₂, hN₂⟩ := hdiv_lim (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have h1 := hN₁ n (le_of_max_le_left hn)
      have h2 := hN₂ n (le_of_max_le_right hn)
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hr_dom (by positivity))] at h2
      calc dist (y (φ n)) b₀ ≤ dist (y (φ n)) (b (φ n)) + dist (b (φ n)) b₀ := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add ((hyb (φ n)).trans h2) h1
        _ = ε := add_halves ε
    have hFa_lim : Tendsto (fun n => F (x (φ n))) atTop (𝓝 (F a₀)) :=
      ((hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds (hKc_sub ha₀_mem))).tendsto).comp hx_lim
    have hFb_lim : Tendsto (fun n => F (y (φ n))) atTop (𝓝 (F b₀)) :=
      ((hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds (hKc_sub hb₀_mem))).tendsto).comp hy_lim
    have ha_eq_b : a₀ = b₀ := hF_inj ha₀_mem hb₀_mem
      (tendsto_nhds_unique hFa_lim (by simpa only [hFxy] using hFb_lim))
    rw [← ha_eq_b] at hy_lim
    let e := chartAt Euc4 (F a₀)
    have hF_at := hF_cd.contMDiffAt (hUF_open.mem_nhds (hKc_sub ha₀_mem))
    have he_at := (contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F a₀))).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 (F a₀)))
    have hg_cd : ContDiffAt ℝ ∞ (e ∘ F) a₀ := contMDiffAt_iff_contDiffAt.mp (he_at.comp a₀ hF_at)
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) a₀).toLinearMap (hF_bij a₀ (hKc_sub ha₀_mem))).toContinuousLinearEquiv
    have hg_strict : HasStrictFDerivAt (e ∘ F) (L : Euc4 →L[ℝ] Euc4) a₀ := by
      have hL_coe : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) a₀ := by ext v; rfl
      rw [hL_coe]; exact hg_cd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hg_strict.toOpenPartialHomeomorph (e ∘ F)
    have hW_nhds : ph.source ∈ 𝓝 a₀ := ph.open_source.mem_nhds hg_strict.mem_toOpenPartialHomeomorph_source
    have hEvX : ∀ᶠ n in atTop, x (φ n) ∈ ph.source := hx_lim.eventually hW_nhds
    have hEvY : ∀ᶠ n in atTop, y (φ n) ∈ ph.source := hy_lim.eventually hW_nhds
    obtain ⟨N, hNx, hNy⟩ := (hEvX.and hEvY).exists
    exact hxy_ne (φ N) (ph.injOn hNx hNy (by change e (F (x (φ N))) = e (F (y (φ N))); rw [hFxy (φ N)]))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, ?_, ?_⟩ <;> simp [hne]

/-- Algebraic inverse of `torusThickMap`: normal `v`-coordinate `z ↦ (4 * (‖z₁‖ - 1), 4 * (‖z₂‖ - 1))`. -/
def r2bTorusUnpackV (z : Euc4) : Euc 2 :=
  WithLp.toLp 2 ![4 * (‖euc4FstCLM z‖ - 1), 4 * (‖euc4SndCLM z‖ - 1)]

/-- Algebraic inverse of `torusThickMap`: unit-circle `θ`-coordinate `z ↦ ‖z₁‖⁻¹ • z₁`. -/
def r2bTorusUnpackTheta (z : Euc4) : Euc 2 :=
  ‖euc4FstCLM z‖⁻¹ • euc4FstCLM z

/-- Algebraic inverse of `torusThickMap`: unit-circle `φ`-coordinate `z ↦ ‖z₂‖⁻¹ • z₂`. -/
def r2bTorusUnpackPhi (z : Euc4) : Euc 2 :=
  ‖euc4SndCLM z‖⁻¹ • euc4SndCLM z

/-- Open domain `{z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0}` where `torusThickMap` unpack is `C^∞`. -/
def r2bTorusUnpackDom : Set Euc4 :=
  {z : Euc4 | euc4FstCLM z ≠ 0 ∧ euc4SndCLM z ≠ 0}

lemma r2bTorusUnpackDom_isOpen : IsOpen r2bTorusUnpackDom :=
  (isClosed_eq euc4FstCLM.continuous continuous_const).isOpen_compl.inter
    (isClosed_eq euc4SndCLM.continuous continuous_const).isOpen_compl

lemma r2bTorusUnpack_torusThickMap {θ φ : BoundaryS1} {v : Euc 2}
    (hv0 : -4 < v 0) (hv1 : -4 < v 1) :
    torusThickMap θ.1 φ.1 v ∈ r2bTorusUnpackDom ∧
    r2bTorusUnpackV (torusThickMap θ.1 φ.1 v) = v ∧
    r2bTorusUnpackTheta (torusThickMap θ.1 φ.1 v) = θ.1 ∧
    r2bTorusUnpackPhi (torusThickMap θ.1 φ.1 v) = φ.1 := by
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith
  have hfst : euc4FstCLM (torusThickMap θ.1 φ.1 v) = (1 + (1 / 4 : ℝ) * v 0) • θ.1 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hsnd : euc4SndCLM (torusThickMap θ.1 φ.1 v) = (1 + (1 / 4 : ℝ) * v 1) • φ.1 := by
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hnf : ‖euc4FstCLM (torusThickMap θ.1 φ.1 v)‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    rw [hfst, norm_smul, Real.norm_of_nonneg hc0.le, norm_eq_one_of_boundaryS1 θ, mul_one]
  have hns : ‖euc4SndCLM (torusThickMap θ.1 φ.1 v)‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    rw [hsnd, norm_smul, Real.norm_of_nonneg hc1.le, norm_eq_one_of_boundaryS1 φ, mul_one]
  refine ⟨⟨fun h => by rw [h, norm_zero] at hnf; linarith,
           fun h => by rw [h, norm_zero] at hns; linarith⟩, ?_, ?_, ?_⟩
  · ext i; fin_cases i
    · simp [r2bTorusUnpackV, hnf]
    · simp [r2bTorusUnpackV, hns]
  · dsimp only [r2bTorusUnpackTheta]; rw [hnf, hfst, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
  · dsimp only [r2bTorusUnpackPhi]; rw [hns, hsnd, smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]

lemma r2bTorusUnpack_reconstruct {z : Euc4} (hz : z ∈ r2bTorusUnpackDom) :
    torusThickMap (r2bTorusUnpackTheta z) (r2bTorusUnpackPhi z) (r2bTorusUnpackV z) = z := by
  have hnf : ‖euc4FstCLM z‖ ≠ 0 := norm_ne_zero_iff.mpr hz.1
  have hns : ‖euc4SndCLM z‖ ≠ 0 := norm_ne_zero_iff.mpr hz.2
  have hc0 : 1 + (1 / 4 : ℝ) * (r2bTorusUnpackV z) 0 = ‖euc4FstCLM z‖ := by
    simp [r2bTorusUnpackV]
  have hc1 : 1 + (1 / 4 : ℝ) * (r2bTorusUnpackV z) 1 = ‖euc4SndCLM z‖ := by
    simp [r2bTorusUnpackV]
  unfold torusThickMap r2bTorusUnpackTheta r2bTorusUnpackPhi
  rw [hc0, hc1, smul_smul, mul_inv_cancel₀ hnf, one_smul, smul_smul, mul_inv_cancel₀ hns, one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma contDiffOn_r2bTorusUnpackV : ContDiffOn ℝ ∞ r2bTorusUnpackV r2bTorusUnpackDom := by
  have hpi : ContDiffOn ℝ ∞ (fun z : Euc4 => fun i : Fin 2 =>
      ![4 * (‖euc4FstCLM z‖ - 1), 4 * (‖euc4SndCLM z‖ - 1)] i) r2bTorusUnpackDom := by
    refine contDiffOn_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiffOn_const.mul ((ContDiffOn.norm ℝ (s := r2bTorusUnpackDom) euc4FstCLM.contDiff.contDiffOn (fun _ hz => hz.1)).sub contDiffOn_const)
    · exact contDiffOn_const.mul ((ContDiffOn.norm ℝ (s := r2bTorusUnpackDom) euc4SndCLM.contDiff.contDiffOn (fun _ hz => hz.2)).sub contDiffOn_const)
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn hpi

lemma continuousOn_r2bTorusUnpackTheta : ContinuousOn r2bTorusUnpackTheta r2bTorusUnpackDom :=
  (ContinuousOn.inv₀ (s := r2bTorusUnpackDom) (f := fun z => ‖euc4FstCLM z‖) euc4FstCLM.continuous.norm.continuousOn
    fun _ hz => norm_ne_zero_iff.mpr hz.1).smul
    euc4FstCLM.continuous.continuousOn

lemma continuousOn_r2bTorusUnpackPhi : ContinuousOn r2bTorusUnpackPhi r2bTorusUnpackDom :=
  (ContinuousOn.inv₀ (s := r2bTorusUnpackDom) (f := fun z => ‖euc4SndCLM z‖) euc4SndCLM.continuous.norm.continuousOn
    fun _ hz => norm_ne_zero_iff.mpr hz.2).smul
    euc4SndCLM.continuous.continuousOn

lemma contDiff_torusThickMap_v (θ φ : Euc 2) :
    ContDiff ℝ ∞ (fun v : Euc 2 => torusThickMap θ φ v) :=
  euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff)).smul
        contDiff_const).prodMk
      ((contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)).smul
        contDiff_const))

/-- Pythagorean identity `‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2`. -/
private lemma r2b_norm_sq_euc2ProdToEuc4 (u v : Euc 2) :
    ‖euc2ProdToEuc4 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [euc2ProdToEuc4, Real.norm_eq_abs]; ring

private lemma r2b_norm_fst_le_euc2Prod (u v : Euc 2) : ‖u‖ ≤ ‖euc2ProdToEuc4 (u, v)‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ‖euc2ProdToEuc4 (u, v)‖ ^ 2 := by
    rw [r2b_norm_sq_euc2ProdToEuc4]; linarith [sq_nonneg ‖v‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma r2b_norm_snd_le_euc2Prod (u v : Euc 2) : ‖v‖ ≤ ‖euc2ProdToEuc4 (u, v)‖ := by
  have hsq : ‖v‖ ^ 2 ≤ ‖euc2ProdToEuc4 (u, v)‖ ^ 2 := by
    rw [r2b_norm_sq_euc2ProdToEuc4]; linarith [sq_nonneg ‖u‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma r2b_norm_euc2Prod_le_add (u v : Euc 2) : ‖euc2ProdToEuc4 (u, v)‖ ≤ ‖u‖ + ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, v)‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    rw [r2b_norm_sq_euc2ProdToEuc4]; nlinarith [norm_nonneg u, norm_nonneg v]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma r2b_norm_euc2Prod_zero_right (u : Euc 2) : ‖euc2ProdToEuc4 (u, 0)‖ = ‖u‖ := by
  have hsq : ‖euc2ProdToEuc4 (u, 0)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [r2b_norm_sq_euc2ProdToEuc4]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma r2b_norm_euc2Prod_zero_left (v : Euc 2) : ‖euc2ProdToEuc4 (0, v)‖ = ‖v‖ := by
  have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [r2b_norm_sq_euc2ProdToEuc4]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `v ↦ torusThickMap θ φ v` is `1`-Lipschitz (in fact `1/4`-Lipschitz) for unit `θ, φ`. -/
private lemma r2b_torusThickMap_dist_le (θ φ : BoundaryS1) (v₁ v₂ : Euc 2) :
    dist (torusThickMap θ.1 φ.1 v₁) (torusThickMap θ.1 φ.1 v₂) ≤ dist v₁ v₂ := by
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : torusThickMap θ.1 φ.1 v₁ - torusThickMap θ.1 φ.1 v₂ =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ.1, ((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ.1) := by
    ext i; fin_cases i <;> simp [torusThickMap, euc2ProdToEuc4] <;> ring
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (v₁ 0 - v₂ 0)) • θ.1,
      ((1 / 4 : ℝ) * (v₁ 1 - v₂ 1)) • φ.1)‖ ^ 2 ≤ ‖v₁ - v₂‖ ^ 2 := by
    rw [r2b_norm_sq_euc2ProdToEuc4, norm_smul, norm_smul,
      norm_eq_one_of_boundaryS1 θ, norm_eq_one_of_boundaryS1 φ, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (v₁ 0 - v₂ 0), sq_nonneg (v₁ 1 - v₂ 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pure Euclidean Taylor-step algebra for `r2b_seam_normal_taylor`, factored out so
chart/diffeomorphism `let` bindings are never unfolded during norm arithmetic. -/
private lemma r2b_seam_taylor_step
    {u_s : Euc 2} {w w' : BoundaryS1} {ε r_w rα rβ M_b : ℝ}
    {zF₀ zF_img : Euc4}
    {α : Euc 2 → Euc4} {β : Euc4 → Euc 2} {Lβ : Euc4 →L[ℝ] Euc 2}
    (hε0 : 0 < ε) (hε_lt : ε < r_w) (hw'_dist : dist w'.1 w.1 < r_w)
    (hrw_rα : 3 * r_w ≤ rα) (hrw_rβ : 4 * r_w ≤ rβ)
    (hMb_ge : 16 * (‖Lβ‖ + 1) ≤ M_b)
    (hzF₀_eq : zF₀ = euc2ProdToEuc4 (u_s, w.1))
    (hα_img : α ((1 + ε) • w'.1) = zF_img)
    (hα_w' : α w'.1 = euc2ProdToEuc4 (u_s, w'.1))
    (hrα : ∀ p : Euc 2 × Euc 2, dist p (w.1, w.1) < rα →
      ‖α p.1 - α p.2 - euc2ProdToEuc4 (0, p.1 - p.2)‖ ≤ (2 * M_b)⁻¹ * ‖p.1 - p.2‖)
    (hrβ : ∀ p : Euc4 × Euc4, dist p (zF₀, zF₀) < rβ →
      ‖β p.1 - β p.2 - Lβ (p.1 - p.2)‖ ≤ (16 : ℝ)⁻¹ * ‖p.1 - p.2‖)
    (hβ_zw' : β (euc2ProdToEuc4 (u_s, w'.1)) = w'.1)
    (hβv_fd : ∀ v : Euc 2, Lβ (euc2ProdToEuc4 (0, v)) = v) :
    let pF := euc4ToEuc2Prod zF_img
    ‖pF.1 - u_s‖ < ε / 8 ∧ ‖pF.2 - (1 + ε) • w'.1‖ < ε / 8 ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let z_t := euc2ProdToEuc4 ((1 - t) • pF.1 + t • u_s, (1 - t) • pF.2 + t • ((1 + ε) • w'.1))
      z_t ∈ Metric.ball zF₀ (4 * r_w) ∧ 1 + ε / 2 < ‖β z_t‖ ∧ ‖β z_t‖ < 1 + 2 * ε := by
  have hw'_1 : ‖w'.1‖ = 1 := norm_eq_one_of_boundaryS1 w'
  have hMb_pos : 0 < M_b := by linarith [norm_nonneg Lβ]
  have hMb_ge8 : 8 ≤ M_b := by linarith [norm_nonneg Lβ]
  have hv_dist : dist ((1 + ε) • w'.1) w.1 < 2 * r_w := by
    calc dist ((1 + ε) • w'.1) w.1 ≤ dist ((1 + ε) • w'.1) w'.1 + dist w'.1 w.1 := dist_triangle _ _ _
      _ = ε + dist w'.1 w.1 := by
          rw [dist_eq_norm, show (1 + ε) • w'.1 - w'.1 = ε • w'.1 by module,
            norm_smul, Real.norm_of_nonneg hε0.le, hw'_1, mul_one]
      _ < r_w + r_w := add_lt_add hε_lt hw'_dist
      _ = 2 * r_w := by ring
  have hα_pair : ‖α ((1 + ε) • w'.1) - α w'.1 - euc2ProdToEuc4 (0, ((1 + ε) • w'.1) - w'.1)‖ ≤
      (2 * M_b)⁻¹ * ‖((1 + ε) • w'.1) - w'.1‖ := by
    refine hrα ((1 + ε) • w'.1, w'.1) ?_
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hv_dist.trans_le (by linarith), hw'_dist.trans_le (by linarith)⟩
  have hnorm_sub : ‖((1 + ε) • w'.1) - w'.1‖ = ε := by
    rw [show (1 + ε) • w'.1 - w'.1 = ε • w'.1 by module, norm_smul, Real.norm_of_nonneg hε0.le, hw'_1, mul_one]
  have hdiff_eq : α ((1 + ε) • w'.1) - α w'.1 - euc2ProdToEuc4 (0, ((1 + ε) • w'.1) - w'.1) =
      euc2ProdToEuc4 ((euc4ToEuc2Prod zF_img).1 - u_s, (euc4ToEuc2Prod zF_img).2 - (1 + ε) • w'.1) := by
    rw [hα_img, hα_w']
    ext i; fin_cases i <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod] <;> ring
  rw [hdiff_eq, hnorm_sub] at hα_pair
  have hfst_le : ‖(euc4ToEuc2Prod zF_img).1 - u_s‖ ≤ (2 * M_b)⁻¹ * ε :=
    (r2b_norm_fst_le_euc2Prod _ _).trans hα_pair
  have hsnd_le : ‖(euc4ToEuc2Prod zF_img).2 - (1 + ε) • w'.1‖ ≤ (2 * M_b)⁻¹ * ε :=
    (r2b_norm_snd_le_euc2Prod _ _).trans hα_pair
  have h2Mb_lt : (2 * M_b)⁻¹ * ε < ε / 8 := by
    rw [inv_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨hfst_le.trans_lt h2Mb_lt, hsnd_le.trans_lt h2Mb_lt, fun t ht0 ht1 => ?_⟩
  let pF := euc4ToEuc2Prod zF_img
  let u_t := (1 - t) • pF.1 + t • u_s
  let v_t := (1 - t) • pF.2 + t • ((1 + ε) • w'.1)
  let z_t := euc2ProdToEuc4 (u_t, v_t)
  let z_w' := euc2ProdToEuc4 (u_s, w'.1)
  have hu_t_le : ‖u_t - u_s‖ ≤ (2 * M_b)⁻¹ * ε := by
    rw [show u_t - u_s = (1 - t) • (pF.1 - u_s) by dsimp only [u_t]; module,
      norm_smul, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hfst_le
  have hv_t_le : ‖v_t - (1 + ε) • w'.1‖ ≤ (2 * M_b)⁻¹ * ε := by
    rw [show v_t - (1 + ε) • w'.1 = (1 - t) • (pF.2 - (1 + ε) • w'.1) by dsimp only [v_t]; module,
      norm_smul, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hsnd_le
  have hzt_zw' : ‖z_t - z_w'‖ ≤ 2 * ε := by
    have h1 : z_t - z_w' = euc2ProdToEuc4 (u_t - u_s, v_t - w'.1) := by
      ext i; fin_cases i <;> simp [z_t, z_w', euc2ProdToEuc4]
    have hvt_w' : ‖v_t - w'.1‖ ≤ ε + (2 * M_b)⁻¹ * ε := by
      calc ‖v_t - w'.1‖ ≤ ‖v_t - (1 + ε) • w'.1‖ + ‖(1 + ε) • w'.1 - w'.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (2 * M_b)⁻¹ * ε + ε := by rw [hnorm_sub]; linarith
        _ = ε + (2 * M_b)⁻¹ * ε := add_comm _ _
    rw [h1]
    have hle := r2b_norm_euc2Prod_le_add (u_t - u_s) (v_t - w'.1)
    have hMb16 : (2 * M_b)⁻¹ * ε ≤ ε / 8 := h2Mb_lt.le
    linarith
  have hzw'_zF₀ : dist z_w' zF₀ < r_w := by
    rw [dist_eq_norm, hzF₀_eq]
    have hsub : z_w' - euc2ProdToEuc4 (u_s, w.1) = euc2ProdToEuc4 (0, w'.1 - w.1) := by
      ext i; fin_cases i <;> simp [z_w', euc2ProdToEuc4]
    rw [hsub, r2b_norm_euc2Prod_zero_left]
    exact hw'_dist
  have hzt_ball : z_t ∈ Metric.ball zF₀ (4 * r_w) := by
    rw [Metric.mem_ball]
    calc dist z_t zF₀ ≤ dist z_t z_w' + dist z_w' zF₀ := dist_triangle _ _ _
      _ < 2 * ε + r_w := add_lt_add_of_le_of_lt (by rwa [dist_eq_norm]) hzw'_zF₀
      _ < 4 * r_w := by linarith
  have hβ_pair : ‖β z_t - β z_w' - Lβ (z_t - z_w')‖ ≤ (16 : ℝ)⁻¹ * ‖z_t - z_w'‖ := by
    refine hrβ (z_t, z_w') ?_
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hzt_ball).trans_le hrw_rβ, hzw'_zF₀.trans_le (by linarith)⟩
  have hdz_split : z_t - z_w' = euc2ProdToEuc4 (u_t - u_s, 0) + euc2ProdToEuc4 (0, v_t - w'.1) := by
    ext i; fin_cases i <;> simp [z_t, z_w', euc2ProdToEuc4]
  have hfd_split : Lβ (z_t - z_w') = Lβ (euc2ProdToEuc4 (u_t - u_s, 0)) + (v_t - w'.1) := by
    rw [hdz_split, map_add, hβv_fd]
  have hfd_u : ‖Lβ (euc2ProdToEuc4 (u_t - u_s, 0))‖ ≤ ε / 32 := by
    calc ‖Lβ (euc2ProdToEuc4 (u_t - u_s, 0))‖
        ≤ ‖Lβ‖ * ‖euc2ProdToEuc4 (u_t - u_s, (0 : Euc 2))‖ := Lβ.le_opNorm _
      _ = ‖Lβ‖ * ‖u_t - u_s‖ := by rw [r2b_norm_euc2Prod_zero_right]
      _ ≤ ‖Lβ‖ * ((2 * M_b)⁻¹ * ε) := mul_le_mul_of_nonneg_left hu_t_le (norm_nonneg _)
      _ ≤ ε / 32 := by
          rw [← mul_assoc, ← div_eq_mul_inv, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [norm_nonneg Lβ]
  have hβ_err : ‖β z_t - (1 + ε) • w'.1‖ < ε / 2 := by
    have hre : β z_t - (1 + ε) • w'.1 =
        (β z_t - β z_w' - Lβ (z_t - z_w')) +
        Lβ (euc2ProdToEuc4 (u_t - u_s, 0)) +
        (v_t - (1 + ε) • w'.1) := by
      rw [hβ_zw', hfd_split]; abel
    rw [hre]
    calc ‖(β z_t - β z_w' - Lβ (z_t - z_w')) +
            Lβ (euc2ProdToEuc4 (u_t - u_s, 0)) + (v_t - (1 + ε) • w'.1)‖
        ≤ ‖β z_t - β z_w' - Lβ (z_t - z_w')‖ +
            ‖Lβ (euc2ProdToEuc4 (u_t - u_s, 0))‖ + ‖v_t - (1 + ε) • w'.1‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (16 : ℝ)⁻¹ * (2 * ε) + ε / 32 + (2 * M_b)⁻¹ * ε := by
            have h1 := hβ_pair.trans (mul_le_mul_of_nonneg_left hzt_zw' (by norm_num))
            linarith
      _ < ε / 2 := by linarith
  have h1e_norm : ‖(1 + ε) • w'.1‖ = 1 + ε := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hw'_1, mul_one]
  have hβ_lo : 1 + ε / 2 < ‖β z_t‖ := by
    have htri := norm_sub_norm_le ((1 + ε) • w'.1) (β z_t)
    rw [norm_sub_rev, h1e_norm] at htri; linarith
  have hβ_hi : ‖β z_t‖ < 1 + 2 * ε := by
    have htri := norm_add_le (β z_t - (1 + ε) • w'.1) ((1 + ε) • w'.1)
    rw [sub_add_cancel, h1e_norm] at htri; linarith
  exact ⟨hzt_ball, hβ_lo, hβ_hi⟩

set_option maxHeartbeats 800000 in
/-- **First-Order Taylor Seam-Crossing Lemma (`r2b_seam_normal_taylor`)**:
Given smooth regular 4D immersions `F, G : Euc4 → M` on open domains `UF, UG`, with `F` injective
on `{u_s} × ClosedD2`, matching identically along the normal `D²` fiber at a seam point
`F (u_s, v) = G (torusThickMap θ_s φ_s v)` for ALL `‖v‖ ≤ 1`: for ANY prescribed angular/spatial
tolerance `η_ang > 0`, there exists `ε₀ > 0` such that for ALL `0 < ε ≤ ε₀`, there is a continuous
homotopy `H : C(unitInterval × BoundaryS1, M)` from `w ↦ G (torusThickMap θ_s φ_s ((1 + ε) • w))`
to `w ↦ F (u_s, (1 + ε) • w)` whose EVERY point `H (t, w)` simultaneously has normal radius
strictly in `(1 + ε / 2, 1 + 2 * ε)` in BOTH `F`-coordinates (`‖u' - u_s‖ < ε`) AND `G`-coordinates
(`dist θ' θ_s < η_ang`, `dist φ' φ_s < η_ang`)! -/
theorem r2b_seam_normal_taylor
    {F G : Euc4 → M} {UF UG : Set Euc4}
    (hUF_open : IsOpen UF) (hUG_open : IsOpen UG)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {u_s : Euc 2} {θ_s φ_s : BoundaryS1}
    (hF_inj_fiber : Set.InjOn F ((fun v : Euc 2 => euc2ProdToEuc4 (u_s, v)) '' Metric.closedBall (0 : Euc 2) 1))
    (hmatch : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      euc2ProdToEuc4 (u_s, v) ∈ UF ∧
      torusThickMap θ_s.1 φ_s.1 v ∈ UG ∧
      F (euc2ProdToEuc4 (u_s, v)) = G (torusThickMap θ_s.1 φ_s.1 v))
    {η_ang : ℝ} (hη_ang : 0 < η_ang) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ w : BoundaryS1, H (0, w) = G (torusThickMap θ_s.1 φ_s.1 ((1 + ε) • w.1))) ∧
          (∀ w : BoundaryS1, H (1, w) = F (euc2ProdToEuc4 (u_s, (1 + ε) • w.1))) ∧
          (∀ (t : unitInterval) (w : BoundaryS1),
            (∃ u' v' : Euc 2,
              euc2ProdToEuc4 (u', v') ∈ UF ∧
              H (t, w) = F (euc2ProdToEuc4 (u', v')) ∧
              ‖u' - u_s‖ < ε ∧ 1 + ε / 2 < ‖v'‖ ∧ ‖v'‖ < 1 + 2 * ε) ∧
            (∃ zG : Euc4, zG ∈ UG ∧ zG ∈ r2bTorusUnpackDom ∧
              H (t, w) = G zG ∧
              1 + ε / 2 < ‖r2bTorusUnpackV zG‖ ∧ ‖r2bTorusUnpackV zG‖ < 1 + 2 * ε ∧
              dist (r2bTorusUnpackTheta zG) θ_s.1 < η_ang ∧ dist (r2bTorusUnpackPhi zG) φ_s.1 < η_ang)) := by
  -- Extend `F` injectively to an open `r_inj`-thickening of `{u_s} × ClosedD2`!
  let K_F : Set Euc4 := (fun v : Euc 2 => euc2ProdToEuc4 (u_s, v)) '' Metric.closedBall (0 : Euc 2) 1
  have hKF_cpt : IsCompact K_F := (isCompact_closedBall (0 : Euc 2) 1).image
    (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id))
  have hKF_sub : K_F ⊆ UF := by rintro _ ⟨v, hv, rfl⟩; exact (hmatch v (mem_closedBall_zero_iff.mp hv)).1
  obtain ⟨r_inj, hr_inj0, hr_inj_sub, hr_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKF_cpt hKF_sub hF_cd hF_bij hF_inj_fiber
  -- Local pointwise Taylor neighborhood around each `w ∈ BoundaryS1`!
  have hloc : ∀ w : BoundaryS1,
      ∃ (r_w : ℝ) (τ_F : Euc4 → Euc4),
        0 < r_w ∧
        ContinuousOn τ_F (Metric.ball (torusThickMap θ_s.1 φ_s.1 w.1) (4 * r_w)) ∧
        (∀ w' : BoundaryS1, dist w' w < r_w → ∀ ε : ℝ, 0 < ε → ε < r_w →
          let zG := torusThickMap θ_s.1 φ_s.1 ((1 + ε) • w'.1)
          zG ∈ Metric.ball (torusThickMap θ_s.1 φ_s.1 w.1) (4 * r_w) ∧
          τ_F zG ∈ Metric.thickening r_inj K_F ∧
          F (τ_F zG) = G zG ∧
          let pF := euc4ToEuc2Prod (τ_F zG)
          ‖pF.1 - u_s‖ < ε / 8 ∧ ‖pF.2 - (1 + ε) • w'.1‖ < ε / 8 ∧
          ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
            let u_t := (1 - t) • pF.1 + t • u_s
            let v_t := (1 - t) • pF.2 + t • ((1 + ε) • w'.1)
            euc2ProdToEuc4 (u_t, v_t) ∈ UF ∧
            ∃ zG' : Euc4, zG' ∈ UG ∧ zG' ∈ r2bTorusUnpackDom ∧
              F (euc2ProdToEuc4 (u_t, v_t)) = G zG' ∧
              1 + ε / 2 < ‖r2bTorusUnpackV zG'‖ ∧ ‖r2bTorusUnpackV zG'‖ < 1 + 2 * ε ∧
              dist (r2bTorusUnpackTheta zG') θ_s.1 < η_ang ∧ dist (r2bTorusUnpackPhi zG') φ_s.1 < η_ang) := by
    intro w
    have hw1 : ‖w.1‖ = 1 := norm_eq_one_of_boundaryS1 w
    obtain ⟨hzF_UF, hzG_UG, hFG_eq⟩ := hmatch w.1 hw1.le
    let zF₀ : Euc4 := euc2ProdToEuc4 (u_s, w.1)
    let zG₀ : Euc4 := torusThickMap θ_s.1 φ_s.1 w.1
    have hzF₀_KF : zF₀ ∈ K_F := ⟨w.1, mem_closedBall_zero_iff.mpr hw1.le, rfl⟩
    have hzG₀_dom : zG₀ ∈ r2bTorusUnpackDom := (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s)
      (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw1.le); linarith)
      (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw1.le); linarith)).1
    let e := chartAt Euc4 (F zF₀)
    have hFz_src : F zF₀ ∈ e.source := mem_chart_source Euc4 (F zF₀)
    have hGz_src : G zG₀ ∈ e.source := hFG_eq ▸ hFz_src
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (F zF₀))
    have hfF_cd : ContDiffAt ℝ ∞ (e ∘ F) zF₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hFz_src)).comp zF₀ (hF_cd.contMDiffAt (hUF_open.mem_nhds hzF_UF)))
    have hfG_cd : ContDiffAt ℝ ∞ (e ∘ G) zG₀ := contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds hGz_src)).comp zG₀ (hG_cd.contMDiffAt (hUG_open.mem_nhds hzG_UG)))
    let LF : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) zF₀).toLinearMap (hF_bij zF₀ hzF_UF)).toContinuousLinearEquiv
    let LG : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ (e ∘ G) zG₀).toLinearMap
        (by dsimp only [e]; rw [hFG_eq]; exact hG_bij zG₀ hzG_UG)).toContinuousLinearEquiv
    have hLF_st : HasStrictFDerivAt (e ∘ F) (LF : Euc4 →L[ℝ] Euc4) zF₀ := by
      have : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F) zF₀ := by ext v; rfl
      rw [this]; exact hfF_cd.hasStrictFDerivAt_fderiv (by simp)
    have hLG_st : HasStrictFDerivAt (e ∘ G) (LG : Euc4 →L[ℝ] Euc4) zG₀ := by
      have : (LG : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ G) zG₀ := by ext v; rfl
      rw [this]; exact hfG_cd.hasStrictFDerivAt_fderiv (by simp)
    let phF := hfF_cd.toOpenPartialHomeomorph (e ∘ F) hLF_st.hasFDerivAt (by simp)
    let phG := hfG_cd.toOpenPartialHomeomorph (e ∘ G) hLG_st.hasFDerivAt (by simp)
    have hzF_phF : zF₀ ∈ phF.source := hfF_cd.mem_toOpenPartialHomeomorph_source hLF_st.hasFDerivAt (by simp)
    have hzG_phG : zG₀ ∈ phG.source := hfG_cd.mem_toOpenPartialHomeomorph_source hLG_st.hasFDerivAt (by simp)
    let τ_F : Euc4 → Euc4 := fun z => phF.symm (e (G z))
    let τ_G : Euc4 → Euc4 := fun z => phG.symm (e (F z))
    have hτF_eq : ∀ v : Euc 2, ‖v‖ ≤ 1 → euc2ProdToEuc4 (u_s, v) ∈ phF.source →
        τ_F (torusThickMap θ_s.1 φ_s.1 v) = euc2ProdToEuc4 (u_s, v) := fun v hv hmem => by
      dsimp only [τ_F]; rw [← (hmatch v hv).2.2]; exact phF.left_inv hmem
    have hτG_eq : ∀ v : Euc 2, ‖v‖ ≤ 1 → torusThickMap θ_s.1 φ_s.1 v ∈ phG.source →
        τ_G (euc2ProdToEuc4 (u_s, v)) = torusThickMap θ_s.1 φ_s.1 v := fun v hv hmem => by
      dsimp only [τ_G]; rw [(hmatch v hv).2.2]; exact phG.left_inv hmem
    have hτF0 : τ_F zG₀ = zF₀ := hτF_eq w.1 hw1.le hzF_phF
    have hτG0 : τ_G zF₀ = zG₀ := hτG_eq w.1 hw1.le hzG_phG
    have hphF_symm_cd : ContDiffAt ℝ ∞ phF.symm (e (G zG₀)) := by
      rw [← hFG_eq]; exact hfF_cd.to_localInverse hLF_st.hasFDerivAt (by simp)
    have hphG_symm_cd : ContDiffAt ℝ ∞ phG.symm (e (F zF₀)) := by
      rw [hFG_eq]; exact hfG_cd.to_localInverse hLG_st.hasFDerivAt (by simp)
    have hτF_cd : ContDiffAt ℝ ∞ τ_F zG₀ := hphF_symm_cd.comp zG₀ hfG_cd
    have hτG_cd : ContDiffAt ℝ ∞ τ_G zF₀ := hphG_symm_cd.comp zF₀ hfF_cd
    -- Derivatives of `α(v) = τ_F (torusThickMap θ_s φ_s v)` and `β(z) = r2bTorusUnpackV (τ_G z)`!
    let α : Euc 2 → Euc4 := fun v => τ_F (torusThickMap θ_s.1 φ_s.1 v)
    let Lα : Euc 2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((0 : Euc 2 →L[ℝ] Euc 2).prod (.id ℝ (Euc 2)))
    have hα_cd : ContDiffAt ℝ ∞ α w.1 :=
      ContDiffAt.comp (g := τ_F) (f := fun v => torusThickMap θ_s.1 φ_s.1 v) w.1 hτF_cd
        (contDiff_torusThickMap_v θ_s.1 φ_s.1).contDiffAt
    have hα_fd : fderiv ℝ α w.1 = Lα := by
      let seq : ℕ → Euc 2 := fun n => (1 - 1 / (n + 2 : ℝ)) • w.1
      have hseq_lim : Tendsto seq atTop (𝓝 w.1) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 2 : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa [seq] using h1.smul_const w.1
      have hphF_ev : ∀ᶠ n in atTop, euc2ProdToEuc4 (u_s, seq n) ∈ phF.source :=
        ((euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp
          hseq_lim) (phF.open_source.mem_nhds hzF_phF)
      refine tendsto_nhds_unique ((hα_cd.fderiv_right (m := 1) (by simp)).continuousAt.tendsto.comp hseq_lim)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [hphF_ev] with n hn
      have hns : ‖seq n‖ < 1 := by
        dsimp only [seq]
        rw [norm_smul, Real.norm_of_nonneg (by have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                                               rw [sub_nonneg, div_le_one this]; linarith [Nat.cast_nonneg (α := ℝ) n]),
          hw1, mul_one]; linarith [show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity]
      have hopen : IsOpen (Metric.ball (0 : Euc 2) 1 ∩ (fun x => euc2ProdToEuc4 (u_s, x)) ⁻¹' phF.source) :=
        Metric.isOpen_ball.inter (phF.open_source.preimage
          (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)))
      have hev : α =ᶠ[𝓝 (seq n)] fun x => euc2ProdToEuc4 (u_s, x) := by
        filter_upwards [hopen.mem_nhds ⟨mem_ball_zero_iff.mpr hns, hn⟩] with x hx
        exact hτF_eq x (mem_ball_zero_iff.mp hx.1).le hx.2
      change Lα = fderiv ℝ α (seq n)
      rw [hev.fderiv_eq]
      exact (euc2ProdToEuc4CLM.hasFDerivAt.comp (seq n) ((hasFDerivAt_const u_s _).prodMk (hasFDerivAt_id _))).fderiv.symm
    have hα_st : HasStrictFDerivAt α Lα w.1 := by
      have hst := hα_cd.hasStrictFDerivAt_fderiv (by simp); rwa [hα_fd] at hst
    let β : Euc4 → Euc 2 := fun z => r2bTorusUnpackV (τ_G z)
    have hβ_cd : ContDiffAt ℝ ∞ β zF₀ :=
      (contDiffOn_r2bTorusUnpackV.contDiffAt
        (r2bTorusUnpackDom_isOpen.mem_nhds (hτG0 ▸ hzG₀_dom))).comp zF₀ hτG_cd
    have hβv_fd : fderiv ℝ β zF₀ ∘L Lα = ContinuousLinearMap.id ℝ (Euc 2) := by
      have hcomp : fderiv ℝ (fun v => β (euc2ProdToEuc4 (u_s, v))) w.1 = fderiv ℝ β zF₀ ∘L Lα := by
        have h1 := fderiv_comp w.1 (hβ_cd.differentiableAt (by simp))
          (euc2ProdToEuc4CLM.hasFDerivAt.comp w.1 ((hasFDerivAt_const u_s w.1).prodMk (hasFDerivAt_id w.1))).differentiableAt
        rw [(euc2ProdToEuc4CLM.hasFDerivAt.comp w.1 ((hasFDerivAt_const u_s w.1).prodMk (hasFDerivAt_id w.1))).fderiv] at h1
        exact h1
      rw [← hcomp]
      have hβv_cd : ContDiffAt ℝ ∞ (fun v => β (euc2ProdToEuc4 (u_s, v))) w.1 :=
        ContDiffAt.comp (g := β) (f := fun v => euc2ProdToEuc4 (u_s, v)) w.1 hβ_cd
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffAt
      let seq : ℕ → Euc 2 := fun n => (1 - 1 / (n + 2 : ℝ)) • w.1
      have hseq_lim : Tendsto seq atTop (𝓝 w.1) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n + 2 : ℝ)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa [seq] using h1.smul_const w.1
      have hphG_ev : ∀ᶠ n in atTop, torusThickMap θ_s.1 φ_s.1 (seq n) ∈ phG.source :=
        ((contDiff_torusThickMap_v θ_s.1 φ_s.1).continuous.continuousAt.tendsto.comp hseq_lim)
          (phG.open_source.mem_nhds hzG_phG)
      refine tendsto_nhds_unique ((hβv_cd.fderiv_right (m := 1) (by simp)).continuousAt.tendsto.comp hseq_lim)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [hphG_ev] with n hn
      have hns : ‖seq n‖ < 1 := by
        dsimp only [seq]
        rw [norm_smul, Real.norm_of_nonneg (by have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
                                               rw [sub_nonneg, div_le_one this]; linarith [Nat.cast_nonneg (α := ℝ) n]),
          hw1, mul_one]; linarith [show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity]
      have hopen : IsOpen (Metric.ball (0 : Euc 2) 1 ∩ (fun x => torusThickMap θ_s.1 φ_s.1 x) ⁻¹' phG.source) :=
        Metric.isOpen_ball.inter (phG.open_source.preimage (contDiff_torusThickMap_v θ_s.1 φ_s.1).continuous)
      have hev : (fun v => β (euc2ProdToEuc4 (u_s, v))) =ᶠ[𝓝 (seq n)] id := by
        filter_upwards [hopen.mem_nhds ⟨mem_ball_zero_iff.mpr hns, hn⟩] with x hx
        have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx.1).le
        dsimp only [β]; rw [hτG_eq x hx1 hx.2]
        exact (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le x (0 : Fin 2)).trans hx1); linarith)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le x (1 : Fin 2)).trans hx1); linarith)).2.1
      change ContinuousLinearMap.id ℝ (Euc 2) = fderiv ℝ (fun v => β (euc2ProdToEuc4 (u_s, v))) (seq n)
      rw [hev.fderiv_eq, fderiv_id]
    let M_b : ℝ := 16 * (‖fderiv ℝ β zF₀‖ + 1)
    have hMb_pos : 0 < M_b := by positivity
    have hMb_ge8 : 8 ≤ M_b := by dsimp only [M_b]; linarith [norm_nonneg (fderiv ℝ β zF₀)]
    have hα_o := (Asymptotics.isLittleO_iff.mp hα_st.isLittleO) (show 0 < (2 * M_b)⁻¹ by positivity)
    have hβ_o := (Asymptotics.isLittleO_iff.mp (hβ_cd.hasStrictFDerivAt_fderiv (by simp)).isLittleO)
      (show 0 < (16 : ℝ)⁻¹ by norm_num)
    rw [Metric.eventually_nhds_iff] at hα_o hβ_o
    obtain ⟨rα, hrα0, hrα⟩ := hα_o
    obtain ⟨rβ, hrβ0, hrβ⟩ := hβ_o
    -- Continuity neighborhoods around `zG₀` and `zF₀`
    have hτF_nb : ∀ᶠ z in 𝓝 zG₀, z ∈ UG ∧ G z ∈ e.source ∧ e (G z) ∈ phF.target ∧
        τ_F z ∈ Metric.thickening r_inj K_F ∧ F (τ_F z) ∈ e.source ∧ ContinuousAt τ_F z := by
      have h1 : UG ∈ 𝓝 zG₀ := hUG_open.mem_nhds hzG_UG
      have h2 : G ⁻¹' e.source ∈ 𝓝 zG₀ := (hG_cd.continuousOn.continuousAt h1).preimage_mem_nhds (e.open_source.mem_nhds hGz_src)
      have h3 : (e ∘ G) ⁻¹' phF.target ∈ 𝓝 zG₀ := hfG_cd.continuousAt.preimage_mem_nhds
        (phF.open_target.mem_nhds (by change e (G zG₀) ∈ phF.target; rw [← hFG_eq]; exact phF.map_source hzF_phF))
      have h4 : τ_F ⁻¹' Metric.thickening r_inj K_F ∈ 𝓝 zG₀ := hτF_cd.continuousAt.preimage_mem_nhds
        (Metric.isOpen_thickening.mem_nhds (hτF0 ▸ Metric.self_subset_thickening hr_inj0 K_F hzF₀_KF))
      have h5 : (F ∘ τ_F) ⁻¹' e.source ∈ 𝓝 zG₀ :=
        ((hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds (hτF0 ▸ hzF_UF))).comp hτF_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change F (τ_F zG₀) ∈ e.source; rw [hτF0]; exact hFz_src))
      filter_upwards [h1, h2, h3, h4, h5] with z a1 a2 a3 a4 a5
      refine ⟨a1, a2, a3, a4, a5, ?_⟩
      exact ContinuousAt.comp (g := phF.symm) (f := e ∘ G)
        (phF.symm.continuousOn.continuousAt (phF.open_target.mem_nhds a3))
        (ContinuousAt.comp (g := e) (f := G)
          (e.continuousOn.continuousAt (e.open_source.mem_nhds a2))
          (hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds a1)))
    have hτG_nb : ∀ᶠ z in 𝓝 zF₀, z ∈ UF ∧ F z ∈ e.source ∧ e (F z) ∈ phG.target ∧
        τ_G z ∈ UG ∧ τ_G z ∈ r2bTorusUnpackDom ∧ G (τ_G z) ∈ e.source ∧
        dist (r2bTorusUnpackTheta (τ_G z)) θ_s.1 < η_ang ∧
        dist (r2bTorusUnpackPhi (τ_G z)) φ_s.1 < η_ang := by
      have h1 : UF ∈ 𝓝 zF₀ := hUF_open.mem_nhds hzF_UF
      have h2 : F ⁻¹' e.source ∈ 𝓝 zF₀ := (hF_cd.continuousOn.continuousAt h1).preimage_mem_nhds (e.open_source.mem_nhds hFz_src)
      have h3 : (e ∘ F) ⁻¹' phG.target ∈ 𝓝 zF₀ := hfF_cd.continuousAt.preimage_mem_nhds
        (phG.open_target.mem_nhds (by change e (F zF₀) ∈ phG.target; rw [hFG_eq]; exact phG.map_source hzG_phG))
      have h4 : τ_G ⁻¹' UG ∈ 𝓝 zF₀ := hτG_cd.continuousAt.preimage_mem_nhds (hUG_open.mem_nhds (hτG0 ▸ hzG_UG))
      have h5 : τ_G ⁻¹' r2bTorusUnpackDom ∈ 𝓝 zF₀ :=
        hτG_cd.continuousAt.preimage_mem_nhds (r2bTorusUnpackDom_isOpen.mem_nhds (hτG0 ▸ hzG₀_dom))
      have h6 : (G ∘ τ_G) ⁻¹' e.source ∈ 𝓝 zF₀ :=
        ((hG_cd.continuousOn.continuousAt (hUG_open.mem_nhds (hτG0 ▸ hzG_UG))).comp hτG_cd.continuousAt).preimage_mem_nhds
          (e.open_source.mem_nhds (by change G (τ_G zF₀) ∈ e.source; rw [hτG0]; exact hGz_src))
      have hθ0 : r2bTorusUnpackTheta (τ_G zF₀) = θ_s.1 := by
        rw [hτG0]; exact (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw1.le); linarith)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw1.le); linarith)).2.2.1
      have hφ0 : r2bTorusUnpackPhi (τ_G zF₀) = φ_s.1 := by
        rw [hτG0]; exact (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw1.le); linarith)
          (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw1.le); linarith)).2.2.2
      have hθ_nhds : Metric.ball θ_s.1 η_ang ∈ 𝓝 (r2bTorusUnpackTheta (τ_G zF₀)) := by
        rw [hθ0]; exact Metric.ball_mem_nhds θ_s.1 hη_ang
      have hφ_nhds : Metric.ball φ_s.1 η_ang ∈ 𝓝 (r2bTorusUnpackPhi (τ_G zF₀)) := by
        rw [hφ0]; exact Metric.ball_mem_nhds φ_s.1 hη_ang
      have h7 : ∀ᶠ z in 𝓝 zF₀, dist (r2bTorusUnpackTheta (τ_G z)) θ_s.1 < η_ang :=
        (ContinuousAt.comp (g := r2bTorusUnpackTheta) (f := τ_G)
          (continuousOn_r2bTorusUnpackTheta.continuousAt
            (r2bTorusUnpackDom_isOpen.mem_nhds (hτG0 ▸ hzG₀_dom))) hτG_cd.continuousAt).eventually hθ_nhds
      have h8 : ∀ᶠ z in 𝓝 zF₀, dist (r2bTorusUnpackPhi (τ_G z)) φ_s.1 < η_ang :=
        (ContinuousAt.comp (g := r2bTorusUnpackPhi) (f := τ_G)
          (continuousOn_r2bTorusUnpackPhi.continuousAt
            (r2bTorusUnpackDom_isOpen.mem_nhds (hτG0 ▸ hzG₀_dom))) hτG_cd.continuousAt).eventually hφ_nhds
      filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with z a1 a2 a3 a4 a5 a6 a7 a8
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
    obtain ⟨r_nbG, hr_nbG0, hr_nbG⟩ := Metric.mem_nhds_iff.mp hτF_nb
    obtain ⟨r_nbF, hr_nbF0, hr_nbF⟩ := Metric.mem_nhds_iff.mp hτG_nb
    -- Also `euc2ProdToEuc4 (u_s, w'.1) ∈ phF.source` near `w`!
    obtain ⟨r_phF, hr_phF0, hr_phF⟩ := Metric.mem_nhds_iff.mp
      ((euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
        (phF.open_source.mem_nhds hzF_phF))
    obtain ⟨r_phG, hr_phG0, hr_phG⟩ := Metric.mem_nhds_iff.mp
      ((contDiff_torusThickMap_v θ_s.1 φ_s.1).continuous.continuousAt.preimage_mem_nhds
        (phG.open_source.mem_nhds hzG_phG))
    let r_w : ℝ := min (min (r_nbG / 8) (r_nbF / 8)) (min (min (rα / 4) (rβ / 8)) (min r_phF r_phG))
    have hrw0 : 0 < r_w :=
      lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min (by positivity) (by positivity)) (lt_min hr_phF0 hr_phG0))
    have hrw_nbG : 4 * r_w ≤ r_nbG := by
      have : r_w ≤ r_nbG / 8 := (min_le_left _ _).trans (min_le_left _ _); linarith
    have hrw_nbF : 4 * r_w ≤ r_nbF := by
      have : r_w ≤ r_nbF / 8 := (min_le_left _ _).trans (min_le_right _ _); linarith
    have hrw_rα : 3 * r_w ≤ rα := by
      have : r_w ≤ rα / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
    have hrw_rβ : 4 * r_w ≤ rβ := by
      have : r_w ≤ rβ / 8 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
    have hrw_phF : r_w ≤ r_phF := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrw_phG : r_w ≤ r_phG := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨r_w, τ_F, hrw0,
      fun z hz => (hr_nbG (Metric.ball_subset_ball hrw_nbG hz)).2.2.2.2.2.continuousWithinAt,
      fun w' hw' ε hε0 hε_lt => ?_⟩
    have hw'_1 : ‖w'.1‖ = 1 := norm_eq_one_of_boundaryS1 w'
    have hw'_dist : dist w'.1 w.1 < r_w := hw'
    have hv_dist : dist ((1 + ε) • w'.1) w.1 < 2 * r_w := by
      calc dist ((1 + ε) • w'.1) w.1 ≤ dist ((1 + ε) • w'.1) w'.1 + dist w'.1 w.1 := dist_triangle _ _ _
        _ = ε + dist w'.1 w.1 := by
            rw [dist_eq_norm, show (1 + ε) • w'.1 - w'.1 = ε • w'.1 by module,
              norm_smul, Real.norm_of_nonneg hε0.le, hw'_1, mul_one]
        _ < r_w + r_w := add_lt_add hε_lt hw'_dist
        _ = 2 * r_w := by ring
    let zG := torusThickMap θ_s.1 φ_s.1 ((1 + ε) • w'.1)
    have hzG_ball : zG ∈ Metric.ball zG₀ (4 * r_w) := by
      rw [Metric.mem_ball]
      exact (r2b_torusThickMap_dist_le θ_s φ_s _ _).trans_lt (hv_dist.trans (by linarith))
    have hG_info := hr_nbG (Metric.ball_subset_ball hrw_nbG hzG_ball)
    have hF_eq_G : F (τ_F zG) = G zG := by
      have hpe : e (F (τ_F zG)) = e (G zG) := phF.right_inv hG_info.2.2.1
      exact e.injOn hG_info.2.2.2.2.1 hG_info.2.1 hpe
    have hα_w' : α w'.1 = euc2ProdToEuc4 (u_s, w'.1) :=
      hτF_eq w'.1 hw'_1.le (hr_phF (Metric.ball_subset_ball hrw_phF hw'_dist))
    have hβ_zw' : β (euc2ProdToEuc4 (u_s, w'.1)) = w'.1 := by
      dsimp only [β]
      rw [hτG_eq w'.1 hw'_1.le (hr_phG (Metric.ball_subset_ball hrw_phG hw'_dist))]
      exact (r2bTorusUnpack_torusThickMap (θ := θ_s) (φ := φ_s)
        (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w'.1 (0 : Fin 2)).trans hw'_1.le); linarith)
        (by have := abs_le.mp (Real.norm_eq_abs _ ▸ (PiLp.norm_apply_le w'.1 (1 : Fin 2)).trans hw'_1.le); linarith)).2.1
    have hstep := r2b_seam_taylor_step (u_s := u_s) (w := w) (w' := w')
      (ε := ε) (r_w := r_w) (rα := rα) (rβ := rβ) (M_b := M_b)
      (zF₀ := zF₀) (zF_img := τ_F zG) (α := α) (β := β) (Lβ := fderiv ℝ β zF₀)
      hε0 hε_lt hw'_dist hrw_rα hrw_rβ le_rfl rfl rfl hα_w'
      (fun p hp => hrα hp)
      (fun p hp => hrβ hp)
      hβ_zw'
      (fun v => congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) hβv_fd)
    refine ⟨hzG_ball, hG_info.2.2.2.1, hF_eq_G, hstep.1, hstep.2.1, fun t ht0 ht1 => ?_⟩
    have hst := hstep.2.2 t ht0 ht1
    have hF_info := hr_nbF (Metric.ball_subset_ball hrw_nbF hst.1)
    have hG_eq_F : F (euc2ProdToEuc4 ((1 - t) • (euc4ToEuc2Prod (τ_F zG)).1 + t • u_s,
        (1 - t) • (euc4ToEuc2Prod (τ_F zG)).2 + t • ((1 + ε) • w'.1))) =
        G (τ_G (euc2ProdToEuc4 ((1 - t) • (euc4ToEuc2Prod (τ_F zG)).1 + t • u_s,
        (1 - t) • (euc4ToEuc2Prod (τ_F zG)).2 + t • ((1 + ε) • w'.1)))) := by
      have hpe : e (G (τ_G _)) = e (F _) := phG.right_inv hF_info.2.2.1
      exact (e.injOn hF_info.2.2.2.2.2.1 hF_info.2.1 hpe).symm
    exact ⟨hF_info.1, τ_G _, hF_info.2.2.2.1, hF_info.2.2.2.2.1, hG_eq_F,
      hst.2.1, hst.2.2, hF_info.2.2.2.2.2.2.1, hF_info.2.2.2.2.2.2.2⟩
  -- Cover compact `BoundaryS1` by finitely many balls `Metric.ball w_i (r_w i)`!
  choose r_w τ_F hrw0 hτF_c hτF_prop using hloc
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hS1_cpt : IsCompact (Set.univ : Set BoundaryS1) := isCompact_univ
  obtain ⟨S_fin, hS_cov⟩ := hS1_cpt.elim_nhds_subcover (fun w => Metric.ball w (r_w w))
    (fun w _ => Metric.ball_mem_nhds w (hrw0 w))
  have hS_ne : S_fin.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    have hmem : r2bUnitCircle 0 ∈ (Set.univ : Set BoundaryS1) := trivial
    have := hS_cov.2 hmem; simp [hem] at this
  let ε₀ : ℝ := S_fin.inf' hS_ne r_w / 2
  have hε₀_pos : 0 < ε₀ := half_pos ((Finset.lt_inf'_iff hS_ne).mpr fun w _ => hrw0 w)
  refine ⟨ε₀, hε₀_pos, fun ε hε0 hε_le => ?_⟩
  have hε_lt : ∀ w ∈ S_fin, ε < r_w w := fun w hw => by
    have hinf : S_fin.inf' hS_ne r_w ≤ r_w w := Finset.inf'_le r_w hw
    dsimp only [ε₀] at hε_le; linarith [hrw0 w]
  -- Global unique pullback `pF_glob : BoundaryS1 → Euc4` glued across the finite cover via `InjOn F (thickening r_inj K_F)`!
  have hex_glob : ∀ w' : BoundaryS1, ∃ w₀ ∈ S_fin, dist w' w₀ < r_w w₀ := fun w' => by
    rcases Set.mem_iUnion₂.mp (hS_cov.2 (Set.mem_univ w')) with ⟨w₀, hw₀, hmem⟩
    exact ⟨w₀, hw₀, Metric.mem_ball.mp hmem⟩
  choose w_of hw_S hw_dist using hex_glob
  let zG_of : BoundaryS1 → Euc4 := fun w' => torusThickMap θ_s.1 φ_s.1 ((1 + ε) • w'.1)
  have hzG_c : Continuous zG_of :=
    (contDiff_torusThickMap_v θ_s.1 φ_s.1).continuous.comp (continuous_subtype_val.const_smul (1 + ε))
  let pF_glob : BoundaryS1 → Euc4 := fun w' => τ_F (w_of w') (zG_of w')
  have hpF_agree : ∀ (w₀ : BoundaryS1) (_ : w₀ ∈ S_fin) (w' : BoundaryS1), dist w' w₀ < r_w w₀ →
      pF_glob w' = τ_F w₀ (zG_of w') := fun w₀ hw₀ w' hdist => by
    have h1 := hτF_prop (w_of w') w' (hw_dist w') ε hε0 (hε_lt _ (hw_S w'))
    have h2 := hτF_prop w₀ w' hdist ε hε0 (hε_lt _ hw₀)
    exact hr_inj h1.2.1 h2.2.1 (h1.2.2.1.trans h2.2.2.1.symm)
  have hpF_c : Continuous pF_glob := by
    rw [continuous_iff_continuousAt]; intro w'
    let w₀ := w_of w'
    have hball_nhds : Metric.ball w₀ (r_w w₀) ∈ 𝓝 w' := Metric.isOpen_ball.mem_nhds (hw_dist w')
    have h1 := hτF_prop w₀ w' (hw_dist w') ε hε0 (hε_lt w₀ (hw_S w'))
    have hcont_loc : ContinuousAt (fun x => τ_F w₀ (zG_of x)) w' :=
      ContinuousAt.comp (g := τ_F w₀) (f := zG_of)
        ((hτF_c w₀).continuousAt (Metric.isOpen_ball.mem_nhds h1.1)) hzG_c.continuousAt
    exact hcont_loc.congr (by filter_upwards [hball_nhds] with x hx; exact (hpF_agree w₀ (hw_S w') x hx).symm)
  let argFun : unitInterval × BoundaryS1 → Euc4 := fun p =>
    let q := euc4ToEuc2Prod (pF_glob p.2)
    euc2ProdToEuc4 ((1 - (p.1 : ℝ)) • q.1 + (p.1 : ℝ) • u_s,
      (1 - (p.1 : ℝ)) • q.2 + (p.1 : ℝ) • ((1 + ε) • p.2.1))
  let H_fun : unitInterval × BoundaryS1 → M := fun p => F (argFun p)
  have hArg_c : Continuous argFun := by
    have ht : Continuous (fun p : unitInterval × BoundaryS1 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hq1 : Continuous (fun p : unitInterval × BoundaryS1 => (euc4ToEuc2Prod (pF_glob p.2)).1) :=
      euc4FstCLM.continuous.comp (hpF_c.comp continuous_snd)
    have hq2 : Continuous (fun p : unitInterval × BoundaryS1 => (euc4ToEuc2Prod (pF_glob p.2)).2) :=
      euc4SndCLM.continuous.comp (hpF_c.comp continuous_snd)
    exact euc2ProdToEuc4CLM.continuous.comp
      ((((continuous_const.sub ht).smul hq1).add (ht.smul continuous_const)).prodMk
        (((continuous_const.sub ht).smul hq2).add
          (ht.smul ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε)))))
  have hH_c : Continuous H_fun := by
    rw [continuous_iff_continuousAt]; rintro ⟨t, w'⟩
    have hinfo := (hτF_prop (w_of w') w' (hw_dist w') ε hε0 (hε_lt _ (hw_S w'))).2.2.2.2.2 t.1 t.2.1 t.2.2
    exact ContinuousAt.comp (g := F) (f := argFun)
      (hF_cd.continuousOn.continuousAt (hUF_open.mem_nhds hinfo.1)) hArg_c.continuousAt
  refine ⟨⟨H_fun, hH_c⟩, fun w' => ?_, fun w' => ?_, fun t w' => ?_⟩
  · change H_fun (0, w') = G (zG_of w')
    have h1 := hτF_prop (w_of w') w' (hw_dist w') ε hε0 (hε_lt _ (hw_S w'))
    dsimp only [H_fun, argFun]; simp only [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    rw [euc2ProdToEuc4_euc4ToEuc2Prod]; exact h1.2.2.1
  · change H_fun (1, w') = F (euc2ProdToEuc4 (u_s, (1 + ε) • w'.1))
    dsimp only [H_fun, argFun]; simp
  · have h1 := hτF_prop (w_of w') w' (hw_dist w') ε hε0 (hε_lt _ (hw_S w'))
    have h2 := h1.2.2.2.2.2 t.1 t.2.1 t.2.2
    let q := euc4ToEuc2Prod (pF_glob w')
    let u_t := (1 - (t : ℝ)) • q.1 + (t : ℝ) • u_s
    let v_t := (1 - (t : ℝ)) • q.2 + (t : ℝ) • ((1 + ε) • w'.1)
    have hu_lt : ‖u_t - u_s‖ < ε := by
      rw [show u_t - u_s = (1 - (t : ℝ)) • (q.1 - u_s) by dsimp only [u_t]; module,
        norm_smul, Real.norm_of_nonneg (by linarith [t.2.2])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])).trans_lt
        (h1.2.2.2.1.trans (by linarith))
    have hv_err : ‖v_t - (1 + ε) • w'.1‖ < ε / 8 := by
      rw [show v_t - (1 + ε) • w'.1 = (1 - (t : ℝ)) • (q.2 - (1 + ε) • w'.1) by dsimp only [v_t]; module,
        norm_smul, Real.norm_of_nonneg (by linarith [t.2.2])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [t.2.1])).trans_lt h1.2.2.2.2.1
    have h1e_norm : ‖(1 + ε) • w'.1‖ = 1 + ε := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 w', mul_one]
    have hv_lo : 1 + ε / 2 < ‖v_t‖ := by
      have htri := norm_sub_norm_le ((1 + ε) • w'.1) v_t
      rw [norm_sub_rev, h1e_norm] at htri; linarith
    have hv_hi : ‖v_t‖ < 1 + 2 * ε := by
      have htri := norm_add_le (v_t - (1 + ε) • w'.1) ((1 + ε) • w'.1)
      rw [sub_add_cancel, h1e_norm] at htri; linarith
    exact ⟨⟨u_t, v_t, h2.1, rfl, hu_lt, hv_lo, hv_hi⟩, h2.2⟩

end ImmersionInjAndTorusUnpack

/-! ## Section 3: Transverse Sphere Exit Meridian Cap -/

section TransverseSphereExitCap

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Transverse Sphere Exit Meridian Cap (`r2b_meridian_cap_of_transverse_sphere_exit`)**:
Given a base chart `F : Euc4 → M`, a `C^∞` framed 2-sphere `g : CInfFramedSphere M K_obs` meeting
`F (·, 0)` at `g.core u₀ = F (x₀, 0)` with exit coordinate pullback `(a, b)` on `closedBall 0 r_exit`
such that:
- `g.core '' Set.range (puncturedSphereCap u₀ hrexit0)` avoids `K_avoid`,
- `a` stays in a convex ball `ball x₀ δ_x` around `x₀`,
- `b 0 = 0`, `b` is `ContDiffAt ℝ ∞ b 0` with bijective `fderiv ℝ b 0`, `b u ≠ 0` on `0 < ‖u‖ ≤ r_exit`,
  and `1 < ‖b (r_exit • z)‖` on `z ∈ BoundaryS1`,
- `F '' {euc2ProdToEuc4 (u, v) | u ∈ ball x₀ δ_x ∧ 1 < ‖v‖ ∧ (‖v‖ ≤ 1 + ε ∨ ∃ z, ‖v‖ ≤ ‖b (r_exit • z)‖)}`
  lies in `UF` and avoids `K_avoid`,
constructs an explicit continuous capping disc `D_mer : C(ClosedD2, M)` with boundary
`z ↦ F (euc2ProdToEuc4 (x₀, (1 + ε) • z))` completely avoiding `K_avoid` and staying inside
`Set.range g.core ∪ F '' {euc2ProdToEuc4 (u, v) | u ∈ ball x₀ δ_x ∧ 1 < ‖v‖}`! -/
theorem r2b_meridian_cap_of_transverse_sphere_exit
    {K_obs K_avoid : Set M}
    {F : Euc4 → M} {UF : Set Euc4}
    (hF_cont : ContinuousOn F UF)
    (g : CInfFramedSphere M K_obs) (u₀ : SphereS2)
    {x₀ : Euc 2} {δ_x r_exit ε : ℝ}
    (hδx0 : 0 < δ_x) (hrexit0 : 0 < r_exit) (hε0 : 0 < ε)
    {a b : Euc 2 → Euc 2}
    (ha_cont : ContinuousOn a (Metric.closedBall (0 : Euc 2) r_exit))
    (hb_cont : ContinuousOn b (Metric.closedBall (0 : Euc 2) r_exit))
    (hb0 : b 0 = 0)
    (hb_cd : ContDiffAt ℝ ∞ b 0)
    (hb_bij : Function.Bijective (fderiv ℝ b 0))
    (hb_ne : ∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ ≤ r_exit → b u ≠ 0)
    (hb_gt1 : ∀ z : BoundaryS1, 1 < ‖b (r_exit • z.1)‖)
    (ha_ball : ∀ z : BoundaryS1, a (r_exit • z.1) ∈ Metric.ball x₀ δ_x)
    (hg_pull : ∀ z : BoundaryS1,
      g.core ⟨sphereReflectTo u₀ (sphereS2HemispherePlus (r_exit • z.1)),
        sphereReflectTo_mem_sphere u₀ (sphereS2HemispherePlus_mem_sphere _)⟩ =
        F (euc2ProdToEuc4 (a (r_exit • z.1), b (r_exit • z.1))))
    (hCap_exit_avoid : Disjoint (g.core '' Set.range (puncturedSphereCap u₀ hrexit0)) K_avoid)
    (hCollar_UF : ∀ u ∈ Metric.ball x₀ δ_x, ∀ v : Euc 2, 1 < ‖v‖ →
      (‖v‖ ≤ 1 + ε ∨ ∃ z : BoundaryS1, ‖v‖ ≤ ‖b (r_exit • z.1)‖) →
      euc2ProdToEuc4 (u, v) ∈ UF ∧ F (euc2ProdToEuc4 (u, v)) ∉ K_avoid) :
    ∃ D_mer : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) = F (euc2ProdToEuc4 (x₀, (1 + ε) • z.1))) ∧
      Disjoint (Set.range D_mer) K_avoid ∧
      Set.range D_mer ⊆ Set.range g.core ∪
        F '' {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.ball x₀ δ_x ∧ 1 < ‖(euc4ToEuc2Prod z).2‖} := by
  let L : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ b 0
  let L_inv : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective L.toLinearMap hb_bij).toContinuousLinearEquiv
  have hL_min : ∃ c_L > 0, ∀ z : BoundaryS1, c_L ≤ ‖L z.1‖ := by
    let c_L : ℝ := (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1)⁻¹
    refine ⟨c_L, by positivity, fun z => ?_⟩
    have h1 : 1 = ‖L_inv.symm (L z.1)‖ := by
      have : L_inv.symm (L z.1) = z.1 := L_inv.symm_apply_apply z.1
      rw [this, norm_eq_one_of_boundaryS1 z]
    have h2 : ‖L_inv.symm (L z.1)‖ ≤ (‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ + 1) * ‖L z.1‖ := by
      have hle : ‖L_inv.symm (L z.1)‖ ≤ ‖(L_inv.symm : Euc 2 →L[ℝ] Euc 2)‖ * ‖L z.1‖ :=
        (L_inv.symm : Euc 2 →L[ℝ] Euc 2).le_opNorm (L z.1)
      nlinarith [norm_nonneg (L z.1)]
    rw [← h1] at h2
    dsimp only [c_L]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  obtain ⟨c_L, hcL0, hcL⟩ := hL_min
  have hb_o := (Asymptotics.isLittleO_iff.mp ((hb_cd.differentiableAt (by simp)).hasFDerivAt.isLittleO))
    (show 0 < c_L / 2 by positivity)
  rw [Metric.eventually_nhds_iff] at hb_o
  obtain ⟨r_o, hro0, hro⟩ := hb_o
  let r₁ : ℝ := min r_exit (r_o / 2)
  have hr₁0 : 0 < r₁ := lt_min hrexit0 (half_pos hro0)
  have hr₁_le : r₁ ≤ r_exit := min_le_left _ _
  have hlin_ne : ∀ (t : ℝ) (z : BoundaryS1), 0 ≤ t → t ≤ 1 →
      (1 - t) • L (r₁ • z.1) + t • b (r₁ • z.1) ≠ 0 := fun t z ht0 ht1 => by
    have hball : dist (r₁ • z.1) 0 < r_o := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr₁0.le, norm_eq_one_of_boundaryS1 z, mul_one]
      exact (min_le_right _ _).trans_lt (by linarith)
    have herr := hro hball
    rw [hb0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg hr₁0.le, norm_eq_one_of_boundaryS1 z, mul_one] at herr
    have hL_ge : r₁ * c_L ≤ ‖L (r₁ • z.1)‖ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hr₁0.le]
      exact mul_le_mul_of_nonneg_left (hcL z) hr₁0.le
    intro h0
    have heq : L (r₁ • z.1) = t • (L (r₁ • z.1) - b (r₁ • z.1)) := by
      have hre : (1 - t) • L (r₁ • z.1) + t • b (r₁ • z.1) =
          L (r₁ • z.1) - t • (L (r₁ • z.1) - b (r₁ • z.1)) := by module
      rw [hre] at h0; exact sub_eq_zero.mp h0
    have hle : ‖L (r₁ • z.1)‖ ≤ t * (c_L / 2 * r₁) := by
      rw [heq, norm_smul, Real.norm_of_nonneg ht0, norm_sub_rev]
      exact mul_le_mul_of_nonneg_left herr ht0
    nlinarith [mul_le_of_le_one_left (show 0 ≤ c_L / 2 * r₁ by positivity) ht1]
  obtain ⟨sgn, H_gl, hHgl0, hHgl1⟩ := r2b_gl2_circle_homotopy L hb_bij
  let linVec : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • L (r₁ • p.2.1) + (p.1 : ℝ) • b (r₁ • p.2.1)
  have hlinVec_c : Continuous linVec :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (L.continuous.comp ((continuous_subtype_val.comp continuous_snd).const_smul r₁))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (hb_cont.comp_continuous ((continuous_subtype_val.comp continuous_snd).const_smul r₁) fun p => by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr₁0.le, norm_eq_one_of_boundaryS1 p.2, mul_one]
          exact hr₁_le))
  have hHlin_mem : ∀ p : unitInterval × BoundaryS1,
      ‖linVec p‖⁻¹ • linVec p ∈ Metric.sphere (0 : Euc 2) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hlin_ne p.1 p.2 p.1.2.1 p.1.2.2))]
  let H_lin : C(unitInterval × BoundaryS1, BoundaryS1) :=
    ⟨fun p => ⟨‖linVec p‖⁻¹ • linVec p, hHlin_mem p⟩,
     Continuous.subtype_mk
       ((hlinVec_c.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hlin_ne p.1 p.2 p.1.2.1 p.1.2.2)).smul hlinVec_c)
       hHlin_mem⟩
  let radVec : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    b (((1 - (p.1 : ℝ)) * r₁ + (p.1 : ℝ) * r_exit) • p.2.1)
  have hradVec_ne : ∀ p : unitInterval × BoundaryS1, radVec p ≠ 0 := fun p => by
    refine hb_ne _ ?_ ?_
    · rw [norm_smul, Real.norm_of_nonneg (by nlinarith [p.1.2.1, p.1.2.2]), norm_eq_one_of_boundaryS1 p.2, mul_one]
      nlinarith [p.1.2.1, p.1.2.2]
    · rw [norm_smul, Real.norm_of_nonneg (by nlinarith [p.1.2.1, p.1.2.2]), norm_eq_one_of_boundaryS1 p.2, mul_one]
      nlinarith [p.1.2.1, p.1.2.2]
  have hradVec_c : Continuous radVec :=
    hb_cont.comp_continuous
      ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
        (continuous_subtype_val.comp continuous_snd))
      fun p => by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by nlinarith [p.1.2.1, p.1.2.2]),
          norm_eq_one_of_boundaryS1 p.2, mul_one]
        nlinarith [p.1.2.1, p.1.2.2]
  have hHrad_mem : ∀ p : unitInterval × BoundaryS1,
      ‖radVec p‖⁻¹ • radVec p ∈ Metric.sphere (0 : Euc 2) 1 := fun p => by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hradVec_ne p))]
  let H_rad : C(unitInterval × BoundaryS1, BoundaryS1) :=
    ⟨fun p => ⟨‖radVec p‖⁻¹ • radVec p, hHrad_mem p⟩,
     Continuous.subtype_mk
       ((hradVec_c.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hradVec_ne p)).smul hradVec_c)
       hHrad_mem⟩
  have hgl_lin : ∀ z : BoundaryS1, H_gl (1, z) = H_lin (0, z) := fun z => by
    apply Subtype.ext; rw [hHgl1 z]
    change ‖L z.1‖⁻¹ • L z.1 = ‖linVec (0, z)‖⁻¹ • linVec (0, z)
    have hlv : linVec (0, z) = r₁ • L z.1 := by dsimp only [linVec]; simp [map_smul]
    rw [hlv, norm_smul, Real.norm_of_nonneg hr₁0.le, mul_inv, smul_smul]
    congr 1; field_simp [hr₁0.ne']
  have hlin_rad : ∀ z : BoundaryS1, H_lin (1, z) = H_rad (0, z) := fun z => by
    apply Subtype.ext
    have h1 : linVec (1, z) = radVec (0, z) := by dsimp only [linVec, radVec]; simp
    change ‖linVec (1, z)‖⁻¹ • linVec (1, z) = ‖radVec (0, z)‖⁻¹ • radVec (0, z); rw [h1]
  obtain ⟨H_s12, hHs12_0, hHs12_1, -⟩ := r2b_homotopy_trans H_gl H_lin hgl_lin
  obtain ⟨H_s1, hHs1_0, hHs1_1, -⟩ := r2b_homotopy_trans H_s12 H_rad (fun z => (hHs12_1 z).trans (hlin_rad z))
  have hF_col_c : ∀ (u v : unitInterval × BoundaryS1 → Euc 2),
      Continuous u → Continuous v →
      (∀ p, u p ∈ Metric.ball x₀ δ_x ∧ 1 < ‖v p‖ ∧
        (‖v p‖ ≤ 1 + ε ∨ ∃ z : BoundaryS1, ‖v p‖ ≤ ‖b (r_exit • z.1)‖)) →
      Continuous (fun p => F (euc2ProdToEuc4 (u p, v p))) := fun u v hu hv hcond =>
    hF_cont.comp_continuous (euc2ProdToEuc4CLM.continuous.comp (hu.prodMk hv))
      fun p => (hCollar_UF (u p) (hcond p).1 (v p) (hcond p).2.1 (hcond p).2.2).1
  have hM1_cond : ∀ p : unitInterval × BoundaryS1,
      x₀ ∈ Metric.ball x₀ δ_x ∧ 1 < ‖(1 + ε) • (H_s1 p : Euc 2)‖ ∧
      (‖(1 + ε) • (H_s1 p : Euc 2)‖ ≤ 1 + ε ∨ ∃ z : BoundaryS1, ‖(1 + ε) • (H_s1 p : Euc 2)‖ ≤ ‖b (r_exit • z.1)‖) := fun p => by
    have hn : ‖(1 + ε) • (H_s1 p : Euc 2)‖ = 1 + ε := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1 (H_s1 p), mul_one]
    exact ⟨Metric.mem_ball_self hδx0, by linarith, Or.inl hn.le⟩
  let H_M1 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (x₀, (1 + ε) • (H_s1 p : Euc 2))),
     hF_col_c _ _ continuous_const ((continuous_subtype_val.comp H_s1.continuous).const_smul (1 + ε)) hM1_cond⟩
  let b_ex : BoundaryS1 → Euc 2 := fun z => b (r_exit • z.1)
  have hbex_c : Continuous b_ex :=
    hb_cont.comp_continuous (continuous_subtype_val.const_smul r_exit) fun z => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
  let a_ex : BoundaryS1 → Euc 2 := fun z => a (r_exit • z.1)
  have haex_c : Continuous a_ex :=
    ha_cont.comp_continuous (continuous_subtype_val.const_smul r_exit) fun z => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hrexit0.le, norm_eq_one_of_boundaryS1 z, mul_one]
  let v_M2 : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    ((1 - (p.1 : ℝ)) * (1 + ε) + (p.1 : ℝ) * ‖b_ex p.2‖) • (‖b_ex p.2‖⁻¹ • b_ex p.2)
  let u_M2 : unitInterval × BoundaryS1 → Euc 2 := fun p =>
    (1 - (p.1 : ℝ)) • x₀ + (p.1 : ℝ) • a_ex p.2
  have huM2_c : Continuous u_M2 :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).smul (haex_c.comp continuous_snd))
  have hvM2_c : Continuous v_M2 :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
      ((continuous_subtype_val.comp continuous_fst).mul (hbex_c.comp continuous_snd).norm)).smul
      (((hbex_c.comp continuous_snd).norm.inv₀ fun p => (zero_lt_one.trans (hb_gt1 p.2)).ne').smul
        (hbex_c.comp continuous_snd))
  have hM2_cond : ∀ p : unitInterval × BoundaryS1,
      u_M2 p ∈ Metric.ball x₀ δ_x ∧ 1 < ‖v_M2 p‖ ∧
      (‖v_M2 p‖ ≤ 1 + ε ∨ ∃ z : BoundaryS1, ‖v_M2 p‖ ≤ ‖b (r_exit • z.1)‖) := fun p => by
    have hnb : 1 < ‖b_ex p.2‖ := hb_gt1 p.2
    have hsc_gt1 : 1 < (1 - (p.1 : ℝ)) * (1 + ε) + (p.1 : ℝ) * ‖b_ex p.2‖ := by
      by_cases ht : (p.1 : ℝ) = 0
      · rw [ht]; linarith
      · have ht_pos : 0 < (p.1 : ℝ) := lt_of_le_of_ne p.1.2.1 (Ne.symm ht)
        nlinarith [p.1.2.2, hε0, hnb]
    have hnv : ‖v_M2 p‖ = (1 - (p.1 : ℝ)) * (1 + ε) + (p.1 : ℝ) * ‖b_ex p.2‖ := by
      dsimp only [v_M2]
      rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (by linarith), mul_one]
    refine ⟨?_, by linarith, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show u_M2 p - x₀ = (p.1 : ℝ) • (a_ex p.2 - x₀) by dsimp only [u_M2]; module,
        norm_smul, Real.norm_of_nonneg p.1.2.1]
      have ha_lt : ‖a_ex p.2 - x₀‖ < δ_x := by simpa [Metric.mem_ball, dist_eq_norm] using ha_ball p.2
      exact (mul_le_of_le_one_left (norm_nonneg _) p.1.2.2).trans_lt ha_lt
    · by_cases hcmp : ‖b_ex p.2‖ ≤ 1 + ε
      · left; rw [hnv]; nlinarith [p.1.2.1, p.1.2.2]
      · right; refine ⟨p.2, ?_⟩; rw [hnv]; nlinarith [p.1.2.1, p.1.2.2]
  let H_M2 : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (u_M2 p, v_M2 p)), hF_col_c u_M2 v_M2 huM2_c hvM2_c hM2_cond⟩
  have hM12 : ∀ z : BoundaryS1, H_M1 (1, z) = H_M2 (0, z) := fun z => by
    change F (euc2ProdToEuc4 (x₀, (1 + ε) • (H_s1 (1, z) : Euc 2))) = F (euc2ProdToEuc4 (u_M2 (0, z), v_M2 (0, z)))
    congr 1; congr 1; apply Prod.ext
    · ext i; fin_cases i <;> simp [u_M2]
    · rw [hHs1_1 z]
      have hr : radVec (1, z) = b_ex z := by dsimp only [radVec, b_ex]; simp
      change (1 + ε) • (‖radVec (1, z)‖⁻¹ • radVec (1, z)) = v_M2 (0, z)
      rw [hr]; dsimp only [v_M2]; simp
  obtain ⟨H_M, hHM0, hHM1, hHM_sub⟩ := r2b_homotopy_trans H_M1 H_M2 hM12
  let D_sp : C(ClosedD2, M) := g.core.comp (puncturedSphereCap u₀ hrexit0)
  have hHM1_eq_Dsp : ∀ z : BoundaryS1, H_M (1, z) = D_sp (boundaryS1ToD2 z) := fun z => by
    rw [hHM1 z]
    have hu1 : u_M2 (1, z) = a_ex z := by dsimp only [u_M2]; simp
    have hv1 : v_M2 (1, z) = b_ex z := by
      dsimp only [v_M2]
      simp only [Set.Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
      rw [smul_smul, mul_inv_cancel₀ (zero_lt_one.trans (hb_gt1 z)).ne', one_smul]
    change F (euc2ProdToEuc4 (u_M2 (1, z), v_M2 (1, z))) = g.core (puncturedSphereCap u₀ hrexit0 (boundaryS1ToD2 z))
    rw [hu1, hv1, ← hg_pull z]
    congr 1; apply Subtype.ext; exact (puncturedSphereCap_boundary u₀ hrexit0 z).symm
  let f_sgn : BoundaryS1 → BoundaryS1 := if sgn then id else r2bReflS1
  have hf_sgn_c : Continuous f_sgn := by
    dsimp only [f_sgn]; split_ifs
    · exact continuous_id
    · exact r2bReflS1_continuous
  let γ_sgn : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (x₀, (1 + ε) • (f_sgn z).1)),
     hF_cont.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         (continuous_const.prodMk ((continuous_subtype_val.comp hf_sgn_c).const_smul (1 + ε))))
       fun z => (hCollar_UF x₀ (Metric.mem_ball_self hδx0) ((1 + ε) • (f_sgn z).1)
         (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]; linarith)
         (Or.inl (by rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]))).1⟩
  have hHM0_eq : ∀ z : BoundaryS1, H_M (0, z) = γ_sgn z := fun z => by
    rw [hHM0 z]; change F (euc2ProdToEuc4 (x₀, (1 + ε) • (H_s1 (0, z) : Euc 2))) = _
    rw [hHs1_0 z, hHs12_0 z, hHgl0 z]
    dsimp only [γ_sgn, f_sgn, ContinuousMap.coe_mk]; cases sgn <;> rfl
  obtain ⟨D_raw, hDraw_bdry, hDraw_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_sp γ_sgn H_M hHM0_eq hHM1_eq_Dsp
  -- If `sgn = false`, precompose `D_raw` with `r2bReflD2` to recover exact identity boundary `z ↦ F (x₀, (1+ε)•z)`!
  let D_mer : C(ClosedD2, M) :=
    if sgn then D_raw else D_raw.comp ⟨r2bReflD2, r2bReflD2_continuous⟩
  have hDmer_range : Set.range D_mer ⊆ Set.range D_raw := by
    dsimp only [D_mer]; split_ifs
    · exact subset_rfl
    · rintro _ ⟨w, rfl⟩; exact ⟨r2bReflD2 w, rfl⟩
  refine ⟨D_mer, fun z => ?_, ?_, ?_⟩
  · dsimp only [D_mer]; split_ifs with hs
    · have h1 := hDraw_bdry z; dsimp only [γ_sgn, f_sgn, ContinuousMap.coe_mk] at h1
      simpa [hs] using h1
    · change D_raw (r2bReflD2 (boundaryS1ToD2 z)) = _
      rw [r2bReflD2_boundary, hDraw_bdry (r2bReflS1 z)]
      dsimp only [γ_sgn, f_sgn, ContinuousMap.coe_mk]; simp [hs]
  · rw [Set.disjoint_left]; intro y hy hK
    rcases hDmer_range hy with ⟨w, rfl⟩
    rcases hDraw_sub w with ⟨w', hw'⟩ | hHMmem
    · rw [← hw'] at hK
      exact Set.disjoint_left.mp hCap_exit_avoid ⟨_, ⟨w', rfl⟩, rfl⟩ hK
    · rcases hHM_sub hHMmem with ⟨p, hp⟩ | ⟨p, hp⟩
      · rw [← hp] at hK
        exact (hCollar_UF x₀ (hM1_cond p).1 _ (hM1_cond p).2.1 (hM1_cond p).2.2).2 hK
      · rw [← hp] at hK
        exact (hCollar_UF (u_M2 p) (hM2_cond p).1 (v_M2 p) (hM2_cond p).2.1 (hM2_cond p).2.2).2 hK
  · intro y hy
    rcases hDmer_range hy with ⟨w, rfl⟩
    rcases hDraw_sub w with ⟨w', hw'⟩ | hHMmem
    · left; rw [← hw']; exact ⟨_, rfl⟩
    · right
      rcases hHM_sub hHMmem with ⟨p, hp⟩ | ⟨p, hp⟩
      · rw [← hp]
        exact ⟨euc2ProdToEuc4 (x₀, (1 + ε) • (H_s1 p : Euc 2)),
          by show (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 ∈ _ ∧ 1 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖
             rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨(hM1_cond p).1, (hM1_cond p).2.1⟩, rfl⟩
      · rw [← hp]
        exact ⟨euc2ProdToEuc4 (u_M2 p, v_M2 p),
          by show (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 ∈ _ ∧ 1 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖
             rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨(hM2_cond p).1, (hM2_cond p).2.1⟩, rfl⟩

end TransverseSphereExitCap

#print axioms r2b_homotopy_trans
#print axioms r2b_gl2_circle_homotopy
#print axioms r2b_punctured_square_cap
#print axioms r2b_injOn_open_nhds_of_compact
#print axioms r2b_seam_normal_taylor
#print axioms r2b_meridian_cap_of_transverse_sphere_exit

end Poincare4DModern.Core
