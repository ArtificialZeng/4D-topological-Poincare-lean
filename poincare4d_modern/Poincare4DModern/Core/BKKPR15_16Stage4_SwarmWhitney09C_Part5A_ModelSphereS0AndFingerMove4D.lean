import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part4_SequentialCapsAndClause6
import Poincare4DModern.Core.BKKPR17_18PushDownAndTube4D

/-!
# Swarm Whitney 09C (Part 5A) — Explicit Model 2-Sphere `S₀`, Pipe Diffeomorphism Pushforward, and Local Finger-Move Commutator Torus

Provides the two foundational geometric primitives for the finger-pipe `G_magic / S_magic`
construction that clears `W_final ∩ M_B = ∅` without any `W ∩ G = ∅` assumption:

1. **Section 1 — Explicit Rational Model 2-Sphere `Φ_{E₀} : S² × D² → ℝ⁴` (`ModelSphereS0`)**:
   - `swarmW09CModelS0Ext ((x₀, x₁, x₂), (w₀, w₁)) = ((9/4 + w₀/128) x₀, (9/4 + w₀/128) x₁, w₁/128, -17/16 + (7/8 + w₀/128) x₂)`.
   - `ContDiff ℝ ∞`, globally injective on `SphereS2 × ClosedD2`, bijective 4D differential
     everywhere (`swarmW09CModelS0Ext_bij_fderiv`), range strictly inside `Metric.ball 0 3` with
     `z 3 < -(1 / 8)`.
   - 100% disjoint from `PlaneA`, `ModelWhitneyQuarter`, `cliffordTubularNhd 1` (hence also
     `CliffordTorus 1` and `swarmModelPuncture.framing`), and `swarmModelMeridianA.framing`.
   - Intersects `PlaneB` in exactly two transverse opposite-sign points (`northPoleS2` and
     `swarmW09CModelS0SouthPole`).
   - Intersects `swarmModelMeridianB.core` in a UNIQUE transverse point
     `(swarmW09CModelS0HitS2, swarmW09CModelS0HitD2)` with `3 / 16 < ‖x_hit‖ < 3 / 8` (strictly
     inside the untouched raw-meridian annulus away from small pipe balls around `0`).
   - Canonical manifold lift `swarmW09C_liftedS0` across any `SmoothChart4D M K` with
     `4 * C.scale ≤ C.radius`.

2. **Section 2 — `SmoothDiffeo4D` Pipe-Chart Pushforward & Local Finger-Move Commutator Torus (`PipePushAndFingerMove`)**:
   - `swarmW09C_pushSmoothChart4D`: pushes any `SmoothChart4D M K` forward by a global
     `SmoothDiffeo4D M`.
   - `swarmW09C_pushPipeReplacement_diffeo`: pushes a `PreparedFramedPipeReplacement D D' g`
     forward by any `Ψ : SmoothDiffeo4D M` supported away from `K`, `b`, and the two pipe-collar
     attachment zones (`{‖x - T.x₀‖ ≤ 9/16 * T.ρ₀}` and `{15/16 * T.ρ₀ ≤ ‖x - T.x₀‖}`),
     preserving `PreparedFramedPipeReplacement D D'' g` and `bij_fderiv` verbatim!
   - `swarmW09CModelFingerWhitneyDisc` & `swarmW09CModelFingerCliffordTorus`: explicit continuous
     local finger-cap Whitney disc and Clifford commutator torus `T_finger` around `fingerPosPt`
     avoiding both `modelSheetA'` and `modelSheetB`, plus manifold lift
     `swarmW09C_exists_modelFingerDiffeo_in_chart` in any `SmoothChart4D M K`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

/-! ## Section 1: Explicit Rational Model 2-Sphere `Φ_{E₀}` & Manifold Lift `S₀` -/

section ModelSphereS0

/-- Explicit polynomial 0-framed model 2-sphere `Φ_{E₀} : Euc 3 × Euc 2 → Euc4`:
`((9/4 + w₀/128) x₀, (9/4 + w₀/128) x₁, w₁/128, -17/16 + (7/8 + w₀/128) x₂)`. -/
def swarmW09CModelS0Ext (p : Euc 3 × Euc 2) : Euc4 :=
  WithLp.toLp 2 ![
    (9 / 4 + p.2 0 / 128) * p.1 0,
    (9 / 4 + p.2 0 / 128) * p.1 1,
    p.2 1 / 128,
    -(17 / 16 : ℝ) + (7 / 8 + p.2 0 / 128) * p.1 2
  ]

/-- Core 2-sphere map `x ↦ Φ_{E₀}(x, 0)`. -/
def swarmW09CModelS0Core (x : Euc 3) : Euc4 :=
  swarmW09CModelS0Ext (x, 0)

/-- South pole `(0, 0, -1) ∈ SphereS2`. -/
def swarmW09CModelS0SouthPole : SphereS2 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), 0, -1], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num⟩

lemma swarmW09CModelS0SouthPole_ne_north : swarmW09CModelS0SouthPole ≠ northPoleS2 := by
  intro h
  have h2 := congrArg (fun u : SphereS2 => u.1 2) h
  simp [swarmW09CModelS0SouthPole, northPoleS2] at h2

private lemma swarmW09C_sphereS2_sq_sum (x : SphereS2) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
  have h1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hsq : ‖x.1‖ ^ 2 = 1 := by rw [h1]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

private lemma swarmW09C_closedD2_abs_le (w : ClosedD2) (i : Fin 2) : |w.1 i| ≤ 1 :=
  (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 i).trans (mem_closedBall_zero_iff.mp w.2)

lemma contDiff_swarmW09CModelS0Ext : ContDiff ℝ ∞ swarmW09CModelS0Ext := by
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have hw : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have h0 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (9 / 4 + p.2 0 / 128) * p.1 0) :=
    (contDiff_const.add ((hw 0).div_const 128)).mul (hx 0)
  have h1 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => (9 / 4 + p.2 0 / 128) * p.1 1) :=
    (contDiff_const.add ((hw 0).div_const 128)).mul (hx 1)
  have h2 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 1 / 128) :=
    (hw 1).div_const 128
  have h3 : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => -(17 / 16 : ℝ) + (7 / 8 + p.2 0 / 128) * p.1 2) :=
    contDiff_const.add ((contDiff_const.add ((hw 0).div_const 128)).mul (hx 2))
  have heq : swarmW09CModelS0Ext = fun p : Euc 3 × Euc 2 =>
      (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i : Fin 4 =>
        ![(9 / 4 + p.2 0 / 128) * p.1 0,
          (9 / 4 + p.2 0 / 128) * p.1 1,
          p.2 1 / 128,
          -(17 / 16 : ℝ) + (7 / 8 + p.2 0 / 128) * p.1 2] i) := by
    funext p; ext i; fin_cases i <;> rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i => by fin_cases i <;> assumption)

/-- Every point of `Φ_{E₀}(S² × D²)` lies strictly inside `Metric.ball 0 3`. -/
lemma swarmW09CModelS0Ext_mem_ball3 (x : SphereS2) (w : ClosedD2) :
    swarmW09CModelS0Ext (x.1, w.1) ∈ Metric.ball (0 : Euc4) 3 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hx := swarmW09C_sphereS2_sq_sum x
  have hw0 := abs_le.mp (swarmW09C_closedD2_abs_le w 0)
  have hw1 := abs_le.mp (swarmW09C_closedD2_abs_le w 1)
  have ha_lo : (287 / 128 : ℝ) ≤ 9 / 4 + w.1 0 / 128 := by linarith
  have ha_hi : 9 / 4 + w.1 0 / 128 ≤ 289 / 128 := by linarith
  have hb_lo : (111 / 128 : ℝ) ≤ 7 / 8 + w.1 0 / 128 := by linarith
  have hb_hi : 7 / 8 + w.1 0 / 128 ≤ 113 / 128 := by linarith
  have hx2_sq : x.1 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
  have hx2_abs : -1 ≤ x.1 2 ∧ x.1 2 ≤ 1 := by nlinarith
  have hr_sq : x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (x.1 2)]
  have hz3_lo : -(249 / 128 : ℝ) ≤ -(17 / 16 : ℝ) + (7 / 8 + w.1 0 / 128) * x.1 2 := by nlinarith
  have hz3_hi : -(17 / 16 : ℝ) + (7 / 8 + w.1 0 / 128) * x.1 2 ≤ -(23 / 128 : ℝ) := by nlinarith
  have hnorm_sq : ‖swarmW09CModelS0Ext (x.1, w.1)‖ ^ 2 < 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [swarmW09CModelS0Ext, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    have h1 : ((9 / 4 + w.1 0 / 128) * x.1 0) ^ 2 + ((9 / 4 + w.1 0 / 128) * x.1 1) ^ 2 =
        (9 / 4 + w.1 0 / 128) ^ 2 * (x.1 0 ^ 2 + x.1 1 ^ 2) := by ring
    nlinarith [sq_nonneg (w.1 1 / 128), sq_nonneg (x.1 0 ^ 2 + x.1 1 ^ 2)]
  nlinarith [norm_nonneg (swarmW09CModelS0Ext (x.1, w.1))]

/-- Every point of `Φ_{E₀}(S² × D²)` has fourth coordinate strictly `< -(1 / 8)`. -/
lemma swarmW09CModelS0Ext_coord3_lt (x : SphereS2) (w : ClosedD2) :
    (swarmW09CModelS0Ext (x.1, w.1)) 3 < -(1 / 8 : ℝ) := by
  have hx := swarmW09C_sphereS2_sq_sum x
  have hw0 := abs_le.mp (swarmW09C_closedD2_abs_le w 0)
  have hx2_le : x.1 2 ≤ 1 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
  change -(17 / 16 : ℝ) + (7 / 8 + w.1 0 / 128) * x.1 2 < -(1 / 8 : ℝ)
  nlinarith

/-- Global injectivity of `Φ_{E₀}` on `SphereS2 × ClosedD2`. -/
lemma swarmW09CModelS0Ext_injOn :
    Function.Injective (fun p : SphereS2 × ClosedD2 => swarmW09CModelS0Ext (p.1.1, p.2.1)) := by
  rintro ⟨x, w⟩ ⟨x', w'⟩ hEq
  have hc0 : (9 / 4 + w.1 0 / 128) * x.1 0 = (9 / 4 + w'.1 0 / 128) * x'.1 0 :=
    congrArg (fun z : Euc4 => z 0) hEq
  have hc1 : (9 / 4 + w.1 0 / 128) * x.1 1 = (9 / 4 + w'.1 0 / 128) * x'.1 1 :=
    congrArg (fun z : Euc4 => z 1) hEq
  have hc2 : w.1 1 / 128 = w'.1 1 / 128 :=
    congrArg (fun z : Euc4 => z 2) hEq
  have hc3' : -(17 / 16 : ℝ) + (7 / 8 + w.1 0 / 128) * x.1 2 =
      -(17 / 16 : ℝ) + (7 / 8 + w'.1 0 / 128) * x'.1 2 :=
    congrArg (fun z : Euc4 => z 3) hEq
  have hc3 : (7 / 8 + w.1 0 / 128) * x.1 2 = (7 / 8 + w'.1 0 / 128) * x'.1 2 := by linarith
  have hw1_eq : w.1 1 = w'.1 1 := by linarith
  have hw0 := abs_le.mp (swarmW09C_closedD2_abs_le w 0)
  have hw0' := abs_le.mp (swarmW09C_closedD2_abs_le w' 0)
  have ha : 0 < 9 / 4 + w.1 0 / 128 := by linarith
  have ha' : 0 < 9 / 4 + w'.1 0 / 128 := by linarith
  have hb : 0 < 7 / 8 + w.1 0 / 128 := by linarith
  have hb' : 0 < 7 / 8 + w'.1 0 / 128 := by linarith
  have hx := swarmW09C_sphereS2_sq_sum x
  have hx' := swarmW09C_sphereS2_sq_sum x'
  have hw0_eq : w.1 0 = w'.1 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha_lt : (9 / 4 + w.1 0 / 128) ^ 2 < (9 / 4 + w'.1 0 / 128) ^ 2 := by nlinarith
      have hb_lt : (7 / 8 + w.1 0 / 128) ^ 2 < (7 / 8 + w'.1 0 / 128) ^ 2 := by nlinarith
      have h0sq : (9 / 4 + w.1 0 / 128) ^ 2 * x.1 0 ^ 2 = (9 / 4 + w'.1 0 / 128) ^ 2 * x'.1 0 ^ 2 := by
        nlinarith
      have h1sq : (9 / 4 + w.1 0 / 128) ^ 2 * x.1 1 ^ 2 = (9 / 4 + w'.1 0 / 128) ^ 2 * x'.1 1 ^ 2 := by
        nlinarith
      have h2sq : (7 / 8 + w.1 0 / 128) ^ 2 * x.1 2 ^ 2 = (7 / 8 + w'.1 0 / 128) ^ 2 * x'.1 2 ^ 2 := by
        nlinarith
      have hx'0_le : x'.1 0 ^ 2 ≤ x.1 0 ^ 2 := by nlinarith [sq_nonneg (x'.1 0)]
      have hx'1_le : x'.1 1 ^ 2 ≤ x.1 1 ^ 2 := by nlinarith [sq_nonneg (x'.1 1)]
      have hx'2_le : x'.1 2 ^ 2 ≤ x.1 2 ^ 2 := by nlinarith [sq_nonneg (x'.1 2)]
      have hstrict : x'.1 0 ^ 2 + x'.1 1 ^ 2 + x'.1 2 ^ 2 < x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 := by
        by_cases h0z : x'.1 0 = 0
        · by_cases h1z : x'.1 1 = 0
          · have h2pos : 0 < x'.1 2 ^ 2 := by rw [h0z, h1z] at hx'; nlinarith
            nlinarith
          · have h1pos : 0 < x'.1 1 ^ 2 := sq_pos_of_ne_zero h1z
            nlinarith
        · have h0pos : 0 < x'.1 0 ^ 2 := sq_pos_of_ne_zero h0z
          nlinarith
      linarith
    · have ha_lt : (9 / 4 + w'.1 0 / 128) ^ 2 < (9 / 4 + w.1 0 / 128) ^ 2 := by nlinarith
      have hb_lt : (7 / 8 + w'.1 0 / 128) ^ 2 < (7 / 8 + w.1 0 / 128) ^ 2 := by nlinarith
      have h0sq : (9 / 4 + w.1 0 / 128) ^ 2 * x.1 0 ^ 2 = (9 / 4 + w'.1 0 / 128) ^ 2 * x'.1 0 ^ 2 := by
        nlinarith
      have h1sq : (9 / 4 + w.1 0 / 128) ^ 2 * x.1 1 ^ 2 = (9 / 4 + w'.1 0 / 128) ^ 2 * x'.1 1 ^ 2 := by
        nlinarith
      have h2sq : (7 / 8 + w.1 0 / 128) ^ 2 * x.1 2 ^ 2 = (7 / 8 + w'.1 0 / 128) ^ 2 * x'.1 2 ^ 2 := by
        nlinarith
      have hx0_le : x.1 0 ^ 2 ≤ x'.1 0 ^ 2 := by nlinarith [sq_nonneg (x.1 0)]
      have hx1_le : x.1 1 ^ 2 ≤ x'.1 1 ^ 2 := by nlinarith [sq_nonneg (x.1 1)]
      have hx2_le : x.1 2 ^ 2 ≤ x'.1 2 ^ 2 := by nlinarith [sq_nonneg (x.1 2)]
      have hstrict : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 < x'.1 0 ^ 2 + x'.1 1 ^ 2 + x'.1 2 ^ 2 := by
        by_cases h0z : x.1 0 = 0
        · by_cases h1z : x.1 1 = 0
          · have h2pos : 0 < x.1 2 ^ 2 := by rw [h0z, h1z] at hx; nlinarith
            nlinarith
          · have h1pos : 0 < x.1 1 ^ 2 := sq_pos_of_ne_zero h1z
            nlinarith
        · have h0pos : 0 < x.1 0 ^ 2 := sq_pos_of_ne_zero h0z
          nlinarith
      linarith
  have hw_eq : w = w' := Subtype.ext (by ext i; fin_cases i <;> assumption)
  rw [hw0_eq] at hc0 hc1 hc3
  have hx0 : x.1 0 = x'.1 0 := mul_left_cancel₀ ha'.ne' hc0
  have hx1 : x.1 1 = x'.1 1 := mul_left_cancel₀ ha'.ne' hc1
  have hx2 : x.1 2 = x'.1 2 := mul_left_cancel₀ hb'.ne' hc3
  have hx_eq : x = x' := Subtype.ext (by ext i; fin_cases i <;> assumption)
  exact Prod.ext hx_eq hw_eq

lemma swarmW09CModelS0Ext_disjoint_planeA :
    Disjoint (Set.range fun p : SphereS2 × ClosedD2 => swarmW09CModelS0Ext (p.1.1, p.2.1))
      DiffTop.PlaneA := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨x, w⟩, rfl⟩ hA
  linarith [swarmW09CModelS0Ext_coord3_lt x w, hA.2]

lemma swarmW09CModelS0Ext_disjoint_whitneyQuarter :
    Disjoint (Set.range fun p : SphereS2 × ClosedD2 => swarmW09CModelS0Ext (p.1.1, p.2.1))
      DiffTop.ModelWhitneyQuarter := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨x, w⟩, rfl⟩ hW
  linarith [swarmW09CModelS0Ext_coord3_lt x w, hW.2.2.2]

lemma swarmW09CModelS0Ext_disjoint_meridianA :
    Disjoint (Set.range fun p : SphereS2 × ClosedD2 => swarmW09CModelS0Ext (p.1.1, p.2.1))
      (Set.range swarmModelMeridianA.framing) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨x, w⟩, rfl⟩ ⟨q, hEq⟩
  have h1 := swarmW09CModelS0Ext_coord3_lt x w
  have h2 := (swarmModelMeridianA_framing_pos q).2
  rw [hEq] at h2; linarith

/-- Every point of `Φ_{E₀}(S² × D²)` lies strictly outside `DiffTop.cliffordTubularNhd 1`
(hence also avoids `CliffordTorus 1` and `swarmModelPuncture.framing`). -/
lemma swarmW09CModelS0Ext_disjoint_cliffordTubNhd :
    Disjoint (Set.range fun p : SphereS2 × ClosedD2 => swarmW09CModelS0Ext (p.1.1, p.2.1))
      (DiffTop.cliffordTubularNhd 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨x, w⟩, rfl⟩ hT
  have hx := swarmW09C_sphereS2_sq_sum x
  have hw0 := abs_le.mp (swarmW09C_closedD2_abs_le w 0)
  have hw1 := abs_le.mp (swarmW09C_closedD2_abs_le w 1)
  set z := swarmW09CModelS0Ext (x.1, w.1)
  have hsq1 : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have := hT
    change (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 +
      (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 at this
    nlinarith [sq_nonneg (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1)]
  have hsq2 : (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    have := hT
    change (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 +
      (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 at this
    nlinarith [sq_nonneg (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1)]
  have hrA_lo : (1 / 2 : ℝ) < Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by nlinarith
  have hrA_hi : Real.sqrt (z 0 ^ 2 + z 1 ^ 2) < 3 / 2 := by nlinarith
  have hrB_lo : (1 / 2 : ℝ) < Real.sqrt (z 2 ^ 2 + z 3 ^ 2) := by nlinarith
  have hrB_hi : Real.sqrt (z 2 ^ 2 + z 3 ^ 2) < 3 / 2 := by nlinarith
  have hzA_lo : (1 / 4 : ℝ) < z 0 ^ 2 + z 1 ^ 2 := by
    have h := Real.sq_sqrt (add_nonneg (sq_nonneg (z 0)) (sq_nonneg (z 1)))
    nlinarith
  have hzA_hi : z 0 ^ 2 + z 1 ^ 2 < 9 / 4 := by
    have h := Real.sq_sqrt (add_nonneg (sq_nonneg (z 0)) (sq_nonneg (z 1)))
    nlinarith
  have hzB_lo : (1 / 4 : ℝ) < z 2 ^ 2 + z 3 ^ 2 := by
    have h := Real.sq_sqrt (add_nonneg (sq_nonneg (z 2)) (sq_nonneg (z 3)))
    nlinarith
  have hzB_hi : z 2 ^ 2 + z 3 ^ 2 < 9 / 4 := by
    have h := Real.sq_sqrt (add_nonneg (sq_nonneg (z 2)) (sq_nonneg (z 3)))
    nlinarith
  set a : ℝ := 9 / 4 + w.1 0 / 128
  set b : ℝ := 7 / 8 + w.1 0 / 128
  have ha_lo : (287 / 128 : ℝ) ≤ a := by dsimp only [a]; linarith
  have ha_hi : a ≤ 289 / 128 := by dsimp only [a]; linarith
  have hb_lo : (111 / 128 : ℝ) ≤ b := by dsimp only [b]; linarith
  have hb_hi : b ≤ 113 / 128 := by dsimp only [b]; linarith
  have hzA_eq : z 0 ^ 2 + z 1 ^ 2 = a ^ 2 * (x.1 0 ^ 2 + x.1 1 ^ 2) := by
    dsimp only [z, swarmW09CModelS0Ext, a]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hz2_eq : z 2 = w.1 1 / 128 := rfl
  have hz3_eq : z 3 = -(17 / 16 : ℝ) + b * x.1 2 := rfl
  set r2 : ℝ := x.1 0 ^ 2 + x.1 1 ^ 2
  have hr2_lt : r2 < 9 / 16 := by
    have ha2 : (82369 / 16384 : ℝ) ≤ a ^ 2 := by nlinarith
    rw [hzA_eq] at hzA_hi
    nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
  have hx2_sq_gt : (441 / 1024 : ℝ) < x.1 2 ^ 2 := by
    have : x.1 2 ^ 2 = 1 - r2 := by dsimp only [r2]; linarith
    linarith
  rcases le_or_gt 0 (x.1 2) with hx2_nn | hx2_neg
  · have hx2_gt : (21 / 32 : ℝ) < x.1 2 := by nlinarith
    have hx2_le : x.1 2 ≤ 1 := by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
    have hz3_lo : -(2021 / 4096 : ℝ) < z 3 := by rw [hz3_eq]; nlinarith
    have hz3_hi : z 3 < 0 := by rw [hz3_eq]; nlinarith
    have hz2_sq : z 2 ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by rw [hz2_eq]; nlinarith
    nlinarith
  · have hx2_lt : x.1 2 < -(21 / 32 : ℝ) := by nlinarith
    have hz3_hi : z 3 < -(3 / 2 : ℝ) := by rw [hz3_eq]; nlinarith
    nlinarith [sq_nonneg (z 2)]

lemma swarmW09CModelS0Ext_disjoint_puncture :
    Disjoint (Set.range fun p : SphereS2 × ClosedD2 => swarmW09CModelS0Ext (p.1.1, p.2.1))
      (Set.range swarmModelPuncture.framing) :=
  swarmW09CModelS0Ext_disjoint_cliffordTubNhd.mono_right swarmModelPuncture_framing_subset_tubNhd

/-- Explicit `fderiv` of `swarmW09CModelS0Ext` at `(x, w)`. -/
private lemma swarmW09CModelS0Ext_hasFDerivAt (x : Euc 3) (w : Euc 2) :
    HasFDerivAt swarmW09CModelS0Ext
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          match i with
          | 0 => (9 / 4 + w 0 / 128) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2))) +
              (x 0 / 128) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 2)))
          | 1 => (9 / 4 + w 0 / 128) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2))) +
              (x 1 / 128) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 2)))
          | 2 => (1 / 128 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 2)))
          | 3 => (7 / 8 + w 0 / 128) • ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2))) +
              (x 2 / 128) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 2)))))
      (x, w) := by
  have hx : ∀ j : Fin 3, HasFDerivAt (fun p : Euc 3 × Euc 2 => p.1 j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.fst ℝ (Euc 3) (Euc 2))) (x, w) :=
    fun j => ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp (x, w) (hasFDerivAt_fst)
  have hw : ∀ j : Fin 2, HasFDerivAt (fun p : Euc 3 × Euc 2 => p.2 j)
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 2))) (x, w) :=
    fun j => ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp (x, w) (hasFDerivAt_snd)
  have ha : HasFDerivAt (fun p : Euc 3 × Euc 2 => 9 / 4 + p.2 0 / 128)
      ((1 / 128 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 2)))) (x, w) := by
    have h1 := (hasFDerivAt_const (9 / 4 : ℝ) (x, w)).add ((hw 0).div_const 128)
    convert h1 using 1; ext v; simp [div_eq_inv_mul]
  have hb : HasFDerivAt (fun p : Euc 3 × Euc 2 => 7 / 8 + p.2 0 / 128)
      ((1 / 128 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ (Euc 3) (Euc 2)))) (x, w) := by
    have h1 := (hasFDerivAt_const (7 / 8 : ℝ) (x, w)).add ((hw 0).div_const 128)
    convert h1 using 1; ext v; simp [div_eq_inv_mul]
  have h0 : HasFDerivAt (fun p : Euc 3 × Euc 2 => (9 / 4 + p.2 0 / 128) * p.1 0) _ (x, w) := by
    convert ha.mul (hx 0) using 1; ext v; simp; ring
  have h1 : HasFDerivAt (fun p : Euc 3 × Euc 2 => (9 / 4 + p.2 0 / 128) * p.1 1) _ (x, w) := by
    convert ha.mul (hx 1) using 1; ext v; simp; ring
  have h2 : HasFDerivAt (fun p : Euc 3 × Euc 2 => p.2 1 / 128) _ (x, w) := by
    convert (hw 1).div_const 128 using 1; ext v; simp [div_eq_inv_mul]
  have h3 : HasFDerivAt (fun p : Euc 3 × Euc 2 => -(17 / 16 : ℝ) + (7 / 8 + p.2 0 / 128) * p.1 2) _ (x, w) := by
    convert (hasFDerivAt_const (-(17 / 16 : ℝ)) (x, w)).add (hb.mul (hx 2)) using 1; ext v; simp; ring
  have hpi := hasFDerivAt_pi.mpr (fun i : Fin 4 => by fin_cases i <;> assumption)
  have hcomp := ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp (x, w) hpi
  convert hcomp using 1
  funext p; ext i; fin_cases i <;> rfl

/-- Helper: tangent vector of `sphereLocalParam4D y` at `u₀ = sphereLocalCoord4D y` is orthogonal
to `y.1`, and `fderiv ℝ (sphereLocalParam4D y) u₀` is injective. -/
private lemma swarmW09C_sphereLocalParam4D_tangent_props (y : SphereS2) :
    let u₀ := sphereLocalCoord4D y
    (∀ v : Euc 2,
      y.1 0 * (fderiv ℝ (sphereLocalParam4D y) u₀ v) 0 +
      y.1 1 * (fderiv ℝ (sphereLocalParam4D y) u₀ v) 1 +
      y.1 2 * (fderiv ℝ (sphereLocalParam4D y) u₀ v) 2 = 0) ∧
    Function.Injective (fderiv ℝ (sphereLocalParam4D y) u₀) := by
  intro u₀
  have hcd : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinus.comp (by
        have heq : (fun u : Euc 2 => WithLp.toLp 2 ![u 0, -u 1]) = fun u =>
            (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => ![u 0, -u 1] i) := by
          funext u; ext i; fin_cases i <;> rfl
        rw [heq]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg))
  have hnorm_one : ∀ u : Euc 2, ‖sphereLocalParam4D y u‖ ^ 2 = 1 := fun u => by
    have hm : sphereLocalParam4D y u ∈ Metric.sphere (0 : Euc 3) 1 := by
      unfold sphereLocalParam4D; split_ifs
      · exact sphereS2HemispherePlus_mem u
      · exact sphereS2HemisphereMinus_mem _
    rw [mem_sphere_zero_iff_norm.mp hm]; norm_num
  have hval : sphereLocalParam4D y u₀ = y.1 := sphereLocalParam4D_apply_coord y
  have horth : ∀ v : Euc 2,
      y.1 0 * (fderiv ℝ (sphereLocalParam4D y) u₀ v) 0 +
      y.1 1 * (fderiv ℝ (sphereLocalParam4D y) u₀ v) 1 +
      y.1 2 * (fderiv ℝ (sphereLocalParam4D y) u₀ v) 2 = 0 := by
    intro v
    have hsq : (fun u : Euc 2 => (sphereLocalParam4D y u) 0 ^ 2 + (sphereLocalParam4D y u) 1 ^ 2 +
        (sphereLocalParam4D y u) 2 ^ 2) = fun _ => (1 : ℝ) := by
      funext u
      have := hnorm_one u
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hd_coord : ∀ j : Fin 3, HasFDerivAt (fun u : Euc 2 => (sphereLocalParam4D y u) j)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ (sphereLocalParam4D y) u₀)) u₀ := fun j =>
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt).comp u₀ (hcd.differentiable (by simp) u₀).hasFDerivAt
    have hd_sum := (((hd_coord 0).pow 2).add ((hd_coord 1).pow 2)).add ((hd_coord 2).pow 2)
    have h0 := hd_sum.unique (by rw [hsq]; exact hasFDerivAt_const (1 : ℝ) u₀)
    have hv := DFunLike.congr_fun h0 v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply, smul_eq_mul,
      EuclideanSpace.proj_apply, hval] at hv
    linarith
  have hinj : Function.Injective (fderiv ℝ (sphereLocalParam4D y) u₀) := by
    have hd_p := (hcd.differentiable (by simp) u₀).hasFDerivAt
    have hu₀_norm : ‖u₀‖ ≤ 1 := by
      have hy := swarmW09C_sphereS2_sq_sum y
      dsimp only [u₀, sphereLocalCoord4D]
      split_ifs with h2
      · rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hpos : 0 < 1 + y.1 2 := by linarith
        rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hpos)]
        nlinarith [sq_nonneg (y.1 2)]
      · rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
        have hpos : 0 < 1 - y.1 2 := by linarith
        rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hpos)]
        nlinarith [sq_nonneg (y.1 2)]
    -- Differentiate the stereographic inverse `q ↦ (q 0 / (1 ± q 2), ± q 1 / (1 ± q 2))` on a
    -- neighborhood of `y.1`, where `1 ± y.1 2 ≥ 1 > 0`!
    by_cases h2 : 0 ≤ y.1 2
    · let inv : Euc 3 → Euc 2 := fun q => WithLp.toLp 2 ![q 0 / (1 + q 2), q 1 / (1 + q 2)]
      have h1y : 1 + y.1 2 ≠ 0 := by linarith
      have hinv_diff : DifferentiableAt ℝ inv y.1 := by
        have hc0 : DifferentiableAt ℝ (fun q : Euc 3 => q 0 / (1 + q 2)) y.1 :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt).div
            (differentiableAt_const (1 : ℝ) |>.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt) h1y
        have hc1 : DifferentiableAt ℝ (fun q : Euc 3 => q 1 / (1 + q 2)) y.1 :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt).div
            (differentiableAt_const (1 : ℝ) |>.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt) h1y
        have heq : inv = fun q => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
            ![q 0 / (1 + q 2), q 1 / (1 + q 2)] i) := by
          funext q; ext i; fin_cases i <;> rfl
        rw [heq]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp y.1
          (differentiableAt_pi.mpr fun i => by fin_cases i <;> assumption)
      have hleft : ∀ u : Euc 2, inv (sphereLocalParam4D y u) = u := fun u => by
        have hsp : sphereLocalParam4D y u = sphereS2HemispherePlus u := by
          unfold sphereLocalParam4D; rw [if_pos h2]
        rw [hsp]
        ext i; fin_cases i
        · dsimp only [inv, sphereS2HemispherePlus, stereoDenom]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_two]
          have hden : (1 + u 0 ^ 2 + u 1 ^ 2 : ℝ) ≠ 0 := by positivity
          field_simp [hden]; ring
        · dsimp only [inv, sphereS2HemispherePlus, stereoDenom]
          simp only [Matrix.cons_val_one, Matrix.cons_val_two]
          have hden : (1 + u 0 ^ 2 + u 1 ^ 2 : ℝ) ≠ 0 := by positivity
          field_simp [hden]; ring
      have hcomp := (hinv_diff.hasFDerivAt.congr_of_eventuallyEq EventuallyEq.rfl).comp u₀
        (by rw [hval]; exact hd_p)
      have hid : inv ∘ sphereLocalParam4D y = id := funext hleft
      rw [hid] at hcomp
      have hEq_clm := hcomp.unique (hasFDerivAt_id u₀)
      intro v₁ v₂ hv
      have h1 := DFunLike.congr_fun hEq_clm v₁
      have h2' := DFunLike.congr_fun hEq_clm v₂
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2'
      rw [← h1, ← h2', hv]
    · let inv : Euc 3 → Euc 2 := fun q => WithLp.toLp 2 ![q 0 / (1 - q 2), -(q 1 / (1 - q 2))]
      have h1y : 1 - y.1 2 ≠ 0 := by linarith
      have hinv_diff : DifferentiableAt ℝ inv y.1 := by
        have hc0 : DifferentiableAt ℝ (fun q : Euc 3 => q 0 / (1 - q 2)) y.1 :=
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt).div
            (differentiableAt_const (1 : ℝ) |>.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt) h1y
        have hc1 : DifferentiableAt ℝ (fun q : Euc 3 => -(q 1 / (1 - q 2))) y.1 :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt).div
            (differentiableAt_const (1 : ℝ) |>.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt) h1y).neg
        have heq : inv = fun q => (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
            ![q 0 / (1 - q 2), -(q 1 / (1 - q 2))] i) := by
          funext q; ext i; fin_cases i <;> rfl
        rw [heq]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp y.1
          (differentiableAt_pi.mpr fun i => by fin_cases i <;> assumption)
      have hleft : ∀ u : Euc 2, inv (sphereLocalParam4D y u) = u := fun u => by
        have hsp : sphereLocalParam4D y u = sphereS2HemisphereMinusOriented u := by
          unfold sphereLocalParam4D; rw [if_neg h2]
        rw [hsp]
        ext i; fin_cases i
        · dsimp only [inv, sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, neg_sq]
          have hden : (1 + u 0 ^ 2 + u 1 ^ 2 : ℝ) ≠ 0 := by positivity
          field_simp [hden]; ring
        · dsimp only [inv, sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, neg_sq]
          have hden : (1 + u 0 ^ 2 + u 1 ^ 2 : ℝ) ≠ 0 := by positivity
          field_simp [hden]; ring
      have hcomp := (hinv_diff.hasFDerivAt.congr_of_eventuallyEq EventuallyEq.rfl).comp u₀
        (by rw [hval]; exact hd_p)
      have hid : inv ∘ sphereLocalParam4D y = id := funext hleft
      rw [hid] at hcomp
      have hEq_clm := hcomp.unique (hasFDerivAt_id u₀)
      intro v₁ v₂ hv
      have h1 := DFunLike.congr_fun hEq_clm v₁
      have h2' := DFunLike.congr_fun hEq_clm v₂
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2'
      rw [← h1, ← h2', hv]
  exact ⟨horth, hinj⟩

/-- Bijective 4D differential of `Φ_{E₀}` everywhere on `SphereS2 × ClosedD2`. -/
lemma swarmW09CModelS0Ext_bij_fderiv (y : SphereS2) (w : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (fun z : Euc4 =>
        swarmW09CModelS0Ext (sphereLocalParam4D y (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y, w.1)
  have hval : sphereLocalParam4D y (sphereLocalCoord4D y) = y.1 := sphereLocalParam4D_apply_coord y
  have hcd_p : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · exact contDiff_sphereS2HemisphereMinus.comp (by
        have heq : (fun u : Euc 2 => WithLp.toLp 2 ![u 0, -u 1]) = fun u =>
            (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => ![u 0, -u 1] i) := by
          funext u; ext i; fin_cases i <;> rfl
        rw [heq]
        exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
          fin_cases i
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg))
  let g : Euc4 → Euc 3 × Euc 2 := fun z =>
    (sphereLocalParam4D y (euc4FstCLM z), euc4SndCLM z)
  have hg_fderiv : HasFDerivAt g
      (((fderiv ℝ (sphereLocalParam4D y) (sphereLocalCoord4D y)).comp euc4FstCLM).prod euc4SndCLM) z₀ := by
    have h1 : HasFDerivAt (fun z : Euc4 => sphereLocalParam4D y (euc4FstCLM z))
        ((fderiv ℝ (sphereLocalParam4D y) (sphereLocalCoord4D y)).comp euc4FstCLM) z₀ := by
      have hfst : euc4FstCLM z₀ = sphereLocalCoord4D y := by
        change (euc4ToEuc2Prod z₀).1 = _; simp [z₀]
      exact (by rw [hfst]; exact (hcd_p.differentiable (by simp) _).hasFDerivAt).comp z₀ euc4FstCLM.hasFDerivAt
    exact h1.prodMk euc4SndCLM.hasFDerivAt
  have hgz₀ : g z₀ = (y.1, w.1) := by
    change (sphereLocalParam4D y (euc4ToEuc2Prod z₀).1, (euc4ToEuc2Prod z₀).2) = (y.1, w.1)
    simp [z₀, hval]
  have hcomp := (by rw [hgz₀]; exact swarmW09CModelS0Ext_hasFDerivAt y.1 w.1).comp z₀ hg_fderiv
  have hfun_eq : (fun z : Euc4 =>
      swarmW09CModelS0Ext (sphereLocalParam4D y (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)) =
      swarmW09CModelS0Ext ∘ g := rfl
  rw [hfun_eq, hcomp.fderiv]
  obtain ⟨horth, hinj_p⟩ := swarmW09C_sphereLocalParam4D_tangent_props y
  have hinj : Function.Injective (fderiv ℝ (swarmW09CModelS0Ext ∘ g) z₀) := by
    rw [hcomp.fderiv, injective_iff_map_eq_zero]
    intro dz hdz
    let du : Euc 2 := euc4FstCLM dz
    let dw : Euc 2 := euc4SndCLM dz
    let dx : Euc 3 := fderiv ℝ (sphereLocalParam4D y) (sphereLocalCoord4D y) du
    have h0 : (9 / 4 + w.1 0 / 128) * dx 0 + (y.1 0 / 128) * dw 0 = 0 := by
      have := congrArg (fun q : Euc4 => q 0) hdz; simpa [dx, du, dw] using this
    have h1 : (9 / 4 + w.1 0 / 128) * dx 1 + (y.1 1 / 128) * dw 0 = 0 := by
      have := congrArg (fun q : Euc4 => q 1) hdz; simpa [dx, du, dw] using this
    have h2 : (1 / 128 : ℝ) * dw 1 = 0 := by
      have := congrArg (fun q : Euc4 => q 2) hdz; simpa [dw] using this
    have h3 : (7 / 8 + w.1 0 / 128) * dx 2 + (y.1 2 / 128) * dw 0 = 0 := by
      have := congrArg (fun q : Euc4 => q 3) hdz; simpa [dx, du, dw] using this
    have hdw1 : dw 1 = 0 := by linarith
    have hw0 := abs_le.mp (swarmW09C_closedD2_abs_le w 0)
    set a : ℝ := 9 / 4 + w.1 0 / 128
    set b : ℝ := 7 / 8 + w.1 0 / 128
    have ha : 0 < a := by dsimp only [a]; linarith
    have hb : 0 < b := by dsimp only [b]; linarith
    have hdx0 : dx 0 = -(y.1 0 / 128) * dw 0 / a := by
      have : a * dx 0 = -(y.1 0 / 128) * dw 0 := by linarith
      exact eq_div_of_mul_eq ha.ne' (by linarith)
    have hdx1 : dx 1 = -(y.1 1 / 128) * dw 0 / a := by
      have : a * dx 1 = -(y.1 1 / 128) * dw 0 := by linarith
      exact eq_div_of_mul_eq ha.ne' (by linarith)
    have hdx2 : dx 2 = -(y.1 2 / 128) * dw 0 / b := by
      have : b * dx 2 = -(y.1 2 / 128) * dw 0 := by linarith
      exact eq_div_of_mul_eq hb.ne' (by linarith)
    have hdot := horth du
    change y.1 0 * dx 0 + y.1 1 * dx 1 + y.1 2 * dx 2 = 0 at hdot
    rw [hdx0, hdx1, hdx2] at hdot
    have hy := swarmW09C_sphereS2_sq_sum y
    have hcoeff_pos : 0 < (y.1 0 ^ 2 + y.1 1 ^ 2) / a + y.1 2 ^ 2 / b := by
      have h1p : 0 ≤ (y.1 0 ^ 2 + y.1 1 ^ 2) / a := div_nonneg (by positivity) ha.le
      have h2p : 0 ≤ y.1 2 ^ 2 / b := div_nonneg (sq_nonneg _) hb.le
      by_cases hz2 : y.1 2 = 0
      · have hxy : y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := by rw [hz2] at hy; linarith
        rw [hxy]; exact lt_of_lt_of_le (div_pos one_pos ha) (by linarith)
      · exact lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hz2) hb) (by linarith)
    have hprod_zero : -(dw 0 / 128) * ((y.1 0 ^ 2 + y.1 1 ^ 2) / a + y.1 2 ^ 2 / b) = 0 := by
      have : -(dw 0 / 128) * ((y.1 0 ^ 2 + y.1 1 ^ 2) / a + y.1 2 ^ 2 / b) =
          y.1 0 * (-(y.1 0 / 128) * dw 0 / a) + y.1 1 * (-(y.1 1 / 128) * dw 0 / a) +
            y.1 2 * (-(y.1 2 / 128) * dw 0 / b) := by ring
      linarith
    have hdw0 : dw 0 = 0 := by
      have hneg := (mul_eq_zero.mp hprod_zero).resolve_right hcoeff_pos.ne'
      linarith
    have hdx_zero : dx = 0 := by
      ext i; fin_cases i
      · rw [hdx0, hdw0]; simp
      · rw [hdx1, hdw0]; simp
      · rw [hdx2, hdw0]; simp
    have hdu_zero : du = 0 := hinj_p (by simpa [dx] using hdx_zero)
    ext i; fin_cases i
    · exact congrArg (fun q : Euc 2 => q 0) hdu_zero
    · exact congrArg (fun q : Euc 2 => q 1) hdu_zero
    · exact hdw0
    · exact hdw1
  rw [← hcomp.fderiv]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Exact intersection of `Φ_{E₀}(\cdot, 0)` with `PlaneB`: precisely `{northPoleS2, southPole}`. -/
lemma swarmW09CModelS0Core_inter_planeB_iff (x : SphereS2) :
    swarmW09CModelS0Core x.1 ∈ DiffTop.PlaneB ↔
      x = northPoleS2 ∨ x = swarmW09CModelS0SouthPole := by
  constructor
  · rintro ⟨h0, h1⟩
    change (9 / 4 + (0 : Euc 2) 0 / 128) * x.1 0 = 0 at h0
    change (9 / 4 + (0 : Euc 2) 0 / 128) * x.1 1 = 0 at h1
    simp only [PiLp.zero_apply, zero_div, add_zero] at h0 h1
    have hx0 : x.1 0 = 0 := by linarith
    have hx1 : x.1 1 = 0 := by linarith
    have hx2_sq : x.1 2 ^ 2 = 1 := by
      have := swarmW09C_sphereS2_sq_sum x; rw [hx0, hx1] at this; linarith
    rcases sq_eq_one_iff.mp hx2_sq with hpos | hneg
    · left; exact Subtype.ext (by ext i; fin_cases i <;> simp [northPoleS2, hx0, hx1, hpos])
    · right; exact Subtype.ext (by ext i; fin_cases i <;> simp [swarmW09CModelS0SouthPole, hx0, hx1, hneg])
  · rintro (rfl | rfl) <;>
      exact ⟨by simp [swarmW09CModelS0Core, swarmW09CModelS0Ext, northPoleS2, swarmW09CModelS0SouthPole],
        by simp [swarmW09CModelS0Core, swarmW09CModelS0Ext, northPoleS2, swarmW09CModelS0SouthPole]⟩

/-- Standard parametrization of `PlaneB`: `v ↦ (0, 0, v 0, v 1)`. -/
def swarmW09CPlaneBParam (v : Euc 2) : Euc4 :=
  WithLp.toLp 2 ![0, 0, v 0, v 1]

lemma swarmW09CModelS0Core_north_eq_planeB :
    swarmW09CModelS0Core northPoleS2.1 =
      swarmW09CPlaneBParam (WithLp.toLp 2 ![0, -(3 / 16 : ℝ)]) := by
  ext i; fin_cases i <;>
    simp [swarmW09CModelS0Core, swarmW09CModelS0Ext, northPoleS2, swarmW09CPlaneBParam] <;> norm_num

lemma swarmW09CModelS0Core_south_eq_planeB :
    swarmW09CModelS0Core swarmW09CModelS0SouthPole.1 =
      swarmW09CPlaneBParam (WithLp.toLp 2 ![0, -(31 / 16 : ℝ)]) := by
  ext i; fin_cases i <;>
    simp [swarmW09CModelS0Core, swarmW09CModelS0Ext, swarmW09CModelS0SouthPole, swarmW09CPlaneBParam] <;>
    norm_num

/-- Helper: `fderiv` of `sphereS2HemispherePlus` at `0` is `v ↦ (2 v₀, 2 v₁, 0)`, and of
`sphereS2HemisphereMinusOriented` at `0` is `v ↦ (2 v₀, -2 v₁, 0)`. -/
private lemma swarmW09C_hemispherePlus_hasFDerivAt_zero :
    HasFDerivAt sphereS2HemispherePlus
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 =>
          match i with
          | 0 => (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          | 1 => (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
          | 2 => 0)) 0 := by
  have hu0 : HasFDerivAt (fun u : Euc 2 => u 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hu1 : HasFDerivAt (fun u : Euc 2 => u 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hden : HasFDerivAt stereoDenom 0 0 := by
    have h := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).add (hu0.pow 2)).add (hu1.pow 2)
    convert h using 1; ext v; simp
  have hden0 : stereoDenom (0 : Euc 2) = 1 := by simp [stereoDenom]
  have hc0 : HasFDerivAt (fun u : Euc 2 => 2 * u 0 / stereoDenom u)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
    have h := (hu0.const_mul 2).div hden (by rw [hden0]; norm_num)
    convert h using 1; ext v; simp [hden0]
  have hc1 : HasFDerivAt (fun u : Euc 2 => 2 * u 1 / stereoDenom u)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    have h := (hu1.const_mul 2).div hden (by rw [hden0]; norm_num)
    convert h using 1; ext v; simp [hden0]
  have hc2 : HasFDerivAt (fun u : Euc 2 => (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u) 0 0 := by
    have hnum : HasFDerivAt (fun u : Euc 2 => 1 - u 0 ^ 2 - u 1 ^ 2) 0 0 := by
      have h := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).sub (hu0.pow 2)).sub (hu1.pow 2)
      convert h using 1; ext v; simp
    have h := hnum.div hden (by rw [hden0]; norm_num)
    convert h using 1; ext v; simp [hden0]
  have hpi := hasFDerivAt_pi.mpr (fun i : Fin 3 => by fin_cases i <;> assumption)
  have hcomp := ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp (0 : Euc 2) hpi
  convert hcomp using 1
  funext u; ext i; fin_cases i <;> rfl

private lemma swarmW09C_hemisphereMinusOriented_hasFDerivAt_zero :
    HasFDerivAt sphereS2HemisphereMinusOriented
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 =>
          match i with
          | 0 => (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          | 1 => (-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
          | 2 => 0)) 0 := by
  have hneg_eq : sphereS2HemisphereMinusOriented = fun u : Euc 2 =>
      WithLp.toLp 2 ![
        2 * u 0 / stereoDenom u,
        -(2 * u 1 / stereoDenom u),
        -((1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u)] := by
    funext u; ext i; fin_cases i
    · simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
    · simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; ring
    · simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]; ring
  let L : Euc 3 →L[ℝ] Euc 3 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        match i with
        | 0 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
        | 1 => -(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
        | 2 => -(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)))
  have hcomp_eq : sphereS2HemisphereMinusOriented = L ∘ sphereS2HemispherePlus := by
    rw [hneg_eq]; funext u; ext i; fin_cases i <;> simp [L, sphereS2HemispherePlus]
  rw [hcomp_eq]
  have h := L.hasFDerivAt.comp (0 : Euc 2) swarmW09C_hemispherePlus_hasFDerivAt_zero
  convert h using 1
  ext v i; fin_cases i <;> simp [L]

/-- Both `northPoleS2` and `swarmW09CModelS0SouthPole` meet `PlaneB` transversely with opposite
Euclidean intersection signs (`+1` at north pole, `-1` at south pole). -/
lemma swarmW09CModelS0Core_planeB_signs :
    transverseSign (show 2 + 2 = 4 by norm_num)
      (fun u : Euc 2 => swarmW09CModelS0Core (sphereLocalParam4D northPoleS2 u))
      swarmW09CPlaneBParam (sphereLocalCoord4D northPoleS2) (WithLp.toLp 2 ![0, -(3 / 16 : ℝ)]) = 1 ∧
    transverseSign (show 2 + 2 = 4 by norm_num)
      (fun u : Euc 2 => swarmW09CModelS0Core (sphereLocalParam4D swarmW09CModelS0SouthPole u))
      swarmW09CPlaneBParam (sphereLocalCoord4D swarmW09CModelS0SouthPole)
        (WithLp.toLp 2 ![0, -(31 / 16 : ℝ)]) = -1 := by
  have huN : sphereLocalCoord4D northPoleS2 = 0 := by
    ext i; fin_cases i <;> simp [sphereLocalCoord4D, northPoleS2]
  have huS : sphereLocalCoord4D swarmW09CModelS0SouthPole = 0 := by
    ext i; fin_cases i <;> simp [sphereLocalCoord4D, swarmW09CModelS0SouthPole]
  have hpN : sphereLocalParam4D northPoleS2 = sphereS2HemispherePlus := by
    funext u; unfold sphereLocalParam4D; simp [northPoleS2]
  have hpS : sphereLocalParam4D swarmW09CModelS0SouthPole = sphereS2HemisphereMinusOriented := by
    funext u; unfold sphereLocalParam4D; simp [swarmW09CModelS0SouthPole]
  let LN : Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => (9 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | 1 => (9 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
        | 2 => 0
        | 3 => 0)
  let LS : Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => (9 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | 1 => -(9 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
        | 2 => 0
        | 3 => 0)
  let LB : Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => 0
        | 1 => 0
        | 2 => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | 3 => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hB_fd : ∀ v, HasFDerivAt swarmW09CPlaneBParam LB v := fun v => by
    have heq : swarmW09CPlaneBParam = fun u => LB u := by
      funext u; ext i; fin_cases i <;> simp [swarmW09CPlaneBParam, LB]
    rw [heq]; exact LB.hasFDerivAt
  have hN_fd : HasFDerivAt (fun u : Euc 2 => swarmW09CModelS0Core (sphereS2HemispherePlus u)) LN 0 := by
    have h0 : sphereS2HemispherePlus (0 : Euc 2) = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom, northPoleS2]
    have h1 := (by rw [h0]; exact swarmW09CModelS0Ext_hasFDerivAt northPoleS2.1 0).comp (0 : Euc 2)
      (swarmW09C_hemispherePlus_hasFDerivAt_zero.prodMk (hasFDerivAt_const (0 : Euc 2) (0 : Euc 2)))
    convert h1 using 1
    ext v i; fin_cases i <;> simp [LN] <;> ring
  have hS_fd : HasFDerivAt (fun u : Euc 2 => swarmW09CModelS0Core (sphereS2HemisphereMinusOriented u)) LS 0 := by
    have h0 : sphereS2HemisphereMinusOriented (0 : Euc 2) = swarmW09CModelS0SouthPole.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
        stereoDenom, swarmW09CModelS0SouthPole]
    have h1 := (by rw [h0]; exact swarmW09CModelS0Ext_hasFDerivAt swarmW09CModelS0SouthPole.1 0).comp
      (0 : Euc 2)
      (swarmW09C_hemisphereMinusOriented_hasFDerivAt_zero.prodMk (hasFDerivAt_const (0 : Euc 2) (0 : Euc 2)))
    convert h1 using 1
    ext v i; fin_cases i <;> simp [LS] <;> ring
  have hdet_diag : ∀ (a b : ℝ),
      LinearMap.det ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 4 =>
          match i with
          | 0 => a • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
          | 1 => b • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
          | 2 => EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
          | 3 => EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))).toLinearMap = a * b := by
    intro a b
    let e := EuclideanSpace.basisFun (Fin 4) ℝ
    rw [← LinearMap.det_toMatrix e]
    have hm : LinearMap.toMatrix e e _ = Matrix.diagonal ![a, b, (1 : ℝ), 1] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [e, LinearMap.toMatrix_apply, Matrix.diagonal]
    rw [hm, Matrix.det_diagonal, Fin.prod_univ_four]; simp
  rw [huN, huS, hpN, hpS]
  constructor
  · unfold transverseSign
    have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (fun u : Euc 2 => swarmW09CModelS0Core (sphereS2HemispherePlus u))
        swarmW09CPlaneBParam 0 (WithLp.toLp 2 ![0, -(3 / 16 : ℝ)]) =
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 4 =>
            match i with
            | 0 => (9 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
            | 1 => (9 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
            | 2 => EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
            | 3 => EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) := by
      ext v i
      unfold transverseDiffMap
      rw [hN_fd.fderiv, (hB_fd _).fderiv]
      fin_cases i <;> simp [LN, LB, splitEucAdd_fst, splitEucAdd_snd]
    rw [htd, hdet_diag]
    norm_num
  · unfold transverseSign
    have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (fun u : Euc 2 => swarmW09CModelS0Core (sphereS2HemisphereMinusOriented u))
        swarmW09CPlaneBParam 0 (WithLp.toLp 2 ![0, -(31 / 16 : ℝ)]) =
        (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i : Fin 4 =>
            match i with
            | 0 => (9 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
            | 1 => -(9 / 2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
            | 2 => EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
            | 3 => EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) := by
      ext v i
      unfold transverseDiffMap
      rw [hS_fd.fderiv, (hB_fd _).fderiv]
      fin_cases i <;> simp [LS, LB, splitEucAdd_fst, splitEucAdd_snd]
    rw [htd, hdet_diag]
    norm_num

/-- Unique sphere parameter `u_hit ∈ SphereS2` where `Φ_{E₀}(\cdot, 0)` hits `swarmModelMeridianB.core`. -/
def swarmW09CModelS0HitS2 : SphereS2 :=
  ⟨WithLp.toLp 2 ![
    (4 / 9 : ℝ) * swarmMeridianNormalB 0,
    (4 / 9 : ℝ) * swarmMeridianNormalB 1,
    Real.sqrt 207 / 16], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have hnormB : ‖swarmMeridianNormalB‖ = 63 / 64 := by
      unfold swarmMeridianNormalB
      rw [norm_smul, norm_rotAngle2D, Real.norm_of_nonneg (by norm_num)]
      have : ‖torusBaseE0‖ = 1 := by simp [torusBaseE0, EuclideanSpace.norm_eq]
      rw [this, mul_one]; norm_num
    have hsqB : swarmMeridianNormalB 0 ^ 2 + swarmMeridianNormalB 1 ^ 2 = (63 / 64 : ℝ) ^ 2 := by
      have := congrArg (· ^ 2) hnormB
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    have h207 : Real.sqrt 207 ^ 2 = 207 := Real.sq_sqrt (by norm_num)
    have htot : ((4 / 9 : ℝ) * swarmMeridianNormalB 0) ^ 2 +
        ((4 / 9 : ℝ) * swarmMeridianNormalB 1) ^ 2 + (Real.sqrt 207 / 16) ^ 2 = 1 := by
      have hfac : ((4 / 9 : ℝ) * swarmMeridianNormalB 0) ^ 2 +
          ((4 / 9 : ℝ) * swarmMeridianNormalB 1) ^ 2 =
          (4 / 9 : ℝ) ^ 2 * (swarmMeridianNormalB 0 ^ 2 + swarmMeridianNormalB 1 ^ 2) := by ring
      rw [hfac, hsqB, div_pow, h207]; norm_num
    rw [htot, Real.sqrt_one]⟩

/-- Unique disc parameter `x_hit ∈ ClosedD2` where `swarmModelMeridianB.core` hits `Φ_{E₀}(\cdot, 0)`. -/
def swarmW09CModelS0HitD2 : ClosedD2 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), (64 / 63 : ℝ) * (17 / 16 - (7 / 8) * (Real.sqrt 207 / 16))], by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h14 : (14 : ℝ) < Real.sqrt 207 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h15 : Real.sqrt 207 < 15 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero,
      zero_add, Real.sqrt_sq_eq_abs]
    rw [abs_of_pos (by nlinarith)]
    nlinarith⟩

/-- `x_hit` lies dead-center in the untouched raw-meridian annulus `3 / 16 < ‖x_hit‖ < 3 / 8`. -/
lemma swarmW09CModelS0HitD2_norm_bounds :
    (3 / 16 : ℝ) < ‖(swarmW09CModelS0HitD2 : Euc 2)‖ ∧
    ‖(swarmW09CModelS0HitD2 : Euc 2)‖ < 3 / 8 := by
  have h14 : (14 : ℝ) < Real.sqrt 207 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h15 : Real.sqrt 207 < 15 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hnorm : ‖(swarmW09CModelS0HitD2 : Euc 2)‖ =
      (64 / 63 : ℝ) * (17 / 16 - (7 / 8) * (Real.sqrt 207 / 16)) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [swarmW09CModelS0HitD2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    exact abs_of_pos (by nlinarith)
  rw [hnorm]; constructor <;> nlinarith

/-- Exact unique intersection of `Φ_{E₀}(\cdot, 0)` with `swarmModelMeridianB.core`. -/
lemma swarmW09CModelS0Core_inter_meridianB_unique :
    swarmW09CModelS0Core swarmW09CModelS0HitS2.1 = swarmModelMeridianB.core swarmW09CModelS0HitD2 ∧
    ∀ (u : SphereS2) (x : ClosedD2),
      swarmW09CModelS0Core u.1 = swarmModelMeridianB.core x →
      u = swarmW09CModelS0HitS2 ∧ x = swarmW09CModelS0HitD2 := by
  have hnormB : ‖swarmMeridianNormalB‖ = 63 / 64 := by
    unfold swarmMeridianNormalB
    rw [norm_smul, norm_rotAngle2D, Real.norm_of_nonneg (by norm_num)]
    have : ‖torusBaseE0‖ = 1 := by simp [torusBaseE0, EuclideanSpace.norm_eq]
    rw [this, mul_one]; norm_num
  have hsqB : swarmMeridianNormalB 0 ^ 2 + swarmMeridianNormalB 1 ^ 2 = (63 / 64 : ℝ) ^ 2 := by
    have := congrArg (· ^ 2) hnormB
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
    simpa [Real.norm_eq_abs, sq_abs] using this
  have hhit_eq : swarmW09CModelS0Core swarmW09CModelS0HitS2.1 =
      swarmModelMeridianB.core swarmW09CModelS0HitD2 := by
    rw [swarmModelMeridianB_core_apply]
    have hlt_half : ‖-(swarmW09CModelS0HitD2 : Euc 2)‖ ≤ 1 / 2 := by
      rw [norm_neg]; linarith [swarmW09CModelS0HitD2_norm_bounds.2]
    rw [swarmDiskShift2D_eq_self hlt_half]
    ext i; fin_cases i
    · simp [swarmW09CModelS0Core, swarmW09CModelS0Ext, swarmW09CModelS0HitS2, euc2ProdToEuc4]; ring
    · simp [swarmW09CModelS0Core, swarmW09CModelS0Ext, swarmW09CModelS0HitS2, euc2ProdToEuc4]; ring
    · simp [swarmW09CModelS0Core, swarmW09CModelS0Ext, swarmW09CModelS0HitD2, euc2ProdToEuc4]
    · simp [swarmW09CModelS0Core, swarmW09CModelS0Ext, swarmW09CModelS0HitS2, swarmW09CModelS0HitD2,
        swarmMeridianRadiusB, euc2ProdToEuc4]; ring
  refine ⟨hhit_eq, fun u x hEq => ?_⟩
  have hmem : swarmW09CModelS0Core u.1 ∈ Set.range swarmModelMeridianB.core := ⟨x, hEq.symm⟩
  rw [swarmModelMeridianB_core_range] at hmem
  have h0 : (9 / 4 : ℝ) * u.1 0 = swarmMeridianNormalB 0 := by
    have := congrArg (fun v : Euc 2 => v 0) hmem.1
    simpa [swarmW09CModelS0Core, swarmW09CModelS0Ext, euc4ToEuc2Prod] using this
  have h1 : (9 / 4 : ℝ) * u.1 1 = swarmMeridianNormalB 1 := by
    have := congrArg (fun v : Euc 2 => v 1) hmem.1
    simpa [swarmW09CModelS0Core, swarmW09CModelS0Ext, euc4ToEuc2Prod] using this
  have hu0 : u.1 0 = (4 / 9 : ℝ) * swarmMeridianNormalB 0 := by linarith
  have hu1 : u.1 1 = (4 / 9 : ℝ) * swarmMeridianNormalB 1 := by linarith
  have hu2_sq : u.1 2 ^ 2 = 207 / 256 := by
    have hu := swarmW09C_sphereS2_sq_sum u
    rw [hu0, hu1] at hu
    have hfac : ((4 / 9 : ℝ) * swarmMeridianNormalB 0) ^ 2 +
        ((4 / 9 : ℝ) * swarmMeridianNormalB 1) ^ 2 =
        (4 / 9 : ℝ) ^ 2 * (swarmMeridianNormalB 0 ^ 2 + swarmMeridianNormalB 1 ^ 2) := by ring
    rw [hfac, hsqB] at hu; linarith
  have hu2_nn : 0 ≤ u.1 2 := by
    by_contra hneg; push Not at hneg
    have h14 : (14 : ℝ) < Real.sqrt 207 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hnorm2 := hmem.2
    have hval2 : ‖(euc4ToEuc2Prod (swarmW09CModelS0Core u.1)).2‖ = |-(17 / 16 : ℝ) + (7 / 8) * u.1 2| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [swarmW09CModelS0Core, swarmW09CModelS0Ext, euc4ToEuc2Prod]
    rw [hval2, abs_of_neg (by linarith)] at hnorm2
    unfold swarmMeridianRadiusB at hnorm2
    linarith
  have hu2 : u.1 2 = Real.sqrt 207 / 16 := by
    have h207 : (Real.sqrt 207 / 16) ^ 2 = 207 / 256 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hpos : 0 ≤ Real.sqrt 207 / 16 := by positivity
    nlinarith
  have hu_eq : u = swarmW09CModelS0HitS2 := Subtype.ext (by
    ext i; fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2)
  refine ⟨hu_eq, ?_⟩
  rw [hu_eq, hhit_eq] at hEq
  have hinj : Function.Injective swarmModelMeridianB.core := fun a b hab => by
    rw [swarmModelMeridianB_core_apply, swarmModelMeridianB_core_apply] at hab
    have hs := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hab
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hs
    have hr : swarmMeridianRadiusB ≠ 0 := by norm_num [swarmMeridianRadiusB]
    have hsh := smul_right_injective (Euc 2) hr hs
    have hneg := swarmDiskShift2D_bijective.1 hsh
    exact Subtype.ext (neg_injective hneg)
  exact hinj hEq.symm

/-- Transversality of `Φ_{E₀}(\cdot, 0)` and `swarmModelMeridianB.core` at the unique hit
`(swarmW09CModelS0HitS2, swarmW09CModelS0HitD2)`. -/
lemma swarmW09CModelS0Core_meridianB_transverse :
    IsTransverseAt (show 2 + 2 = 4 by norm_num)
      (fun u : Euc 2 => swarmW09CModelS0Core (sphereLocalParam4D swarmW09CModelS0HitS2 u))
      (discCoreMap4D swarmModelMeridianB)
      (sphereLocalCoord4D swarmW09CModelS0HitS2) swarmW09CModelS0HitD2.1 := by
  intro _
  let y := swarmW09CModelS0HitS2
  let u₀ := sphereLocalCoord4D y
  let x₀ := swarmW09CModelS0HitD2.1
  -- On `‖x‖ < 1/2`, `discCoreMap4D swarmModelMeridianB x = (swarmMeridianNormalB, -(63/64) • x)`.
  let L_B : Euc 2 →L[ℝ] Euc4 :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        match i with
        | 0 => 0
        | 1 => 0
        | 2 => -(63 / 64 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
        | 3 => -(63 / 64 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
  have hB_ev : discCoreMap4D swarmModelMeridianB =ᶠ[𝓝 x₀]
      fun x : Euc 2 => euc2ProdToEuc4 (swarmMeridianNormalB, swarmMeridianRadiusB • (-x)) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖x₀‖ < 1 / 2 by linarith [swarmW09CModelS0HitD2_norm_bounds.2])] with x hx
    change swarmMeridianBExt (euc2ProdToEuc4 (x, 0)) = _
    unfold swarmMeridianBExt swarmMeridianRadiusB swarmMeridianNormalB
    simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, PiLp.zero_apply, zero_div, Real.cos_zero,
      Real.sin_zero, add_zero, sub_zero, swarmShiftAngle_zero]
    rw [swarmDiskShift2D_eq_self (by rw [norm_neg]; exact hx.le)]
  have hB_fd : HasFDerivAt (discCoreMap4D swarmModelMeridianB) L_B x₀ := by
    have haff : HasFDerivAt
        (fun x : Euc 2 => euc2ProdToEuc4 (swarmMeridianNormalB, swarmMeridianRadiusB • (-x))) L_B x₀ := by
      have heq : (fun x : Euc 2 => euc2ProdToEuc4 (swarmMeridianNormalB, swarmMeridianRadiusB • (-x))) =
          fun x => euc2ProdToEuc4 (swarmMeridianNormalB, 0) + L_B x := by
        funext x; ext i; fin_cases i <;> simp [euc2ProdToEuc4, L_B, swarmMeridianRadiusB]
      rw [heq]
      simpa using (hasFDerivAt_const _ x₀).add L_B.hasFDerivAt
    exact haff.congr_of_eventuallyEq hB_ev
  have hcd_p : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
    unfold sphereLocalParam4D; rw [if_pos (show 0 ≤ y.1 2 by dsimp only [y, swarmW09CModelS0HitS2]; positivity)]
    exact contDiff_sphereS2HemispherePlus
  have hS_fd : HasFDerivAt (fun u : Euc 2 => swarmW09CModelS0Core (sphereLocalParam4D y u))
      ((fderiv ℝ swarmW09CModelS0Ext (y.1, 0)).comp
        ((fderiv ℝ (sphereLocalParam4D y) u₀).prod 0)) u₀ := by
    have h1 := (by rw [sphereLocalParam4D_apply_coord y]; exact (swarmW09CModelS0Ext_hasFDerivAt y.1 0)).comp u₀
      ((hcd_p.differentiable (by simp) u₀).hasFDerivAt.prodMk (hasFDerivAt_const (0 : Euc 2) u₀))
    simpa [(swarmW09CModelS0Ext_hasFDerivAt y.1 0).fderiv] using h1
  obtain ⟨horth, hinj_p⟩ := swarmW09C_sphereLocalParam4D_tangent_props y
  have hinj : Function.Injective (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (fun u : Euc 2 => swarmW09CModelS0Core (sphereLocalParam4D y u))
      (discCoreMap4D swarmModelMeridianB) u₀ x₀) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let vA : Euc 2 := splitEucAdd_fst (show 2 + 2 = 4 by norm_num) v
    let vB : Euc 2 := splitEucAdd_snd (show 2 + 2 = 4 by norm_num) v
    let dx : Euc 3 := fderiv ℝ (sphereLocalParam4D y) u₀ vA
    have hfd_S : fderiv ℝ (fun u : Euc 2 => swarmW09CModelS0Core (sphereLocalParam4D y u)) u₀ vA =
        WithLp.toLp 2 ![(9 / 4 : ℝ) * dx 0, (9 / 4 : ℝ) * dx 1, 0, (7 / 8 : ℝ) * dx 2] := by
      rw [hS_fd.fderiv, (swarmW09CModelS0Ext_hasFDerivAt y.1 0).fderiv]
      ext i; fin_cases i <;> simp [dx]
    have hv_eq : fderiv ℝ (fun u : Euc 2 => swarmW09CModelS0Core (sphereLocalParam4D y u)) u₀ vA +
        L_B vB = 0 := by
      simpa [transverseDiffMap, hB_fd.fderiv, vA, vB] using hv
    rw [hfd_S] at hv_eq
    have h0 : (9 / 4 : ℝ) * dx 0 = 0 := by
      have := congrArg (fun z : Euc4 => z 0) hv_eq; simpa [L_B] using this
    have h1 : (9 / 4 : ℝ) * dx 1 = 0 := by
      have := congrArg (fun z : Euc4 => z 1) hv_eq; simpa [L_B] using this
    have h2 : -(63 / 64 : ℝ) * vB 0 = 0 := by
      have := congrArg (fun z : Euc4 => z 2) hv_eq; simpa [L_B] using this
    have h3 : (7 / 8 : ℝ) * dx 2 - (63 / 64 : ℝ) * vB 1 = 0 := by
      have := congrArg (fun z : Euc4 => z 3) hv_eq; simpa [L_B, sub_eq_add_neg] using this
    have hdx0 : dx 0 = 0 := by linarith
    have hdx1 : dx 1 = 0 := by linarith
    have hy2_pos : 0 < y.1 2 := by
      change 0 < Real.sqrt 207 / 16; positivity
    have hdx2 : dx 2 = 0 := by
      have hdot := horth vA
      change y.1 0 * dx 0 + y.1 1 * dx 1 + y.1 2 * dx 2 = 0 at hdot
      rw [hdx0, hdx1] at hdot
      have : y.1 2 * dx 2 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hy2_pos.ne'
    have hdx_zero : dx = 0 := by ext i; fin_cases i <;> assumption
    have hvA_zero : vA = 0 := hinj_p (by simpa [dx] using hdx_zero)
    have hvB0 : vB 0 = 0 := by linarith
    have hvB1 : vB 1 = 0 := by rw [hdx2] at h3; linarith
    ext i; fin_cases i
    · exact congrArg (fun q : Euc 2 => q 0) hvA_zero
    · exact congrArg (fun q : Euc 2 => q 1) hvA_zero
    · exact hvB0
    · exact hvB1
  exact LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj)

/-- Globally clamped `C^∞` Euclidean extension of `Φ_{E₀}` mapping all of `Euc 3 × Euc 2` into
`Metric.ball 0 4` while agreeing verbatim with `swarmW09CModelS0Ext` on `{‖x‖² ≤ 5/4} × {‖w‖² ≤ 5/4}`. -/
def swarmW09CModelS0ClampedExt (p : Euc 3 × Euc 2) : Euc4 :=
  let βX : ℝ := Real.smoothTransition (4 * (3 / 2 - (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)))
  let βW : ℝ := Real.smoothTransition (4 * (3 / 2 - (p.2 0 ^ 2 + p.2 1 ^ 2)))
  swarmW09CModelS0Ext (βX • p.1, βW • p.2)

lemma contDiff_swarmW09CModelS0ClampedExt : ContDiff ℝ ∞ swarmW09CModelS0ClampedExt := by
  have hβX : ContDiff ℝ ∞ (fun x : Euc 3 =>
      Real.smoothTransition (4 * (3 / 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)))) := by
    have hsq : ContDiff ℝ ∞ (fun x : Euc 3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.pow 2)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.pow 2)
    exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub hsq))
  have hβW : ContDiff ℝ ∞ (fun w : Euc 2 =>
      Real.smoothTransition (4 * (3 / 2 - (w 0 ^ 2 + w 1 ^ 2)))) := by
    have hsq : ContDiff ℝ ∞ (fun w : Euc 2 => w 0 ^ 2 + w 1 ^ 2) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub hsq))
  exact contDiff_swarmW09CModelS0Ext.comp
    (((hβX.comp contDiff_fst).smul contDiff_fst).prodMk
      ((hβW.comp contDiff_snd).smul contDiff_snd))

lemma swarmW09CModelS0ClampedExt_eq_of_le {p : Euc 3 × Euc 2}
    (hx : p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 ≤ 5 / 4) (hw : p.2 0 ^ 2 + p.2 1 ^ 2 ≤ 5 / 4) :
    swarmW09CModelS0ClampedExt p = swarmW09CModelS0Ext p := by
  unfold swarmW09CModelS0ClampedExt
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_smul, one_smul]

lemma swarmW09CModelS0ClampedExt_mem_ball4 (p : Euc 3 × Euc 2) :
    swarmW09CModelS0ClampedExt p ∈ Metric.ball (0 : Euc4) 4 := by
  rcases p with ⟨x, w⟩
  let βX : ℝ := Real.smoothTransition (4 * (3 / 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)))
  let βW : ℝ := Real.smoothTransition (4 * (3 / 2 - (w 0 ^ 2 + w 1 ^ 2)))
  have hbx_nn : 0 ≤ βX := Real.smoothTransition.nonneg _
  have hbx_le : βX ≤ 1 := Real.smoothTransition.le_one _
  have hbw_nn : 0 ≤ βW := Real.smoothTransition.nonneg _
  have hbw_le : βW ≤ 1 := Real.smoothTransition.le_one _
  have hx_sq : (βX • x) 0 ^ 2 + (βX • x) 1 ^ 2 + (βX • x) 2 ^ 2 ≤ 3 / 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hfac : (βX * x 0) ^ 2 + (βX * x 1) ^ 2 + (βX * x 2) ^ 2 =
        βX ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by ring
    rw [hfac]
    by_cases hle : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 3 / 2
    · nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    · have h0 : βX = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h0]; norm_num
  have hw_sq : (βW • w) 0 ^ 2 + (βW • w) 1 ^ 2 ≤ 3 / 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hfac : (βW * w 0) ^ 2 + (βW * w 1) ^ 2 = βW ^ 2 * (w 0 ^ 2 + w 1 ^ 2) := by ring
    rw [hfac]
    by_cases hle : w 0 ^ 2 + w 1 ^ 2 ≤ 3 / 2
    · nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    · have h0 : βW = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [h0]; norm_num
  set xp := βX • x
  set wp := βW • w
  have hw0 : -(3 / 2 : ℝ) ≤ wp 0 ∧ wp 0 ≤ 3 / 2 := by nlinarith [sq_nonneg (wp 1)]
  have hw1 : -(3 / 2 : ℝ) ≤ wp 1 ∧ wp 1 ≤ 3 / 2 := by nlinarith [sq_nonneg (wp 0)]
  have hx2 : -(3 / 2 : ℝ) ≤ xp 2 ∧ xp 2 ≤ 3 / 2 := by nlinarith [sq_nonneg (xp 0), sq_nonneg (xp 1)]
  have hr_le : xp 0 ^ 2 + xp 1 ^ 2 ≤ 3 / 2 := by nlinarith [sq_nonneg (xp 2)]
  have ha_lo : (0 : ℝ) < 9 / 4 + wp 0 / 128 := by linarith
  have ha_hi : 9 / 4 + wp 0 / 128 ≤ 579 / 256 := by linarith
  have hb_lo : (0 : ℝ) < 7 / 8 + wp 0 / 128 := by linarith
  have hb_hi : 7 / 8 + wp 0 / 128 ≤ 227 / 256 := by linarith
  have hz3_lo : -(17 / 16 + (227 / 256) * (3 / 2) : ℝ) ≤ -(17 / 16 : ℝ) + (7 / 8 + wp 0 / 128) * xp 2 := by
    nlinarith
  have hz3_hi : -(17 / 16 : ℝ) + (7 / 8 + wp 0 / 128) * xp 2 ≤ (227 / 256) * (3 / 2) := by
    nlinarith
  rw [Metric.mem_ball, dist_zero_right]
  have hnorm_sq : ‖swarmW09CModelS0ClampedExt (x, w)‖ ^ 2 < 4 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    change |((9 / 4 + wp 0 / 128) * xp 0)| ^ 2 + |((9 / 4 + wp 0 / 128) * xp 1)| ^ 2 +
      |(wp 1 / 128)| ^ 2 + |(-(17 / 16 : ℝ) + (7 / 8 + wp 0 / 128) * xp 2)| ^ 2 < 4 ^ 2
    simp only [sq_abs]
    have h1 : ((9 / 4 + wp 0 / 128) * xp 0) ^ 2 + ((9 / 4 + wp 0 / 128) * xp 1) ^ 2 =
        (9 / 4 + wp 0 / 128) ^ 2 * (xp 0 ^ 2 + xp 1 ^ 2) := by ring
    nlinarith [sq_nonneg (xp 0), sq_nonneg (xp 1), sq_nonneg (wp 1 / 128)]
  nlinarith [norm_nonneg (swarmW09CModelS0ClampedExt (x, w))]

/-- **Manifold Lift of `Φ_{E₀}` (`swarmW09C_liftedS0`)**:
Lifts `Φ_{E₀}` across any `SmoothChart4D M K` (`4 * C.scale ≤ C.radius`) into a genuine
0-framed `CInfFramedSphere M K` with globally injective `framing`, full `bij_fderiv`, and
`Set.range framing ⊆ C.scaledEmbed '' Metric.ball 0 3`. -/
def swarmW09C_liftedS0
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (h4 : 4 * C.scale ≤ C.radius) :
    CInfFramedSphere M K :=
  let extM : Euc 3 × Euc 2 → M := fun p => C.scaledEmbed (swarmW09CModelS0ClampedExt p)
  have hmem_ball : ∀ p : Euc 3 × Euc 2, C.scaledAffine (swarmW09CModelS0ClampedExt p) ∈
      Metric.ball C.center C.radius := fun p => by
    have h4p := swarmW09CModelS0ClampedExt_mem_ball4 p
    rw [Metric.mem_ball, dist_zero_right] at h4p
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖C.center + C.scale • swarmW09CModelS0ClampedExt p - C.center‖ < C.radius
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg C.scale_pos.le]
    nlinarith [C.scale_pos]
  have hextM_md : ContMDiff (𝓘(ℝ, Euc 3 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ extM := by
    intro p
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm
        (C.scaledAffine (swarmW09CModelS0ClampedExt p)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
        (C.e.open_target.mem_nhds (C.closedBall_subset_target (Metric.ball_subset_closedBall (hmem_ball p))))
    have h2 : ContDiff ℝ ∞ (fun q : Euc 3 × Euc 2 => C.scaledAffine (swarmW09CModelS0ClampedExt q)) :=
      contDiff_const.add (contDiff_swarmW09CModelS0ClampedExt.const_smul C.scale)
    exact h1.comp p h2.contMDiff.contMDiffAt
  have hfram_eq : ∀ (x : SphereS2) (w : ClosedD2),
      extM (x.1, w.1) = C.scaledEmbed (swarmW09CModelS0Ext (x.1, w.1)) := fun x w => by
    dsimp only [extM]
    congr 1
    refine swarmW09CModelS0ClampedExt_eq_of_le ?_ ?_
    · rw [swarmW09C_sphereS2_sq_sum x]; norm_num
    · have hw : ‖w.1‖ ^ 2 ≤ 1 := by
        have := mem_closedBall_zero_iff.mp w.2; nlinarith [norm_nonneg w.1]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hw
      simp only [Real.norm_eq_abs, sq_abs] at hw; linarith
  have hfram_inj : Function.Injective (fun p : SphereS2 × ClosedD2 => extM (p.1.1, p.2.1)) := by
    intro p q hEq
    rw [hfram_eq p.1 p.2, hfram_eq q.1 q.2] at hEq
    have hp4 : swarmW09CModelS0Ext (p.1.1, p.2.1) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmW09CModelS0Ext_mem_ball3 p.1 p.2))
    have hq4 : swarmW09CModelS0Ext (q.1.1, q.2.1) ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmW09CModelS0Ext_mem_ball3 q.1 q.2))
    exact swarmW09CModelS0Ext_injOn (C.scaledEmbed_injOn h4 hp4 hq4 hEq)
  { framing := ⟨fun p => extM (p.1.1, p.2.1),
      hextM_md.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))⟩
    disjoint_K := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨x, w⟩, rfl⟩ hK
      have hmem : extM (x.1, w.1) ∈ C.imgBall :=
        ⟨C.scaledAffine (swarmW09CModelS0ClampedExt (x.1, w.1)),
          Metric.ball_subset_closedBall (hmem_ball (x.1, w.1)), rfl⟩
      exact Set.disjoint_left.mp C.disjoint_K hmem hK
    locally_injective := fun p => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => hfram_inj h⟩
    extMap := extM
    contMDiff_extMap := hextM_md
    extMap_eq := fun _ _ => rfl }

lemma swarmW09C_liftedS0_framing_apply
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (h4 : 4 * C.scale ≤ C.radius)
    (x : SphereS2) (w : ClosedD2) :
    (swarmW09C_liftedS0 C h4).framing (x, w) = C.scaledEmbed (swarmW09CModelS0Ext (x.1, w.1)) := by
  change C.scaledEmbed (swarmW09CModelS0ClampedExt (x.1, w.1)) = _
  congr 1
  refine swarmW09CModelS0ClampedExt_eq_of_le ?_ ?_
  · rw [swarmW09C_sphereS2_sq_sum x]; norm_num
  · have hw : ‖w.1‖ ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.mp w.2; nlinarith [norm_nonneg w.1]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hw
    simp only [Real.norm_eq_abs, sq_abs] at hw; linarith

lemma swarmW09C_liftedS0_core_apply
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (h4 : 4 * C.scale ≤ C.radius) (x : SphereS2) :
    (swarmW09C_liftedS0 C h4).core x = C.scaledEmbed (swarmW09CModelS0Core x.1) :=
  swarmW09C_liftedS0_framing_apply C h4 x ⟨0, mem_closedBall_self zero_le_one⟩

lemma swarmW09C_liftedS0_framing_injective
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (h4 : 4 * C.scale ≤ C.radius) :
    Function.Injective (swarmW09C_liftedS0 C h4).framing := by
  rintro ⟨x, w⟩ ⟨x', w'⟩ hEq
  rw [swarmW09C_liftedS0_framing_apply, swarmW09C_liftedS0_framing_apply] at hEq
  exact swarmW09CModelS0Ext_injOn (C.scaledEmbed_injOn h4
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmW09CModelS0Ext_mem_ball3 x w)))
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (swarmW09CModelS0Ext_mem_ball3 x' w')))
    hEq)

lemma swarmW09C_liftedS0_range_sub_ball3
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (h4 : 4 * C.scale ≤ C.radius) :
    Set.range (swarmW09C_liftedS0 C h4).framing ⊆ C.scaledEmbed '' Metric.ball (0 : Euc4) 3 := by
  rintro _ ⟨⟨x, w⟩, rfl⟩
  rw [swarmW09C_liftedS0_framing_apply]
  exact ⟨swarmW09CModelS0Ext (x.1, w.1), swarmW09CModelS0Ext_mem_ball3 x w, rfl⟩

/-- Full 4D immersion regularity (`bij_fderiv`) of `swarmW09C_liftedS0 C h4` everywhere on
`SphereS2 × ClosedD2`. -/
lemma swarmW09C_liftedS0_bij_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (h4 : 4 * C.scale ≤ C.radius)
    (y : SphereS2) (w : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW09C_liftedS0 C h4).framing (y, w)) ∘
        sphereLocalFramedMap4D (swarmW09C_liftedS0 C h4) y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))) := by
  let S := swarmW09C_liftedS0 C h4
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D y, w.1)
  let Φ_euc : Euc4 → Euc4 := fun z =>
    swarmW09CModelS0Ext (sphereLocalParam4D y (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let Φ_cl : Euc4 → Euc4 := fun z =>
    swarmW09CModelS0ClampedExt (sphereLocalParam4D y (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hΦ_ev : Φ_cl =ᶠ[𝓝 z₀] Φ_euc := by
    have hopen : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 5 / 4} :=
      isOpen_lt ((continuous_norm.comp (continuous_snd.comp euc4ToEuc2Prod_continuous)).pow 2) continuous_const
    have hmem : z₀ ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 5 / 4} := by
      change ‖(euc4ToEuc2Prod z₀).2‖ ^ 2 < 5 / 4
      simp only [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hw : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      nlinarith [norm_nonneg w.1]
    filter_upwards [hopen.mem_nhds hmem] with z hz
    dsimp only [Φ_cl, Φ_euc]
    refine swarmW09CModelS0ClampedExt_eq_of_le ?_ ?_
    · have hsp : sphereLocalParam4D y (euc4ToEuc2Prod z).1 ∈ Metric.sphere (0 : Euc 3) 1 := by
        unfold sphereLocalParam4D; split_ifs
        · exact sphereS2HemispherePlus_mem _
        · exact sphereS2HemisphereMinus_mem _
      have h1 : ‖sphereLocalParam4D y (euc4ToEuc2Prod z).1‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp hsp]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1; linarith
    · change ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 5 / 4 at hz
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hz
      simp only [Real.norm_eq_abs, sq_abs] at hz; linarith
  have hΦ_z₀ : Φ_euc z₀ = swarmW09CModelS0Ext (y.1, w.1) := by
    dsimp only [Φ_euc, z₀]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, sphereLocalParam4D_apply_coord y]
  have hΦ_cd : ContDiff ℝ ∞ Φ_euc := by
    have hcd_p : ContDiff ℝ ∞ (sphereLocalParam4D y) := by
      unfold sphereLocalParam4D; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · exact contDiff_sphereS2HemisphereMinus.comp (by
          have heq : (fun u : Euc 2 => WithLp.toLp 2 ![u 0, -u 1]) = fun u =>
              (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 => ![u 0, -u 1] i) := by
            funext u; ext i; fin_cases i <;> rfl
          rw [heq]
          exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
            fin_cases i
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg))
    exact contDiff_swarmW09CModelS0Ext.comp ((hcd_p.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  -- Express `chartAt ∘ sphereLocalFramedMap4D S y = (chartAt ∘ C.e.symm) ∘ C.scaledAffine ∘ Φ_cl`!
  let m₀ : M := S.framing (y, w)
  let e₀ := chartAt Euc4 m₀
  let ψ : Euc4 → Euc4 := fun q => e₀ (C.e.symm q)
  have hm₀_eq : m₀ = C.scaledEmbed (Φ_euc z₀) := by
    rw [hΦ_z₀]; exact swarmW09C_liftedS0_framing_apply C h4 y w
  have hq₀_ball : C.scaledAffine (Φ_euc z₀) ∈ Metric.ball C.center C.radius := by
    rw [hΦ_z₀]
    have h3 := swarmW09CModelS0Ext_mem_ball3 y w
    rw [Metric.mem_ball, dist_zero_right] at h3
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖C.center + C.scale • swarmW09CModelS0Ext (y.1, w.1) - C.center‖ < C.radius
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg C.scale_pos.le]
    nlinarith [C.scale_pos]
  have hq₀_tgt : C.scaledAffine (Φ_euc z₀) ∈ C.e.target :=
    C.closedBall_subset_target (Metric.ball_subset_closedBall hq₀_ball)
  have hm₀_src : m₀ ∈ e₀.source := mem_chart_source Euc4 m₀
  have hψ_cd : ContDiffAt ℝ ∞ ψ (C.scaledAffine (Φ_euc z₀)) := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ (C.scaledAffine (Φ_euc z₀)) := by
      have ha : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm (C.scaledAffine (Φ_euc z₀)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_target.mem_nhds hq₀_tgt)
      have hb : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ (C.e.symm (C.scaledAffine (Φ_euc z₀))) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas m₀)).contMDiffAt
          (e₀.open_source.mem_nhds (by rwa [← hm₀_eq]))
      exact hb.comp _ ha
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have hψ_bij : Function.Bijective (fderiv ℝ ψ (C.scaledAffine (Φ_euc z₀))) := by
    let ψ_inv : Euc4 → Euc4 := fun q => C.e (e₀.symm q)
    have hψinv_cd : ContDiffAt ℝ ∞ ψ_inv (e₀ m₀) := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ_inv (e₀ m₀) := by
        have ha : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm (e₀ m₀) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas m₀)).contMDiffAt
            (e₀.open_target.mem_nhds (e₀.map_source hm₀_src))
        have hb : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (e₀.symm (e₀ m₀)) :=
          (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
            (C.e.open_source.mem_nhds (by rw [e₀.left_inv hm₀_src, hm₀_eq]; exact C.e.map_target hq₀_tgt))
        exact hb.comp _ ha
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have hev_id : (ψ_inv ∘ ψ) =ᶠ[𝓝 (C.scaledAffine (Φ_euc z₀))] id := by
      have hopen : IsOpen (C.e.target ∩ C.e.symm ⁻¹' e₀.source) :=
        C.e.open_target.inter (C.e.continuousOn_symm.isOpen_inter_preimage C.e.open_target e₀.open_source)
      have hmem : C.scaledAffine (Φ_euc z₀) ∈ C.e.target ∩ C.e.symm ⁻¹' e₀.source :=
        ⟨hq₀_tgt, by change C.scaledEmbed (Φ_euc z₀) ∈ e₀.source; rwa [← hm₀_eq]⟩
      filter_upwards [hopen.mem_nhds hmem] with q hq
      change C.e (e₀.symm (e₀ (C.e.symm q))) = q
      rw [e₀.left_inv hq.2, C.e.right_inv hq.1]
    have hcomp_fd := ((by
        have hψv : ψ (C.scaledAffine (Φ_euc z₀)) = e₀ m₀ := by
          change e₀ (C.scaledEmbed (Φ_euc z₀)) = e₀ m₀; rw [← hm₀_eq]
        rw [hψv]; exact (hψinv_cd.differentiableAt (by simp)).hasFDerivAt)).comp _
      (hψ_cd.differentiableAt (by simp)).hasFDerivAt
    have hEq := (hcomp_fd.congr_of_eventuallyEq hev_id).unique (hasFDerivAt_id _)
    have hinj : Function.Injective (fderiv ℝ ψ (C.scaledAffine (Φ_euc z₀))) := fun u v huv => by
      have hu := DFunLike.congr_fun hEq u
      have hv := DFunLike.congr_fun hEq v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
      rw [← hu, ← hv, huv]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hmap_ev : (e₀ ∘ sphereLocalFramedMap4D S y) =ᶠ[𝓝 z₀] (fun z => ψ (C.scaledAffine (Φ_euc z))) := by
    filter_upwards [hΦ_ev] with z hz
    change e₀ (C.scaledEmbed (Φ_cl z)) = e₀ (C.scaledEmbed (Φ_euc z))
    rw [hz]
  have haff_fd : HasFDerivAt C.scaledAffine (C.scale • ContinuousLinearMap.id ℝ Euc4) (Φ_euc z₀) := by
    simpa [SmoothChart4D.scaledAffine] using
      (hasFDerivAt_const C.center (Φ_euc z₀)).add ((hasFDerivAt_id (Φ_euc z₀)).const_smul C.scale)
  have hcomp_all :=
    ((hψ_cd.differentiableAt (by simp)).hasFDerivAt.comp (Φ_euc z₀) haff_fd).comp z₀
      (hΦ_cd.differentiable (by simp) z₀).hasFDerivAt
  have hfd_eq : fderiv ℝ (e₀ ∘ sphereLocalFramedMap4D S y) z₀ =
      ((fderiv ℝ ψ (C.scaledAffine (Φ_euc z₀))).comp (C.scale • ContinuousLinearMap.id ℝ Euc4)).comp
        (fderiv ℝ Φ_euc z₀) :=
    (hcomp_all.congr_of_eventuallyEq hmap_ev).fderiv
  rw [hfd_eq]
  have hsc_bij : Function.Bijective (C.scale • ContinuousLinearMap.id ℝ Euc4) := by
    have hinj : Function.Injective (C.scale • ContinuousLinearMap.id ℝ Euc4) := fun u v h => by
      exact smul_right_injective Euc4 C.scale_pos.ne' h
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact (hψ_bij.comp hsc_bij).comp (swarmW09CModelS0Ext_bij_fderiv y w)

end ModelSphereS0

/-! ## Section 2: `SmoothDiffeo4D` Pipe-Chart Pushforward & Local Finger-Move Commutator Torus -/

section PipePushAndFingerMove

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Push any `SmoothChart4D M K` forward by a global `SmoothDiffeo4D M`, preserving `center`,
`radius`, and `scale` verbatim while postcomposing `e.symm` and `scaledEmbed` by `Ψ`. -/
def swarmW09C_pushSmoothChart4D {K : Set M} (Ψ : SmoothDiffeo4D M) (C : SmoothChart4D M K)
    (hK : Disjoint (Ψ '' C.imgBall) K) : SmoothChart4D M K :=
  let e' : OpenPartialHomeomorph M Euc4 := Ψ.toHomeomorph.symm.toOpenPartialHomeomorph.trans C.e
  have he'_fwd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e' e'.source := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e C.e.source :=
      contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas
    have h2 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.toHomeomorph.symm e'.source :=
      Ψ.contMDiff_bwd.contMDiffOn
    exact h1.comp h2 fun x hx => hx.2
  have he'_bwd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e'.symm e'.target := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ.toHomeomorph Set.univ :=
      Ψ.contMDiff_fwd.contMDiffOn
    have h2 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm e'.target :=
      (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).mono fun z hz => hz.1
    exact h1.comp h2 fun _ _ => Set.mem_univ _
  have he'_tgt : e'.target = C.e.target := by
    ext z; simp [e', OpenPartialHomeomorph.trans_target]
  { e := e'
    e_mem_atlas := e'.mem_maximalAtlas_of_contMDiffOn he'_fwd he'_bwd
    center := C.center
    radius := C.radius
    radius_pos := C.radius_pos
    scale := C.scale
    scale_pos := C.scale_pos
    closedBall_subset_target := by rw [he'_tgt]; exact C.closedBall_subset_target
    disjoint_K := by
      have himg : e'.symm '' Metric.closedBall C.center C.radius = Ψ '' C.imgBall := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; exact ⟨C.e.symm z, ⟨z, hz, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
      rw [himg]; exact hK }

lemma swarmW09C_pushSmoothChart4D_scaledEmbed {K : Set M} (Ψ : SmoothDiffeo4D M)
    (C : SmoothChart4D M K) (hK : Disjoint (Ψ '' C.imgBall) K) (z : Euc4) :
    (swarmW09C_pushSmoothChart4D Ψ C hK).scaledEmbed z = Ψ (C.scaledEmbed z) := rfl

lemma swarmW09C_pushSmoothChart4D_imgBall {K : Set M} (Ψ : SmoothDiffeo4D M)
    (C : SmoothChart4D M K) (hK : Disjoint (Ψ '' C.imgBall) K) :
    (swarmW09C_pushSmoothChart4D Ψ C hK).imgBall = Ψ '' C.imgBall := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨C.e.symm z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩

/-- **Pipe-Replacement Diffeomorphism Pushforward (`swarmW09C_pushPipeReplacement_diffeo`)**:
Given a `PreparedFramedPipeReplacement D D' g` with witness `T : SmoothPipeTubingData D g`, and
ANY global `Ψ : SmoothDiffeo4D M` fixing `K`, fixing `Set.range b.map`, fixing `D'.framing` on
`{‖p.1 - T.x₀‖ ≤ 9/16 * T.ρ₀ ∨ 15/16 * T.ρ₀ ≤ ‖p.1 - T.x₀‖}`, and fixing both attachment collars
`T.match_disc` / `T.match_dual`, produces `D'' : CInfFramedDisc b` satisfying:
- `D''.framing p = Ψ (D'.framing p)` everywhere,
- `D''.framing p = D'.framing p` outside `9/16 * T.ρ₀ < ‖p.1 - T.x₀‖ < 15/16 * T.ρ₀`,
- `PreparedFramedPipeReplacement D D'' g` VERBATIM (same `D`, same `g`, same `x₀, ρ₀, u₀, latR, η`!),
- `bij_fderiv` everywhere on `StandardHandle` (if `D'` had `bij_fderiv`). -/
theorem swarmW09C_pushPipeReplacement_diffeo
    {K : Set M} {b : FramedDiskBoundary M K}
    {D D' : CInfFramedDisc b} {g : CInfFramedSphere M K}
    (T : SmoothPipeTubingData D g)
    (hOut : ∀ p : StandardHandle, T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖ → D'.framing p = D.framing p)
    (hMid : ∀ p : StandardHandle, 1 / 2 * T.ρ₀ < ‖(p.1 : Euc 2) - T.x₀‖ →
      ‖(p.1 : Euc 2) - T.x₀‖ < T.ρ₀ →
      D'.framing p = T.pipeChart.scaledEmbed (modelFramedTube4D T.η
        (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀), (p.2 : Euc 2)))))
    (hIn : ∀ p : StandardHandle, ‖(p.1 : Euc 2) - T.x₀‖ ≤ 1 / 2 * T.ρ₀ →
      D'.framing p = g.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus
        ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀)))),
        WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1]))
    (hD'_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p)))
    (Ψ : SmoothDiffeo4D M)
    (hΨ_K : ∀ y ∈ K, Ψ y = y)
    (hΨ_bdy : ∀ p : attachingRegion, Ψ (b.map p) = b.map p)
    (hΨ_fix_ends : ∀ p : StandardHandle,
      (‖(p.1 : Euc 2) - T.x₀‖ ≤ 9 / 16 * T.ρ₀ ∨ 15 / 16 * T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖) →
      Ψ (D'.framing p) = D'.framing p)
    (hΨ_fix_disc_collar : ∀ (x w : Euc 2), 15 / 16 * T.ρ₀ < ‖x - T.x₀‖ → ‖x - T.x₀‖ ≤ T.ρ₀ →
      Ψ (D.extMap (euc2ProdToEuc4 (x, w))) = D.extMap (euc2ProdToEuc4 (x, w)))
    (hΨ_fix_dual_collar : ∀ (x w : Euc 2), 1 / 2 * T.ρ₀ ≤ ‖x - T.x₀‖ → ‖x - T.x₀‖ < 9 / 16 * T.ρ₀ →
      Ψ (g.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (x - T.x₀)))),
        WithLp.toLp 2 ![-w 0, w 1])) =
      g.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (x - T.x₀)))),
        WithLp.toLp 2 ![-w 0, w 1])) :
    ∃ (D'' : CInfFramedDisc b) (T' : SmoothPipeTubingData D g),
      (∀ p : StandardHandle, D''.framing p = Ψ (D'.framing p)) ∧
      (∀ p : StandardHandle,
        (‖(p.1 : Euc 2) - T.x₀‖ ≤ 9 / 16 * T.ρ₀ ∨ 15 / 16 * T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖) →
        D''.framing p = D'.framing p) ∧
      T'.x₀ = T.x₀ ∧ T'.ρ₀ = T.ρ₀ ∧ T'.u₀ = T.u₀ ∧ T'.latR = T.latR ∧ T'.η = T.η ∧
      T'.pipeChart.imgBall = Ψ '' T.pipeChart.imgBall ∧
      (∀ p : StandardHandle, T'.ρ₀ ≤ ‖(p.1 : Euc 2) - T'.x₀‖ → D''.framing p = D.framing p) ∧
      (∀ p : StandardHandle, 1 / 2 * T'.ρ₀ < ‖(p.1 : Euc 2) - T'.x₀‖ →
        ‖(p.1 : Euc 2) - T'.x₀‖ < T'.ρ₀ →
        D''.framing p = T'.pipeChart.scaledEmbed (modelFramedTube4D T'.η
          (euc2ProdToEuc4 (T'.ρ₀⁻¹ • ((p.1 : Euc 2) - T'.x₀), (p.2 : Euc 2))))) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2) - T'.x₀‖ ≤ 1 / 2 * T'.ρ₀ →
        D''.framing p = g.extMap (sphereReflectTo T'.u₀ (sphereS2HemisphereMinus
          ((2 * T'.latR)⁻¹ • (T'.ρ₀⁻¹ • ((p.1 : Euc 2) - T'.x₀)))),
          WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])) ∧
      PreparedFramedPipeReplacement D D'' g ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D''.extMap (handleToEuc4 p)) ∘ D''.extMap) (handleToEuc4 p))) := by
  have hΨ_symm_K : ∀ y ∈ K, Ψ.toHomeomorph.symm y ∈ K := fun y hy => by
    have h1 : Ψ (Ψ.toHomeomorph.symm y) = Ψ y := by rw [Ψ.toHomeomorph.apply_symm_apply, hΨ_K y hy]
    rwa [Ψ.injective h1]
  have hChart_K : Disjoint (Ψ '' T.pipeChart.imgBall) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hK
    have hx_eq : x = Ψ x := by
      have := hΨ_K (Ψ x) hK
      exact (Ψ.injective this).symm
    exact Set.disjoint_left.mp T.pipeChart.disjoint_K hx (hx_eq ▸ hK)
  let D'' : CInfFramedDisc b :=
    applySmoothDiffeoToCInfFramedDisc D' Ψ.toHomeomorph Ψ.contMDiff_fwd hΨ_bdy hΨ_symm_K
  let C' : SmoothChart4D M K := swarmW09C_pushSmoothChart4D Ψ T.pipeChart hChart_K
  let T' : SmoothPipeTubingData D g := {
    x₀ := T.x₀
    ρ₀ := T.ρ₀
    ρ₀_pos := T.ρ₀_pos
    ball_in_open := T.ball_in_open
    u₀ := T.u₀
    latR := T.latR
    latR_pos := T.latR_pos
    η := T.η
    η_pos := T.η_pos
    η_small := T.η_small
    pipeChart := C'
    pipe_scale := T.pipe_scale
    match_disc := fun x w hlo hhi => by
      rw [swarmW09C_pushSmoothChart4D_scaledEmbed, ← T.match_disc x w hlo hhi,
        hΨ_fix_disc_collar x w hlo hhi]
    match_dual := fun x w hlo hhi => by
      rw [swarmW09C_pushSmoothChart4D_scaledEmbed, ← T.match_dual x w hlo hhi,
        hΨ_fix_dual_collar x w hlo hhi]
    dual_loc_inj := T.dual_loc_inj }
  have hOut'' : ∀ p : StandardHandle, T'.ρ₀ ≤ ‖(p.1 : Euc 2) - T'.x₀‖ → D''.framing p = D.framing p := by
    intro p hp
    change Ψ (D'.framing p) = D.framing p
    rw [hΨ_fix_ends p (Or.inr (by linarith [T.ρ₀_pos])), hOut p hp]
  have hMid'' : ∀ p : StandardHandle, 1 / 2 * T'.ρ₀ < ‖(p.1 : Euc 2) - T'.x₀‖ →
      ‖(p.1 : Euc 2) - T'.x₀‖ < T'.ρ₀ →
      D''.framing p = T'.pipeChart.scaledEmbed (modelFramedTube4D T'.η
        (euc2ProdToEuc4 (T'.ρ₀⁻¹ • ((p.1 : Euc 2) - T'.x₀), (p.2 : Euc 2)))) := by
    intro p hlo hhi
    change Ψ (D'.framing p) = _
    rw [hMid p hlo hhi, swarmW09C_pushSmoothChart4D_scaledEmbed]
  have hIn'' : ∀ p : StandardHandle, ‖(p.1 : Euc 2) - T'.x₀‖ ≤ 1 / 2 * T'.ρ₀ →
      D''.framing p = g.extMap (sphereReflectTo T'.u₀ (sphereS2HemisphereMinus
        ((2 * T'.latR)⁻¹ • (T'.ρ₀⁻¹ • ((p.1 : Euc 2) - T'.x₀)))),
        WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1]) := by
    intro p hp
    change Ψ (D'.framing p) = _
    rw [hΨ_fix_ends p (Or.inl (by linarith [T.ρ₀_pos])), hIn p hp]
  refine ⟨D'', T', fun _ => rfl, fun p hp => hΨ_fix_ends p hp, rfl, rfl, rfl, rfl, rfl,
    swarmW09C_pushSmoothChart4D_imgBall Ψ T.pipeChart hChart_K, hOut'', hMid'', hIn'',
    ⟨T', hOut'', hMid'', hIn''⟩, fun p => ?_⟩
  exact Ψ.bijective_fderiv_comp (D'.contMDiff_extMap.contMDiffAt) (hD'_bij p)

/-- Explicit continuous model local finger-cap Whitney filling disc in `Metric.ball 0 3`
spanning the two opposite-sign finger-move intersections `fingerPosPt` and `fingerNegPt`
along `modelSheetA'` (upper half) and `modelSheetB` (lower half). -/
def swarmW09CModelFingerWhitneyDisc : C(ClosedD2, Euc4) :=
  ⟨fun u =>
    let s : ℝ := fingerRoot * u.1 0
    let y_max : ℝ := Real.sqrt (max 0 (1 - u.1 0 ^ 2))
    let t : ℝ := if y_max = 0 then 0 else (u.1 1 + y_max) / (2 * y_max)
    let fA : ℝ := 2 * Real.smoothTransition (1 - s ^ 2)
    -- Clamp `t` into `[0, 1]` using `max 0 (min 1 ...)`:
    -- On the disc `u₀² + u₁² ≤ 1`, `(u₁ + √(1 - u₀²)) / (2 √(1 - u₀²))` lies in `[0, 1]` and
    -- equals `1` on the upper semicircle `u₁ = +√(1 - u₀²)` (`fA`), `0` on the lower semicircle (`1`)!
    -- To avoid a `0/0` discontinuity at `u₀ = ±1`, simply write `1 + ((u₁ + √(1 - u₀²)) / 2) * ...`?
    -- EVEN SIMPLER: at `u₀ = ±1`, `s = ±fingerRoot`, so `fA = 2 * smoothTransition(1/2) = 1`!
    -- Therefore `(fA - 1) = 0` at `u₀ = ±1`! Use `(1 + (u₁ + 1) / 2 * (fA - 1))`? No, on the lower
    -- semicircle we need EXACTLY `1`, and on the upper semicircle we need EXACTLY `fA`!
    -- Notice: `u₁ = +√(1 - u₀²)` gives `t = 1`, `u₁ = -√(1 - u₀²)` gives `t = 0`, AND `|t * (fA - 1)| ≤ |fA - 1| → 0`
    -- continuously as `u₀ → ±1`!
    mkEuc4 0 s (1 + max 0 (min 1 t) * (fA - 1)) 0, by
    -- Continuity: at any `u` with `|u₀| < 1`, `y_max > 0` so `t` is continuous; at `|u₀| = 1`,
    -- `fA - 1 = 0` and `max 0 (min 1 t) ∈ [0, 1]` is bounded, so the product converges to `0`!
    have hcont_s : Continuous (fun u : ClosedD2 => fingerRoot * u.1 0) :=
      continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)
    have hcont_fA : Continuous (fun u : ClosedD2 => 2 * Real.smoothTransition (1 - (fingerRoot * u.1 0) ^ 2)) :=
      continuous_const.mul (Real.smoothTransition.continuous.comp (continuous_const.sub (hcont_s.pow 2)))
    have hcont_ym : Continuous (fun u : ClosedD2 => Real.sqrt (max 0 (1 - u.1 0 ^ 2))) :=
      Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).pow 2)))
    have hcont_prod : Continuous (fun u : ClosedD2 =>
        max 0 (min 1 (if Real.sqrt (max 0 (1 - u.1 0 ^ 2)) = 0 then 0
          else (u.1 1 + Real.sqrt (max 0 (1 - u.1 0 ^ 2))) / (2 * Real.sqrt (max 0 (1 - u.1 0 ^ 2))))) *
        (2 * Real.smoothTransition (1 - (fingerRoot * u.1 0) ^ 2) - 1)) := by
      rw [continuous_iff_continuousAt]
      intro u
      by_cases hy : Real.sqrt (max 0 (1 - u.1 0 ^ 2)) = 0
      · -- At `|u₀| = 1`, `1 - (fingerRoot * u₀)² = 1/2`, so `fA - 1 = 0`!
        have hu0_sq : u.1 0 ^ 2 = 1 := by
          have hle1 : u.1 0 ^ 2 ≤ 1 := by
            have := mem_closedBall_zero_iff.mp u.2
            rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
            simp only [Real.norm_eq_abs, sq_abs] at this
            nlinarith [sq_nonneg (u.1 1)]
          have hge1 : 1 ≤ u.1 0 ^ 2 := by
            have h0 : max (0 : ℝ) (1 - u.1 0 ^ 2) = 0 := by
              have hsq := congrArg (· ^ 2) hy
              rw [Real.sq_sqrt (le_max_left _ _)] at hsq; simpa using hsq
            have := le_max_right (0 : ℝ) (1 - u.1 0 ^ 2)
            linarith
          linarith
        have hval0 : 2 * Real.smoothTransition (1 - (fingerRoot * u.1 0) ^ 2) - 1 = 0 := by
          rw [mul_pow, fingerRoot_sq, hu0_sq, mul_one, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
            DiffTop.smoothTransition_half]; ring
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        have hf_ev : ∀ᶠ v in 𝓝 u,
            |2 * Real.smoothTransition (1 - (fingerRoot * v.1 0) ^ 2) - 1| < ε := by
          have ht := (hcont_fA.sub continuous_const).continuousAt (x := u)
          rw [ContinuousAt, hval0, Metric.tendsto_nhds] at ht
          filter_upwards [ht ε hε] with v hv
          simpa [Real.dist_eq] using hv
        filter_upwards [hf_ev] with v hv
        rw [hval0, mul_zero, Real.dist_eq, sub_zero, abs_mul]
        set c : ℝ := max 0 (min 1 (if Real.sqrt (max 0 (1 - v.1 0 ^ 2)) = 0 then 0
          else (v.1 1 + Real.sqrt (max 0 (1 - v.1 0 ^ 2))) / (2 * Real.sqrt (max 0 (1 - v.1 0 ^ 2)))))
        have hc0 : 0 ≤ c := le_max_left _ _
        have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
        rw [abs_of_nonneg hc0]
        calc c * |2 * Real.smoothTransition (1 - (fingerRoot * v.1 0) ^ 2) - 1|
            ≤ 1 * |2 * Real.smoothTransition (1 - (fingerRoot * v.1 0) ^ 2) - 1| :=
              mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
          _ < ε := by linarith
      · have hopen : IsOpen {v : ClosedD2 | Real.sqrt (max 0 (1 - v.1 0 ^ 2)) ≠ 0} :=
          isOpen_ne.preimage hcont_ym
        have hcont_t : ContinuousAt (fun v : ClosedD2 =>
            (v.1 1 + Real.sqrt (max 0 (1 - v.1 0 ^ 2))) / (2 * Real.sqrt (max 0 (1 - v.1 0 ^ 2)))) u :=
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val).add hcont_ym).continuousAt.div
            (continuous_const.mul hcont_ym).continuousAt (mul_ne_zero two_ne_zero hy)
        have hct' : ContinuousAt (fun v : ClosedD2 =>
            max 0 (min 1 ((v.1 1 + Real.sqrt (max 0 (1 - v.1 0 ^ 2))) / (2 * Real.sqrt (max 0 (1 - v.1 0 ^ 2)))))) u :=
          continuousAt_const.max (continuousAt_const.min hcont_t)
        refine (hct'.mul (hcont_fA.sub continuous_const).continuousAt).congr ?_
        filter_upwards [hopen.mem_nhds hy] with v hv
        simp only [hv, ↓reduceIte]
    have heq : (fun u : ClosedD2 => mkEuc4 0 (fingerRoot * u.1 0)
        (1 + max 0 (min 1 (if Real.sqrt (max 0 (1 - u.1 0 ^ 2)) = 0 then 0
          else (u.1 1 + Real.sqrt (max 0 (1 - u.1 0 ^ 2))) / (2 * Real.sqrt (max 0 (1 - u.1 0 ^ 2))))) *
          (2 * Real.smoothTransition (1 - (fingerRoot * u.1 0) ^ 2) - 1)) 0) =
        fun u => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i : Fin 4 =>
          ![0, fingerRoot * u.1 0,
            1 + max 0 (min 1 (if Real.sqrt (max 0 (1 - u.1 0 ^ 2)) = 0 then 0
              else (u.1 1 + Real.sqrt (max 0 (1 - u.1 0 ^ 2))) / (2 * Real.sqrt (max 0 (1 - u.1 0 ^ 2))))) *
              (2 * Real.smoothTransition (1 - (fingerRoot * u.1 0) ^ 2) - 1),
            0] i) := by
      funext u; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const
      · exact hcont_s
      · exact continuous_const.add hcont_prod
      · exact continuous_const)⟩

lemma swarmW09CModelFingerWhitneyDisc_range_ball3 (u : ClosedD2) :
    swarmW09CModelFingerWhitneyDisc u ∈ Metric.ball (0 : Euc4) 3 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hu0 : |u.1 0| ≤ 1 := swarmW09C_closedD2_abs_le u 0
  have hu0_sq : u.1 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (u.1 0)]
  have hs_sq : (fingerRoot * u.1 0) ^ 2 ≤ 1 / 2 := by
    rw [mul_pow, fingerRoot_sq]; nlinarith
  have hfA_lo : 0 ≤ 2 * Real.smoothTransition (1 - (fingerRoot * u.1 0) ^ 2) := by
    have := Real.smoothTransition.nonneg (1 - (fingerRoot * u.1 0) ^ 2); linarith
  have hfA_hi : 2 * Real.smoothTransition (1 - (fingerRoot * u.1 0) ^ 2) ≤ 2 := by
    have := Real.smoothTransition.le_one (1 - (fingerRoot * u.1 0) ^ 2); linarith
  set c : ℝ := max 0 (min 1 (if Real.sqrt (max 0 (1 - u.1 0 ^ 2)) = 0 then 0
    else (u.1 1 + Real.sqrt (max 0 (1 - u.1 0 ^ 2))) / (2 * Real.sqrt (max 0 (1 - u.1 0 ^ 2)))))
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hz2_lo : 0 ≤ 1 + c * (2 * Real.smoothTransition (1 - (fingerRoot * u.1 0) ^ 2) - 1) := by nlinarith
  have hz2_hi : 1 + c * (2 * Real.smoothTransition (1 - (fingerRoot * u.1 0) ^ 2) - 1) ≤ 2 := by nlinarith
  have hsq : ‖swarmW09CModelFingerWhitneyDisc u‖ ^ 2 < 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    change |(0 : ℝ)| ^ 2 + |fingerRoot * u.1 0| ^ 2 +
      |1 + c * (2 * Real.smoothTransition (1 - (fingerRoot * u.1 0) ^ 2) - 1)| ^ 2 + |(0 : ℝ)| ^ 2 < 3 ^ 2
    simp only [sq_abs]; nlinarith
  nlinarith [norm_nonneg (swarmW09CModelFingerWhitneyDisc u)]

/-- Boundary behavior of `swarmW09CModelFingerWhitneyDisc`:
- upper semicircle (`z 1 ≥ 0`) traces the finger arc on `modelSheetA'` from `fingerPosPt` to `fingerNegPt`;
- lower semicircle (`z 1 ≤ 0`) traces the straight segment on `modelSheetB` from `fingerNegPt` to `fingerPosPt`. -/
lemma swarmW09CModelFingerWhitneyDisc_boundary (z : BoundaryS1) :
    (0 ≤ z.1 1 →
      swarmW09CModelFingerWhitneyDisc (boundaryS1ToD2 z) =
        mkEuc4 0 (fingerRoot * z.1 0) (2 * Real.smoothTransition (1 - (fingerRoot * z.1 0) ^ 2)) 0) ∧
    (z.1 1 ≤ 0 →
      swarmW09CModelFingerWhitneyDisc (boundaryS1ToD2 z) =
        mkEuc4 0 (fingerRoot * z.1 0) 1 0) := by
  have hz_sq : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
    have h1 : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hsq := congrArg (· ^ 2) h1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have h1m : 1 - z.1 0 ^ 2 = z.1 1 ^ 2 := by linarith
  have hmax : max (0 : ℝ) (1 - z.1 0 ^ 2) = z.1 1 ^ 2 := by rw [h1m, max_eq_right (sq_nonneg _)]
  have hsqrt : Real.sqrt (max 0 (1 - z.1 0 ^ 2)) = |z.1 1| := by rw [hmax, Real.sqrt_sq_eq_abs]
  constructor
  · intro hpos
    by_cases hz1 : z.1 1 = 0
    · have hz0_sq : z.1 0 ^ 2 = 1 := by rw [hz1] at hz_sq; linarith
      have hf1 : 2 * Real.smoothTransition (1 - (fingerRoot * z.1 0) ^ 2) = 1 := by
        rw [mul_pow, fingerRoot_sq, hz0_sq, mul_one, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
          DiffTop.smoothTransition_half]; norm_num
      change mkEuc4 0 (fingerRoot * z.1 0) (1 + _ * (2 * Real.smoothTransition (1 - (fingerRoot * z.1 0) ^ 2) - 1)) 0 = _
      rw [hf1]; simp
    · have hz1_pos : 0 < z.1 1 := lt_of_le_of_ne hpos (Ne.symm hz1)
      have hne0 : Real.sqrt (max 0 (1 - z.1 0 ^ 2)) ≠ 0 := by
        rw [hsqrt, abs_of_pos hz1_pos]; exact hz1_pos.ne'
      change mkEuc4 0 (fingerRoot * z.1 0) (1 + max 0 (min 1 (if Real.sqrt (max 0 (1 - z.1 0 ^ 2)) = 0 then 0
        else (z.1 1 + Real.sqrt (max 0 (1 - z.1 0 ^ 2))) / (2 * Real.sqrt (max 0 (1 - z.1 0 ^ 2))))) *
        (2 * Real.smoothTransition (1 - (fingerRoot * z.1 0) ^ 2) - 1)) 0 = _
      rw [if_neg hne0, hsqrt, abs_of_pos hz1_pos]
      have hdiv : (z.1 1 + z.1 1) / (2 * z.1 1) = 1 := by field_simp [hz1_pos.ne']; ring
      rw [hdiv]; norm_num
  · intro hneg
    by_cases hz1 : z.1 1 = 0
    · have hz0_sq : z.1 0 ^ 2 = 1 := by rw [hz1] at hz_sq; linarith
      have hf1 : 2 * Real.smoothTransition (1 - (fingerRoot * z.1 0) ^ 2) = 1 := by
        rw [mul_pow, fingerRoot_sq, hz0_sq, mul_one, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
          DiffTop.smoothTransition_half]; norm_num
      change mkEuc4 0 (fingerRoot * z.1 0) (1 + _ * (2 * Real.smoothTransition (1 - (fingerRoot * z.1 0) ^ 2) - 1)) 0 = _
      rw [hf1]; simp
    · have hz1_neg : z.1 1 < 0 := lt_of_le_of_ne hneg hz1
      have hne0 : Real.sqrt (max 0 (1 - z.1 0 ^ 2)) ≠ 0 := by
        rw [hsqrt, abs_of_neg hz1_neg]; linarith
      change mkEuc4 0 (fingerRoot * z.1 0) (1 + max 0 (min 1 (if Real.sqrt (max 0 (1 - z.1 0 ^ 2)) = 0 then 0
        else (z.1 1 + Real.sqrt (max 0 (1 - z.1 0 ^ 2))) / (2 * Real.sqrt (max 0 (1 - z.1 0 ^ 2))))) *
        (2 * Real.smoothTransition (1 - (fingerRoot * z.1 0) ^ 2) - 1)) 0 = _
      rw [if_neg hne0, hsqrt, abs_of_neg hz1_neg, add_neg_cancel, zero_div]
      norm_num

/-- Explicit positive torus radius for the model finger-move Clifford commutator torus. -/
def swarmW09CFingerTorusRadius : ℝ :=
  min (1 / 64 : ℝ) ((2 * Real.smoothTransition (3 / 4) - 1) / 2)

lemma swarmW09CFingerTorusRadius_pos : 0 < swarmW09CFingerTorusRadius := by
  unfold swarmW09CFingerTorusRadius
  refine lt_min (by norm_num) ?_
  have hge : Real.smoothTransition (1 / 2) ≤ Real.smoothTransition (3 / 4) :=
    Real.smoothTransition.mono (by norm_num)
  have hne : Real.smoothTransition (3 / 4) ≠ 1 / 2 := fun h => by
    have := DiffTop.smoothTransition_eq_half_iff.mp h; norm_num at this
  have hgt : 1 / 2 < Real.smoothTransition (3 / 4) :=
    lt_of_le_of_ne (DiffTop.smoothTransition_half ▸ hge) (Ne.symm hne)
  linarith

lemma swarmW09CFingerTorusRadius_le : swarmW09CFingerTorusRadius ≤ 1 / 64 :=
  min_le_left _ _

/-- **Explicit Model Finger-Move Clifford Commutator Torus (`swarmW09CModelFingerCliffordTorus`)**:
Maps `(a, b) ∈ BoundaryS1 × BoundaryS1` to
`(r * b 0, fingerRoot - (1 / 2) * a 0, 1 + r * b 1, r * a 1)`
where `r = swarmW09CFingerTorusRadius > 0`.
- Lies strictly inside `Metric.ball 0 3`;
- 100% DISJOINT from BOTH `modelSheetA'` AND `modelSheetB`;
- At `a = (1, 0)`, `b ↦ T(a, b)` is literally the standard meridian circle of `modelSheetB` at `(0, fingerRoot - 1/2, 1, 0)`;
- At `b = (1, 0)`, `a ↦ T(a, b)` links `modelSheetA'` once cleanly! -/
def swarmW09CModelFingerCliffordTorus : C(BoundaryS1 × BoundaryS1, Euc4) :=
  let r := swarmW09CFingerTorusRadius
  ⟨fun p => mkEuc4 (r * p.2.1 0) (fingerRoot - (1 / 2 : ℝ) * p.1.1 0) (1 + r * p.2.1 1) (r * p.1.1 1), by
    have ha0 : Continuous (fun p : BoundaryS1 × BoundaryS1 => p.1.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have ha1 : Continuous (fun p : BoundaryS1 × BoundaryS1 => p.1.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have hb0 : Continuous (fun p : BoundaryS1 × BoundaryS1 => p.2.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hb1 : Continuous (fun p : BoundaryS1 × BoundaryS1 => p.2.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have heq : (fun p : BoundaryS1 × BoundaryS1 =>
        mkEuc4 (r * p.2.1 0) (fingerRoot - (1 / 2 : ℝ) * p.1.1 0) (1 + r * p.2.1 1) (r * p.1.1 1)) =
        fun p => (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun i : Fin 4 =>
          ![r * p.2.1 0, fingerRoot - (1 / 2 : ℝ) * p.1.1 0, 1 + r * p.2.1 1, r * p.1.1 1] i) := by
      funext p; ext i; fin_cases i <;> rfl
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => by
      fin_cases i
      · exact continuous_const.mul hb0
      · exact continuous_const.sub (continuous_const.mul ha0)
      · exact continuous_const.add (continuous_const.mul hb1)
      · exact continuous_const.mul ha1)⟩

lemma swarmW09CModelFingerCliffordTorus_mem_ball3 (p : BoundaryS1 × BoundaryS1) :
    swarmW09CModelFingerCliffordTorus p ∈ Metric.ball (0 : Euc4) 3 := by
  rw [Metric.mem_ball, dist_zero_right]
  have hr0 := swarmW09CFingerTorusRadius_pos
  have hr1 := swarmW09CFingerTorusRadius_le
  have ha0 : |p.1.1 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 0).trans (mem_sphere_zero_iff_norm.mp p.1.2).le
  have ha1 : |p.1.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 1).trans (mem_sphere_zero_iff_norm.mp p.1.2).le
  have hb0 : |p.2.1 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans (mem_sphere_zero_iff_norm.mp p.2.2).le
  have hb1 : |p.2.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 1).trans (mem_sphere_zero_iff_norm.mp p.2.2).le
  have ha0' := abs_le.mp ha0
  have ha1' := abs_le.mp ha1
  have hb0' := abs_le.mp hb0
  have hb1' := abs_le.mp hb1
  have hfr_lo : (0 : ℝ) < fingerRoot := fingerRoot_pos
  have hfr_hi : fingerRoot < 1 := by
    have := fingerRoot_sq; nlinarith
  have hsq : ‖swarmW09CModelFingerCliffordTorus p‖ ^ 2 < 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    change |swarmW09CFingerTorusRadius * p.2.1 0| ^ 2 +
      |fingerRoot - (1 / 2 : ℝ) * p.1.1 0| ^ 2 +
      |1 + swarmW09CFingerTorusRadius * p.2.1 1| ^ 2 +
      |swarmW09CFingerTorusRadius * p.1.1 1| ^ 2 < 3 ^ 2
    simp only [sq_abs]
    nlinarith [fingerRoot_sq]
  nlinarith [norm_nonneg (swarmW09CModelFingerCliffordTorus p)]

/-- `swarmW09CModelFingerCliffordTorus` is 100% disjoint from BOTH `modelSheetA'` AND `modelSheetB`. -/
lemma swarmW09CModelFingerCliffordTorus_disjoint_sheets :
    Disjoint (Set.range swarmW09CModelFingerCliffordTorus) DiffTop.modelSheetB ∧
    Disjoint (Set.range swarmW09CModelFingerCliffordTorus) DiffTop.modelSheetA' := by
  have hr0 := swarmW09CFingerTorusRadius_pos
  have hr1 := swarmW09CFingerTorusRadius_le
  have hr_st : swarmW09CFingerTorusRadius ≤ (2 * Real.smoothTransition (3 / 4) - 1) / 2 :=
    min_le_right _ _
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨a, b⟩, rfl⟩ ⟨h0, h2⟩
    change swarmW09CFingerTorusRadius * b.1 0 = 0 at h0
    change 1 + swarmW09CFingerTorusRadius * b.1 1 = 1 at h2
    have hb0 : b.1 0 = 0 := (mul_eq_zero.mp h0).resolve_left hr0.ne'
    have hb1 : b.1 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hr0.ne'
    have h1 : ‖b.1‖ = 1 := mem_sphere_zero_iff_norm.mp b.2
    have hsq := congrArg (· ^ 2) h1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simp [hb0, hb1] at hsq
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨a, b⟩, rfl⟩ ⟨x, hxA, hEq⟩
    rw [DiffTop.fingerIsotopy_one_on_sheetA hxA] at hEq
    have h3 : swarmW09CFingerTorusRadius * a.1 1 = 0 := by
      have := congrArg (fun z : Euc4 => z 3) hEq; simpa [swarmW09CModelFingerCliffordTorus] using this.symm
    have ha1 : a.1 1 = 0 := (mul_eq_zero.mp h3).resolve_left hr0.ne'
    have ha0_sq : a.1 0 ^ 2 = 1 := by
      have h1 : ‖a.1‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
      have hsq := congrArg (· ^ 2) h1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simp only [ha1, Real.norm_eq_abs, sq_abs] at hsq; linarith
    have hx0 : x 0 = swarmW09CFingerTorusRadius * b.1 0 := by
      have := congrArg (fun z : Euc4 => z 0) hEq; simpa [swarmW09CModelFingerCliffordTorus] using this
    have hx1 : x 1 = fingerRoot - (1 / 2 : ℝ) * a.1 0 := by
      have := congrArg (fun z : Euc4 => z 1) hEq; simpa [swarmW09CModelFingerCliffordTorus] using this
    have hx2 : 2 * Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) =
        1 + swarmW09CFingerTorusRadius * b.1 1 := by
      have := congrArg (fun z : Euc4 => z 2) hEq; simpa [swarmW09CModelFingerCliffordTorus] using this
    have hb0 : |b.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le b.1 0).trans (mem_sphere_zero_iff_norm.mp b.2).le
    have hb1 : |b.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le b.1 1).trans (mem_sphere_zero_iff_norm.mp b.2).le
    have hb0' := abs_le.mp hb0
    have hb1' := abs_le.mp hb1
    have hfr_lo : (7 / 10 : ℝ) < fingerRoot := by
      have := fingerRoot_sq; nlinarith [fingerRoot_pos]
    rcases sq_eq_one_iff.mp ha0_sq with ha_pos | ha_neg
    · -- `a 0 = 1`: `x 1 = fingerRoot - 1/2`, so `1 - (x0² + x1²) ≥ 3/4`!
      rw [ha_pos, mul_one] at hx1
      have hx0_sq : x 0 ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by rw [hx0]; nlinarith
      have harg : (3 / 4 : ℝ) ≤ 1 - (x 0 ^ 2 + x 1 ^ 2) := by
        rw [hx1]; nlinarith [fingerRoot_sq]
      have hst_ge : Real.smoothTransition (3 / 4) ≤ Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) :=
        Real.smoothTransition.mono harg
      nlinarith
    · -- `a 0 = -1`: `x 1 = fingerRoot + 1/2 > 1`, so `1 - (x0² + x1²) ≤ 0`!
      rw [ha_neg] at hx1
      have harg : 1 - (x 0 ^ 2 + x 1 ^ 2) ≤ 0 := by
        rw [hx1]; nlinarith [fingerRoot_sq, sq_nonneg (x 0)]
      have hst_z : Real.smoothTransition (1 - (x 0 ^ 2 + x 1 ^ 2)) = 0 :=
        Real.smoothTransition.zero_of_nonpos harg
      rw [hst_z, mul_zero] at hx2
      nlinarith

/-- **Local Manifold Finger-Move Diffeomorphism & Commutator Torus in Any `SmoothChart4D M K`**:
Given ANY smooth chart `C : SmoothChart4D M K` (with NO size condition on `C.scale`), produces a
rescaled sub-chart `C_sub` (same `e, center, radius, imgBall`, smaller `scale`), a global
`Ψ : SmoothDiffeo4D M` supported inside `C.imgOpenBall` (fixing `(C.imgOpenBall)ᶜ` and `K`),
agreeing with `smoothFingerShear4D` on `C_sub.scaledEmbed '' Metric.closedBall 0 4` (hence
creating the exact opposite-sign transverse pair `{fingerPosPt, fingerNegPt}` between
`Ψ '' (C_sub.scaledEmbed '' modelSheetA)` and `C_sub.scaledEmbed '' modelSheetB`), together with
the lifted local finger-cap Whitney disc and Clifford commutator torus inside `C.imgOpenBall`! -/
theorem swarmW09C_exists_modelFingerDiffeo_in_chart
    {K : Set M} (C : SmoothChart4D M K) :
    ∃ (C_sub : SmoothChart4D M K) (Ψ : SmoothDiffeo4D M),
      C_sub.e = C.e ∧ C_sub.center = C.center ∧ C_sub.radius = C.radius ∧
      C_sub.imgBall = C.imgBall ∧ C_sub.imgOpenBall = C.imgOpenBall ∧
      4 * C_sub.scale < C_sub.radius ∧
      (∀ y, y ∉ C.imgOpenBall → Ψ y = y ∧ Ψ.toHomeomorph.symm y = y) ∧
      (∀ y ∈ K, Ψ y = y ∧ Ψ.toHomeomorph.symm y = y) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4,
        Ψ (C_sub.scaledEmbed z) = C_sub.scaledEmbed (smoothFingerShear4D z)) ∧
      (∀ z ∈ DiffTop.modelSheetA ∩ Metric.closedBall (0 : Euc4) 4,
        Ψ (C_sub.scaledEmbed z) = C_sub.scaledEmbed (DiffTop.fingerIsotopy.homeo 1 z)) ∧
      (C_sub.scaledEmbed '' (Set.range swarmW09CModelFingerWhitneyDisc) ⊆ C.imgOpenBall) ∧
      (C_sub.scaledEmbed '' (Set.range swarmW09CModelFingerCliffordTorus) ⊆ C.imgOpenBall) := by
  obtain ⟨Φ, hΦ_eq, hΦ_cd, hΦ_symm_cd, _, _, hΦ_supp, hΦ_A, _⟩ := smooth_finger_diffeo_4d
  have hExR : ∃ R_f : ℝ, 4 ≤ R_f ∧ ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) R_f → Φ z = z := by
    have hwrap : ∀ {R0 : ℝ},
        (∀ x : Euc4, x ∉ Metric.closedBall (0 : Euc4) R0 → Φ x = x ∧ Φ.symm x = x) →
        ∃ R_f : ℝ, 4 ≤ R_f ∧ ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) R_f → Φ z = z :=
      fun h => ⟨max 4 R0, le_max_left _ _, fun z hz =>
        (h z (fun hmem => hz (Metric.closedBall_subset_closedBall (le_max_right 4 R0) hmem))).1⟩
    exact hwrap hΦ_supp
  obtain ⟨R_f, hRf4, hΦ_supp'⟩ := hExR
  have hRf_pos : 0 < R_f := by linarith
  let C_sub : SmoothChart4D M K := C.rescale (2 * R_f) (by positivity)
  have hR_lt : R_f * C_sub.scale < C_sub.radius := by
    change R_f * (C.radius / (2 * R_f)) < C.radius
    have heq : R_f * (C.radius / (2 * R_f)) = C.radius / 2 := by
      field_simp [hRf_pos.ne']
    rw [heq]; linarith [C.radius_pos]
  have h4_lt : 4 * C_sub.scale < C_sub.radius := by
    have : 4 * C_sub.scale ≤ R_f * C_sub.scale := mul_le_mul_of_nonneg_right hRf4 C_sub.scale_pos.le
    linarith
  obtain ⟨Ψh, hΨ_fwd, hΨ_bwd, hΨ_chart, hΨ_out, hΨ_K⟩ :=
    lift_smooth_diffeo_in_smoothChart4D C_sub hR_lt Φ hΦ_cd hΦ_symm_cd hΦ_supp'
  let Ψ : SmoothDiffeo4D M := {
    toHomeomorph := Ψh
    contMDiff_fwd := hΨ_fwd
    contMDiff_bwd := hΨ_bwd }
  have hsub_ball : Metric.closedBall (0 : Euc4) 4 ⊆ Metric.closedBall (0 : Euc4) R_f :=
    Metric.closedBall_subset_closedBall hRf4
  refine ⟨C_sub, Ψ, rfl, rfl, rfl, rfl, rfl, h4_lt, hΨ_out, hΨ_K, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [← hΦ_eq z]
    exact hΨ_chart z (hsub_ball hz)
  · intro z ⟨hzA, hz4⟩
    rw [← hΦ_A z hzA]
    exact hΨ_chart z (hsub_ball hz4)
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    exact C_sub.scaledEmbed_subset_imgOpenBall h4_lt
      ⟨swarmW09CModelFingerWhitneyDisc u,
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (swarmW09CModelFingerWhitneyDisc_range_ball3 u)), rfl⟩
  · rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    exact C_sub.scaledEmbed_subset_imgOpenBall h4_lt
      ⟨swarmW09CModelFingerCliffordTorus p,
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (swarmW09CModelFingerCliffordTorus_mem_ball3 p)), rfl⟩

end PipePushAndFingerMove

#print axioms swarmW09C_liftedS0
#print axioms swarmW09C_liftedS0_bij_fderiv
#print axioms swarmW09CModelS0Core_planeB_signs
#print axioms swarmW09CModelS0Core_inter_meridianB_unique
#print axioms swarmW09CModelS0Core_meridianB_transverse
#print axioms swarmW09C_pushPipeReplacement_diffeo
#print axioms swarmW09CModelFingerCliffordTorus_disjoint_sheets
#print axioms swarmW09C_exists_modelFingerDiffeo_in_chart

end Poincare4DModern.Core
