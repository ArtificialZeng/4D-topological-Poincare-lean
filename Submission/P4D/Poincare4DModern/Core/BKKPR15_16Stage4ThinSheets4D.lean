import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.SmoothFlow
import Submission.P4D.Poincare4DModern.Core.BKKPR16_1GeometricCasson4D
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16Interface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 4 Thin Model Sheets & Twisted Whitney Collar Disjointness (Audit Finding A1)

Pure `ℝ⁴` real-analysis module proving that thin 4D normal thickenings of the finger-pushed
model sheet `A'` and stationary model sheet `B` lie strictly inside the outer-collar domain of
`twistedWhitneyModel` (`BKKPR15_16Stage4PipingAndGluedMatch4D.lean:15-55`) with explicit uniform
margin `‖u(Θ⁻¹ y)‖ > 3` (hence `‖u_handle‖ > 3/4 > 1/2`, strictly inside `outerCollarOuterHalf`
and 100% disjoint from both `W_int` and `outerCollarInnerOpen`).

## Important Subtlety on `DiffTop.fingerBump2`
In `DiffTop/SmoothFlow.lean:828`, `fingerBump2 : ContDiffBump (1 : ℝ)` uses Mathlib's
`ContDiffBump.toFun`, which evaluates `someContDiffBumpBase ℝ := Nonempty.some hb.out` on the
`Prop`-valued class `HasContDiffBump ℝ`. Because `HasContDiffBump ℝ : Prop` erases the concrete
formula `ContDiffBumpBase.ofInnerProductSpace ℝ`, `fingerBump2 z` is provably `= 1` on `[0, 2]`
and continuous at `0`, while its numerical rate of drop on `[-1/16, 0)` is unobservable unless
either:
1. one takes the continuity-derived open radius `thinSheetARadius ∈ (0, 1/16]` on which
   `fingerBump2 ≥ 99/100` unconditionally (`thinModelSheetAOpen` / `thinModelSheetA'Open`), OR
2. one assumes the quantitative lower bound `∀ z ∈ [-1/16, 0], 99/100 ≤ fingerBump2 z` (which we
   also verify for Mathlib's concrete `ContDiffBumpBase.ofInnerProductSpace ℝ` in
   `ofInnerProductSpace_fingerBump2_ge`).

Both the **100% unconditional** open thin-sheet theorems (`thinModelSheetA'Open`,
`thinModelSheetA'Nonneg`, and exact `thinModelSheetB`) AND the **parameterized** fixed-`1/16`
theorems for `thinModelSheetA'` are proved below with zero `sorry` and standard axioms only.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Exact Verbatim Twisted Whitney Model (Definitionally Matching Stage 4) -/

/-- Piecewise-linear height profile matching `twistedHeight` in
`BKKPR15_16Stage4PipingAndGluedMatch4D.lean:15` verbatim. -/
def twistedHeightThin (t : ℝ) : ℝ :=
  3 / 2 - (5 / 2) * min 1 (max 0 (8 * (|t| - 1 / 8)))

lemma continuous_twistedHeightThin : Continuous twistedHeightThin := by
  unfold twistedHeightThin
  fun_prop

private lemma continuous_mkEuc4_thin {X : Type*} [TopologicalSpace X]
    {a b c d : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous (fun p => mkEuc4 (a p) (b p) (c p) (d p)) := by
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
  exact continuous_pi fun i => by fin_cases i <;> assumption

/-- Twisted Whitney model homeomorphism matching `twistedWhitneyModel` in
`BKKPR15_16Stage4PipingAndGluedMatch4D.lean:31` verbatim (definitionally equal on
`toFun` and `invFun`, so Stage 4 consumers can rewrite by `rfl`). -/
def twistedWhitneyModelThin : Euc 4 ≃ₜ Euc 4 where
  toFun x := mkEuc4 (x 2) (x 0 / 8) (twistedHeightThin (x 2) + x 1 / 8) (x 3)
  invFun x := mkEuc4 (8 * x 1) (8 * (x 2 - twistedHeightThin (x 0))) (x 0) (x 3)
  left_inv x := by
    apply euc4_ext <;> simp <;> ring
  right_inv x := by
    apply euc4_ext <;> simp
  continuous_toFun := by
    have h (i : Fin 4) : Continuous (fun x : Euc 4 => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact continuous_mkEuc4_thin (h 2) ((h 0).div_const 8)
      ((continuous_twistedHeightThin.comp (h 2)).add ((h 1).div_const 8)) (h 3)
  continuous_invFun := by
    have h (i : Fin 4) : Continuous (fun x : Euc 4 => x i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact continuous_mkEuc4_thin ((h 1).const_mul 8)
      (((h 2).sub (continuous_twistedHeightThin.comp (h 0))).const_mul 8) (h 0) (h 3)

/-- The twisted core tube `{y : Euc 4 | ‖u(Θ⁻¹ y)‖ ≤ 1}`, matching `twistedInnerRegion`
in `BKKPR15_16Stage4PipingAndGluedMatch4D.lean:97` verbatim. -/
def twistedCoreTube : Set (Euc 4) :=
  {y : Euc 4 | ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ ≤ 1}

/-- The fixed collar-controlled domain in model coordinates, matching
`twistedWhitneyCollarDomain` in `BKKPR15_16Stage4PipingAndGluedMatch4D.lean:50` verbatim. -/
def twistedCollarDomain : Set (Euc 4) :=
  Metric.ball (0 : Euc 4) 4 ∩
    {y : Euc 4 | 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖}

lemma twistedHeightThin_le_three_halves (t : ℝ) : twistedHeightThin t ≤ 3 / 2 := by
  unfold twistedHeightThin
  have hmin : (0 : ℝ) ≤ min 1 (max 0 (8 * (|t| - 1 / 8))) :=
    le_min zero_le_one (le_max_left _ _)
  linarith

lemma twistedHeightThin_eq_three_halves_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 8) :
    twistedHeightThin t = 3 / 2 := by
  unfold twistedHeightThin
  have hmax : max (0 : ℝ) (8 * (|t| - 1 / 8)) = 0 := max_eq_left (by linarith)
  rw [hmax, min_eq_right zero_le_one]
  norm_num

lemma twistedHeightThin_eq_neg_one_of_abs_ge {t : ℝ} (ht : 1 / 4 ≤ |t|) :
    twistedHeightThin t = -1 := by
  unfold twistedHeightThin
  have h1 : (1 : ℝ) ≤ max 0 (8 * (|t| - 1 / 8)) :=
    (show (1 : ℝ) ≤ 8 * (|t| - 1 / 8) by linarith).trans (le_max_right _ _)
  rw [min_eq_left h1]
  norm_num

lemma norm_u_twistedWhitneyModelThin_symm_sq (y : Euc 4) :
    ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ ^ 2 =
      (8 * y 1) ^ 2 + (8 * (y 2 - twistedHeightThin (y 0))) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖8 * y 1‖ ^ 2 + ‖8 * (y 2 - twistedHeightThin (y 0))‖ ^ 2 = _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

lemma mem_twistedCoreTube_iff (y : Euc 4) :
    y ∈ twistedCoreTube ↔
      (8 * y 1) ^ 2 + (8 * (y 2 - twistedHeightThin (y 0))) ^ 2 ≤ 1 := by
  rw [twistedCoreTube, Set.mem_ofPred_eq, ← norm_u_twistedWhitneyModelThin_symm_sq]
  have hnn : 0 ≤ ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ :=
    norm_nonneg _
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

lemma handle_u_norm_eq_div (x : Euc 4) :
    ‖(Outer.euc4ToHandleInterior x).1.1‖ =
      ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖ / (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖) := by
  change ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖)⁻¹ • (Outer.euc4HomeoEuc2ProdEuc2 x).1‖ = _
  have hpos : 0 < 1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖ := by
    linarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 x).1]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), ← div_eq_inv_mul]

lemma handle_u_norm_gt_of_norm_gt {x : Euc 4} {r : ℝ} (hr : 0 ≤ r)
    (hx : r < ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖) :
    r / (1 + r) < ‖(Outer.euc4ToHandleInterior x).1.1‖ := by
  rw [handle_u_norm_eq_div]
  have hpos1 : 0 < 1 + r := by linarith
  have hpos2 : 0 < 1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖ := by
    linarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 x).1]
  rw [div_lt_div_iff₀ hpos1 hpos2]
  linarith

lemma handle_u_norm_gt_three_quarters_of_three_lt {x : Euc 4}
    (hx : 3 < ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖) :
    (3 / 4 : ℝ) < ‖(Outer.euc4ToHandleInterior x).1.1‖ := by
  have h := handle_u_norm_gt_of_norm_gt (by norm_num : (0 : ℝ) ≤ 3) hx
  linarith

lemma handle_u_norm_gt_half_of_one_lt {x : Euc 4}
    (hx : 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 x).1‖) :
    (1 / 2 : ℝ) < ‖(Outer.euc4ToHandleInterior x).1.1‖ := by
  have h := handle_u_norm_gt_of_norm_gt (by norm_num : (0 : ℝ) ≤ 1) hx
  linarith

/-! ## Section 2: Thin Model Sheet Definitions & Inclusions -/

/-- Unpushed thin 4D normal thickening of `DiffTop.modelSheetA` with fixed radius `1/16`. -/
def thinModelSheetA : Set (Euc 4) :=
  {x : Euc 4 | |x 2| < 1 / 16 ∧ |x 3| < 1 / 16}

/-- Finger-pushed thin 4D normal thickening of `DiffTop.modelSheetA` with fixed radius `1/16`. -/
def thinModelSheetA' : Set (Euc 4) :=
  DiffTop.fingerIsotopy.homeo 1 '' {x : Euc 4 | |x 2| < 1 / 16 ∧ |x 3| < 1 / 16}

/-- Thin 4D normal thickening of `DiffTop.modelSheetB` with fixed radius `1/16`. -/
def thinModelSheetB : Set (Euc 4) :=
  {y : Euc 4 | |y 0| < 1 / 16 ∧ |y 2 - 1| < 1 / 16}

/-- Positive-side half of `thinModelSheetA` (`0 ≤ x 2 < 1/16 ∧ |x 3| < 1/16`), where
`fingerBump2 = 1` unconditionally along the entire flow. -/
def thinModelSheetANonneg : Set (Euc 4) :=
  {x : Euc 4 | 0 ≤ x 2 ∧ x 2 < 1 / 16 ∧ |x 3| < 1 / 16}

/-- Finger-pushed image of `thinModelSheetANonneg`. -/
def thinModelSheetA'Nonneg : Set (Euc 4) :=
  DiffTop.fingerIsotopy.homeo 1 '' thinModelSheetANonneg

private lemma exists_thinSheetARadius :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 16 ∧
      ∀ z ∈ Set.Icc (-δ) 2, (99 / 100 : ℝ) ≤ DiffTop.fingerBump2 z := by
  have hb0 : DiffTop.fingerBump2 (0 : ℝ) = 1 :=
    DiffTop.fingerBump2.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      change |(0 : ℝ) - 1| ≤ 1
      norm_num)
  have hopen : IsOpen {z : ℝ | (99 / 100 : ℝ) < DiffTop.fingerBump2 z} :=
    isOpen_lt continuous_const DiffTop.fingerBump2.continuous
  have hmem0 : (0 : ℝ) ∈ {z : ℝ | (99 / 100 : ℝ) < DiffTop.fingerBump2 z} := by
    show (99 / 100 : ℝ) < DiffTop.fingerBump2 0
    rw [hb0]
    norm_num
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen 0 hmem0
  let δ : ℝ := min (r / 2) (1 / 16)
  refine ⟨δ, lt_min (by linarith) (by norm_num), min_le_right _ _, fun z hz => ?_⟩
  by_cases hz0 : 0 ≤ z
  · have h1 : DiffTop.fingerBump2 z = 1 :=
      DiffTop.fingerBump2.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        change -(1 : ℝ) ≤ z - 1 ∧ z - 1 ≤ 1
        exact ⟨by linarith, by linarith [hz.2]⟩)
    rw [h1]
    norm_num
  · have hzball : z ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg (lt_of_not_ge hz0)]
      have hδr : δ ≤ r / 2 := min_le_left _ _
      linarith [hz.1]
    exact le_of_lt (hr_sub hzball)

/-- Unconditional positive radius `δ ∈ (0, 1/16]` derived from continuity of `DiffTop.fingerBump2`
at `0` such that `99/100 ≤ DiffTop.fingerBump2 z` on `[-δ, 2]`. -/
def thinSheetARadius : ℝ := Classical.choose exists_thinSheetARadius

lemma thinSheetARadius_pos : 0 < thinSheetARadius :=
  (Classical.choose_spec exists_thinSheetARadius).1

lemma thinSheetARadius_le_one_sixteenth : thinSheetARadius ≤ 1 / 16 :=
  (Classical.choose_spec exists_thinSheetARadius).2.1

lemma fingerBump2_ge_of_mem_thinSheetARadius {z : ℝ}
    (hz : z ∈ Set.Icc (-thinSheetARadius) 2) :
    (99 / 100 : ℝ) ≤ DiffTop.fingerBump2 z :=
  (Classical.choose_spec exists_thinSheetARadius).2.2 z hz

/-- Unconditional open symmetric thin thickening of `DiffTop.modelSheetA` whose finger-pushed
image unconditionally avoids `twistedCoreTube` with margin `‖u‖ > 3`. -/
def thinModelSheetAOpen : Set (Euc 4) :=
  {x : Euc 4 | |x 2| < thinSheetARadius ∧ |x 3| < 1 / 16}

/-- Finger-pushed image of `thinModelSheetAOpen`. -/
def thinModelSheetA'Open : Set (Euc 4) :=
  DiffTop.fingerIsotopy.homeo 1 '' thinModelSheetAOpen

lemma isOpen_thinModelSheetA : IsOpen thinModelSheetA := by
  have h (i : Fin 4) : Continuous (fun x : Euc 4 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt (h 2).abs continuous_const).inter (isOpen_lt (h 3).abs continuous_const)

lemma isOpen_thinModelSheetA' : IsOpen thinModelSheetA' :=
  (DiffTop.fingerIsotopy.homeo 1).isOpenMap _ isOpen_thinModelSheetA

lemma isOpen_thinModelSheetB : IsOpen thinModelSheetB := by
  have h (i : Fin 4) : Continuous (fun x : Euc 4 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt (h 0).abs continuous_const).inter
    (isOpen_lt ((h 2).sub continuous_const).abs continuous_const)

lemma isOpen_thinModelSheetAOpen : IsOpen thinModelSheetAOpen := by
  have h (i : Fin 4) : Continuous (fun x : Euc 4 => x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (isOpen_lt (h 2).abs continuous_const).inter (isOpen_lt (h 3).abs continuous_const)

lemma isOpen_thinModelSheetA'Open : IsOpen thinModelSheetA'Open :=
  (DiffTop.fingerIsotopy.homeo 1).isOpenMap _ isOpen_thinModelSheetAOpen

lemma modelSheetA_subset_thin : DiffTop.modelSheetA ⊆ thinModelSheetA := by
  intro x hx
  exact ⟨by rw [hx.1, abs_zero]; norm_num, by rw [hx.2, abs_zero]; norm_num⟩

lemma modelSheetA'_subset_thin : DiffTop.modelSheetA' ⊆ thinModelSheetA' :=
  Set.image_mono modelSheetA_subset_thin

lemma modelSheetB_subset_thin : DiffTop.modelSheetB ⊆ thinModelSheetB := by
  intro y hy
  exact ⟨by rw [hy.1, abs_zero]; norm_num, by rw [hy.2, sub_self, abs_zero]; norm_num⟩

lemma modelSheetA_subset_thinOpen : DiffTop.modelSheetA ⊆ thinModelSheetAOpen := by
  intro x hx
  exact ⟨by rw [hx.1, abs_zero]; exact thinSheetARadius_pos, by rw [hx.2, abs_zero]; norm_num⟩

lemma modelSheetA'_subset_thinOpen : DiffTop.modelSheetA' ⊆ thinModelSheetA'Open :=
  Set.image_mono modelSheetA_subset_thinOpen

lemma thinModelSheetAOpen_subset_thin : thinModelSheetAOpen ⊆ thinModelSheetA := by
  intro x hx
  exact ⟨lt_of_lt_of_le hx.1 thinSheetARadius_le_one_sixteenth, hx.2⟩

lemma thinModelSheetA'Open_subset_thin : thinModelSheetA'Open ⊆ thinModelSheetA' :=
  Set.image_mono thinModelSheetAOpen_subset_thin

lemma thinModelSheetA_subset_thick : thinModelSheetA ⊆ thickModelSheetA := by
  intro x hx
  show |x 2| < 1 / 4
  linarith [hx.1]

lemma thinModelSheetA'_subset_thick : thinModelSheetA' ⊆ thickModelSheetA' :=
  Set.image_mono thinModelSheetA_subset_thick

lemma thinModelSheetA'Open_subset_thick : thinModelSheetA'Open ⊆ thickModelSheetA' :=
  thinModelSheetA'Open_subset_thin.trans thinModelSheetA'_subset_thick

lemma thinModelSheetB_subset_thick : thinModelSheetB ⊆ thickModelSheetB := by
  intro y hy
  show |y 2 - 1| < 1 / 4
  linarith [hy.2]

lemma disjoint_thinModelSheetA_B : Disjoint thinModelSheetA thinModelSheetB :=
  disjoint_thickModelSheetA_B.mono thinModelSheetA_subset_thick thinModelSheetB_subset_thick

lemma disjoint_thinModelSheetAOpen_B : Disjoint thinModelSheetAOpen thinModelSheetB :=
  disjoint_thinModelSheetA_B.mono_left thinModelSheetAOpen_subset_thin

/-! ## Section 3: Monotone 1-D ODE Comparison for `DiffTop.fingerIsotopy` -/

private lemma fingerIsotopy_coord_hasDerivAt (i : Fin 4) (t : ℝ) (x : Euc 4) :
    HasDerivAt (fun s => (DiffTop.fingerIsotopy.homeo s x) i)
      (DiffTop.fingerVec (DiffTop.fingerIsotopy.homeo t x) i) t := by
  have hflow : HasDerivAt (fun s => DiffTop.fingerVectorField.globalFlow 0 s x)
      (DiffTop.fingerVec (DiffTop.fingerVectorField.globalFlow 0 t x)) t :=
    DiffTop.fingerVectorField.globalFlow_hasDerivAt 0 t x
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hflow

/-- Coordinate `0` is invariant along `DiffTop.fingerIsotopy`. -/
lemma fingerIsotopy_coord0 (t : ℝ) (x : Euc 4) :
    (DiffTop.fingerIsotopy.homeo t x) 0 = x 0 := by
  have hd : ∀ s, HasDerivAt (fun τ => (DiffTop.fingerIsotopy.homeo τ x) 0) 0 s := fun s => by
    simpa [DiffTop.fingerVec] using fingerIsotopy_coord_hasDerivAt 0 s x
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [DiffTop.fingerIsotopy.homeo_zero] using hconst

/-- Coordinate `1` is invariant along `DiffTop.fingerIsotopy`. -/
lemma fingerIsotopy_coord1 (t : ℝ) (x : Euc 4) :
    (DiffTop.fingerIsotopy.homeo t x) 1 = x 1 := by
  have hd : ∀ s, HasDerivAt (fun τ => (DiffTop.fingerIsotopy.homeo τ x) 1) 0 s := fun s => by
    simpa [DiffTop.fingerVec] using fingerIsotopy_coord_hasDerivAt 1 s x
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [DiffTop.fingerIsotopy.homeo_zero] using hconst

/-- Coordinate `3` is invariant along `DiffTop.fingerIsotopy`. -/
lemma fingerIsotopy_coord3 (t : ℝ) (x : Euc 4) :
    (DiffTop.fingerIsotopy.homeo t x) 3 = x 3 := by
  have hd : ∀ s, HasDerivAt (fun τ => (DiffTop.fingerIsotopy.homeo τ x) 3) 0 s := fun s => by
    simpa [DiffTop.fingerVec] using fingerIsotopy_coord_hasDerivAt 3 s x
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simpa [DiffTop.fingerIsotopy.homeo_zero] using hconst

/-- `DiffTop.fingerAmplitude` is constant along every trajectory of `DiffTop.fingerIsotopy`. -/
lemma fingerAmplitude_fingerIsotopy (t : ℝ) (x : Euc 4) :
    DiffTop.fingerAmplitude (DiffTop.fingerIsotopy.homeo t x) = DiffTop.fingerAmplitude x := by
  unfold DiffTop.fingerAmplitude
  rw [fingerIsotopy_coord0, fingerIsotopy_coord1, fingerIsotopy_coord3]

/-- Exact 1-D autonomous ODE satisfied by the `x₂`-coordinate of `DiffTop.fingerIsotopy`. -/
lemma fingerIsotopy_coord2_hasDerivAt (t : ℝ) (x : Euc 4) :
    HasDerivAt (fun s => (DiffTop.fingerIsotopy.homeo s x) 2)
      (DiffTop.fingerAmplitude x * DiffTop.fingerBump2 ((DiffTop.fingerIsotopy.homeo t x) 2)) t := by
  have h := fingerIsotopy_coord_hasDerivAt 2 t x
  simpa [DiffTop.fingerVec, fingerAmplitude_fingerIsotopy] using h

/-- Along any trajectory of `DiffTop.fingerIsotopy`, `t ↦ (fingerIsotopy.homeo t x) 2` is
monotone nondecreasing. -/
lemma fingerIsotopy_coord2_monotone (x : Euc 4) :
    Monotone (fun t => (DiffTop.fingerIsotopy.homeo t x) 2) := by
  refine monotone_of_deriv_nonneg (fun s => (fingerIsotopy_coord2_hasDerivAt s x).differentiableAt)
    fun s => ?_
  rw [(fingerIsotopy_coord2_hasDerivAt s x).deriv]
  exact mul_nonneg (DiffTop.fingerAmplitude_nonneg x) (DiffTop.fingerBump2.nonneg)

/-- For all `t ≥ 0`, `(fingerIsotopy.homeo t x) 2 ≥ x 2`. -/
lemma fingerIsotopy_coord2_ge_init {t : ℝ} (ht : 0 ≤ t) (x : Euc 4) :
    x 2 ≤ (DiffTop.fingerIsotopy.homeo t x) 2 := by
  simpa [DiffTop.fingerIsotopy.homeo_zero] using fingerIsotopy_coord2_monotone x ht

/-- Upper velocity bound: for all `t ≥ 0`, `(fingerIsotopy.homeo t x) 2 ≤ x 2 + t * fingerAmplitude x`. -/
lemma fingerIsotopy_coord2_le_add {t : ℝ} (ht : 0 ≤ t) (x : Euc 4) :
    (DiffTop.fingerIsotopy.homeo t x) 2 ≤ x 2 + t * DiffTop.fingerAmplitude x := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [DiffTop.fingerIsotopy.homeo_zero]
  · let f : ℝ → ℝ := fun s => (DiffTop.fingerIsotopy.homeo s x) 2
    obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f
      (fun s => DiffTop.fingerAmplitude x * DiffTop.fingerBump2 (f s))
      hpos
      (fun s _ => (fingerIsotopy_coord2_hasDerivAt s x).continuousAt.continuousWithinAt)
      (fun s _ => fingerIsotopy_coord2_hasDerivAt s x)
    have hle : DiffTop.fingerAmplitude x * DiffTop.fingerBump2 (f ξ) ≤ DiffTop.fingerAmplitude x := by
      calc DiffTop.fingerAmplitude x * DiffTop.fingerBump2 (f ξ)
          ≤ DiffTop.fingerAmplitude x * 1 :=
            mul_le_mul_of_nonneg_left DiffTop.fingerBump2.le_one (DiffTop.fingerAmplitude_nonneg x)
        _ = DiffTop.fingerAmplitude x := mul_one _
    have hf0 : f 0 = x 2 := by simp [f, DiffTop.fingerIsotopy.homeo_zero]
    rw [hξ, hf0, sub_zero, div_le_iff₀ hpos] at hle
    linarith

/-- **1-D Monotone ODE Lower Comparison**:
If `x 2 ≥ -δ` and `fingerBump2 ≥ c` on `[-δ, 2]`, then at time `t = 1` the `x₂`-coordinate
reaches at least `min 2 (x 2 + c * fingerAmplitude x)`. -/
lemma fingerIsotopy_one_coord2_ge_min {x : Euc 4} {δ c : ℝ}
    (hx2 : -δ ≤ x 2)
    (hb2 : ∀ z ∈ Set.Icc (-δ) 2, c ≤ DiffTop.fingerBump2 z) :
    min 2 (x 2 + c * DiffTop.fingerAmplitude x) ≤ (DiffTop.fingerIsotopy.homeo 1 x) 2 := by
  let f : ℝ → ℝ := fun s => (DiffTop.fingerIsotopy.homeo s x) 2
  by_cases h2 : 2 ≤ f 1
  · exact (min_le_left _ _).trans h2
  · have hf1_lt : f 1 < 2 := lt_of_not_ge h2
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope f
      (fun s => DiffTop.fingerAmplitude x * DiffTop.fingerBump2 (f s))
      zero_lt_one
      (fun s _ => (fingerIsotopy_coord2_hasDerivAt s x).continuousAt.continuousWithinAt)
      (fun s _ => fingerIsotopy_coord2_hasDerivAt s x)
    have hf0 : f 0 = x 2 := by simp [f, DiffTop.fingerIsotopy.homeo_zero]
    have hfξ_lo : -δ ≤ f ξ := hx2.trans (fingerIsotopy_coord2_ge_init hξ_mem.1.le x)
    have hfξ_hi : f ξ ≤ 2 := (fingerIsotopy_coord2_monotone x hξ_mem.2.le).trans hf1_lt.le
    have hbump : c ≤ DiffTop.fingerBump2 (f ξ) := hb2 (f ξ) ⟨hfξ_lo, hfξ_hi⟩
    have hderiv : c * DiffTop.fingerAmplitude x ≤
        DiffTop.fingerAmplitude x * DiffTop.fingerBump2 (f ξ) := by
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left hbump (DiffTop.fingerAmplitude_nonneg x)
    rw [hξ, hf0, sub_zero, div_one] at hderiv
    exact (min_le_right _ _).trans (by linarith)

/-! ## Section 4: Explicit `Real.smoothTransition` Quantitative Lower Bounds -/

private lemma exp_one_ge_eight_thirds : (8 / 3 : ℝ) ≤ Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  exact h

private lemma exp_four_gt_fifty : (50 : ℝ) < Real.exp 4 := by
  have hpow : ((8 / 3 : ℝ) ^ 4) ≤ Real.exp 1 ^ 4 := by
    gcongr
    exact exp_one_ge_eight_thirds
  have hexp : Real.exp 1 ^ 4 = Real.exp 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at hpow
  norm_num at hpow
  linarith

private lemma exp_six_gt_two_hundred : (200 : ℝ) < Real.exp 6 := by
  have hpow : ((8 / 3 : ℝ) ^ 6) ≤ Real.exp 1 ^ 6 := by
    gcongr
    exact exp_one_ge_eight_thirds
  have hexp : Real.exp 1 ^ 6 = Real.exp 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at hpow
  norm_num at hpow
  linarith

private lemma exp_eight_thirds_gt_ten : (10 : ℝ) < Real.exp (8 / 3) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 3) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma smoothTransition_gt_of_exp_gt {t M : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hM0 : 0 ≤ M) (hM : M < Real.exp ((1 - t)⁻¹ - t⁻¹)) :
    M / (M + 1) < Real.smoothTransition t := by
  unfold Real.smoothTransition
  have hden : 0 < expNegInvGlue t + expNegInvGlue (1 - t) := Real.smoothTransition.pos_denom t
  have hM1 : 0 < M + 1 := by linarith
  rw [div_lt_div_iff₀ hM1 hden]
  have h1 : expNegInvGlue t = Real.exp (-t⁻¹) := by
    simp [expNegInvGlue, not_le.mpr ht0]
  have h2 : expNegInvGlue (1 - t) = Real.exp (-(1 - t)⁻¹) := by
    simp [expNegInvGlue, not_le.mpr (sub_pos.mpr ht1)]
  rw [h1, h2]
  have hmul := mul_lt_mul_of_pos_right hM (Real.exp_pos (-(1 - t)⁻¹))
  rw [← Real.exp_add, show ((1 - t)⁻¹ - t⁻¹) + -(1 - t)⁻¹ = -t⁻¹ by ring] at hmul
  linarith

lemma smoothTransition_three_fourths_gt :
    (10 / 11 : ℝ) < Real.smoothTransition (3 / 4) := by
  have h := smoothTransition_gt_of_exp_gt (t := 3 / 4) (M := 10)
    (by norm_num) (by norm_num) (by norm_num) (by
      have heq : ((1 : ℝ) - 3 / 4)⁻¹ - (3 / 4)⁻¹ = 8 / 3 := by norm_num
      rw [heq]
      exact exp_eight_thirds_gt_ten)
  norm_num at h
  exact h

lemma smoothTransition_thirteen_sixteenths_gt :
    (50 / 51 : ℝ) < Real.smoothTransition (13 / 16) := by
  have h := smoothTransition_gt_of_exp_gt (t := 13 / 16) (M := 50)
    (by norm_num) (by norm_num) (by norm_num) (by
      refine lt_of_lt_of_le exp_four_gt_fifty ?_
      exact Real.exp_le_exp.mpr (by norm_num))
  norm_num at h
  exact h

lemma smoothTransition_59_64_gt :
    (199 / 200 : ℝ) < Real.smoothTransition (59 / 64) := by
  have h := smoothTransition_gt_of_exp_gt (t := 59 / 64) (M := 200)
    (by norm_num) (by norm_num) (by norm_num) (by
      refine lt_of_lt_of_le exp_six_gt_two_hundred ?_
      exact Real.exp_le_exp.mpr (by norm_num))
  linarith

lemma smoothTransition_15_16_gt :
    (99 / 100 : ℝ) < Real.smoothTransition (15 / 16) := by
  have h := smoothTransition_gt_of_exp_gt (t := 15 / 16) (M := 200)
    (by norm_num) (by norm_num) (by norm_num) (by
      refine lt_of_lt_of_le exp_six_gt_two_hundred ?_
      exact Real.exp_le_exp.mpr (by norm_num))
  linarith

/-- Concrete verification that Mathlib's inner-product bump base satisfies `≥ 99/100`
on `[-1/16, 0]` (shifted to center `1` with `rIn = 1, rOut = 2`). -/
lemma ofInnerProductSpace_fingerBump2_ge {z : ℝ} (hz : z ∈ Set.Icc (-(1 / 16) : ℝ) 0) :
    (99 / 100 : ℝ) ≤ (ContDiffBumpBase.ofInnerProductSpace ℝ).toFun 2 (z - 1) := by
  change (99 / 100 : ℝ) ≤ Real.smoothTransition ((2 - ‖z - 1‖) / (2 - 1))
  have hnorm : ‖z - 1‖ = 1 - z := by
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith [hz.2])]
    ring
  rw [hnorm]
  have harg : (15 / 16 : ℝ) ≤ (2 - (1 - z)) / (2 - 1) := by linarith [hz.1]
  exact le_of_lt (lt_of_lt_of_le smoothTransition_15_16_gt (Real.smoothTransition.monotone harg))

private lemma fingerBump3_eq_one_of_abs_lt {z : ℝ} (hz : |z| < 1 / 16) :
    DiffTop.fingerBump3 z = 1 :=
  DiffTop.fingerBump3.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    change |z| ≤ 1 / 2
    linarith)

/-- Explicit amplitude lower bound `A > 1.99` on the central box
`|x 0| ≤ 1/4 ∧ |x 1| ≤ 1/8 ∧ |x 3| < 1/16`. -/
lemma fingerAmplitude_gt_of_small_box {x : Euc 4}
    (hx0 : |x 0| ≤ 1 / 4) (hx1 : |x 1| ≤ 1 / 8) (hx3 : |x 3| < 1 / 16) :
    (199 / 100 : ℝ) < DiffTop.fingerAmplitude x := by
  unfold DiffTop.fingerAmplitude
  rw [fingerBump3_eq_one_of_abs_lt hx3, mul_one]
  have hx0sq : x 0 ^ 2 ≤ 1 / 16 := by nlinarith [(abs_le.mp hx0).1, (abs_le.mp hx0).2]
  have hx1sq : x 1 ^ 2 ≤ 1 / 64 := by nlinarith [(abs_le.mp hx1).1, (abs_le.mp hx1).2]
  have hst := Real.smoothTransition.monotone (show (59 / 64 : ℝ) ≤ 1 - (x 0 ^ 2 + x 1 ^ 2) by
    linarith)
  linarith [smoothTransition_59_64_gt]

/-- Explicit `x₂`-height lower bound `> 1.9 > 13/8` on the central box when `fingerBump2 ≥ 99/100`
on `[-δ, 2]`. -/
lemma fingerIsotopy_one_coord2_gt_of_small_box {x : Euc 4} {δ : ℝ}
    (hδ : δ ≤ 1 / 16) (hx0 : |x 0| ≤ 1 / 4) (hx1 : |x 1| ≤ 1 / 8)
    (hx2 : -δ < x 2) (hx3 : |x 3| < 1 / 16)
    (hb2 : ∀ z ∈ Set.Icc (-δ) 2, (99 / 100 : ℝ) ≤ DiffTop.fingerBump2 z) :
    (19 / 10 : ℝ) < (DiffTop.fingerIsotopy.homeo 1 x) 2 := by
  have hA := fingerAmplitude_gt_of_small_box hx0 hx1 hx3
  have hmin := fingerIsotopy_one_coord2_ge_min (le_of_lt hx2) hb2
  have h1 : (19 / 10 : ℝ) < min 2 (x 2 + (99 / 100) * DiffTop.fingerAmplitude x) :=
    lt_min (by norm_num) (by linarith)
  exact lt_of_lt_of_le h1 hmin

/-! ## Section 5: Core Margin Theorem `‖u(Θ⁻¹ y)‖ > 3`, Tube Disjointness & Outer-Collar Inclusion -/

/-- Master real-analysis margin estimate for finger-pushed thin sheets:
for ANY `δ ≤ 1/16` such that `fingerBump2 ≥ 99/100` on `[-δ, 2]`, every point `x` with
`-δ < x 2` and `|x 3| < 1/16` maps under `fingerIsotopy.homeo 1` to `y` with
`3 < ‖u(Θ⁻¹ y)‖`. -/
theorem fingerIsotopy_one_norm_u_gt_three {x : Euc 4} {δ : ℝ}
    (hδ : δ ≤ 1 / 16) (hx2 : -δ < x 2) (hx3 : |x 3| < 1 / 16)
    (hb2 : ∀ z ∈ Set.Icc (-δ) 2, (99 / 100 : ℝ) ≤ DiffTop.fingerBump2 z) :
    3 < ‖(Outer.euc4HomeoEuc2ProdEuc2
      (twistedWhitneyModelThin.symm (DiffTop.fingerIsotopy.homeo 1 x))).1‖ := by
  set y : Euc 4 := DiffTop.fingerIsotopy.homeo 1 x
  have hy0 : y 0 = x 0 := fingerIsotopy_coord0 1 x
  have hy1 : y 1 = x 1 := fingerIsotopy_coord1 1 x
  have hy2_ge : x 2 ≤ y 2 := fingerIsotopy_coord2_ge_init zero_le_one x
  have hsq : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ ^ 2 =
      (8 * y 1) ^ 2 + (8 * (y 2 - twistedHeightThin (y 0))) ^ 2 :=
    norm_u_twistedWhitneyModelThin_symm_sq y
  suffices h9 : (9 : ℝ) < (8 * y 1) ^ 2 + (8 * (y 2 - twistedHeightThin (y 0))) ^ 2 by
    have hnn : 0 ≤ ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ :=
      norm_nonneg _
    nlinarith
  -- Case 1: |y 1| > 3/8 ⇒ (8 * y 1)² > 9 immediately.
  by_cases h1_hi : (3 / 8 : ℝ) < |y 1|
  · have h8y1 : (9 : ℝ) < (8 * y 1) ^ 2 := by
      have habs : (3 : ℝ) < |8 * y 1| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith
      nlinarith [sq_abs (8 * y 1)]
    nlinarith [sq_nonneg (8 * (y 2 - twistedHeightThin (y 0)))]
  -- Case 2: |y 0| ≥ 1/4 ⇒ twistedHeightThin (y 0) = -1, while y 2 ≥ x 2 > -1/16.
  by_cases h0_hi : (1 / 4 : ℝ) ≤ |y 0|
  · have hz : twistedHeightThin (y 0) = -1 := twistedHeightThin_eq_neg_one_of_abs_ge h0_hi
    rw [hz]
    have hdiff : (15 / 16 : ℝ) < y 2 - -1 := by linarith
    nlinarith [sq_nonneg (8 * y 1)]
  -- Remaining cases: |y 0| < 1/4 and |y 1| ≤ 3/8.
  push Not at h1_hi h0_hi
  have hx0sq : x 0 ^ 2 < 1 / 16 := by
    rw [← hy0]
    nlinarith [(abs_lt.mp h0_hi).1, (abs_lt.mp h0_hi).2]
  have hb3 : DiffTop.fingerBump3 (x 3) = 1 := fingerBump3_eq_one_of_abs_lt hx3
  have hz_le : twistedHeightThin (y 0) ≤ 3 / 2 := twistedHeightThin_le_three_halves (y 0)
  have hmin := fingerIsotopy_one_coord2_ge_min (le_of_lt hx2) hb2
  -- Case 3: 5/16 ≤ |y 1| ≤ 3/8 ⇒ both (8 * y 1)² ≥ 25/4 and (8 * (y 2 - z))² > (19/10)².
  by_cases h1_mid : (5 / 16 : ℝ) ≤ |y 1|
  · have hx1sq : x 1 ^ 2 ≤ 9 / 64 := by
      rw [← hy1]
      nlinarith [(abs_le.mp h1_hi).1, (abs_le.mp h1_hi).2]
    have hA : (20 / 11 : ℝ) < DiffTop.fingerAmplitude x := by
      unfold DiffTop.fingerAmplitude
      rw [hb3, mul_one]
      have hst := Real.smoothTransition.monotone
        (show (3 / 4 : ℝ) ≤ 1 - (x 0 ^ 2 + x 1 ^ 2) by linarith)
      linarith [smoothTransition_three_fourths_gt]
    have hy2_gt : (139 / 80 : ℝ) < y 2 :=
      lt_of_lt_of_le (lt_min (by norm_num) (by linarith)) hmin
    have hdiff : (19 / 10 : ℝ) < 8 * (y 2 - twistedHeightThin (y 0)) := by linarith
    have h8y1 : (25 / 4 : ℝ) ≤ (8 * y 1) ^ 2 := by
      have habs : (5 / 2 : ℝ) ≤ |8 * y 1| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        linarith
      nlinarith [sq_abs (8 * y 1)]
    nlinarith
  -- Case 4: |y 1| < 5/16 ⇒ 1 - (x 0² + x 1²) > 13/16 ⇒ y 2 > 15/8 ⇒ 8 * (y 2 - z) > 3.
  · push Not at h1_mid
    have hx1sq : x 1 ^ 2 < 25 / 256 := by
      rw [← hy1]
      nlinarith [(abs_lt.mp h1_mid).1, (abs_lt.mp h1_mid).2]
    have hA : (100 / 51 : ℝ) < DiffTop.fingerAmplitude x := by
      unfold DiffTop.fingerAmplitude
      rw [hb3, mul_one]
      have hst := Real.smoothTransition.monotone
        (show (13 / 16 : ℝ) ≤ 1 - (x 0 ^ 2 + x 1 ^ 2) by linarith)
      linarith [smoothTransition_thirteen_sixteenths_gt]
    have hy2_gt : (15 / 8 : ℝ) < y 2 :=
      lt_of_lt_of_le (lt_min (by norm_num) (by linarith)) hmin
    have hdiff : (3 : ℝ) < 8 * (y 2 - twistedHeightThin (y 0)) := by linarith
    nlinarith [sq_nonneg (8 * y 1)]

/-! ### 5.1 Unconditional Theorems for `thinModelSheetB` -/

/-- On `thinModelSheetB`, `‖u(Θ⁻¹ y)‖ > 7/2 = 3.5` unconditionally. -/
theorem thinModelSheetB_norm_u_gt_seven_halves {y : Euc 4} (hy : y ∈ thinModelSheetB) :
    (7 / 2 : ℝ) < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ := by
  have hz : twistedHeightThin (y 0) = 3 / 2 :=
    twistedHeightThin_eq_three_halves_of_abs_le (by linarith [hy.1])
  have hy2 : y 2 < 17 / 16 := by linarith [(abs_lt.mp hy.2).2]
  have hsq := norm_u_twistedWhitneyModelThin_symm_sq y
  rw [hz] at hsq
  have hdiff : (7 / 2 : ℝ) < 8 * (3 / 2 - y 2) := by linarith
  have hnn : 0 ≤ ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ :=
    norm_nonneg _
  nlinarith [sq_nonneg (8 * y 1)]

/-- On `thinModelSheetB`, `‖u(Θ⁻¹ y)‖ > 3` unconditionally. -/
theorem thinModelSheetB_norm_u_gt_three {y : Euc 4} (hy : y ∈ thinModelSheetB) :
    3 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ := by
  linarith [thinModelSheetB_norm_u_gt_seven_halves hy]

/-- `thinModelSheetB` is unconditionally disjoint from `twistedCoreTube`. -/
theorem thinModelSheetB_disjoint_twistedTube :
    Disjoint thinModelSheetB twistedCoreTube := by
  rw [Set.disjoint_left]
  intro y hyB hyT
  have hgt : 3 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ :=
    thinModelSheetB_norm_u_gt_three hyB
  have hle : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ ≤ 1 := hyT
  linarith

theorem thinModelSheetB_subset_twistedCollarDomain :
    Metric.ball (0 : Euc 4) 4 ∩ thinModelSheetB ⊆ twistedCollarDomain := by
  rintro y ⟨hball, hyB⟩
  exact ⟨hball, (by linarith [thinModelSheetB_norm_u_gt_three hyB] :
    1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖)⟩

/-! ### 5.2 Unconditional Theorems for `thinModelSheetA'Open` & `thinModelSheetA'Nonneg` -/

/-- On the open thin sheet `thinModelSheetA'Open`, `‖u(Θ⁻¹ y)‖ > 3` unconditionally. -/
theorem thinModelSheetA'Open_norm_u_gt_three {y : Euc 4} (hy : y ∈ thinModelSheetA'Open) :
    3 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ := by
  rcases hy with ⟨x, hx, rfl⟩
  exact fingerIsotopy_one_norm_u_gt_three thinSheetARadius_le_one_sixteenth
    (abs_lt.mp hx.1).1 hx.2 (fun z hz => fingerBump2_ge_of_mem_thinSheetARadius hz)

/-- `thinModelSheetA'Open` is unconditionally disjoint from `twistedCoreTube`. -/
theorem thinModelSheetA'Open_disjoint_twistedTube :
    Disjoint thinModelSheetA'Open twistedCoreTube := by
  rw [Set.disjoint_left]
  intro y hyA hyT
  have hgt := thinModelSheetA'Open_norm_u_gt_three hyA
  have hle : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ ≤ 1 := hyT
  linarith

/-- On `thinModelSheetA'Open ∪ thinModelSheetB`, `‖u(Θ⁻¹ y)‖ > 3` unconditionally. -/
theorem thinSheetsOpen_norm_u_gt_three {y : Euc 4}
    (hy : y ∈ thinModelSheetA'Open ∪ thinModelSheetB) :
    3 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ := by
  rcases hy with hyA | hyB
  · exact thinModelSheetA'Open_norm_u_gt_three hyA
  · exact thinModelSheetB_norm_u_gt_three hyB

/-- Unconditional collar-domain inclusion for `thinModelSheetA'Open ∪ thinModelSheetB`
(with actual margin `‖u(Θ⁻¹ y)‖ > 3 > 1`). -/
theorem thinSheetsOpen_subset_twistedCollarDomain :
    Metric.ball (0 : Euc 4) 4 ∩ (thinModelSheetA'Open ∪ thinModelSheetB) ⊆ twistedCollarDomain := by
  rintro y ⟨hball, hy⟩
  exact ⟨hball, (by linarith [thinSheetsOpen_norm_u_gt_three hy] :
    1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖)⟩

/-- On the positive-side fixed-`1/16` sheet `thinModelSheetA'Nonneg`, `‖u(Θ⁻¹ y)‖ > 3`
unconditionally (zero assumptions on `fingerBump2`). -/
theorem thinModelSheetA'Nonneg_norm_u_gt_three {y : Euc 4} (hy : y ∈ thinModelSheetA'Nonneg) :
    3 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ := by
  rcases hy with ⟨x, ⟨hx2_nn, _, hx3⟩, rfl⟩
  have hlt : -thinSheetARadius < x 2 := by linarith [thinSheetARadius_pos]
  exact fingerIsotopy_one_norm_u_gt_three thinSheetARadius_le_one_sixteenth hlt hx3
    (fun z hz => fingerBump2_ge_of_mem_thinSheetARadius hz)

/-- `thinModelSheetA'Nonneg` is unconditionally disjoint from `twistedCoreTube`. -/
theorem thinModelSheetA'Nonneg_disjoint_twistedTube :
    Disjoint thinModelSheetA'Nonneg twistedCoreTube := by
  rw [Set.disjoint_left]
  intro y hyA hyT
  have hgt := thinModelSheetA'Nonneg_norm_u_gt_three hyA
  have hle : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ ≤ 1 := hyT
  linarith

/-! ### 5.3 Handle-Coordinate Outer-Half Inclusion & Disjointness from `W_int` and `outerCollarInnerOpen` -/

/-- In handle coordinates `Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y)`
(i.e. `(Outer.euc4HomeoHandleInterior (twistedWhitneyModelThin.symm y)).1`), every point of
`thinModelSheetA'Open ∪ thinModelSheetB` satisfies `‖u_handle‖ > 3/4 > 1/2`. -/
theorem thinSheetsOpen_handle_norm_gt_three_quarters {y : Euc 4}
    (hy : y ∈ thinModelSheetA'Open ∪ thinModelSheetB) :
    (3 / 4 : ℝ) < ‖(Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y)).1.1‖ :=
  handle_u_norm_gt_three_quarters_of_three_lt (thinSheetsOpen_norm_u_gt_three hy)

theorem thinSheetsOpen_handle_norm_gt_half {y : Euc 4}
    (hy : y ∈ thinModelSheetA'Open ∪ thinModelSheetB) :
    (1 / 2 : ℝ) < ‖(Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y)).1.1‖ := by
  linarith [thinSheetsOpen_handle_norm_gt_three_quarters hy]

/-- Every point `y ∈ thinModelSheetA'Open ∪ thinModelSheetB` maps under
`Outer.euc4ToHandleInterior ∘ twistedWhitneyModelThin.symm` into `outerCollarOuterHalf`,
strictly avoiding BOTH `outerCollarInnerOpen` AND `{p : StandardHandle | ‖(p.1 : Euc 2)‖ ≤ 1/2}`. -/
theorem thinSheetsOpen_mem_outerCollarOuterHalf {y : Euc 4}
    (hy : y ∈ thinModelSheetA'Open ∪ thinModelSheetB) :
    let hmem : Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y) ∈ outerCollarAnnulus :=
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (thinSheetsOpen_handle_norm_gt_half hy).le
    (⟨Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y), hmem⟩ : outerCollarAnnulus) ∈
      outerCollarOuterHalf ∧
    (⟨Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y), hmem⟩ : outerCollarAnnulus) ∉
      outerCollarInnerOpen ∧
    ¬ (‖(Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y)).1.1‖ ≤ 1 / 2) := by
  have hgt := thinSheetsOpen_handle_norm_gt_half hy
  refine ⟨hgt, ?_, not_le.mpr hgt⟩
  intro hinner
  have hlt : ‖(Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y)).1.1‖ < 1 / 2 :=
    hinner.2.1
  linarith

/-- For ANY interior flat disc `W_int` and outer Whitney collar `C` satisfying the overlap-free
gluing disjointness `hOuter_disj`, the collar-chart image of `thinModelSheetA'Open ∪ thinModelSheetB`
is 100% disjoint from BOTH `Set.range W_int.map` AND `C.collarMap '' outerCollarInnerOpen`. -/
theorem thinSheetsOpen_collarMap_disjoint_W_int_and_innerOpen
    {M : Type} [MetricSpace M] {K K_int : Set M}
    {b_int : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (W_int : FlatFramedDiskEmbedding b_int)
    (C : OuterWhitneyCollar4D b_int b_full)
    (hOuter_disj : Disjoint (C.collarMap '' outerCollarOuterHalf) (Set.range W_int.map))
    {y : Euc 4} (hy : y ∈ thinModelSheetA'Open ∪ thinModelSheetB)
    (hmem : Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y) ∈ outerCollarAnnulus) :
    let q : outerCollarAnnulus :=
      ⟨Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y), hmem⟩
    C.collarMap q ∉ Set.range W_int.map ∧
      C.collarMap q ∉ C.collarMap '' outerCollarInnerOpen := by
  have hprops := thinSheetsOpen_mem_outerCollarOuterHalf hy
  let q : outerCollarAnnulus :=
    ⟨Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y), hmem⟩
  have hq_out : q ∈ outerCollarOuterHalf := hprops.1
  have hq_not_in : q ∉ outerCollarInnerOpen := hprops.2.1
  refine ⟨?_, ?_⟩
  · exact Set.disjoint_left.mp hOuter_disj ⟨q, hq_out, rfl⟩
  · rintro ⟨p, hp, hpeq⟩
    have hqp : p = q := C.isEmbedding.injective hpeq
    exact hq_not_in (hqp ▸ hp)

/-! ### 5.4 Fixed-`1/16` Parameterized Theorems for `thinModelSheetA'` -/

private lemma fingerBump2_ge_Icc_of_neg_part
    (hb2 : ∀ z ∈ Set.Icc (-(1 / 16) : ℝ) 0, (99 / 100 : ℝ) ≤ DiffTop.fingerBump2 z) :
    ∀ z ∈ Set.Icc (-(1 / 16) : ℝ) 2, (99 / 100 : ℝ) ≤ DiffTop.fingerBump2 z := by
  intro z hz
  by_cases hz0 : z ≤ 0
  · exact hb2 z ⟨hz.1, hz0⟩
  · have h1 : DiffTop.fingerBump2 z = 1 :=
      DiffTop.fingerBump2.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        change -(1 : ℝ) ≤ z - 1 ∧ z - 1 ≤ 1
        exact ⟨by linarith, by linarith [hz.2]⟩)
    rw [h1]
    norm_num

/-- Under the quantitative `fingerBump2` bound on `[-1/16, 0]` (verified for Mathlib's concrete
`ContDiffBumpBase.ofInnerProductSpace ℝ` in `ofInnerProductSpace_fingerBump2_ge`), every point
of the fixed-`1/16` `thinModelSheetA'` satisfies `‖u(Θ⁻¹ y)‖ > 3`. -/
theorem thinModelSheetA'_norm_u_gt_three_of_bump2
    (hb2 : ∀ z ∈ Set.Icc (-(1 / 16) : ℝ) 0, (99 / 100 : ℝ) ≤ DiffTop.fingerBump2 z)
    {y : Euc 4} (hy : y ∈ thinModelSheetA') :
    3 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ := by
  rcases hy with ⟨x, hx, rfl⟩
  exact fingerIsotopy_one_norm_u_gt_three le_rfl (abs_lt.mp hx.1).1 hx.2
    (fingerBump2_ge_Icc_of_neg_part hb2)

/-- Disjointness of fixed-`1/16` `thinModelSheetA'` from `twistedCoreTube` under `hb2`. -/
theorem thinModelSheetA'_disjoint_twistedTube_of_bump2
    (hb2 : ∀ z ∈ Set.Icc (-(1 / 16) : ℝ) 0, (99 / 100 : ℝ) ≤ DiffTop.fingerBump2 z) :
    Disjoint thinModelSheetA' twistedCoreTube := by
  rw [Set.disjoint_left]
  intro y hyA hyT
  have hgt := thinModelSheetA'_norm_u_gt_three_of_bump2 hb2 hyA
  have hle : ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖ ≤ 1 := hyT
  linarith

/-- Collar-domain inclusion for fixed-`1/16` `thinModelSheetA' ∪ thinModelSheetB` under `hb2`. -/
theorem thinSheets_subset_twistedCollarDomain_of_bump2
    (hb2 : ∀ z ∈ Set.Icc (-(1 / 16) : ℝ) 0, (99 / 100 : ℝ) ≤ DiffTop.fingerBump2 z) :
    Metric.ball (0 : Euc 4) 4 ∩ (thinModelSheetA' ∪ thinModelSheetB) ⊆ twistedCollarDomain := by
  rintro y ⟨hball, hyA | hyB⟩
  · exact ⟨hball, (by linarith [thinModelSheetA'_norm_u_gt_three_of_bump2 hb2 hyA] :
      1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖)⟩
  · exact ⟨hball, (by linarith [thinModelSheetB_norm_u_gt_three hyB] :
      1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModelThin.symm y)).1‖)⟩

/-- Handle outer-half margin `‖u_handle‖ > 3/4 > 1/2` for fixed-`1/16`
`thinModelSheetA' ∪ thinModelSheetB` under `hb2`. -/
theorem thinSheets_handle_norm_gt_three_quarters_of_bump2
    (hb2 : ∀ z ∈ Set.Icc (-(1 / 16) : ℝ) 0, (99 / 100 : ℝ) ≤ DiffTop.fingerBump2 z)
    {y : Euc 4} (hy : y ∈ thinModelSheetA' ∪ thinModelSheetB) :
    (3 / 4 : ℝ) < ‖(Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y)).1.1‖ := by
  rcases hy with hyA | hyB
  · exact handle_u_norm_gt_three_quarters_of_three_lt
      (thinModelSheetA'_norm_u_gt_three_of_bump2 hb2 hyA)
  · exact handle_u_norm_gt_three_quarters_of_three_lt
      (thinModelSheetB_norm_u_gt_three hyB)

/-- Disjointness from both `Set.range W_int.map` and `C.collarMap '' outerCollarInnerOpen` for
fixed-`1/16` `thinModelSheetA' ∪ thinModelSheetB` under `hb2`. -/
theorem thinSheets_collarMap_disjoint_W_int_and_innerOpen_of_bump2
    (hb2 : ∀ z ∈ Set.Icc (-(1 / 16) : ℝ) 0, (99 / 100 : ℝ) ≤ DiffTop.fingerBump2 z)
    {M : Type} [MetricSpace M] {K K_int : Set M}
    {b_int : FramedDiskBoundary M K_int} {b_full : FramedDiskBoundary M K}
    (W_int : FlatFramedDiskEmbedding b_int)
    (C : OuterWhitneyCollar4D b_int b_full)
    (hOuter_disj : Disjoint (C.collarMap '' outerCollarOuterHalf) (Set.range W_int.map))
    {y : Euc 4} (hy : y ∈ thinModelSheetA' ∪ thinModelSheetB)
    (hmem : Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y) ∈ outerCollarAnnulus) :
    let q : outerCollarAnnulus :=
      ⟨Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y), hmem⟩
    C.collarMap q ∉ Set.range W_int.map ∧
      C.collarMap q ∉ C.collarMap '' outerCollarInnerOpen := by
  have hgt : (1 / 2 : ℝ) < ‖(Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y)).1.1‖ := by
    linarith [thinSheets_handle_norm_gt_three_quarters_of_bump2 hb2 hy]
  let q : outerCollarAnnulus :=
    ⟨Outer.euc4ToHandleInterior (twistedWhitneyModelThin.symm y), hmem⟩
  have hq_out : q ∈ outerCollarOuterHalf := hgt
  have hq_not_in : q ∉ outerCollarInnerOpen := fun hin => by linarith [hin.2.1]
  refine ⟨?_, ?_⟩
  · exact Set.disjoint_left.mp hOuter_disj ⟨q, hq_out, rfl⟩
  · rintro ⟨p, hp, hpeq⟩
    have hqp : p = q := C.isEmbedding.injective hpeq
    exact hq_not_in (hqp ▸ hp)

#print axioms thinModelSheetB_norm_u_gt_three
#print axioms thinModelSheetB_disjoint_twistedTube
#print axioms thinModelSheetB_subset_twistedCollarDomain
#print axioms thinModelSheetA'Open_norm_u_gt_three
#print axioms thinModelSheetA'Open_disjoint_twistedTube
#print axioms thinSheetsOpen_norm_u_gt_three
#print axioms thinSheetsOpen_subset_twistedCollarDomain
#print axioms thinModelSheetA'Nonneg_norm_u_gt_three
#print axioms thinModelSheetA'Nonneg_disjoint_twistedTube
#print axioms thinSheetsOpen_handle_norm_gt_three_quarters
#print axioms thinSheetsOpen_handle_norm_gt_half
#print axioms thinSheetsOpen_mem_outerCollarOuterHalf
#print axioms thinSheetsOpen_collarMap_disjoint_W_int_and_innerOpen
#print axioms thinModelSheetA'_norm_u_gt_three_of_bump2
#print axioms thinModelSheetA'_disjoint_twistedTube_of_bump2
#print axioms thinSheets_subset_twistedCollarDomain_of_bump2
#print axioms thinSheets_handle_norm_gt_three_quarters_of_bump2
#print axioms thinSheets_collarMap_disjoint_W_int_and_innerOpen_of_bump2

end Poincare4DModern.Core
