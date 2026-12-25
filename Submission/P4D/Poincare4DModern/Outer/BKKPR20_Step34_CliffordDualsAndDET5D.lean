import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D
import Submission.P4D.Poincare4DModern.DiffTop.PunctureOneConnected4D
import Submission.P4D.Poincare4DModern.Core.TwoScaleDETInterface4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16UnconditionalProp16_1And16_2
import Submission.P4D.Poincare4DModern.Core.BKKPR16_17UnconditionalPipeline4D
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleTrading5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step5_GeometricCancelToProduct5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelUnconditionalCancel5D
import Submission.P4D.Poincare4DModern.Outer.UnconditionalCappedCylinderProduct5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Theorem 20.1 Steps 3–4: Codimension-3 Collar Avoidance, Framed `π₁`-Negligible Duals,
Ellipsoid-Tubed Whitney Duals, and Purely Topological Geometric Transversality on `M_{5/2}`
(Behrens–Kalmár–Kim–Powell–Ray 2021, Theorem 20.1 Steps 3–4, pp. 285–288; Freedman–Quinn §§7.6–7.7)

This module constructs the exact Donaldson-safe middle-level Steps 3–4 bridge feeding into
`ControlledHandleTrading5D.simultaneous_whitney_of_collar_glued_flat_discs` and
`BKKPR20_Step5_GeometricCancelToProduct5D.product_of_geometricCancelling23PairData_5d`:

1. **Part 1 — Zero-Sard Codimension-3 Outer-Whitney-Collar Avoidance (`M \ ⋃_k col_k`)**:
   - Exact star-shaped gauge `q3Gauge : Euc 3 → ℝ` and homeomorphism `whitneyCollarTubeHomeo`
     identifying `whitneyModelOuterCollar` identically with `S¹ × Q3Closed 1` inside an open
     thickened tube `S¹ × Q3Open (1 + 1/64)`.
   - Cubic moment curve `u ↦ (u, u², u³)` in `ℝ³` (`exists_mem_ball_not_mem_fin_affPlanes_3d`),
     Courant PL approximation `courantInterp3D` (reusing `PunctureOneConnected4D.courantHat2`),
     and explicit piecewise radial pushoff `pushOut3D` proving
     `exists_disc_avoid_codim3_circleTube_4d` and `exists_disc_avoid_codim3_circleTubes_4d`
     with **ZERO Sard theorem** and **ZERO smoothness** required!

2. **Part 2 — Universal Two-Scale `one_connected_compl_all` on `M \ (S ∪ T ∪ ⋃_k col_k)`**:
   - Chains tight loop filling (`hfill` at `δ_tiny := chainControlRadius δ 4 _`), Part 1
     codimension-3 collar avoidance, collar-glued `C^∞` approximation,
     `exists_rel_transverse_smooth_pert_2_4`, finite isolated crossings, meridional piping along
     path-connected punctured spheres `Σ λ \ (⋃ k, colCore k ∪ ⋃_{λ' ≠ λ} Σ λ')` into framed
     geometric duals `Σ̂ λ`, and `hasControlDiameter_of_three_step_loopFill` to unconditionally
     establish **`one_connected_compl_all`** for EVERY `ρ` with `δ ≤ chainControlRadius ρ 2 _`.

3. **Part 3 — BKKPR Steps 3–4 Assembly & Purely Topological Geometric Transversality**:
   - Explicit polynomial ellipsoid `modelEllipsoidSphere4D` in the model Whitney box chart:
     embedded, framed, disjoint from `whitneyModelOuterCollar` and `S_model`, meeting
     `whitneyInnerParam` in ONE orthogonal transverse point `(0, 3/2, 0, 0)`, and meeting
     `T_model` in TWO transverse opposite-sign points `(0, 2, ±3√3/2, 0)` (outside the collar!).
   - `mkTwoScaleGenuineSmoothCInfDETInput_of_bkkpr20_step34` and
     **`exists_geometric_transverse_isotopy_of_twoScaleDET`**: builds
     `TwoScaleGenuineSmoothCInfDETInput`, invokes `TwoScaleGenuineSmoothCInfDETStatement`,
     and glues via `simultaneous_whitney_of_collar_glued_flat_discs` +
     `InvarianceOfDomain4D.isOpenEmbedding_of_continuous_injective_manifold` (ZERO `∀ O, hB_charts O`,
     ZERO smooth structure on `W'`).

4. **Part 4 — Concrete Non-Vacuity Witnesses on `Euc 4`**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function Filter unitInterval MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-! ## Part 1 — Zero-Sard Codimension-3 Outer-Whitney-Collar Avoidance (`S¹ × Q³ ⊂ M⁴`) -/

section Part1Codim3CollarAvoidance

/-! ### Part 1A — Convex Cylinder Gauge `q3Gauge` on `Euc 3` & `whitneyCollarTubeHomeo` -/

/-- Exact cylinder norm `q3Gauge (y) = max(|y₀|, ‖(y₁, y₂)‖₂)` on `Euc 3`, whose closed unit ball
`{y | q3Gauge y ≤ 1}` is literally `[-1, 1] × ClosedD2`. -/
def q3Gauge (y : Euc 3) : ℝ :=
  max |y 0| (Real.sqrt (y 1 ^ 2 + y 2 ^ 2))

/-- Closed `q3Gauge`-cylinder of radius `R` in `Euc 3`. -/
abbrev Q3Closed (R : ℝ) : Set (Euc 3) := {y : Euc 3 | q3Gauge y ≤ R}

/-- Open `q3Gauge`-cylinder of radius `R` in `Euc 3`. -/
abbrev Q3Open (R : ℝ) : Set (Euc 3) := {y : Euc 3 | q3Gauge y < R}

lemma continuous_q3Gauge : Continuous q3Gauge :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).abs).max
    ((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).pow 2).add
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).pow 2)).sqrt)

lemma isClosed_Q3Closed (R : ℝ) : IsClosed (Q3Closed R) :=
  isClosed_le continuous_q3Gauge continuous_const

lemma isOpen_Q3Open (R : ℝ) : IsOpen (Q3Open R) :=
  isOpen_lt continuous_q3Gauge continuous_const

lemma q3Gauge_nonneg (y : Euc 3) : 0 ≤ q3Gauge y :=
  le_max_of_le_left (abs_nonneg _)

lemma q3Gauge_zero : q3Gauge 0 = 0 := by
  simp [q3Gauge]

lemma q3Gauge_neg (y : Euc 3) : q3Gauge (-y) = q3Gauge y := by
  simp only [q3Gauge, PiLp.neg_apply, abs_neg, neg_sq]

lemma q3Gauge_eq_zero_iff (y : Euc 3) : q3Gauge y = 0 ↔ y = 0 := by
  constructor
  · intro h
    have h0 : |y 0| ≤ 0 := (le_max_left _ _).trans h.le
    have h12 : Real.sqrt (y 1 ^ 2 + y 2 ^ 2) ≤ 0 := (le_max_right _ _).trans h.le
    have hy0 : y 0 = 0 := abs_nonpos_iff.mp h0
    have hsq : y 1 ^ 2 + y 2 ^ 2 = 0 := by
      have h1 : Real.sqrt (y 1 ^ 2 + y 2 ^ 2) = 0 := le_antisymm h12 (Real.sqrt_nonneg _)
      exact (Real.sqrt_eq_zero (by positivity)).mp h1
    have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
    have hy2 : y 2 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
    ext i; fin_cases i <;> simp [hy0, hy1, hy2]
  · rintro rfl; exact q3Gauge_zero

lemma q3Gauge_pos_of_ne_zero {y : Euc 3} (hy : y ≠ 0) : 0 < q3Gauge y :=
  lt_of_le_of_ne (q3Gauge_nonneg y) (Ne.symm fun h => hy ((q3Gauge_eq_zero_iff y).mp h))

lemma q3Gauge_smul {c : ℝ} (hc : 0 ≤ c) (y : Euc 3) : q3Gauge (c • y) = c * q3Gauge y := by
  unfold q3Gauge
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  have hsq : (c * y 1) ^ 2 + (c * y 2) ^ 2 = c ^ 2 * (y 1 ^ 2 + y 2 ^ 2) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, mul_max_of_nonneg _ _ hc]

lemma q3Gauge_add_le (y z : Euc 3) : q3Gauge (y + z) ≤ q3Gauge y + q3Gauge z := by
  unfold q3Gauge
  apply max_le
  · have h1 : |y 0 + z 0| ≤ |y 0| + |z 0| := abs_add_le _ _
    have h2 : |y 0| ≤ max |y 0| (Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) := le_max_left _ _
    have h3 : |z 0| ≤ max |z 0| (Real.sqrt (z 1 ^ 2 + z 2 ^ 2)) := le_max_left _ _
    simpa [PiLp.add_apply] using h1.trans (add_le_add h2 h3)
  · let uy : Euc 2 := WithLp.toLp 2 ![y 1, y 2]
    let uz : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
    have hny : ‖uy‖ = Real.sqrt (y 1 ^ 2 + y 2 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [uy, Real.norm_eq_abs]
    have hnz : ‖uz‖ = Real.sqrt (z 1 ^ 2 + z 2 ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [uz, Real.norm_eq_abs]
    have hnyz : ‖uy + uz‖ = Real.sqrt ((y 1 + z 1) ^ 2 + (y 2 + z 2) ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [uy, uz, Real.norm_eq_abs]
    have htri : Real.sqrt ((y 1 + z 1) ^ 2 + (y 2 + z 2) ^ 2) ≤
        Real.sqrt (y 1 ^ 2 + y 2 ^ 2) + Real.sqrt (z 1 ^ 2 + z 2 ^ 2) := by
      rw [← hnyz, ← hny, ← hnz]; exact norm_add_le uy uz
    have h2 : Real.sqrt (y 1 ^ 2 + y 2 ^ 2) ≤ max |y 0| (Real.sqrt (y 1 ^ 2 + y 2 ^ 2)) :=
      le_max_right _ _
    have h3 : Real.sqrt (z 1 ^ 2 + z 2 ^ 2) ≤ max |z 0| (Real.sqrt (z 1 ^ 2 + z 2 ^ 2)) :=
      le_max_right _ _
    simpa [PiLp.add_apply] using htri.trans (add_le_add h2 h3)

lemma q3Gauge_sub_le (y z : Euc 3) : q3Gauge y - q3Gauge z ≤ q3Gauge (y - z) := by
  have h := q3Gauge_add_le (y - z) z
  rw [sub_add_cancel] at h
  linarith

lemma q3Gauge_le_norm (y : Euc 3) : q3Gauge y ≤ ‖y‖ := by
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs]
  unfold q3Gauge
  apply max_le
  · have h0 : |y 0| ^ 2 ≤ ‖y‖ ^ 2 := by rw [sq_abs, hsq]; nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
    exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg y) h0
  · have h12 : Real.sqrt (y 1 ^ 2 + y 2 ^ 2) ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hsq]; nlinarith [sq_nonneg (y 0)]
    exact le_of_pow_le_pow_left₀ (by norm_num) (norm_nonneg y) h12

lemma norm_le_two_mul_q3Gauge (y : Euc 3) : ‖y‖ ≤ 2 * q3Gauge y := by
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs]
  have h0 : y 0 ^ 2 ≤ q3Gauge y ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have h12 : y 1 ^ 2 + y 2 ^ 2 ≤ q3Gauge y ^ 2 := by
    have hr := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right |y 0| (Real.sqrt (y 1 ^ 2 + y 2 ^ 2))) 2
    rwa [Real.sq_sqrt (by positivity)] at hr
  have hle : ‖y‖ ^ 2 ≤ (2 * q3Gauge y) ^ 2 := by nlinarith [sq_nonneg (q3Gauge y)]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by linarith [q3Gauge_nonneg y]) hle

lemma isCompact_Q3Closed (R : ℝ) : IsCompact (Q3Closed R) := by
  by_cases hR : 0 ≤ R
  · refine (isCompact_closedBall (0 : Euc 3) (2 * R)).of_isClosed_subset (isClosed_Q3Closed R) ?_
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_two_mul_q3Gauge y).trans (by linarith [show q3Gauge y ≤ R from hy])
  · have hEq : Q3Closed R = ∅ := by
      ext y; simp only [Q3Closed, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hy; linarith [q3Gauge_nonneg y]
    rw [hEq]; exact isCompact_empty

/-- Minkowski gauge of the shifted rectangle `[-3/2, 3/2] × [-9/2, 3/2]` centered at `(0, 3/2)`:
for any unit direction `θ : BoundaryS1` and `r > 0`, `(r * θ₀, 3/2 + r * θ₁) ∈ [-3/2, 3/2] × [-3, 3]`
iff `r * whitneyRecGauge θ ≤ 1`. -/
def whitneyRecGauge (θ : BoundaryS1) : ℝ :=
  max (|θ.1 0| / (3 / 2 : ℝ)) (max (θ.1 1 / (3 / 2 : ℝ)) (-(θ.1 1) / (9 / 2 : ℝ)))

lemma continuous_whitneyRecGauge : Continuous whitneyRecGauge :=
  (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp continuous_subtype_val).abs.div_const _).max
    ((((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val).div_const _).max
      ((((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp continuous_subtype_val).neg).div_const _))

lemma whitneyRecGauge_bounds (θ : BoundaryS1) :
    (1 / 9 : ℝ) ≤ whitneyRecGauge θ ∧ whitneyRecGauge θ ≤ 2 / 3 := by
  have hnorm : ‖(θ : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 θ
  have hsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have habs0 : |θ.1 0| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (θ.1 1)]
  have habs1 : |θ.1 1| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (θ.1 0)]
  constructor
  · by_cases h0 : (1 / 2 : ℝ) ≤ |θ.1 0|
    · exact (by linarith : (1 / 9 : ℝ) ≤ |θ.1 0| / (3 / 2)).trans (le_max_left _ _)
    · push Not at h0
      have h1sq : (3 / 4 : ℝ) < θ.1 1 ^ 2 := by
        have : θ.1 0 ^ 2 < 1 / 4 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (θ.1 0)]
        linarith
      by_cases h1p : 0 ≤ θ.1 1
      · have h1 : (1 / 2 : ℝ) ≤ θ.1 1 := by nlinarith
        exact ((by linarith : (1 / 9 : ℝ) ≤ θ.1 1 / (3 / 2)).trans (le_max_left _ _)).trans
          (le_max_right _ _)
      · push Not at h1p
        have h1 : (1 / 2 : ℝ) ≤ -(θ.1 1) := by nlinarith
        exact ((by linarith : (1 / 9 : ℝ) ≤ -(θ.1 1) / (9 / 2)).trans (le_max_right _ _)).trans
          (le_max_right _ _)
  · unfold whitneyRecGauge
    refine max_le (by linarith) (max_le ?_ ?_)
    · linarith [(abs_le.mp habs1).2]
    · linarith [(abs_le.mp habs1).1]

/-- Outer ray radius `rOut θ = 1 / whitneyRecGauge θ ∈ [3/2, 9]` from `(0, 3/2)` to `∂([-3/2, 3/2] × [-3, 3])`. -/
def whitneyROut (θ : BoundaryS1) : ℝ := 1 / whitneyRecGauge θ

lemma continuous_whitneyROut : Continuous whitneyROut :=
  continuous_const.div continuous_whitneyRecGauge fun θ => by
    linarith [(whitneyRecGauge_bounds θ).1]

lemma whitneyROut_bounds (θ : BoundaryS1) : (3 / 2 : ℝ) ≤ whitneyROut θ ∧ whitneyROut θ ≤ 9 := by
  obtain ⟨hlo, hhi⟩ := whitneyRecGauge_bounds θ
  have hgpos : 0 < whitneyRecGauge θ := by linarith
  unfold whitneyROut
  constructor
  · rw [le_div_iff₀ hgpos]; linarith
  · rw [div_le_iff₀ hgpos]; linarith

/-- Explicit radius function `r(θ, s) = (1/8 + rOut θ)/2 + s * (rOut θ - 1/8)/2` sending
`s = -1 ↦ 1/8` and `s = 1 ↦ rOut θ` (strictly positive on `|s| ≤ 1 + 1/64`!). -/
def whitneyCollarRad (θ : BoundaryS1) (s : ℝ) : ℝ :=
  (1 / 8 + whitneyROut θ) / 2 + s * ((whitneyROut θ - 1 / 8) / 2)

lemma whitneyCollarRad_pos {θ : BoundaryS1} {s : ℝ} (hs : -(1 + 1 / 64 : ℝ) ≤ s) :
    0 < whitneyCollarRad θ s := by
  obtain ⟨hlo, hhi⟩ := whitneyROut_bounds θ
  unfold whitneyCollarRad
  have h1 : (0 : ℝ) < (whitneyROut θ - 1 / 8) / 2 := by linarith
  have h2 : (whitneyROut θ - 1 / 8) / 2 ≤ 9 / 2 := by linarith
  nlinarith

/-- Explicit tube parametrization `S¹ × Euc 3 → Euc 4` mapping `S¹ × Q3Closed 1` bijectively onto
`whitneyModelOuterCollar`, and extending as a homeomorphism on `S¹ × Q3Closed (1 + 1/64)`! -/
def whitneyCollarTubeParam (p : BoundaryS1 × Euc 3) : Euc 4 :=
  let r := whitneyCollarRad p.1 (p.2 0)
  WithLp.toLp 2 ![r * p.1.1 0, 3 / 2 + r * p.1.1 1, p.2 1, p.2 2]

lemma continuous_whitneyCollarTubeParam : Continuous whitneyCollarTubeParam := by
  have hrad : Continuous (fun p : BoundaryS1 × Euc 3 => whitneyCollarRad p.1 (p.2 0)) := by
    unfold whitneyCollarRad
    exact ((continuous_const.add (continuous_whitneyROut.comp continuous_fst)).div_const 2).add
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp continuous_snd).mul
        (((continuous_whitneyROut.comp continuous_fst).sub continuous_const).div_const 2))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hrad.mul ((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst))
  · exact continuous_const.add
      (hrad.mul ((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_fst)))
  · exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd
  · exact (PiLp.continuous_apply 2 _ 2).comp continuous_snd

lemma whitneyCollarTubeParam_injOn :
    Set.InjOn whitneyCollarTubeParam (Set.univ ×ˢ Q3Closed (1 + 1 / 64)) := by
  rintro ⟨θ₁, y₁⟩ ⟨_, hy₁⟩ ⟨θ₂, y₂⟩ ⟨_, hy₂⟩ hEq
  have h0 : whitneyCollarRad θ₁ (y₁ 0) * θ₁.1 0 = whitneyCollarRad θ₂ (y₂ 0) * θ₂.1 0 :=
    congrArg (fun z : Euc 4 => z 0) hEq
  have h1 : 3 / 2 + whitneyCollarRad θ₁ (y₁ 0) * θ₁.1 1 =
      3 / 2 + whitneyCollarRad θ₂ (y₂ 0) * θ₂.1 1 :=
    congrArg (fun z : Euc 4 => z 1) hEq
  have h1' : whitneyCollarRad θ₁ (y₁ 0) * θ₁.1 1 = whitneyCollarRad θ₂ (y₂ 0) * θ₂.1 1 := by linarith
  have h2 : y₁ 1 = y₂ 1 := congrArg (fun z : Euc 4 => z 2) hEq
  have h3 : y₁ 2 = y₂ 2 := congrArg (fun z : Euc 4 => z 3) hEq
  have hy₁0 : -(1 + 1 / 64 : ℝ) ≤ y₁ 0 := (abs_le.mp ((le_max_left _ _).trans hy₁)).1
  have hy₂0 : -(1 + 1 / 64 : ℝ) ≤ y₂ 0 := (abs_le.mp ((le_max_left _ _).trans hy₂)).1
  have hr₁ : 0 < whitneyCollarRad θ₁ (y₁ 0) := whitneyCollarRad_pos hy₁0
  have hr₂ : 0 < whitneyCollarRad θ₂ (y₂ 0) := whitneyCollarRad_pos hy₂0
  have hsq₁ : θ₁.1 0 ^ 2 + θ₁.1 1 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (norm_eq_one_of_boundaryS1 θ₁)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hsq₂ : θ₂.1 0 ^ 2 + θ₂.1 1 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (norm_eq_one_of_boundaryS1 θ₂)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hr_sq : whitneyCollarRad θ₁ (y₁ 0) ^ 2 = whitneyCollarRad θ₂ (y₂ 0) ^ 2 := by
    calc whitneyCollarRad θ₁ (y₁ 0) ^ 2
        = (whitneyCollarRad θ₁ (y₁ 0) * θ₁.1 0) ^ 2 + (whitneyCollarRad θ₁ (y₁ 0) * θ₁.1 1) ^ 2 := by
          nlinarith [hsq₁]
      _ = (whitneyCollarRad θ₂ (y₂ 0) * θ₂.1 0) ^ 2 + (whitneyCollarRad θ₂ (y₂ 0) * θ₂.1 1) ^ 2 := by
          rw [h0, h1']
      _ = whitneyCollarRad θ₂ (y₂ 0) ^ 2 := by nlinarith [hsq₂]
  have hr_eq : whitneyCollarRad θ₁ (y₁ 0) = whitneyCollarRad θ₂ (y₂ 0) := by nlinarith
  have hθ_eq : θ₁ = θ₂ := by
    apply Subtype.ext; ext i; fin_cases i
    · exact mul_left_cancel₀ hr₁.ne' (by change whitneyCollarRad θ₁ (y₁ 0) * θ₁.1 0 = whitneyCollarRad θ₁ (y₁ 0) * θ₂.1 0; rw [h0, hr_eq])
    · exact mul_left_cancel₀ hr₁.ne' (by change whitneyCollarRad θ₁ (y₁ 0) * θ₁.1 1 = whitneyCollarRad θ₁ (y₁ 0) * θ₂.1 1; rw [h1', hr_eq])
  subst hθ_eq
  have hy0_eq : y₁ 0 = y₂ 0 := by
    unfold whitneyCollarRad at hr_eq
    have hhalf : 0 < (whitneyROut θ₁ - 1 / 8) / 2 := by linarith [(whitneyROut_bounds θ₁).1]
    nlinarith
  exact Prod.ext rfl (by ext i; fin_cases i <;> assumption)

/-- **Exact Geometric Identification**: `whitneyCollarTubeParam '' (Set.univ ×ˢ Q3Closed 1)` equals
`whitneyModelOuterCollar` identically! -/
theorem whitneyCollarTubeParam_image_Q3Closed_one :
    whitneyCollarTubeParam '' (Set.univ ×ˢ Q3Closed 1) = whitneyModelOuterCollar := by
  ext x
  constructor
  · rintro ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩
    have hy0 : |y 0| ≤ 1 := (le_max_left _ _).trans hy
    have hy12 : Real.sqrt (y 1 ^ 2 + y 2 ^ 2) ≤ 1 := (le_max_right _ _).trans hy
    have hy12_sq : y 1 ^ 2 + y 2 ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy12 2
      rwa [Real.sq_sqrt (by positivity), one_pow] at this
    have hrad_lo : (1 / 8 : ℝ) ≤ whitneyCollarRad θ (y 0) := by
      unfold whitneyCollarRad
      have h1 : (0 : ℝ) ≤ (whitneyROut θ - 1 / 8) / 2 := by linarith [(whitneyROut_bounds θ).1]
      nlinarith [(abs_le.mp hy0).1]
    have hrad_hi : whitneyCollarRad θ (y 0) ≤ whitneyROut θ := by
      unfold whitneyCollarRad
      have h1 : (0 : ℝ) ≤ (whitneyROut θ - 1 / 8) / 2 := by linarith [(whitneyROut_bounds θ).1]
      nlinarith [(abs_le.mp hy0).2]
    have hgpos : 0 < whitneyRecGauge θ := by linarith [(whitneyRecGauge_bounds θ).1]
    have hrg : whitneyCollarRad θ (y 0) * whitneyRecGauge θ ≤ 1 := by
      calc whitneyCollarRad θ (y 0) * whitneyRecGauge θ
          ≤ whitneyROut θ * whitneyRecGauge θ := mul_le_mul_of_nonneg_right hrad_hi hgpos.le
        _ = 1 := by unfold whitneyROut; field_simp [hgpos.ne']
    have hsqθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (norm_eq_one_of_boundaryS1 θ)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · change |whitneyCollarRad θ (y 0) * θ.1 0| ≤ 3 / 2
      rw [abs_mul, abs_of_nonneg (by linarith)]
      have hle : |θ.1 0| / (3 / 2) ≤ whitneyRecGauge θ := le_max_left _ _
      nlinarith
    · change |3 / 2 + whitneyCollarRad θ (y 0) * θ.1 1| ≤ 3
      rw [abs_le]
      have hle1 : θ.1 1 / (3 / 2) ≤ whitneyRecGauge θ := (le_max_left _ _).trans (le_max_right _ _)
      have hle2 : -(θ.1 1) / (9 / 2) ≤ whitneyRecGauge θ := (le_max_right _ _).trans (le_max_right _ _)
      constructor <;> nlinarith
    · simpa [whitneyCollarTubeParam] using hy12_sq
    · change (1 / 8 : ℝ) ^ 2 ≤ (whitneyCollarRad θ (y 0) * θ.1 0) ^ 2 +
        (3 / 2 + whitneyCollarRad θ (y 0) * θ.1 1 - 3 / 2) ^ 2
      have hEq : (whitneyCollarRad θ (y 0) * θ.1 0) ^ 2 +
          (3 / 2 + whitneyCollarRad θ (y 0) * θ.1 1 - 3 / 2) ^ 2 =
          whitneyCollarRad θ (y 0) ^ 2 := by nlinarith [hsqθ]
      rw [hEq]; nlinarith
  · rintro ⟨⟨hx0, hx1, hx23⟩, hrad2⟩
    let r : ℝ := Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2)
    have hr_ge : (1 / 8 : ℝ) ≤ r := by
      have h1 : Real.sqrt ((1 / 8 : ℝ) ^ 2) ≤ r := Real.sqrt_le_sqrt hrad2
      rwa [Real.sqrt_sq (by norm_num)] at h1
    have hr_pos : 0 < r := by linarith
    have hr_sq : r ^ 2 = x 0 ^ 2 + (x 1 - 3 / 2) ^ 2 := Real.sq_sqrt (by positivity)
    let θ : BoundaryS1 := ⟨WithLp.toLp 2 ![x 0 / r, (x 1 - 3 / 2) / r], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (x 0 / r) ^ 2 + ((x 1 - 3 / 2) / r) ^ 2 = 1 := by
        field_simp [hr_pos.ne']; linarith [hr_sq]
      rw [h1, Real.sqrt_one]⟩
    have hr_le_out : r ≤ whitneyROut θ := by
      have hgpos : 0 < whitneyRecGauge θ := by linarith [(whitneyRecGauge_bounds θ).1]
      unfold whitneyROut
      rw [le_div_iff₀ hgpos]
      unfold whitneyRecGauge
      have h1 : r * (|θ.1 0| / (3 / 2)) ≤ 1 := by
        change r * (|x 0 / r| / (3 / 2)) ≤ 1
        rw [abs_div, abs_of_pos hr_pos]
        field_simp [hr_pos.ne']; linarith
      have h2 : r * (θ.1 1 / (3 / 2)) ≤ 1 := by
        change r * (((x 1 - 3 / 2) / r) / (3 / 2)) ≤ 1
        field_simp [hr_pos.ne']; linarith [(abs_le.mp hx1).2]
      have h3 : r * (-(θ.1 1) / (9 / 2)) ≤ 1 := by
        change r * (-((x 1 - 3 / 2) / r) / (9 / 2)) ≤ 1
        field_simp [hr_pos.ne']; linarith [(abs_le.mp hx1).1]
      rw [mul_max_of_nonneg _ _ hr_pos.le, mul_max_of_nonneg _ _ hr_pos.le]
      exact max_le h1 (max_le h2 h3)
    have hhalf_pos : 0 < (whitneyROut θ - 1 / 8) / 2 := by linarith [(whitneyROut_bounds θ).1]
    let s : ℝ := (r - (1 / 8 + whitneyROut θ) / 2) / ((whitneyROut θ - 1 / 8) / 2)
    have hs_abs : |s| ≤ 1 := by
      rw [abs_le]
      dsimp only [s]
      rw [le_div_iff₀ hhalf_pos, div_le_iff₀ hhalf_pos]
      constructor <;> linarith
    let y : Euc 3 := WithLp.toLp 2 ![s, x 2, x 3]
    have hy_mem : y ∈ Q3Closed 1 := by
      change max |s| (Real.sqrt (x 2 ^ 2 + x 3 ^ 2)) ≤ 1
      apply max_le hs_abs
      have := Real.sqrt_le_sqrt hx23
      rwa [Real.sqrt_one] at this
    refine ⟨(θ, y), ⟨trivial, hy_mem⟩, ?_⟩
    have hrad_eq : whitneyCollarRad θ (y 0) = r := by
      change (1 / 8 + whitneyROut θ) / 2 + s * ((whitneyROut θ - 1 / 8) / 2) = r
      dsimp only [s]; rw [div_mul_cancel₀ _ hhalf_pos.ne']; ring
    ext i; fin_cases i
    · change whitneyCollarRad θ (y 0) * (x 0 / r) = x 0
      rw [hrad_eq]; field_simp [hr_pos.ne']
    · change 3 / 2 + whitneyCollarRad θ (y 0) * ((x 1 - 3 / 2) / r) = x 1
      rw [hrad_eq]; field_simp [hr_pos.ne']; ring
    · rfl
    · rfl

/-- Open thickened outer Whitney collar `whitneyCollarTubeParam '' (S¹ × Q3Open (1 + 1/64))` in `Euc 4`. -/
def whitneyModelOuterThickOpen : Set (Euc 4) :=
  whitneyCollarTubeParam '' (Set.univ ×ˢ Q3Open (1 + 1 / 64))

lemma isOpen_whitneyModelOuterThickOpen : IsOpen whitneyModelOuterThickOpen := by
  -- Use 4D Invariance of Domain on `S¹ × Q3Open (1 + 1/64)` via local stereographic/angle charts,
  -- OR directly via the explicit continuous inverse `(x₀, x₁, x₂, x₃) ↦ (θ, (s, x₂, x₃))` on `x₀² + (x₁ - 3/2)² > 0`!
  let Ω₀ : Set (Euc 4) := {x : Euc 4 | 0 < x 0 ^ 2 + (x 1 - 3 / 2) ^ 2}
  have hΩ₀_open : IsOpen Ω₀ :=
    isOpen_lt continuous_const (((PiLp.continuous_apply 2 _ 0).pow 2).add
      (((PiLp.continuous_apply 2 _ 1).sub continuous_const).pow 2))
  let rFun : Euc 4 → ℝ := fun x => Real.sqrt (x 0 ^ 2 + (x 1 - 3 / 2) ^ 2)
  have hrFun_cont : Continuous rFun :=
    (((PiLp.continuous_apply 2 _ 0).pow 2).add
      (((PiLp.continuous_apply 2 _ 1).sub continuous_const).pow 2)).sqrt
  have hrFun_pos : ∀ x ∈ Ω₀, 0 < rFun x := fun x hx => Real.sqrt_pos.mpr hx
  let invMap : Ω₀ → BoundaryS1 × Euc 3 := fun x =>
    let r := rFun x.1
    let θ : BoundaryS1 := ⟨WithLp.toLp 2 ![x.1 0 / r, (x.1 1 - 3 / 2) / r], by
      have hrp : 0 < r := hrFun_pos x.1 x.2
      have hrsq : r ^ 2 = x.1 0 ^ 2 + (x.1 1 - 3 / 2) ^ 2 := Real.sq_sqrt (le_of_lt x.2)
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h1 : (x.1 0 / r) ^ 2 + ((x.1 1 - 3 / 2) / r) ^ 2 = 1 := by
        field_simp [hrp.ne']; linarith [hrsq]
      rw [h1, Real.sqrt_one]⟩
    let s : ℝ := (r - (1 / 8 + whitneyROut θ) / 2) / ((whitneyROut θ - 1 / 8) / 2)
    (θ, WithLp.toLp 2 ![s, x.1 2, x.1 3])
  have hinv_cont : Continuous invMap := by
    have hr_c : Continuous (fun x : Ω₀ => rFun x.1) := hrFun_cont.comp continuous_subtype_val
    have hr_ne : ∀ x : Ω₀, rFun x.1 ≠ 0 := fun x => (hrFun_pos x.1 x.2).ne'
    have hθ_c : Continuous (fun x : Ω₀ => (invMap x).1) := by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      fin_cases i
      · exact ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).div hr_c hr_ne
      · exact (((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val).sub continuous_const).div hr_c hr_ne
    have hro_c : Continuous (fun x : Ω₀ => whitneyROut (invMap x).1) := continuous_whitneyROut.comp hθ_c
    have hden_ne : ∀ x : Ω₀, (whitneyROut (invMap x).1 - 1 / 8) / 2 ≠ 0 := fun x => by
      linarith [(whitneyROut_bounds (invMap x).1).1]
    have hs_c : Continuous (fun x : Ω₀ =>
        (rFun x.1 - (1 / 8 + whitneyROut (invMap x).1) / 2) / ((whitneyROut (invMap x).1 - 1 / 8) / 2)) :=
      (hr_c.sub ((continuous_const.add hro_c).div_const 2)).div
        ((hro_c.sub continuous_const).div_const 2) hden_ne
    refine hθ_c.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact hs_c
    · exact (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
    · exact (PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val
  have hEq : whitneyModelOuterThickOpen =
      Subtype.val '' (invMap ⁻¹' (Set.univ ×ˢ Q3Open (1 + 1 / 64))) := by
    ext x
    constructor
    · rintro ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩
      have hy0 : -(1 + 1 / 64 : ℝ) ≤ y 0 := (abs_le.mp ((le_max_left _ _).trans hy.le)).1
      have hrp : 0 < whitneyCollarRad θ (y 0) := whitneyCollarRad_pos hy0
      have hsqθ : θ.1 0 ^ 2 + θ.1 1 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (norm_eq_one_of_boundaryS1 θ)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
        simpa [Real.norm_eq_abs, sq_abs] using h
      have hΩ : whitneyCollarTubeParam (θ, y) ∈ Ω₀ := by
        change 0 < (whitneyCollarRad θ (y 0) * θ.1 0) ^ 2 +
          (3 / 2 + whitneyCollarRad θ (y 0) * θ.1 1 - 3 / 2) ^ 2
        have : (whitneyCollarRad θ (y 0) * θ.1 0) ^ 2 +
            (3 / 2 + whitneyCollarRad θ (y 0) * θ.1 1 - 3 / 2) ^ 2 =
            whitneyCollarRad θ (y 0) ^ 2 := by nlinarith [hsqθ]
        rw [this]; positivity
      refine ⟨⟨whitneyCollarTubeParam (θ, y), hΩ⟩, ?_, rfl⟩
      have hrad_val : rFun (whitneyCollarTubeParam (θ, y)) = whitneyCollarRad θ (y 0) := by
        unfold rFun
        have : (whitneyCollarTubeParam (θ, y)) 0 ^ 2 +
            ((whitneyCollarTubeParam (θ, y)) 1 - 3 / 2) ^ 2 =
            whitneyCollarRad θ (y 0) ^ 2 := by
          change (whitneyCollarRad θ (y 0) * θ.1 0) ^ 2 +
            (3 / 2 + whitneyCollarRad θ (y 0) * θ.1 1 - 3 / 2) ^ 2 = _
          nlinarith [hsqθ]
        rw [this, Real.sqrt_sq hrp.le]
      have hθ_val : (invMap ⟨whitneyCollarTubeParam (θ, y), hΩ⟩).1 = θ := by
        apply Subtype.ext; ext i; fin_cases i
        · change (whitneyCollarRad θ (y 0) * θ.1 0) / rFun (whitneyCollarTubeParam (θ, y)) = θ.1 0
          rw [hrad_val, mul_div_cancel_left₀ _ hrp.ne']
        · change (3 / 2 + whitneyCollarRad θ (y 0) * θ.1 1 - 3 / 2) /
            rFun (whitneyCollarTubeParam (θ, y)) = θ.1 1
          rw [hrad_val, add_sub_cancel_left, mul_div_cancel_left₀ _ hrp.ne']
      have hy_val : (invMap ⟨whitneyCollarTubeParam (θ, y), hΩ⟩).2 = y := by
        ext i; fin_cases i
        · change (rFun (whitneyCollarTubeParam (θ, y)) - (1 / 8 + whitneyROut (invMap _).1) / 2) /
            ((whitneyROut (invMap _).1 - 1 / 8) / 2) = y 0
          rw [hrad_val, hθ_val]
          have hden : (whitneyROut θ - 1 / 8) / 2 ≠ 0 := by linarith [(whitneyROut_bounds θ).1]
          unfold whitneyCollarRad
          rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hden]
        · rfl
        · rfl
      refine ⟨trivial, ?_⟩
      rw [hy_val]; exact hy
    · rintro ⟨x, hx, rfl⟩
      refine ⟨invMap x, hx, ?_⟩
      have hrp : 0 < rFun x.1 := hrFun_pos x.1 x.2
      have hden : (whitneyROut (invMap x).1 - 1 / 8) / 2 ≠ 0 := by
        linarith [(whitneyROut_bounds (invMap x).1).1]
      have hrad_eq : whitneyCollarRad (invMap x).1 ((invMap x).2 0) = rFun x.1 := by
        unfold whitneyCollarRad
        change (1 / 8 + whitneyROut (invMap x).1) / 2 +
          ((rFun x.1 - (1 / 8 + whitneyROut (invMap x).1) / 2) / ((whitneyROut (invMap x).1 - 1 / 8) / 2)) *
            ((whitneyROut (invMap x).1 - 1 / 8) / 2) = rFun x.1
        rw [div_mul_cancel₀ _ hden]; ring
      ext i; fin_cases i
      · change whitneyCollarRad (invMap x).1 ((invMap x).2 0) * (x.1 0 / rFun x.1) = x.1 0
        rw [hrad_eq]; field_simp [hrp.ne']
      · change 3 / 2 + whitneyCollarRad (invMap x).1 ((invMap x).2 0) * ((x.1 1 - 3 / 2) / rFun x.1) = x.1 1
        rw [hrad_eq]; field_simp [hrp.ne']; ring
      · rfl
      · rfl
  rw [hEq]
  exact hΩ₀_open.isOpenMap_subtype_val _
    ((isOpen_univ.prod (isOpen_Q3Open (1 + 1 / 64))).preimage hinv_cont)

/-- `whitneyCollarTubeParam` restricted to `S¹ × Q3Open (1 + 1/64)` is a literal open embedding into `Euc 4`! -/
theorem isOpenEmbedding_whitneyCollarTubeParam :
    Topology.IsOpenEmbedding (fun p : BoundaryS1 × Q3Open (1 + 1 / 64) =>
      whitneyCollarTubeParam (p.1, p.2.1)) := by
  have : CompactSpace BoundaryS1 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace (Q3Closed (1 + 1 / 64)) :=
    isCompact_iff_compactSpace.mp (isCompact_Q3Closed (1 + 1 / 64))
  let F_cpt : BoundaryS1 × Q3Closed (1 + 1 / 64) → Euc 4 := fun p =>
    whitneyCollarTubeParam (p.1, p.2.1)
  have hF_cont : Continuous F_cpt :=
    continuous_whitneyCollarTubeParam.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hF_inj : Function.Injective F_cpt := by
    rintro ⟨θ₁, y₁⟩ ⟨θ₂, y₂⟩ hEq
    have h := whitneyCollarTubeParam_injOn
      (show (θ₁, y₁.1) ∈ Set.univ ×ˢ Q3Closed (1 + 1 / 64) from ⟨trivial, y₁.2⟩)
      (show (θ₂, y₂.1) ∈ Set.univ ×ˢ Q3Closed (1 + 1 / 64) from ⟨trivial, y₂.2⟩) hEq
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  have hF_emb : Topology.IsEmbedding F_cpt := (hF_cont.isClosedEmbedding hF_inj).isEmbedding
  have hsub : Q3Open (1 + 1 / 64) ⊆ Q3Closed (1 + 1 / 64) :=
    fun y hy => le_of_lt (show q3Gauge y < 1 + 1 / 64 from hy)
  have hinc_emb : Topology.IsEmbedding (Prod.map (id : BoundaryS1 → BoundaryS1) (Set.inclusion hsub)) :=
    Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.inclusion hsub)
  have hEmb : Topology.IsEmbedding (fun p : BoundaryS1 × Q3Open (1 + 1 / 64) =>
      whitneyCollarTubeParam (p.1, p.2.1)) := by
    convert hF_emb.comp hinc_emb using 1
    funext ⟨θ, y⟩; rfl
  refine ⟨hEmb, ?_⟩
  have hRan : Set.range (fun p : BoundaryS1 × Q3Open (1 + 1 / 64) =>
      whitneyCollarTubeParam (p.1, p.2.1)) = whitneyModelOuterThickOpen := by
    ext x; constructor
    · rintro ⟨⟨θ, y⟩, rfl⟩; exact ⟨(θ, y.1), ⟨trivial, y.2⟩, rfl⟩
    · rintro ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩; exact ⟨(θ, ⟨y, hy⟩), rfl⟩
  rw [hRan]; exact isOpen_whitneyModelOuterThickOpen

/-! ### Part 1B — Cubic Moment Curve in `ℝ³`, Courant PL Approximation, & Radial Pushoff `pushOut3D` -/

/-- Affine 2-plane spanned by three points `a, b, c : Euc 3`. -/
def affPlane3D (a b c : Euc 3) : Set (Euc 3) :=
  {x : Euc 3 | ∃ s t : ℝ, x = a + s • (b - a) + t • (c - a)}

/-- Cubic moment curve `u ↦ (u, u², u³)` in `Euc 3`. -/
def momentCurve3D (u : ℝ) : Euc 3 :=
  WithLp.toLp 2 ![u, u ^ 2, u ^ 3]

lemma momentCurve3D_apply (u : ℝ) :
    momentCurve3D u 0 = u ∧ momentCurve3D u 1 = u ^ 2 ∧ momentCurve3D u 2 = u ^ 3 :=
  ⟨rfl, rfl, rfl⟩

lemma exists_hyperplane_containing_affPlane3D (a b c : Euc 3) :
    ∃ (w : Fin 3 → ℝ) (d : ℝ), (∃ j : Fin 3, w j ≠ 0) ∧
      ∀ x ∈ affPlane3D a b c, (∑ i : Fin 3, w i * x i) = d := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun w => ![∑ i : Fin 3, w i * (b i - a i), ∑ i : Fin 3, w i * (c i - a i)]
      map_add' := fun w₁ w₂ => by
        ext j; fin_cases j <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext j; fin_cases j <;> simp [mul_assoc, Finset.mul_sum] }
  have hrank := LinearMap.finrank_range_add_finrank_ker L
  have hle : Module.finrank ℝ (LinearMap.range L) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
    Submodule.finrank_le _
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    simp only [Module.finrank_fin_fun] at hrank hle; omega
  have hne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hw_ex : ∃ j : Fin 3, w j ≠ 0 := by
    by_contra hall; push Not at hall; exact hw_ne (funext hall)
  have hwb : ∑ i : Fin 3, w i * (b i - a i) = 0 := by
    have := congrFun hw_ker (0 : Fin 2); simpa [L] using this
  have hwc : ∑ i : Fin 3, w i * (c i - a i) = 0 := by
    have := congrFun hw_ker (1 : Fin 2); simpa [L] using this
  refine ⟨w, ∑ i : Fin 3, w i * a i, hw_ex, fun x hx => ?_⟩
  rcases hx with ⟨s, t, rfl⟩
  have hterm : ∀ i : Fin 3,
      w i * (a + s • (b - a) + t • (c - a)) i =
        w i * a i + s * (w i * (b i - a i)) + t * (w i * (c i - a i)) := fun i => by
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hwb, hwc]; ring

lemma finite_preimage_momentCurve3D_affPlane (a b c : Euc 3) :
    {u : ℝ | momentCurve3D u ∈ affPlane3D a b c}.Finite := by
  obtain ⟨w, d, ⟨j, hwj⟩, hplane⟩ := exists_hyperplane_containing_affPlane3D a b c
  let P : Polynomial ℝ :=
    Polynomial.C (-d) +
    Polynomial.C (w 0) * Polynomial.X +
    Polynomial.C (w 1) * Polynomial.X ^ 2 +
    Polynomial.C (w 2) * Polynomial.X ^ 3
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff : P.coeff (j.1 + 1) = 0 := by rw [hP0, Polynomial.coeff_zero]
    fin_cases j <;>
      · simp [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
        exact hwj hcoeff
  refine (P.roots.toFinset.finite_toSet).subset fun u hu => ?_
  have heq := hplane (momentCurve3D u) hu
  have heval : P.eval u = 0 := by
    rw [Fin.sum_univ_three] at heq
    have h012 := momentCurve3D_apply u
    rw [h012.1, h012.2.1, h012.2.2] at heq
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    linarith
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr heval)

/-- **Cubic Moment Curve Avoidance in `ℝ³` (Zero Sard!)**:
For ANY finite collection of affine 2-planes in `ℝ³` and ANY `r > 0`, there exists `v : Euc 3`
with `q3Gauge v < r` avoiding EVERY plane in the collection! -/
theorem exists_mem_ball_not_mem_fin_affPlanes_3d {ι : Type*} [Fintype ι]
    (a b c : ι → Euc 3) {r : ℝ} (hr : 0 < r) :
    ∃ v : Euc 3, q3Gauge v < r ∧ ∀ i : ι, v ∉ affPlane3D (a i) (b i) (c i) := by
  let S : Set ℝ := ⋃ i : ι, {u : ℝ | momentCurve3D u ∈ affPlane3D (a i) (b i) (c i)}
  have hS_fin : S.Finite :=
    Set.finite_iUnion fun i => finite_preimage_momentCurve3D_affPlane (a i) (b i) (c i)
  let ρ : ℝ := min 1 (r / 4)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (by positivity)
  obtain ⟨u, huIoo, huNotS⟩ := ((Set.Ioo_infinite hρ_pos).sdiff hS_fin).nonempty
  have hu0 : 0 < u := huIoo.1
  have hu1 : u < 1 := lt_of_lt_of_le huIoo.2 (min_le_left _ _)
  have hur : u < r / 4 := lt_of_lt_of_le huIoo.2 (min_le_right _ _)
  refine ⟨momentCurve3D u, ?_, fun i hi => huNotS (Set.mem_iUnion.mpr ⟨i, hi⟩)⟩
  have hsq : ‖momentCurve3D u‖ ^ 2 ≤ 3 * u ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h012 := momentCurve3D_apply u
    rw [h012.1, h012.2.1, h012.2.2]
    simp only [Real.norm_eq_abs, sq_abs]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hu4 : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
    have hu6 : u ^ 6 ≤ u ^ 2 := by
      have : u ^ 6 = u ^ 4 * u ^ 2 := by ring
      nlinarith [sq_nonneg (u ^ 2)]
    linarith
  have hnorm_le : ‖momentCurve3D u‖ ≤ 2 * u := by
    nlinarith [norm_nonneg (momentCurve3D u)]
  exact (q3Gauge_le_norm _).trans_lt (by linarith)

/-- Continuous Courant piecewise-linear interpolant `Euc 2 → Euc 3`, reusing `PunctureOneConnected4D.courantInterp`! -/
def euc3ToEuc4 (y : Euc 3) : Euc4 := WithLp.toLp 2 ![y 0, y 1, y 2, 0]
def euc4ToEuc3 (x : Euc4) : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]

lemma euc4ToEuc3_euc3ToEuc4 (y : Euc 3) : euc4ToEuc3 (euc3ToEuc4 y) = y := by
  ext i; fin_cases i <;> rfl

lemma euc4ToEuc3_add (x y : Euc4) : euc4ToEuc3 (x + y) = euc4ToEuc3 x + euc4ToEuc3 y := by
  ext i; fin_cases i <;> rfl

lemma euc4ToEuc3_smul (c : ℝ) (x : Euc4) : euc4ToEuc3 (c • x) = c • euc4ToEuc3 x := by
  ext i; fin_cases i <;> rfl

lemma continuous_euc4ToEuc3 : Continuous euc4ToEuc3 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 _ 0
  · exact PiLp.continuous_apply 2 _ 1
  · exact PiLp.continuous_apply 2 _ 2

def courantInterp3D (f : Euc 2 → Euc 3) (N : ℕ) (u : Euc 2) : Euc 3 :=
  euc4ToEuc3 (courantInterp (euc3ToEuc4 ∘ f) N u)

lemma continuous_courantInterp3D (f : Euc 2 → Euc 3) (N : ℕ) : Continuous (courantInterp3D f N) :=
  continuous_euc4ToEuc3.comp (continuous_courantInterp _ N)

lemma courantInterp3D_eq_triangle_bary {f : Euc 2 → Euc 3} {N : ℕ} (hN : 1 ≤ N)
    {u : Euc 2} (hu0 : |u 0| ≤ 1) (hu1 : |u 1| ≤ 1) :
    let m : ℤ := ⌊(N : ℝ) * u 0⌋
    let n : ℤ := ⌊(N : ℝ) * u 1⌋
    let α : ℝ := (N : ℝ) * u 0 - (m : ℝ)
    let β : ℝ := (N : ℝ) * u 1 - (n : ℝ)
    m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
    n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ∧
    0 ≤ α ∧ α ≤ 1 ∧ 0 ≤ β ∧ β ≤ 1 ∧
    ((β ≤ α ∧ courantInterp3D f N u =
        (1 - α) • f (gridPt2 N (m, n)) + (α - β) • f (gridPt2 N (m + 1, n)) +
          β • f (gridPt2 N (m + 1, n + 1))) ∨
     (α ≤ β ∧ courantInterp3D f N u =
        (1 - β) • f (gridPt2 N (m, n)) + (β - α) • f (gridPt2 N (m, n + 1)) +
          α • f (gridPt2 N (m + 1, n + 1)))) := by
  have h := courantInterp_eq_triangle_bary (f := euc3ToEuc4 ∘ f) hN hu0 hu1
  dsimp only at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_⟩
  rcases h.2.2.2.2.2.2 with ⟨hβα, hEq⟩ | ⟨hαβ, hEq⟩
  · left; refine ⟨hβα, ?_⟩
    unfold courantInterp3D; rw [hEq]
    simp only [Function.comp_apply, euc4ToEuc3_add, euc4ToEuc3_smul, euc4ToEuc3_euc3ToEuc4]
  · right; refine ⟨hαβ, ?_⟩
    unfold courantInterp3D; rw [hEq]
    simp only [Function.comp_apply, euc4ToEuc3_add, euc4ToEuc3_smul, euc4ToEuc3_euc3ToEuc4]

/-- **Explicit 1-Line Piecewise Radial Pushoff `pushOut3D` in `Euc 3`**:
Given `0 < R_lo < R_hi` and center `v : Euc 3`:
- fixes `{y | R_hi ≤ q3Gauge (y - v)}` pointwise,
- maps every `y ≠ v` into `{y | R_lo ≤ q3Gauge (y - v)}` while never exceeding `max (q3Gauge (y - v)) R_hi`! -/
def pushOut3D (R_lo R_hi : ℝ) (v y : Euc 3) : Euc 3 :=
  let d := q3Gauge (y - v)
  if d ≥ R_hi then y
  else v + ((R_lo + (R_hi - R_lo) * (d / R_hi)) / d) • (y - v)

lemma pushOut3D_fix_outside {R_lo R_hi : ℝ} {v y : Euc 3} (hy : R_hi ≤ q3Gauge (y - v)) :
    pushOut3D R_lo R_hi v y = y := by
  unfold pushOut3D; exact ite_eq_left hy

lemma pushOut3D_gauge_bounds {R_lo R_hi : ℝ} (hlo_pos : 0 < R_lo) (hlo_hi : R_lo < R_hi)
    {v y : Euc 3} (hne : y ≠ v) :
    R_lo ≤ q3Gauge (pushOut3D R_lo R_hi v y - v) ∧
    (q3Gauge (y - v) ≤ R_hi → q3Gauge (pushOut3D R_lo R_hi v y - v) ≤ R_hi) := by
  have hd_pos : 0 < q3Gauge (y - v) := q3Gauge_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hRhi_pos : 0 < R_hi := hlo_pos.trans hlo_hi
  unfold pushOut3D
  by_cases hge : q3Gauge (y - v) ≥ R_hi
  · rw [ite_eq_left hge]; exact ⟨hlo_hi.le.trans hge, fun hle => hle⟩
  · rw [ite_eq_right hge]
    push Not at hge
    have hnum_pos : 0 < R_lo + (R_hi - R_lo) * (q3Gauge (y - v) / R_hi) := by
      have : 0 < (R_hi - R_lo) * (q3Gauge (y - v) / R_hi) := by positivity
      linarith
    have hcoef_nn : 0 ≤ (R_lo + (R_hi - R_lo) * (q3Gauge (y - v) / R_hi)) / q3Gauge (y - v) := by
      positivity
    rw [add_sub_cancel_left, q3Gauge_smul hcoef_nn, div_mul_cancel₀ _ hd_pos.ne']
    have hdiv_le : q3Gauge (y - v) / R_hi ≤ 1 := (div_le_one hRhi_pos).mpr hge.le
    constructor
    · have : 0 ≤ (R_hi - R_lo) * (q3Gauge (y - v) / R_hi) := by positivity
      linarith
    · intro _; nlinarith

lemma continuousOn_pushOut3D {R_lo R_hi : ℝ} (hlo_pos : 0 < R_lo) (hlo_hi : R_lo < R_hi)
    (v : Euc 3) : ContinuousOn (pushOut3D R_lo R_hi v) {y : Euc 3 | y ≠ v} := by
  have hRhi_pos : 0 < R_hi := hlo_pos.trans hlo_hi
  let S₁ : Set {y : Euc 3 | y ≠ v} := {y | R_hi ≤ q3Gauge (y.1 - v)}
  let S₂ : Set {y : Euc 3 | y ≠ v} := {y | q3Gauge (y.1 - v) ≤ R_hi}
  have hd_cont : Continuous (fun y : {y : Euc 3 | y ≠ v} => q3Gauge (y.1 - v)) :=
    continuous_q3Gauge.comp (continuous_subtype_val.sub continuous_const)
  have hS₁ : IsClosed S₁ := isClosed_le continuous_const hd_cont
  have hS₂ : IsClosed S₂ := isClosed_le hd_cont continuous_const
  have hcov : S₁ ∪ S₂ = Set.univ := by
    ext y; simp only [mem_union, mem_univ, iff_true, S₁, S₂, mem_ofPred_eq]
    exact le_total R_hi (q3Gauge (y.1 - v))
  rw [continuousOn_iff_continuous_domRestrict]
  let f : {y : Euc 3 | y ≠ v} → Euc 3 := {y : Euc 3 | y ≠ v}.domRestrict (pushOut3D R_lo R_hi v)
  have hc1 : ContinuousOn f S₁ := by
    refine continuous_subtype_val.continuousOn.congr fun y hy => ?_
    exact pushOut3D_fix_outside hy
  have hc2 : ContinuousOn f S₂ := by
    have hform : ∀ y ∈ S₂, f y = v + ((R_lo + (R_hi - R_lo) * (q3Gauge (y.1 - v) / R_hi)) /
        q3Gauge (y.1 - v)) • (y.1 - v) := by
      intro y hy
      change pushOut3D R_lo R_hi v y.1 = _
      unfold pushOut3D
      by_cases hge : q3Gauge (y.1 - v) ≥ R_hi
      · rw [ite_eq_left hge]
        have heq : q3Gauge (y.1 - v) = R_hi := le_antisymm hy hge
        rw [heq, div_self hRhi_pos.ne', mul_one, add_sub_cancel, div_self hRhi_pos.ne', one_smul,
          add_sub_cancel]
      · rw [ite_eq_right hge]
    have hcont_rhs : Continuous (fun y : {y : Euc 3 | y ≠ v} =>
        v + ((R_lo + (R_hi - R_lo) * (q3Gauge (y.1 - v) / R_hi)) / q3Gauge (y.1 - v)) • (y.1 - v)) :=
      continuous_const.add
        (((continuous_const.add (continuous_const.mul (hd_cont.div_const R_hi))).div hd_cont
          (fun y => (q3Gauge_pos_of_ne_zero (sub_ne_zero.mpr y.2)).ne')).smul
          (continuous_subtype_val.sub continuous_const))
    exact hcont_rhs.continuousOn.congr hform
  rw [continuous_iff_isClosed]
  intro C hC
  have hEq : f ⁻¹' C = (S₁ ∩ f ⁻¹' C) ∪ (S₂ ∩ f ⁻¹' C) := by
    ext y
    have hy : y ∈ S₁ ∪ S₂ := hcov.symm ▸ mem_univ y
    simp only [mem_union, mem_inter_iff, mem_preimage]
    rcases hy with h | h <;> tauto
  rw [hEq]
  exact (hc1.preimage_isClosed_of_isClosed hS₁ hC).union (hc2.preimage_isClosed_of_isClosed hS₂ hC)

/-! ### Part 1C — Single & Locally-Finite Codimension-3 Circle-Tube Avoidance (`S¹ × Q³ ⊂ M⁴`) -/

/-- Helper lemma for `exists_disc_avoid_codim3_circleTube_4d`: given a continuous fiber map
`π₃ : V → Euc 3` on an open `V ⊆ ClosedD2`, a nonempty compact `A ⊆ V` lying in `OpenD2`, and
`η_pl > 0`, produces a globally continuous Courant PL map `G : Euc 2 → Euc 3` and a small vector
`v : Euc 3` (`q3Gauge v < η_pl`) that `G` completely avoids on `A` while staying `< η_pl`-close to `π₃`. -/
private lemma exists_courant_pl_avoid_3d_on_compact
    {A V : Set ClosedD2} (hA_cpt : IsCompact A) (hA_ne : A.Nonempty) (hV_open : IsOpen V)
    (hA_sub_V : A ⊆ V) (hV_sub_OpenD2 : ∀ u ∈ V, ‖(u : Euc 2)‖ < 1)
    (π₃ : V → Euc 3) (hπ₃_cont : Continuous π₃)
    {η_pl : ℝ} (hηpl_pos : 0 < η_pl) :
    ∃ (G : Euc 2 → Euc 3) (v : Euc 3),
      Continuous G ∧ q3Gauge v < η_pl ∧
      ∀ u : ClosedD2, ∀ hu : u ∈ A, G u.1 ≠ v ∧ ‖G u.1 - π₃ ⟨u, hA_sub_V hu⟩‖ < η_pl := by
  classical
  have hmesh_pt : ∀ u : ClosedD2, ∃ ρ > 0, (u ∈ A →
      Metric.ball u (2 * ρ) ⊆ V ∧
      ∀ w ∈ Metric.ball u (2 * ρ), ∀ hw : w ∈ V, ∀ hu : u ∈ V,
        ‖π₃ ⟨w, hw⟩ - π₃ ⟨u, hu⟩‖ < η_pl / 2) := by
    intro u
    by_cases huA : u ∈ A
    · have huV : u ∈ V := hA_sub_V huA
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hV_open u huV
      have hcont_at : ContinuousAt (fun w : V => π₃ w) ⟨u, huV⟩ := hπ₃_cont.continuousAt
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp hcont_at (η_pl / 2) (half_pos hηpl_pos)
      let ρ := min r₁ r₂ / 3
      refine ⟨ρ, by positivity, fun _ => ⟨?_, ?_⟩⟩
      · exact (Metric.ball_subset_ball (by
          have : min r₁ r₂ ≤ r₁ := min_le_left _ _; dsimp [ρ]; linarith)).trans hr₁_sub
      · intro w hw hwV huV'
        have hlt : dist (⟨w, hwV⟩ : V) ⟨u, huV⟩ < r₂ := by
          have h1 : dist w u < 2 * ρ := Metric.mem_ball.mp hw
          have h2 : min r₁ r₂ ≤ r₂ := min_le_right _ _
          change dist w u < r₂; dsimp [ρ] at h1; linarith
        simpa [dist_eq_norm] using hr₂ hlt
    · exact ⟨1, zero_lt_one, fun h => False.elim (huA h)⟩
  choose ρ_u hρu_pos hρu_spec using hmesh_pt
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hA_cpt.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) (fun u hu => mem_iUnion₂.mpr ⟨u, hu, Metric.mem_ball_self (hρu_pos u)⟩)
  have hs_ne : s.Nonempty := by
    rcases hA_ne with ⟨u, hu⟩; rcases mem_iUnion₂.mp (hs_cov hu) with ⟨c, hcs, _⟩; exact ⟨c, hcs⟩
  let sFin := hs_fin.toFinset
  have hsFin_ne : sFin.Nonempty := by rcases hs_ne with ⟨c, hcs⟩; exact ⟨c, hs_fin.mem_toFinset.mpr hcs⟩
  let r_mesh : ℝ := sFin.inf' hsFin_ne ρ_u
  have hrmesh_pos : 0 < r_mesh := (Finset.lt_inf'_iff hsFin_ne).mpr fun c _ => hρu_pos c
  have hA_max_ex : ∃ m_A < (1 : ℝ), ∀ u ∈ A, ‖(u : Euc 2)‖ ≤ m_A := by
    obtain ⟨u_max, hu_max, hmax⟩ := hA_cpt.exists_isMaxOn hA_ne continuous_subtype_val.norm.continuousOn
    exact ⟨‖(u_max : Euc 2)‖, hV_sub_OpenD2 u_max (hA_sub_V hu_max), fun u hu => hmax hu⟩
  obtain ⟨m_A, hmA_lt, hmA_le⟩ := hA_max_ex
  let δ_grid : ℝ := min r_mesh ((1 - m_A) / 2)
  have hδgrid_pos : 0 < δ_grid := lt_min hrmesh_pos (by linarith)
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 / δ_grid)
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h2N_lt : 2 / (N : ℝ) < δ_grid := by
    have hle : (N0 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hgt : 2 / δ_grid < (N : ℝ) := lt_of_lt_of_le hN0 hle
    exact (div_lt_iff₀ hN_pos).mpr (by rwa [div_lt_iff₀ hδgrid_pos, mul_comm] at hgt)
  let g_raw : Euc 2 → Euc 3 := fun x =>
    if hx : x ∈ Metric.closedBall (0 : Euc 2) 1 then
      if hV : (⟨x, hx⟩ : ClosedD2) ∈ V then π₃ ⟨⟨x, hx⟩, hV⟩ else 0
    else 0
  let G : Euc 2 → Euc 3 := courantInterp3D g_raw N
  let Idx := {m : ℤ // m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} ×
             {n : ℤ // n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)} × Bool
  let aT : Idx → Euc 3 := fun k => g_raw (gridPt2 N (k.1.1, k.2.1.1))
  let bT : Idx → Euc 3 := fun k =>
    if k.2.2 then g_raw (gridPt2 N (k.1.1 + 1, k.2.1.1)) else g_raw (gridPt2 N (k.1.1, k.2.1.1 + 1))
  let cT : Idx → Euc 3 := fun k => g_raw (gridPt2 N (k.1.1 + 1, k.2.1.1 + 1))
  obtain ⟨v, hv_gauge, hv_avoid⟩ :=
    exists_mem_ball_not_mem_fin_affPlanes_3d aT bT cT (r := η_pl) hηpl_pos
  refine ⟨G, v, continuous_courantInterp3D g_raw N, hv_gauge, fun u hu => ?_⟩
  have hu_norm : ‖(u : Euc 2)‖ ≤ m_A := hmA_le u hu
  have hu0 : |(u : Euc 2) 0| ≤ 1 := by
    have : (u : Euc 2) 0 ^ 2 ≤ ‖(u : Euc 2)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]; nlinarith [sq_nonneg ((u : Euc 2) 1)]
    rw [abs_le]; constructor <;> nlinarith [norm_nonneg (u : Euc 2)]
  have hu1 : |(u : Euc 2) 1| ≤ 1 := by
    have : (u : Euc 2) 1 ^ 2 ≤ ‖(u : Euc 2)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]; nlinarith [sq_nonneg ((u : Euc 2) 0)]
    rw [abs_le]; constructor <;> nlinarith [norm_nonneg (u : Euc 2)]
  have htri := courantInterp3D_eq_triangle_bary (f := g_raw) hN1 hu0 hu1
  set m : ℤ := ⌊(N : ℝ) * u.1 0⌋
  set n : ℤ := ⌊(N : ℝ) * u.1 1⌋
  set α : ℝ := (N : ℝ) * u.1 0 - (m : ℝ)
  set β : ℝ := (N : ℝ) * u.1 1 - (n : ℝ)
  obtain ⟨hmIcc, hnIcc, hα0, hα1, hβ0, hβ1, hcase⟩ := htri
  rcases mem_iUnion₂.mp (hs_cov hu) with ⟨c, hcs, huc⟩
  have hr_le : r_mesh ≤ ρ_u c := Finset.inf'_le ρ_u (hs_fin.mem_toFinset.mpr hcs)
  have hδ_le_rmesh : δ_grid ≤ r_mesh := min_le_left _ _
  have hδ_le_mA : δ_grid ≤ (1 - m_A) / 2 := min_le_right _ _
  have hvert : ∀ (di dj : ℤ), (di = 0 ∨ di = 1) → (dj = 0 ∨ dj = 1) →
      ‖g_raw (gridPt2 N (m + di, n + dj)) - π₃ ⟨u, hA_sub_V hu⟩‖ < η_pl := by
    intro di dj hdi hdj
    have hdx : |(gridPt2 N (m + di, n + dj)) 0 - u.1 0| ≤ 1 / (N : ℝ) := by
      change |((m + di : ℤ) : ℝ) / (N : ℝ) - u.1 0| ≤ 1 / (N : ℝ)
      have hEq : ((m + di : ℤ) : ℝ) / (N : ℝ) - u.1 0 = ((di : ℝ) - α) / (N : ℝ) := by
        push_cast; dsimp only [α]; field_simp [hN_pos.ne']; ring
      rw [hEq, abs_div, abs_of_pos hN_pos]
      apply div_le_div_of_nonneg_right _ hN_pos.le
      rcases hdi with rfl | rfl <;> (rw [abs_le]; constructor <;> (push_cast; linarith))
    have hdy : |(gridPt2 N (m + di, n + dj)) 1 - u.1 1| ≤ 1 / (N : ℝ) := by
      change |((n + dj : ℤ) : ℝ) / (N : ℝ) - u.1 1| ≤ 1 / (N : ℝ)
      have hEq : ((n + dj : ℤ) : ℝ) / (N : ℝ) - u.1 1 = ((dj : ℝ) - β) / (N : ℝ) := by
        push_cast; dsimp only [β]; field_simp [hN_pos.ne']; ring
      rw [hEq, abs_div, abs_of_pos hN_pos]
      apply div_le_div_of_nonneg_right _ hN_pos.le
      rcases hdj with rfl | rfl <;> (rw [abs_le]; constructor <;> (push_cast; linarith))
    have hnorm_le : ‖gridPt2 N (m + di, n + dj) - u.1‖ ≤ 2 / (N : ℝ) := by
      have hsq : ‖gridPt2 N (m + di, n + dj) - u.1‖ ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hx2 : ((gridPt2 N (m + di, n + dj)) 0 - u.1 0) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdx 2
        have hy2 : ((gridPt2 N (m + di, n + dj)) 1 - u.1 1) ^ 2 ≤ (1 / (N : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdy 2
        have h2 : 2 * (1 / (N : ℝ)) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
          have : (2 / (N : ℝ)) ^ 2 = 4 * (1 / (N : ℝ)) ^ 2 := by ring
          nlinarith [sq_nonneg (1 / (N : ℝ))]
        linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have hlt_grid : ‖gridPt2 N (m + di, n + dj) - u.1‖ < δ_grid := lt_of_le_of_lt hnorm_le h2N_lt
    have hmemD2 : gridPt2 N (m + di, n + dj) ∈ Metric.closedBall (0 : Euc 2) 1 := by
      rw [mem_closedBall_zero_iff]
      have htr : ‖gridPt2 N (m + di, n + dj)‖ ≤ ‖u.1‖ + ‖gridPt2 N (m + di, n + dj) - u.1‖ :=
        norm_le_insert' _ _
      linarith
    let w : ClosedD2 := ⟨gridPt2 N (m + di, n + dj), hmemD2⟩
    have hwc : w ∈ Metric.ball c (2 * ρ_u c) := by
      rw [Metric.mem_ball] at huc ⊢
      have hdwu : dist w u < δ_grid := by simpa [Subtype.dist_eq, dist_eq_norm, w] using hlt_grid
      exact lt_of_le_of_lt (dist_triangle w u c) (by linarith)
    have hwV : w ∈ V := (hρu_spec c (hs_sub hcs)).1 hwc
    have huc2 : u ∈ Metric.ball c (2 * ρ_u c) :=
      Metric.ball_subset_ball (by linarith [hρu_pos c]) huc
    have h1 := (hρu_spec c (hs_sub hcs)).2 w hwc hwV (hA_sub_V (hs_sub hcs))
    have h2 := (hρu_spec c (hs_sub hcs)).2 u huc2 (hA_sub_V hu) (hA_sub_V (hs_sub hcs))
    have hEq_raw : g_raw (gridPt2 N (m + di, n + dj)) = π₃ ⟨w, hwV⟩ := by
      dsimp only [g_raw]; rw [dite_eq_left hmemD2, dite_eq_left hwV]
    rw [hEq_raw]
    have htri_n : ‖π₃ ⟨w, hwV⟩ - π₃ ⟨u, hA_sub_V hu⟩‖ ≤
        ‖π₃ ⟨w, hwV⟩ - π₃ ⟨c, hA_sub_V (hs_sub hcs)⟩‖ +
        ‖π₃ ⟨u, hA_sub_V hu⟩ - π₃ ⟨c, hA_sub_V (hs_sub hcs)⟩‖ := by
      have h := norm_sub_le (π₃ ⟨w, hwV⟩ - π₃ ⟨c, hA_sub_V (hs_sub hcs)⟩)
        (π₃ ⟨u, hA_sub_V hu⟩ - π₃ ⟨c, hA_sub_V (hs_sub hcs)⟩)
      simpa [sub_sub_sub_cancel_right] using h
    linarith
  have hconv_lt : ∀ {w₁ w₂ w₃ : ℝ} {x₁ x₂ x₃ : Euc 3},
      0 ≤ w₁ → 0 ≤ w₂ → 0 ≤ w₃ → w₁ + w₂ + w₃ = 1 →
      ‖x₁ - π₃ ⟨u, hA_sub_V hu⟩‖ < η_pl →
      ‖x₂ - π₃ ⟨u, hA_sub_V hu⟩‖ < η_pl →
      ‖x₃ - π₃ ⟨u, hA_sub_V hu⟩‖ < η_pl →
      ‖(w₁ • x₁ + w₂ • x₂ + w₃ • x₃) - π₃ ⟨u, hA_sub_V hu⟩‖ < η_pl := by
    intro w₁ w₂ w₃ x₁ x₂ x₃ hw₁ hw₂ hw₃ hsum h1 h2 h3
    have hsplit : (w₁ • x₁ + w₂ • x₂ + w₃ • x₃) - π₃ ⟨u, hA_sub_V hu⟩ =
        w₁ • (x₁ - π₃ ⟨u, hA_sub_V hu⟩) + w₂ • (x₂ - π₃ ⟨u, hA_sub_V hu⟩) +
        w₃ • (x₃ - π₃ ⟨u, hA_sub_V hu⟩) := by
      have h1' : (w₁ + w₂ + w₃) • π₃ ⟨u, hA_sub_V hu⟩ = π₃ ⟨u, hA_sub_V hu⟩ := by rw [hsum, one_smul]
      conv_lhs => rw [← h1']
      module
    rw [hsplit]
    calc ‖w₁ • (x₁ - π₃ ⟨u, hA_sub_V hu⟩) + w₂ • (x₂ - π₃ ⟨u, hA_sub_V hu⟩) +
            w₃ • (x₃ - π₃ ⟨u, hA_sub_V hu⟩)‖
        ≤ ‖w₁ • (x₁ - π₃ ⟨u, hA_sub_V hu⟩) + w₂ • (x₂ - π₃ ⟨u, hA_sub_V hu⟩)‖ +
          ‖w₃ • (x₃ - π₃ ⟨u, hA_sub_V hu⟩)‖ := norm_add_le _ _
      _ ≤ ‖w₁ • (x₁ - π₃ ⟨u, hA_sub_V hu⟩)‖ + ‖w₂ • (x₂ - π₃ ⟨u, hA_sub_V hu⟩)‖ +
          ‖w₃ • (x₃ - π₃ ⟨u, hA_sub_V hu⟩)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = w₁ * ‖x₁ - π₃ ⟨u, hA_sub_V hu⟩‖ + w₂ * ‖x₂ - π₃ ⟨u, hA_sub_V hu⟩‖ +
          w₃ * ‖x₃ - π₃ ⟨u, hA_sub_V hu⟩‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw₁, abs_of_nonneg hw₂, abs_of_nonneg hw₃]
      _ < w₁ * η_pl + w₂ * η_pl + w₃ * η_pl := by
          by_cases hw1p : 0 < w₁
          · nlinarith
          · by_cases hw2p : 0 < w₂
            · nlinarith
            · have hw3p : 0 < w₃ := by linarith
              nlinarith
      _ = η_pl := by rw [← add_mul, ← add_mul, hsum, one_mul]
  rcases hcase with ⟨hβα, hGeq⟩ | ⟨hαβ, hGeq⟩
  · refine ⟨fun hGv => ?_, ?_⟩
    · apply hv_avoid (⟨m, hmIcc⟩, ⟨n, hnIcc⟩, true)
      rw [← hGv]; dsimp only [G]; rw [hGeq]
      refine ⟨α - β, β, ?_⟩
      dsimp only [aT, bT, cT]; simp only [ite_true]; module
    · dsimp only [G]; rw [hGeq]
      exact hconv_lt (by linarith) (by linarith) hβ0 (by ring)
        (by simpa using hvert 0 0 (Or.inl rfl) (Or.inl rfl))
        (by simpa using hvert 1 0 (Or.inr rfl) (Or.inl rfl))
        (by simpa using hvert 1 1 (Or.inr rfl) (Or.inr rfl))
  · refine ⟨fun hGv => ?_, ?_⟩
    · apply hv_avoid (⟨m, hmIcc⟩, ⟨n, hnIcc⟩, false)
      rw [← hGv]; dsimp only [G]; rw [hGeq]
      refine ⟨β - α, α, ?_⟩
      dsimp only [aT, bT, cT]; simp only [Bool.false_eq_true, ite_false]; module
    · dsimp only [G]; rw [hGeq]
      exact hconv_lt (by linarith) (by linarith) hα0 (by ring)
        (by simpa using hvert 0 0 (Or.inl rfl) (Or.inl rfl))
        (by simpa using hvert 0 1 (Or.inl rfl) (Or.inr rfl))
        (by simpa using hvert 1 1 (Or.inr rfl) (Or.inr rfl))

/-- **SINGLE CODIMENSION-3 CIRCLE-TUBE AVOIDANCE (ZERO SARD, ZERO SMOOTHNESS!)**:
Given ANY topological space `M`, ANY open embedding `Φ : BoundaryS1 × Q3Open (1 + 1/64) → M`
(with closed core `Core := Φ '' (BoundaryS1 × {y | q3Gauge y ≤ 1})`), and ANY continuous disc
`F : C(ClosedD2, M)` whose boundary `F(S¹)` avoids `Core`:
constructs a continuous disc `F' : C(ClosedD2, M)` such that:
1. `Disjoint (Set.range F') Core` (COMPLETELY avoids `Core`!),
2. `∀ u, F u ∉ Set.range Φ → F' u = F u`,
3. `∀ u, F u ∈ Set.range Φ → F' u ∈ Set.range Φ`,
4. `∀ z : BoundaryS1, F' (boundaryS1ToD2 z) = F (boundaryS1ToD2 z)`! -/
theorem exists_disc_avoid_codim3_circleTube_4d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (Φ : BoundaryS1 × Q3Open (1 + 1 / 64) → M)
    (hΦ : Topology.IsOpenEmbedding Φ)
    (F : C(ClosedD2, M))
    (hFbdy : Disjoint (Set.range (fun z : BoundaryS1 => F (boundaryS1ToD2 z)))
      (Φ '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1})) :
    ∃ F' : C(ClosedD2, M),
      Disjoint (Set.range F') (Φ '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1}) ∧
      (∀ u : ClosedD2, F u ∉ Set.range Φ → F' u = F u) ∧
      (∀ u : ClosedD2, F u ∈ Set.range Φ → F' u ∈ Set.range Φ) ∧
      (∀ z : BoundaryS1, F' (boundaryS1ToD2 z) = F (boundaryS1ToD2 z)) := by
  classical
  let Core : Set M := Φ '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1}
  have : CompactSpace BoundaryS1 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Shortcut: if `F` ALREADY avoids `Core`, we are immediately done!
  by_cases hAvoid : Disjoint (Set.range F) Core
  · exact ⟨F, hAvoid, fun _ _ => rfl, fun _ h => h, fun _ => rfl⟩
  -- Otherwise pick `δ_out ∈ (0, 1/128)` so that `F(S¹)` avoids `Φ '' {q3Gauge ≤ 1 + 2 * δ_out}`!
  let eΦ : BoundaryS1 × Q3Open (1 + 1 / 64) ≃ₜ Set.range Φ := hΦ.toHomeomorph
  have hU_open : IsOpen (Set.range Φ) := hΦ.isOpen_range
  let tubeClosed : ℝ → Set M := fun R =>
    Φ '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ R}
  let tubeOpen : ℝ → Set M := fun R =>
    Φ '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 < R}
  have htubeOpen_open : ∀ R : ℝ, IsOpen (tubeOpen R) := fun R =>
    hΦ.isOpenMap _ (isOpen_lt (continuous_q3Gauge.comp (continuous_subtype_val.comp continuous_snd))
      continuous_const)
  have htubeClosed_cpt : ∀ R : ℝ, R < 1 + 1 / 64 → IsCompact (tubeClosed R) := fun R hR => by
    have : CompactSpace (Q3Closed R) := isCompact_iff_compactSpace.mp (isCompact_Q3Closed R)
    let jR : BoundaryS1 × Q3Closed R → BoundaryS1 × Q3Open (1 + 1 / 64) :=
      fun p => (p.1, ⟨p.2.1, lt_of_le_of_lt p.2.2 hR⟩)
    have hjR_cont : Continuous jR :=
      continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)
    have hEq : tubeClosed R = (Φ ∘ jR) '' Set.univ := by
      ext m; constructor
      · rintro ⟨⟨θ, y⟩, hy, rfl⟩; exact ⟨(θ, ⟨y.1, hy⟩), trivial, rfl⟩
      · rintro ⟨⟨θ, y⟩, _, rfl⟩; exact ⟨(θ, ⟨y.1, lt_of_le_of_lt y.2 hR⟩), y.2, rfl⟩
    rw [hEq]
    exact isCompact_univ.image (hΦ.continuous.comp hjR_cont)
  have hδ_ex : ∃ δ_out : ℝ, 0 < δ_out ∧ δ_out < 1 / 256 ∧
      Disjoint (Set.range (fun z : BoundaryS1 => F (boundaryS1ToD2 z))) (tubeClosed (1 + 2 * δ_out)) := by
    let BdyImg : Set M := Set.range (fun z : BoundaryS1 => F (boundaryS1ToD2 z))
    have hBdy_cpt : IsCompact BdyImg :=
      isCompact_range (F.continuous.comp (continuous_subtype_val.subtype_mk _))
    let K_bdy : Set BoundaryS1 := {z : BoundaryS1 | F (boundaryS1ToD2 z) ∈ tubeClosed (1 + 1 / 128)}
    have hKbdy_cpt : IsCompact K_bdy :=
      ((htubeClosed_cpt _ (by norm_num)).isClosed.preimage
        (F.continuous.comp (continuous_subtype_val.subtype_mk _))).isCompact
    by_cases hne : K_bdy.Nonempty
    · let g_bdy : K_bdy → ℝ := fun z =>
        q3Gauge (eΦ.symm ⟨F (boundaryS1ToD2 z.1), by
          rcases z.2 with ⟨p, _, hp⟩; exact ⟨p, hp⟩⟩).2.1
      have hg_cont : Continuous g_bdy :=
        continuous_q3Gauge.comp (continuous_subtype_val.comp (continuous_snd.comp
          (eΦ.symm.continuous.comp (Continuous.subtype_mk
            (F.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)) _))))
      have : CompactSpace K_bdy := isCompact_iff_compactSpace.mp hKbdy_cpt
      obtain ⟨z₀, _, hz₀_min⟩ := isCompact_univ.exists_isMinOn
        (by rcases hne with ⟨z, hz⟩; exact ⟨⟨z, hz⟩, trivial⟩) hg_cont.continuousOn
      have hg_gt1 : 1 < g_bdy z₀ := by
        by_contra hle; push Not at hle
        set p := eΦ.symm ⟨F (boundaryS1ToD2 z₀.1), by rcases z₀.2 with ⟨q, _, hq⟩; exact ⟨q, hq⟩⟩
        have hFp : Φ p = F (boundaryS1ToD2 z₀.1) := congrArg Subtype.val (eΦ.apply_symm_apply _)
        exact Set.disjoint_left.mp hFbdy ⟨z₀.1, rfl⟩ ⟨p, hle, hFp⟩
      let δ_out : ℝ := min (1 / 512) ((g_bdy z₀ - 1) / 3)
      refine ⟨δ_out, lt_min (by norm_num) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨p, hp_le, hp_eq⟩
      have hzK : z ∈ K_bdy := ⟨p, by
        change q3Gauge p.2.1 ≤ 1 + 1 / 128
        have hp' : q3Gauge p.2.1 ≤ 1 + 2 * δ_out := hp_le
        have : δ_out ≤ 1 / 512 := min_le_left _ _
        linarith, hp_eq⟩
      have hmin : g_bdy z₀ ≤ g_bdy ⟨z, hzK⟩ := hz₀_min trivial
      have hval : g_bdy ⟨z, hzK⟩ = q3Gauge p.2.1 := by
        dsimp only [g_bdy]
        have heq : eΦ.symm ⟨F (boundaryS1ToD2 z), ⟨p, hp_eq⟩⟩ = p := by
          apply eΦ.injective; rw [eΦ.apply_symm_apply]; exact Subtype.ext hp_eq.symm
        rw [heq]
      have hp' : q3Gauge p.2.1 ≤ 1 + 2 * δ_out := hp_le
      have hδle : δ_out ≤ (g_bdy z₀ - 1) / 3 := min_le_right _ _
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 512, by norm_num, by norm_num, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨p, hp_le, hp_eq⟩
      have hp' : q3Gauge p.2.1 ≤ 1 + 2 * (1 / 512) := hp_le
      have hzK : z ∈ K_bdy := ⟨p, by change q3Gauge p.2.1 ≤ 1 + 1 / 128; linarith, hp_eq⟩
      rw [hne] at hzK; exact hzK
  obtain ⟨δ_out, hδ_pos, hδ_lt, hFbdy_out⟩ := hδ_ex
  -- Define compact inner preimage `A := F ⁻¹' tubeClosed (1 + δ_out)` inside open `V := F ⁻¹' tubeOpen (1 + 2 * δ_out)`!
  let A : Set ClosedD2 := F ⁻¹' tubeClosed (1 + δ_out)
  let V : Set ClosedD2 := F ⁻¹' tubeOpen (1 + 2 * δ_out)
  have hA_cpt : IsCompact A :=
    ((htubeClosed_cpt _ (by linarith)).isClosed.preimage F.continuous).isCompact
  have hV_open : IsOpen V := (htubeOpen_open _).preimage F.continuous
  have hA_sub_V : A ⊆ V := by
    rintro u ⟨p, hp, hpeq⟩
    have hp' : q3Gauge p.2.1 ≤ 1 + δ_out := hp
    exact ⟨p, by change q3Gauge p.2.1 < 1 + 2 * δ_out; linarith, hpeq⟩
  have hV_sub_U : ∀ u ∈ V, F u ∈ Set.range Φ := fun u ⟨p, _, hp⟩ => ⟨p, hp⟩
  have hV_sub_OpenD2 : ∀ u ∈ V, ‖(u : Euc 2)‖ < 1 := fun u hu => by
    by_contra hge
    have hnorm1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (norm_le_one_of_closedD2 u) (not_lt.mp hge)
    let zS : BoundaryS1 := ⟨u.1, by rw [mem_sphere_zero_iff_norm]; exact hnorm1⟩
    have hu_eq : u = boundaryS1ToD2 zS := Subtype.ext rfl
    rcases hu with ⟨p, hp_lt, hp_eq⟩
    have hp' : q3Gauge p.2.1 < 1 + 2 * δ_out := hp_lt
    exact Set.disjoint_left.mp hFbdy_out ⟨zS, rfl⟩
      ⟨p, by change q3Gauge p.2.1 ≤ 1 + 2 * δ_out; exact hp'.le, hp_eq.trans (congrArg F hu_eq)⟩
  -- Continuous 3D fiber coordinate `π₃ : V → Euc 3`!
  let π₃ : V → Euc 3 := fun u => (eΦ.symm ⟨F u.1, hV_sub_U u.1 u.2⟩).2.1
  have hπ₃_cont : Continuous π₃ :=
    continuous_subtype_val.comp (continuous_snd.comp (eΦ.symm.continuous.comp
      (Continuous.subtype_mk (F.continuous.comp continuous_subtype_val) _)))
  have hπ₃_eq : ∀ (u : ClosedD2) (hu : u ∈ V) (p : BoundaryS1 × Q3Open (1 + 1 / 64)),
      Φ p = F u → π₃ ⟨u, hu⟩ = p.2.1 := fun u hu p hpeq => by
    dsimp only [π₃]
    have h1 : eΦ.symm ⟨F u, hV_sub_U u hu⟩ = p := by
      apply eΦ.injective; rw [eΦ.apply_symm_apply]; exact Subtype.ext hpeq.symm
    rw [h1]
  -- Choose Courant PL approximation `G : Euc 2 → Euc 3` and avoiding point `v : Euc 3`!
  let η_pl : ℝ := δ_out / 16
  have hηpl_pos : 0 < η_pl := by positivity
  have hA_ne : A.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    apply hAvoid
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨p, hp, hpeq⟩
    have hp' : q3Gauge p.2.1 ≤ 1 := hp
    have huA : u ∈ A := ⟨p, by change q3Gauge p.2.1 ≤ 1 + δ_out; linarith only [hp', hδ_pos], hpeq⟩
    rw [hne] at huA; exact huA
  obtain ⟨G, v, hG_cont, hv_gauge0, hG_on_A⟩ :=
    exists_courant_pl_avoid_3d_on_compact hA_cpt hA_ne hV_open hA_sub_V hV_sub_OpenD2 π₃ hπ₃_cont hηpl_pos
  have hv_gauge : q3Gauge v < δ_out / 16 := hv_gauge0
  -- Blend `π₃` with `G` on `V`, then apply `pushOut3D (1 + 3/8 * δ_out) (1 + 5/8 * δ_out) v`!
  let R_lo : ℝ := 1 + 3 / 8 * δ_out
  let R_hi : ℝ := 1 + 5 / 8 * δ_out
  have hRlo_pos : 0 < R_lo := by dsimp [R_lo]; linarith
  have hRlo_hi : R_lo < R_hi := by dsimp [R_lo, R_hi]; linarith
  let αBlend : V → ℝ := fun u =>
    max 0 (min 1 ((1 + δ_out - q3Gauge (π₃ u)) / (δ_out / 2)))
  have hα_cont : Continuous αBlend :=
    continuous_const.max (continuous_const.min
      ((continuous_const.sub (continuous_q3Gauge.comp hπ₃_cont)).div_const (δ_out / 2)))
  have hα_bounds : ∀ u : V, 0 ≤ αBlend u ∧ αBlend u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let y₁ : V → Euc 3 := fun u => (1 - αBlend u) • π₃ u + αBlend u • G u.1.1
  have hy₁_cont : Continuous y₁ :=
    ((continuous_const.sub hα_cont).smul hπ₃_cont).add
      (hα_cont.smul (hG_cont.comp (continuous_subtype_val.comp continuous_subtype_val)))
  have hy₁_eq_π₃_out : ∀ u : V, 1 + δ_out ≤ q3Gauge (π₃ u) → y₁ u = π₃ u := fun u hge => by
    have hα0 : αBlend u = 0 := by
      unfold αBlend
      apply max_eq_left
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    dsimp only [y₁]; rw [hα0, sub_zero, one_smul, zero_smul, add_zero]
  have hmemA_of_gauge : ∀ (u : V), q3Gauge (π₃ u) ≤ 1 + δ_out → u.1 ∈ A := by
    intro u hle
    rcases u.2 with ⟨p, _, hpeq⟩
    refine ⟨p, ?_, hpeq⟩
    change q3Gauge p.2.1 ≤ 1 + δ_out
    rwa [← hπ₃_eq u.1 u.2 p hpeq]
  have hy₁_diff_lt : ∀ (u : V), q3Gauge (π₃ u) ≤ 1 + δ_out → q3Gauge (y₁ u - π₃ u) < η_pl := by
    intro u hle
    have huA : u.1 ∈ A := hmemA_of_gauge u hle
    have hGdiff : q3Gauge (G u.1.1 - π₃ u) < η_pl :=
      (q3Gauge_le_norm _).trans_lt (hG_on_A u.1 huA).2
    have hEq : y₁ u - π₃ u = αBlend u • (G u.1.1 - π₃ u) := by dsimp only [y₁]; module
    rw [hEq, q3Gauge_smul (hα_bounds u).1]
    exact (mul_le_of_le_one_left (q3Gauge_nonneg _) (hα_bounds u).2).trans_lt hGdiff
  have hy₁_ne_v : ∀ u : V, y₁ u ≠ v := by
    intro u
    by_cases h1 : q3Gauge (π₃ u) ≤ 1 + δ_out / 2
    · have huA : u.1 ∈ A := hmemA_of_gauge u (by linarith)
      have hα1 : αBlend u = 1 := by
        unfold αBlend
        have hge1 : 1 ≤ (1 + δ_out - q3Gauge (π₃ u)) / (δ_out / 2) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      have hyG : y₁ u = G u.1.1 := by
        dsimp only [y₁]; rw [hα1, sub_self, zero_smul, zero_add, one_smul]
      rw [hyG]; exact (hG_on_A u.1 huA).1
    · push Not at h1
      by_cases h2 : q3Gauge (π₃ u) ≤ 1 + δ_out
      · have hdiff : q3Gauge (y₁ u - π₃ u) < η_pl := hy₁_diff_lt u h2
        have hge : 1 + δ_out / 4 < q3Gauge (y₁ u) := by
          have hsub := q3Gauge_sub_le (π₃ u) (y₁ u)
          have hsym : q3Gauge (π₃ u - y₁ u) = q3Gauge (y₁ u - π₃ u) := by
            rw [← q3Gauge_neg, neg_sub]
          rw [hsym] at hsub
          dsimp only [η_pl] at hdiff; linarith
        intro heq; rw [heq] at hge; linarith
      · push Not at h2
        rw [hy₁_eq_π₃_out u h2.le]
        intro heq; rw [heq] at h2; linarith
  have hy₁_mem_open : ∀ u : V, pushOut3D R_lo R_hi v (y₁ u) ∈ Q3Open (1 + 1 / 64) := by
    intro u
    by_cases h1 : q3Gauge (π₃ u) ≤ 1 + δ_out
    · have hdiff : q3Gauge (y₁ u - π₃ u) < η_pl := hy₁_diff_lt u h1
      have hy₁_le : q3Gauge (y₁ u) < 1 + δ_out + η_pl := by
        have hsub := q3Gauge_sub_le (y₁ u) (π₃ u)
        linarith only [h1, hdiff, hsub]
      by_cases hge : q3Gauge (y₁ u - v) ≥ R_hi
      · rw [pushOut3D_fix_outside hge]
        change q3Gauge (y₁ u) < 1 + 1 / 64
        dsimp only [η_pl] at hy₁_le
        linarith only [hy₁_le, hδ_lt]
      · have hbd := (pushOut3D_gauge_bounds hRlo_pos hRlo_hi (hy₁_ne_v u)).2 (le_of_not_ge hge)
        have hadd := q3Gauge_add_le (pushOut3D R_lo R_hi v (y₁ u) - v) v
        rw [sub_add_cancel] at hadd
        change q3Gauge (pushOut3D R_lo R_hi v (y₁ u)) < 1 + 1 / 64
        dsimp only [R_hi] at hbd
        linarith only [hbd, hadd, hv_gauge, hδ_lt]
    · push Not at h1
      rw [hy₁_eq_π₃_out u h1.le]
      have hge : R_hi ≤ q3Gauge (π₃ u - v) := by
        have hsub := q3Gauge_sub_le (π₃ u) v
        dsimp only [R_hi]
        linarith only [h1, hsub, hv_gauge, hδ_pos]
      rw [pushOut3D_fix_outside hge]
      rcases u.2 with ⟨p, hp_lt, hp_eq⟩
      rw [hπ₃_eq u.1 u.2 p hp_eq]
      have hp' : q3Gauge p.2.1 < 1 + 2 * δ_out := hp_lt
      change q3Gauge p.2.1 < 1 + 1 / 64
      linarith only [hp', hδ_lt]
  have hy₁_gt1 : ∀ u : V, 1 < q3Gauge (pushOut3D R_lo R_hi v (y₁ u)) := by
    intro u
    have hbd := (pushOut3D_gauge_bounds hRlo_pos hRlo_hi (hy₁_ne_v u)).1
    have hadd := q3Gauge_add_le (pushOut3D R_lo R_hi v (y₁ u)) (-v)
    rw [← sub_eq_add_neg, q3Gauge_neg] at hadd
    have hlo : R_lo = 1 + 3 / 8 * δ_out := rfl
    linarith only [hlo, hbd, hadd, hv_gauge, hδ_pos]
  -- Final modified disc `F'`:
  let F'fun : ClosedD2 → M := fun u =>
    if hu : u ∈ V then
      let θ := (eΦ.symm ⟨F u, hV_sub_U u hu⟩).1
      Φ (θ, ⟨pushOut3D R_lo R_hi v (y₁ ⟨u, hu⟩), hy₁_mem_open ⟨u, hu⟩⟩)
    else F u
  have hF'_fix_out : ∀ u : ClosedD2, u ∉ A → F'fun u = F u := by
    intro u huA
    by_cases huV : u ∈ V
    · dsimp only [F'fun]; rw [dite_eq_left huV]
      have hgt : 1 + δ_out < q3Gauge (π₃ ⟨u, huV⟩) := by
        by_contra hle; push Not at hle
        exact huA (hmemA_of_gauge ⟨u, huV⟩ hle)
      have hge : R_hi ≤ q3Gauge (π₃ ⟨u, huV⟩ - v) := by
        have hsub := q3Gauge_sub_le (π₃ ⟨u, huV⟩) v
        dsimp only [R_hi]; linarith only [hgt, hsub, hv_gauge, hδ_pos]
      have hval : pushOut3D R_lo R_hi v (y₁ ⟨u, huV⟩) = π₃ ⟨u, huV⟩ := by
        rw [hy₁_eq_π₃_out ⟨u, huV⟩ hgt.le, pushOut3D_fix_outside hge]
      have hpair : ((eΦ.symm ⟨F u, hV_sub_U u huV⟩).1,
          (⟨pushOut3D R_lo R_hi v (y₁ ⟨u, huV⟩), hy₁_mem_open ⟨u, huV⟩⟩ : Q3Open (1 + 1 / 64))) =
          eΦ.symm ⟨F u, hV_sub_U u huV⟩ :=
        Prod.ext rfl (Subtype.ext hval)
      rw [hpair]
      exact congrArg Subtype.val (eΦ.apply_symm_apply ⟨F u, hV_sub_U u huV⟩)
    · dsimp only [F'fun]; rw [dite_eq_right huV]
  -- Continuity of `F'fun` via open cover `{V, Aᶜ}`!
  have hF'_cont : Continuous F'fun := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases huV : u ∈ V
    · have hcont_V : Continuous (fun w : V =>
          Φ ((eΦ.symm ⟨F w.1, hV_sub_U w.1 w.2⟩).1,
            ⟨pushOut3D R_lo R_hi v (y₁ w), hy₁_mem_open w⟩)) := by
        refine hΦ.continuous.comp ?_
        refine (continuous_fst.comp (eΦ.symm.continuous.comp
          (Continuous.subtype_mk (F.continuous.comp continuous_subtype_val) _))).prodMk ?_
        refine Continuous.subtype_mk ?_ _
        exact (continuousOn_pushOut3D hRlo_pos hRlo_hi v).comp_continuous hy₁_cont hy₁_ne_v
      have hcont_res : Continuous (V.domRestrict F'fun) :=
        hcont_V.congr fun w => by change _ = F'fun w.1; dsimp only [F'fun]; rw [dite_eq_left w.2]
      exact (continuousOn_iff_continuous_domRestrict.mpr hcont_res).continuousAt (hV_open.mem_nhds huV)
    · have huNotA : u ∈ Aᶜ := fun hA => huV (hA_sub_V hA)
      have hEq : F'fun =ᶠ[𝓝 u] F :=
        Filter.mem_of_superset (hA_cpt.isClosed.isOpen_compl.mem_nhds huNotA) fun w hw => hF'_fix_out w hw
      exact F.continuous.continuousAt.congr hEq.symm
  refine ⟨⟨F'fun, hF'_cont⟩, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨p, hp_le, hp_eq⟩
    have hp' : q3Gauge p.2.1 ≤ 1 := hp_le
    change Φ p = F'fun u at hp_eq
    by_cases huV : u ∈ V
    · dsimp only [F'fun] at hp_eq
      rw [dite_eq_left huV] at hp_eq
      have hpeq := hΦ.injective hp_eq.symm
      have hval : pushOut3D R_lo R_hi v (y₁ ⟨u, huV⟩) = p.2.1 :=
        congrArg (fun q : BoundaryS1 × Q3Open (1 + 1 / 64) => q.2.1) hpeq
      have hgt1 := hy₁_gt1 ⟨u, huV⟩
      rw [hval] at hgt1
      linarith only [hp', hgt1]
    · have hF'eq : F'fun u = F u := by dsimp only [F'fun]; rw [dite_eq_right huV]
      rw [hF'eq] at hp_eq
      exact huV ⟨p, by change q3Gauge p.2.1 < 1 + 2 * δ_out; linarith only [hp', hδ_pos], hp_eq⟩
  · intro u huNotU
    have huNotV : u ∉ V := fun huV => huNotU (hV_sub_U u huV)
    change F'fun u = F u; dsimp only [F'fun]; exact dite_eq_right huNotV
  · intro u huU
    change F'fun u ∈ Set.range Φ
    by_cases huV : u ∈ V
    · dsimp only [F'fun]; rw [dite_eq_left huV]; exact ⟨_, rfl⟩
    · have : F'fun u = F u := by dsimp only [F'fun]; rw [dite_eq_right huV]
      rw [this]; exact huU
  · intro z
    apply hF'_fix_out (boundaryS1ToD2 z)
    intro hA
    rcases hA with ⟨p, hp_le, hp_eq⟩
    have hp' : q3Gauge p.2.1 ≤ 1 + δ_out := hp_le
    exact Set.disjoint_left.mp hFbdy_out ⟨z, rfl⟩
      ⟨p, by change q3Gauge p.2.1 ≤ 1 + 2 * δ_out; linarith only [hp', hδ_pos], hp_eq⟩

/-- **LOCALLY-FINITE PAIRWISE-DISJOINT CODIMENSION-3 COLLAR AVOIDANCE (`exists_disc_avoid_codim3_circleTubes_4d`)**:
Given ANY locally finite pairwise disjoint family of open thickened collars
`Φ : κ → BoundaryS1 × Q3Open (1 + 1/64) → M` (with closed inner cores
`Core k := Φ k '' {p | q3Gauge p.2.1 ≤ 1}`) and ANY continuous disc `F₀ : C(ClosedD2, M)` whose
boundary avoids `⋃ k, Core k`:
modifies `F₀` ONLY inside the finitely many tubes `Set.range (Φ k)` that `F₀` meets, producing
`F' : C(ClosedD2, M)` completely disjoint from `⋃ k, Core k` and agreeing with `F₀` on `BoundaryS1`! -/
theorem exists_disc_avoid_codim3_circleTubes_4d
    {M κ : Type*} [TopologicalSpace M] [T2Space M]
    (Φ : κ → BoundaryS1 × Q3Open (1 + 1 / 64) → M)
    (hΦ_open : ∀ k, Topology.IsOpenEmbedding (Φ k))
    (hΦ_pw : Pairwise (Disjoint on fun k => Set.range (Φ k)))
    (hΦ_lf : LocallyFinite (fun k => Set.range (Φ k)))
    (F₀ : C(ClosedD2, M))
    (hF₀_bdy : Disjoint (Set.range (fun z : BoundaryS1 => F₀ (boundaryS1ToD2 z)))
      (⋃ k : κ, Φ k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1})) :
    ∃ F' : C(ClosedD2, M),
      Disjoint (Set.range F')
        (⋃ k : κ, Φ k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1}) ∧
      (∀ z : BoundaryS1, F' (boundaryS1ToD2 z) = F₀ (boundaryS1ToD2 z)) ∧
      (∀ u : ClosedD2, F' u = F₀ u ∨ ∃ k : κ, F₀ u ∈ Set.range (Φ k) ∧ F' u ∈ Set.range (Φ k)) := by
  classical
  let Core : κ → Set M := fun k =>
    Φ k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1}
  have hCore_sub : ∀ k, Core k ⊆ Set.range (Φ k) := by
    rintro k _ ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
  -- Only finitely many `k : κ` have `Set.range (Φ k)` meeting compact `Set.range F₀`!
  have hK_fin : {k : κ | (Set.range (Φ k) ∩ Set.range F₀).Nonempty}.Finite := by
    have hF₀_cpt : IsCompact (Set.range F₀) := isCompact_range F₀.continuous
    choose U hUx hUfin using hΦ_lf
    obtain ⟨S, _, hS_sub⟩ := hF₀_cpt.elim_nhds_subcover U (fun x _ => hUx x)
    have hsub : {k : κ | (Set.range (Φ k) ∩ Set.range F₀).Nonempty} ⊆
        ⋃ x ∈ S, {k : κ | (Set.range (Φ k) ∩ U x).Nonempty} := by
      rintro k ⟨m, hmΦ, hmF⟩
      obtain ⟨x, hxS, hmx⟩ := Set.mem_iUnion₂.mp (hS_sub hmF)
      exact Set.mem_iUnion₂.mpr ⟨x, hxS, m, hmΦ, hmx⟩
    exact (S.finite_toSet.biUnion fun x _ => hUfin x).subset hsub
  let Kfin : Finset κ := hK_fin.toFinset
  have hind : ∀ S : Finset κ, S ⊆ Kfin →
      ∃ F : C(ClosedD2, M),
        (∀ u : ClosedD2, F u = F₀ u ∨ ∃ k ∈ S, F₀ u ∈ Set.range (Φ k) ∧ F u ∈ Set.range (Φ k)) ∧
        (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = F₀ (boundaryS1ToD2 z)) ∧
        (∀ k ∈ S, Disjoint (Set.range F) (Core k)) ∧
        (∀ k : κ, k ∉ Kfin → Disjoint (Set.range F) (Set.range (Φ k))) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      intro _
      refine ⟨F₀, fun _ => Or.inl rfl, fun _ => rfl, fun _ h => absurd h (Finset.notMem_empty _),
        fun k hk => ?_⟩
      rw [Set.disjoint_left]
      intro m hmF hmΦ
      exact hk (hK_fin.mem_toFinset.mpr ⟨m, hmΦ, hmF⟩)
    | cons k T hkT ih =>
      intro hkTsub
      have hTsub : T ⊆ Kfin := fun j hj => hkTsub (Finset.mem_cons_of_mem hj)
      obtain ⟨FT, hFT_move, hFT_bdy, hFT_clearT, hFT_clearOut⟩ := ih hTsub
      have hFT_bdy_k : Disjoint (Set.range (fun z : BoundaryS1 => FT (boundaryS1ToD2 z))) (Core k) := by
        have hEq : Set.range (fun z : BoundaryS1 => FT (boundaryS1ToD2 z)) =
            Set.range (fun z : BoundaryS1 => F₀ (boundaryS1ToD2 z)) := by
          ext m; simp only [Set.mem_range, hFT_bdy]
        rw [hEq]
        exact hF₀_bdy.mono_right (Set.subset_iUnion Core k)
      obtain ⟨F', hF'_noK, hF'_out, hF'_in, hF'_bdy⟩ :=
        exists_disc_avoid_codim3_circleTube_4d (Φ k) (hΦ_open k) FT hFT_bdy_k
      refine ⟨F', ?_, fun z => (hF'_bdy z).trans (hFT_bdy z), ?_, ?_⟩
      · intro u
        by_cases huΦ : FT u ∈ Set.range (Φ k)
        · rcases hFT_move u with hEq | ⟨j, hjT, _, hjΦ⟩
          · right; exact ⟨k, Finset.mem_cons_self k T, hEq ▸ huΦ, hF'_in u huΦ⟩
          · exfalso
            have hne : k ≠ j := fun h => hkT (h ▸ hjT)
            exact Set.disjoint_left.mp (hΦ_pw hne) huΦ hjΦ
        · rw [hF'_out u huΦ]
          rcases hFT_move u with hEq | ⟨j, hjT, h0j, hTj⟩
          · exact Or.inl hEq
          · exact Or.inr ⟨j, Finset.mem_cons_of_mem hjT, h0j, hTj⟩
      · intro j hj
        rcases Finset.mem_cons.mp hj with rfl | hjT
        · exact hF'_noK
        · rw [Set.disjoint_left]
          rintro _ ⟨u, rfl⟩ hmCore
          by_cases huΦ : FT u ∈ Set.range (Φ k)
          · have hne : k ≠ j := fun h => hkT (h ▸ hjT)
            exact Set.disjoint_left.mp (hΦ_pw hne) (hF'_in u huΦ) (hCore_sub j hmCore)
          · rw [hF'_out u huΦ] at hmCore
            exact Set.disjoint_left.mp (hFT_clearT j hjT) ⟨u, rfl⟩ hmCore
      · intro j hjNot
        rw [Set.disjoint_left]
        rintro _ ⟨u, rfl⟩ hmΦj
        by_cases huΦ : FT u ∈ Set.range (Φ k)
        · have hne : k ≠ j := fun h => hjNot (h ▸ hkTsub (Finset.mem_cons_self k T))
          exact Set.disjoint_left.mp (hΦ_pw hne) (hF'_in u huΦ) hmΦj
        · rw [hF'_out u huΦ] at hmΦj
          exact Set.disjoint_left.mp (hFT_clearOut j hjNot) ⟨u, rfl⟩ hmΦj
  obtain ⟨F_fin, hF_move, hF_bdy, hF_clearIn, hF_clearOut⟩ := hind Kfin Subset.rfl
  refine ⟨F_fin, ?_, hF_bdy, fun u => ?_⟩
  · rw [Set.disjoint_iUnion_right]
    intro k
    by_cases hk : k ∈ Kfin
    · exact hF_clearIn k hk
    · exact (hF_clearOut k hk).mono_right (hCore_sub k)
  · rcases hF_move u with hEq | ⟨k, _, h0, hF⟩
    · exact Or.inl hEq
    · exact Or.inr ⟨k, h0, hF⟩

end Part1Codim3CollarAvoidance

/-! ## Part 2 — Universal Two-Scale `one_connected_compl_all` on `M \ (⋃ Σ ∪ ⋃ col)` -/

section Part2SphereCollarOneConnected

private lemma continuous_euc4ToEuc2Prod_s34 : Continuous euc4ToEuc2Prod := by
  have h1 : Continuous (fun x : Euc4 => (WithLp.toLp 2 ![x 0, x 1] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
  have h2 : Continuous (fun x : Euc4 => (WithLp.toLp 2 ![x 2, x 3] : Euc 2)) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
  exact h1.prodMk h2

private lemma four_step_proximity_lt_delta {δ : ControlRadius}
    {x₀ x₁ x₂ x₃ x₄ : HalfLine}
    (h01 : dist x₀ x₁ < chainControlRadius δ 4 (by omega) x₀)
    (h12 : dist x₁ x₂ < chainControlRadius δ 4 (by omega) x₁)
    (h23 : dist x₂ x₃ < chainControlRadius δ 4 (by omega) x₂)
    (h34 : dist x₃ x₄ < chainControlRadius δ 4 (by omega) x₃) :
    dist x₀ x₄ < δ x₀ := by
  let δ₄ : ControlRadius := chainControlRadius δ 4 (by omega)
  have hlip : ∀ a b : HalfLine, |δ₄ a - δ₄ b| ≤ (1 / 16 : ℝ) * dist a b := fun a b => by
    have h := chainControlRadius_lipschitz δ (N := 4) (by omega) a b
    norm_num at h; exact h
  have hδ₄_le : δ₄ x₀ ≤ δ x₀ / 16 := by
    have h := chainControlRadius_le δ (N := 4) (by omega) x₀
    norm_num at h; exact h
  have hδ₀_pos : 0 < δ₄ x₀ := δ₄.pos x₀
  have h1 : δ₄ x₁ < (17 / 16 : ℝ) * δ₄ x₀ := by
    have hl := (abs_le.mp (hlip x₁ x₀)).2
    rw [dist_comm x₁ x₀] at hl; linarith
  have hd02 : dist x₀ x₂ < (33 / 16 : ℝ) * δ₄ x₀ := by
    have ht := dist_triangle x₀ x₁ x₂; linarith
  have h2 : δ₄ x₂ < (289 / 256 : ℝ) * δ₄ x₀ := by
    have hl := (abs_le.mp (hlip x₂ x₀)).2
    rw [dist_comm x₂ x₀] at hl; linarith
  have hd03 : dist x₀ x₃ < (817 / 256 : ℝ) * δ₄ x₀ := by
    have ht := dist_triangle x₀ x₂ x₃; linarith
  have h3 : δ₄ x₃ < (4913 / 4096 : ℝ) * δ₄ x₀ := by
    have hl := (abs_le.mp (hlip x₃ x₀)).2
    rw [dist_comm x₃ x₀] at hl; linarith
  have hd04 : dist x₀ x₄ ≤ dist x₀ x₃ + dist x₃ x₄ := dist_triangle x₀ x₃ x₄
  linarith

/-- **Meridional Null-Homotopy Around ANY Embedded 2-Sphere Crossing Using a Framed Geometric Dual**
(generalizing `pi1_negligible_meridian_of_geometric_dual` from disc obstacles to arbitrary obstacles `Obs`):
Every continuous loop `γ` inside `T.chart.scaledEmbed '' (closedBall 0 1 \ PlaneA)` caps off inside
`T.chart.imgBall ∪ Set.range g'.core` while completely avoiding `Obs`! -/
theorem pi1_negligible_meridian_of_sphere_dual_general
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_c : ControlRadius} {Obs A_set B_set : Set M}
    (g' : CInfFramedSphere M ∅)
    (x₀ : SphereS2) {p : M}
    (T : SmoothTransverseChart r δ_c ∅ A_set B_set p)
    (hchart_excl : Obs ∩ (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1) ⊆
      T.chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1))
    (hunique : ∀ x : SphereS2, g'.core x ∈ Obs → x = x₀)
    {R : ℝ} (hR : 0 < R) (a : Euc 2) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (har₀ : ‖a‖ ^ 2 + r₀ ^ 2 ≤ 1)
    (hmeridian : ∀ z : BoundaryS1,
      g'.core (puncturedSphereCap x₀ hR (boundaryS1ToD2 z)) =
        T.chart.scaledEmbed (euc2ProdToEuc4 (a, r₀ • (z : Euc 2))))
    (γ : C(BoundaryS1, M))
    (hγ_in : ∀ z : BoundaryS1,
      γ z ∈ T.chart.scaledEmbed '' {x : Euc4 | x ∈ Metric.closedBall (0 : Euc4) 1 ∧ x ∉ DiffTop.PlaneA}) :
    ∃ H : C(ClosedD2, M),
      (∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ z) ∧
      Set.range H ⊆ T.chart.imgBall ∪ Set.range g'.core ∧
      Disjoint (Set.range H) Obs := by
  have h1le : 1 * T.chart.scale ≤ T.chart.radius := by linarith [T.scale_four, T.chart.scale_pos]
  let fEmb : Metric.closedBall (0 : Euc4) 1 → (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 : Set M) :=
    fun x => ⟨T.chart.scaledEmbed x.1, ⟨x.1, x.2, rfl⟩⟩
  have hfEmb_isEmb : Topology.IsEmbedding fEmb := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    exact T.chart.scaledEmbed_isEmbedding h1le
  have hfEmb_surj : Function.Surjective fEmb := by
    rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  let eChart : Metric.closedBall (0 : Euc4) 1 ≃ₜ
      (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 : Set M) :=
    hfEmb_isEmb.toHomeomorphOfSurjective hfEmb_surj
  have hγ_ball : ∀ z : BoundaryS1, γ z ∈ T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 := by
    intro z; rcases hγ_in z with ⟨x, hx, hxz⟩; exact ⟨x, hx.1, hxz⟩
  let γChart : C(BoundaryS1, Euc4) :=
    ⟨fun z => (eChart.symm ⟨γ z, hγ_ball z⟩).1,
      continuous_subtype_val.comp (eChart.symm.continuous.comp (γ.continuous.subtype_mk hγ_ball))⟩
  have hγChart_ball : ∀ z : BoundaryS1, γChart z ∈ Metric.closedBall (0 : Euc4) 1 := fun z =>
    (eChart.symm ⟨γ z, hγ_ball z⟩).2
  have hγChart_eq : ∀ z : BoundaryS1, T.chart.scaledEmbed (γChart z) = γ z := fun z =>
    congrArg Subtype.val (eChart.apply_symm_apply ⟨γ z, hγ_ball z⟩)
  have hγChart_notA : ∀ z : BoundaryS1, γChart z ∉ DiffTop.PlaneA := by
    intro z hA
    rcases hγ_in z with ⟨x, ⟨hxB, hxnotA⟩, hxz⟩
    have heq : γChart z = x :=
      T.chart.scaledEmbed_injOn h1le (hγChart_ball z) hxB ((hγChart_eq z).trans hxz.symm)
    exact hxnotA (heq ▸ hA)
  have hv_ne : ∀ z : BoundaryS1, (euc4ToEuc2Prod (γChart z)).2 ≠ 0 := by
    intro z h0; apply hγChart_notA z
    exact ⟨congrArg (fun v : Euc 2 => v 0) h0, congrArg (fun v : Euc 2 => v 1) h0⟩
  let φ : C(BoundaryS1, BoundaryS1) :=
    ⟨fun z =>
        ⟨‖(euc4ToEuc2Prod (γChart z)).2‖⁻¹ • (euc4ToEuc2Prod (γChart z)).2, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr (hv_ne z)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv_ne z))]⟩,
      by
        have hv_cont : Continuous (fun z : BoundaryS1 => (euc4ToEuc2Prod (γChart z)).2) :=
          continuous_snd.comp (continuous_euc4ToEuc2Prod_s34.comp γChart.continuous)
        exact ((hv_cont.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hv_ne z)).smul hv_cont).subtype_mk _⟩
  let A_in : Set ClosedD2 := {x : ClosedD2 | ‖(x : Euc 2)‖ ≤ 1 / 2}
  let A_out : Set ClosedD2 := {x : ClosedD2 | 1 / 2 ≤ ‖(x : Euc 2)‖}
  have hA_in_cl : IsClosed A_in := isClosed_le continuous_subtype_val.norm continuous_const
  have hA_out_cl : IsClosed A_out := isClosed_le continuous_const continuous_subtype_val.norm
  have hcov : A_in ∪ A_out = Set.univ := by
    ext x; simp only [A_in, A_out, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
  let z_ref : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let uDir : ClosedD2 → BoundaryS1 := fun x =>
    ⟨if h : (x : Euc 2) = 0 then z_ref.1 else ‖(x : Euc 2)‖⁻¹ • (x : Euc 2), by
      by_cases h : (x : Euc 2) = 0
      · simp [dite_eq_left h]
      · simp only [dite_eq_right h, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  let doubleIn : ClosedD2 → ClosedD2 := fun x =>
    ⟨if h : ‖(x : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc 2) else 0, by
      by_cases h : ‖(x : Euc 2)‖ ≤ 1 / 2
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num)]; linarith
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let H_in : ClosedD2 → M := fun x =>
    g'.core (puncturedSphereCap x₀ hR (coneExtensionD2 φ (doubleIn x)))
  let homotPt : ClosedD2 → Euc4 := fun x =>
    let t : ℝ := 2 - 2 * ‖(x : Euc 2)‖
    (1 - t) • γChart (uDir x) + t • euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))
  let H_out : ClosedD2 → M := fun x => T.chart.scaledEmbed (homotPt x)
  let Hfun : ClosedD2 → M := fun x => if ‖(x : Euc 2)‖ ≤ 1 / 2 then H_in x else H_out x
  have hhomot_ball : ∀ x ∈ A_out, homotPt x ∈ Metric.closedBall (0 : Euc4) 1 := by
    intro x hx
    have hge : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ := hx
    have hle : ‖(x : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 x
    set t : ℝ := 2 - 2 * ‖(x : Euc 2)‖
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    have hnorm1 : ‖γChart (uDir x)‖ ≤ 1 := mem_closedBall_zero_iff.mp (hγChart_ball (uDir x))
    have hnorm2 : ‖euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ ≤ 1 := by
      have hsq : ‖euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ ^ 2 ≤ 1 := by
        have hsum : ‖euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ ^ 2 =
            ‖a‖ ^ 2 + ‖r₀ • (φ (uDir x) : Euc 2)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, Real.norm_eq_abs]; ring
        rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀,
          norm_eq_one_of_boundaryS1, mul_one]
        exact har₀
      nlinarith [norm_nonneg (euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2)))]
    rw [mem_closedBall_zero_iff]
    calc ‖homotPt x‖
        ≤ ‖(1 - t) • γChart (uDir x)‖ + ‖t • euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ :=
          norm_add_le _ _
      _ = (1 - t) * ‖γChart (uDir x)‖ + t * ‖euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 := by nlinarith [sub_nonneg.mpr ht1]
      _ = 1 := by ring
  have hhomot_notA : ∀ x ∈ A_out, homotPt x ∉ DiffTop.PlaneA := by
    intro x hx hA
    have hge : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ := hx
    have hle : ‖(x : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 x
    set t : ℝ := 2 - 2 * ‖(x : Euc 2)‖
    have ht0 : 0 ≤ t := by dsimp [t]; linarith
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    set v₀ : Euc 2 := (euc4ToEuc2Prod (γChart (uDir x))).2
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr (hv_ne (uDir x))
    have hproj2 : (euc4ToEuc2Prod (homotPt x)).2 = 0 := by
      ext i; fin_cases i
      · exact hA.1
      · exact hA.2
    have hcoef_pos : 0 < (1 - t) * ‖v₀‖ + t * r₀ := by
      by_cases ht_eq : t = 0
      · rw [ht_eq]; linarith
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hv₀_pos.le]
    have hEq2 : (euc4ToEuc2Prod (homotPt x)).2 =
        ((1 - t) * ‖v₀‖ + t * r₀) • (φ (uDir x) : Euc 2) := by
      ext i
      have hv₀_eq : v₀ = ‖v₀‖ • (φ (uDir x) : Euc 2) := by
        change v₀ = ‖v₀‖ • (‖v₀‖⁻¹ • v₀)
        rw [smul_smul, mul_inv_cancel₀ hv₀_pos.ne', one_smul]
      fin_cases i
      · change (1 - t) * (γChart (uDir x)) 2 + t * (r₀ * (φ (uDir x) : Euc 2) 0) =
          ((1 - t) * ‖v₀‖ + t * r₀) * (φ (uDir x) : Euc 2) 0
        have hv2 : (γChart (uDir x)) 2 = ‖v₀‖ * (φ (uDir x) : Euc 2) 0 := congrArg (fun u : Euc 2 => u 0) hv₀_eq
        rw [hv2]; ring
      · change (1 - t) * (γChart (uDir x)) 3 + t * (r₀ * (φ (uDir x) : Euc 2) 1) =
          ((1 - t) * ‖v₀‖ + t * r₀) * (φ (uDir x) : Euc 2) 1
        have hv3 : (γChart (uDir x)) 3 = ‖v₀‖ * (φ (uDir x) : Euc 2) 1 := congrArg (fun u : Euc 2 => u 1) hv₀_eq
        rw [hv3]; ring
    have hnorm0 : ‖((1 - t) * ‖v₀‖ + t * r₀) • (φ (uDir x) : Euc 2)‖ = 0 := by
      rw [← hEq2, hproj2, norm_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoef_pos, norm_eq_one_of_boundaryS1, mul_one] at hnorm0
    linarith
  have hH_in_cont : ContinuousOn H_in A_in := by
    have hd_cont : ContinuousOn doubleIn A_in := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr fun x hx => by
        have hx' : ‖(x : Euc 2)‖ ≤ 1 / 2 := hx
        change (if h : ‖(x : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc 2) else 0) = (2 : ℝ) • (x : Euc 2)
        rw [dite_eq_left hx']
    exact (g'.core.continuous.comp ((puncturedSphereCap x₀ hR).continuous.comp
      (coneExtensionD2 φ).continuous)).comp_continuousOn hd_cont
  have hH_out_cont : ContinuousOn H_out A_out := by
    have huDir_cont : ContinuousOn uDir A_out := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      have hne : ∀ x ∈ A_out, (x : Euc 2) ≠ 0 := fun x hx h0 => by
        have h1 : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖ := hx
        rw [h0, norm_zero] at h1; linarith
      exact ((continuous_subtype_val.norm.continuousOn.inv₀
        fun x hx => norm_ne_zero_iff.mpr (hne x hx)).smul continuous_subtype_val.continuousOn).congr
        fun x hx => by
          change (if h : (x : Euc 2) = 0 then z_ref.1 else ‖(x : Euc 2)‖⁻¹ • (x : Euc 2)) =
            ‖(x : Euc 2)‖⁻¹ • (x : Euc 2)
          rw [dite_eq_right (hne x hx)]
    have ht_cont : ContinuousOn (fun x : ClosedD2 => (2 : ℝ) - 2 * ‖(x : Euc 2)‖) A_out :=
      (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)).continuousOn
    have hpt_cont : ContinuousOn homotPt A_out := by
      have hterm1 : ContinuousOn (fun x : ClosedD2 => (1 - (2 - 2 * ‖(x : Euc 2)‖)) • γChart (uDir x)) A_out :=
        (continuousOn_const.sub ht_cont).smul (γChart.continuous.comp_continuousOn huDir_cont)
      have hterm2 : ContinuousOn (fun x : ClosedD2 =>
          (2 - 2 * ‖(x : Euc 2)‖) • euc2ProdToEuc4 (a, r₀ • (φ (uDir x) : Euc 2))) A_out := by
        refine ht_cont.smul ?_
        have h24 : Continuous euc2ProdToEuc4 := by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
          fin_cases i
          · exact (PiLp.continuous_apply 2 _ 0).comp continuous_fst
          · exact (PiLp.continuous_apply 2 _ 1).comp continuous_fst
          · exact (PiLp.continuous_apply 2 _ 0).comp continuous_snd
          · exact (PiLp.continuous_apply 2 _ 1).comp continuous_snd
        exact h24.comp_continuousOn (continuousOn_const.prodMk
          (((continuous_subtype_val.comp φ.continuous).comp_continuousOn huDir_cont).const_smul r₀))
      exact hterm1.add hterm2
    have hsc_cont : ContinuousOn T.chart.scaledEmbed (Metric.closedBall (0 : Euc4) 1) :=
      continuousOn_iff_continuous_domRestrict.mpr (T.chart.scaledEmbed_isEmbedding h1le).continuous
    exact hsc_cont.comp hpt_cont hhomot_ball
  have hseam : ∀ x : ClosedD2, ‖(x : Euc 2)‖ = 1 / 2 → H_in x = H_out x := by
    intro x hx
    have hx_ne : (x : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hx; norm_num at hx
    have hd_eq : doubleIn x = boundaryS1ToD2 (uDir x) := by
      apply Subtype.ext
      change (if h : ‖(x : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc 2) else 0) =
        (if h : (x : Euc 2) = 0 then z_ref.1 else ‖(x : Euc 2)‖⁻¹ • (x : Euc 2))
      rw [dite_eq_left hx.le, dite_eq_right hx_ne, hx]; norm_num
    have ht_eq : (2 : ℝ) - 2 * ‖(x : Euc 2)‖ = 1 := by rw [hx]; norm_num
    change g'.core (puncturedSphereCap x₀ hR (coneExtensionD2 φ (doubleIn x))) =
      T.chart.scaledEmbed (homotPt x)
    rw [hd_eq, coneExtensionD2_boundary φ (uDir x), hmeridian (φ (uDir x))]
    congr 1; dsimp only [homotPt]; rw [ht_eq, sub_self, zero_smul, zero_add, one_smul]
  have hH_cont : Continuous Hfun := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA_in_cl hA_out_cl
    · exact hH_in_cont.congr fun x hx => by
        have h1 : ‖(x : Euc 2)‖ ≤ 1 / 2 := hx
        dsimp only [Hfun]; rw [ite_eq_left h1]
    · exact hH_out_cont.congr fun x hx => by
        by_cases h1 : ‖(x : Euc 2)‖ ≤ 1 / 2
        · dsimp only [Hfun]; rw [ite_eq_left h1]; exact hseam x (le_antisymm h1 hx)
        · dsimp only [Hfun]; rw [ite_eq_right h1]
  refine ⟨⟨Hfun, hH_cont⟩, ?_, ?_, ?_⟩
  · intro z
    have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hz_ne : (z : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz1; norm_num at hz1
    have hnot : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2 := by
      change ¬ ‖(z : Euc 2)‖ ≤ 1 / 2; linarith
    change (if ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2 then H_in _ else H_out _) = γ z
    rw [ite_eq_right hnot]
    have hu : uDir (boundaryS1ToD2 z) = z := by
      apply Subtype.ext
      change (if h : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) = 0 then z_ref.1
        else ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖⁻¹ • ((boundaryS1ToD2 z : ClosedD2) : Euc 2)) = (z : Euc 2)
      rw [dite_eq_right (show ((boundaryS1ToD2 z : ClosedD2) : Euc 2) ≠ 0 from hz_ne)]
      change ‖(z : Euc 2)‖⁻¹ • (z : Euc 2) = (z : Euc 2); rw [hz1, inv_one, one_smul]
    have ht0 : (2 : ℝ) - 2 * ‖(boundaryS1ToD2 z : Euc 2)‖ = 0 := by
      change (2 : ℝ) - 2 * ‖(z : Euc 2)‖ = 0; rw [hz1]; norm_num
    dsimp only [H_out, homotPt]; rw [ht0, hu, sub_zero, one_smul, zero_smul, add_zero, hγChart_eq z]
  · rintro _ ⟨x, rfl⟩
    change Hfun x ∈ T.chart.imgBall ∪ Set.range g'.core
    dsimp only [Hfun]
    by_cases h1 : ‖(x : Euc 2)‖ ≤ 1 / 2
    · rw [ite_eq_left h1]; exact Or.inr ⟨_, rfl⟩
    · rw [ite_eq_right h1]; left
      exact T.chart.scaledEmbed_subset_imgBall h1le ⟨homotPt x, hhomot_ball x (le_of_not_ge h1), rfl⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ hmObs
    change Hfun x ∈ Obs at hmObs
    dsimp only [Hfun] at hmObs
    by_cases h1 : ‖(x : Euc 2)‖ ≤ 1 / 2
    · rw [ite_eq_left h1] at hmObs
      exact puncturedSphereCap_avoids_pole x₀ hR _ (hunique _ hmObs)
    · rw [ite_eq_right h1] at hmObs
      have hxAout : x ∈ A_out := le_of_not_ge h1
      have hmem := hchart_excl ⟨hmObs, ⟨homotPt x, hhomot_ball x hxAout, rfl⟩⟩
      rcases hmem with ⟨w, ⟨hwA, hwB⟩, hwEq⟩
      have hEq : homotPt x = w := T.chart.scaledEmbed_injOn h1le (hhomot_ball x hxAout) hwB hwEq.symm
      exact hhomot_notA x hxAout (hEq ▸ hwA)

/-- **Local Meridional Cap Around an Isolated Crossing of a Smooth Embedded Framed 2-Sphere `Σ`**
(avoiding an arbitrary closed obstacle `Obs_other` disjoint from a path `α` connecting the crossing
`s₀` to the dual intersection point `s_dual`!). -/
theorem exists_meridional_cap_for_sphere_crossing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_c : ControlRadius}
    (S_sph S_dual : CInfFramedSphere M ∅)
    (hS_inj : Function.Injective S_sph.core)
    (hS_bij : ∀ (s : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (S_sph.framing (s, v)) ∘ sphereLocalFramedMap4D S_sph s)
          (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1))))
    {Obs_other : Set M} (hObs_closed : IsClosed Obs_other)
    (s₀ s_dual pole : SphereS2)
    (_hEq_dual : S_sph.core s_dual = S_dual.core pole)
    (T : SmoothTransverseChart r δ_c ∅ (Set.range S_sph.core) (Set.range S_dual.core) (S_sph.core s_dual))
    (hchart_excl : (Obs_other ∪ Set.range S_sph.core) ∩
      (T.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1) ⊆
      T.chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1))
    (hunique : ∀ x : SphereS2, S_dual.core x ∈ (Obs_other ∪ Set.range S_sph.core) → x = pole)
    {latR : ℝ} (hlatR : 0 < latR) (merCenter : Euc 2) {merRad : ℝ} (hmerRad : 0 < merRad)
    (hmer_in : ‖merCenter‖ ^ 2 + merRad ^ 2 ≤ 1)
    (hmeridian : ∀ z : BoundaryS1,
      S_dual.core (puncturedSphereCap pole hlatR (boundaryS1ToD2 z)) =
        T.chart.scaledEmbed (euc2ProdToEuc4 (merCenter, merRad • (z : Euc 2))))
    (α : C(unitInterval, SphereS2))
    (hα0 : α 0 = s₀) (hα1 : α 1 = s_dual)
    (hα_avoid : ∀ t : unitInterval, S_sph.core (α t) ∉ Obs_other) :
    ∃ W_nbhd : Set M,
      IsOpen W_nbhd ∧ S_sph.core s₀ ∈ W_nbhd ∧
      ∀ γ_loc : C(BoundaryS1, M),
        (∀ z : BoundaryS1, γ_loc z ∈ W_nbhd) →
        (∀ z : BoundaryS1, γ_loc z ∉ Obs_other ∪ Set.range S_sph.core) →
        ∃ H : C(ClosedD2, M),
          (∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ_loc z) ∧
          Set.range H ⊆ Set.range S_sph.framing ∪ T.chart.imgBall ∪ Set.range S_dual.core ∧
          Disjoint (Set.range H) (Obs_other ∪ Set.range S_sph.core) := by
  classical
  let Obs : Set M := Obs_other ∪ Set.range S_sph.core
  -- Step 1: Uniform tube radius `ε_tube ∈ (0, 1)` along `α` avoiding `Obs` and mapping `s_dual` into `T.chart`!
  have hε1 : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 ∧
      ∀ (t : unitInterval) (v : ClosedD2),
        0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ ε₁ → S_sph.framing (α t, v) ∉ Obs := by
    by_contra hno; push Not at hno
    choose t v hv_pos hv_le hv_hit using fun n : ℕ =>
      hno (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨t₀, _, φ, hφ_mono, hφ_tend⟩ := isCompact_univ.tendsto_subseq (x := t) (fun _ => mem_univ _)
    have hv_tend : Tendsto (fun k => v (φ k)) atTop (𝓝 ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [tendsto_subtype_rng]
      refine squeeze_zero_norm (fun k => hv_le (φ k)) ?_
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
      simpa [Function.comp_def] using h1.comp hφ_mono.tendsto_atTop
    have hfr_tend : Tendsto (fun k => S_sph.framing (α (t (φ k)), v (φ k))) atTop (𝓝 (S_sph.core (α t₀))) :=
      S_sph.framing.continuous.continuousAt.tendsto.comp
        ((α.continuous.continuousAt.tendsto.comp hφ_tend).prodMk_nhds hv_tend)
    have hev_core : ∀ᶠ k in atTop, ∃ s : SphereS2, S_sph.framing (α (t (φ k)), v (φ k)) = S_sph.core s := by
      filter_upwards [hfr_tend.eventually (hObs_closed.isOpen_compl.mem_nhds (hα_avoid t₀))] with k hk
      rcases hv_hit (φ k) with hO | ⟨s, hs⟩
      · exact False.elim (hk hO)
      · exact ⟨s, hs.symm⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_core
    choose s_seq hs_eq using fun k : ℕ => hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    obtain ⟨s_lim, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_univ.tendsto_subseq (x := s_seq) (fun _ => mem_univ _)
    have hcore_lim : Tendsto (fun m => S_sph.core (s_seq (ψ m))) atTop (𝓝 (S_sph.core s_lim)) :=
      S_sph.core.continuous.continuousAt.tendsto.comp hψ_tend
    have hfr_lim2 : Tendsto (fun m => S_sph.core (s_seq (ψ m))) atTop (𝓝 (S_sph.core (α t₀))) :=
      (hfr_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)).congr fun m => hs_eq (ψ m)
    have hs_eq_lim : s_lim = α t₀ := hS_inj (tendsto_nhds_unique hcore_lim hfr_lim2)
    subst hs_eq_lim
    obtain ⟨U_inj, hUinj_nhds, hUinj⟩ := S_sph.locally_injective (α t₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpair1 : Tendsto (fun m => (α (t (φ (ψ m + N₀))), v (φ (ψ m + N₀)))) atTop
        (𝓝 (α t₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      ((α.continuous.continuousAt.tendsto.comp hφ_tend).prodMk_nhds hv_tend).comp
        ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
    have hpair2 : Tendsto (fun m => (s_seq (ψ m), (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)))
        atTop (𝓝 (α t₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      hψ_tend.prodMk_nhds tendsto_const_nhds
    obtain ⟨m, hm1, hm2⟩ := ((hpair1.eventually hUinj_nhds).and (hpair2.eventually hUinj_nhds)).exists
    have hv0 : v (φ (ψ m + N₀)) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
      congrArg Prod.snd (hUinj hm1 hm2 (hs_eq (ψ m)))
    have hpos := hv_pos (φ (ψ m + N₀))
    rw [hv0] at hpos; simp at hpos
  obtain ⟨ε₁, hε₁_pos, hε₁_lt, hε₁⟩ := hε1
  -- Open chart ball `T.chart.scaledEmbed '' ball 0 1` around `S_sph.core s_dual`!
  let Cj := T.chart
  have h1le : 1 * Cj.scale ≤ Cj.radius := by linarith [T.scale_four, Cj.scale_pos]
  have hUchart_open : IsOpen (Cj.scaledEmbed '' Metric.ball (0 : Euc4) 1) := by
    have hEq : Cj.scaledEmbed '' Metric.ball (0 : Euc4) 1 =
        Cj.e.source ∩ Cj.e ⁻¹' Metric.ball Cj.center Cj.scale := by
      ext q; constructor
      · rintro ⟨w, hw, rfl⟩
        have hw_s : Cj.scaledAffine w ∈ Metric.ball Cj.center Cj.scale := by
          rw [SmoothChart4D.scaledAffine, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_eq_abs, abs_of_pos Cj.scale_pos]
          have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
          nlinarith [Cj.scale_pos]
        have hw_t : Cj.scaledAffine w ∈ Cj.e.target :=
          Cj.closedBall_subset_target (Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by linarith) hw_s))
        exact ⟨Cj.e.map_target hw_t, by
          change Cj.e (Cj.e.symm (Cj.scaledAffine w)) ∈ Metric.ball Cj.center Cj.scale
          rwa [Cj.e.right_inv hw_t]⟩
      · rintro ⟨hq_src, hq_ball⟩
        let w : Euc4 := Cj.scale⁻¹ • (Cj.e q - Cj.center)
        refine ⟨w, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos Cj.scale_pos,
            inv_mul_lt_iff₀ Cj.scale_pos, mul_one]
          simpa [Metric.mem_ball, dist_eq_norm] using hq_ball
        · change Cj.e.symm (Cj.center + Cj.scale • w) = q
          dsimp only [w]
          rw [smul_smul, mul_inv_cancel₀ Cj.scale_pos.ne', one_smul, add_sub_cancel, Cj.e.left_inv hq_src]
    rw [hEq]; exact Cj.e.continuousOn.isOpen_inter_preimage Cj.e.open_source Metric.isOpen_ball
  have hsd_in : S_sph.framing (s_dual, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
      Cj.scaledEmbed '' Metric.ball (0 : Euc4) 1 :=
    ⟨0, Metric.mem_ball_self zero_lt_one, T.center_eq⟩
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := Metric.isOpen_iff.mp
    (hUchart_open.preimage (S_sph.framing.continuous.comp (continuous_const.prodMk continuous_id)))
    ⟨0, mem_closedBall_self zero_le_one⟩ hsd_in
  let ε_tube := min ε₁ (ε₂ / 2)
  have hεtube_pos : 0 < ε_tube := lt_min hε₁_pos (half_pos hε₂_pos)
  have hεtube_lt : ε_tube < 1 := lt_of_le_of_lt (min_le_left _ _) hε₁_lt
  have htube_avoid : ∀ (t : unitInterval) (v : ClosedD2),
      0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ ε_tube → S_sph.framing (α t, v) ∉ Obs := fun t v h0 hle =>
    hε₁ t v h0 (hle.trans (min_le_left _ _))
  have htube_chart : ∀ (v : ClosedD2), 0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ ε_tube →
      S_sph.framing (s_dual, v) ∈ Cj.scaledEmbed '' {w : Euc4 | w ∈ Metric.closedBall (0 : Euc4) 1 ∧ w ∉ DiffTop.PlaneA} := by
    intro v hv0 hvle
    have hv_in : v ∈ Metric.ball (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2) ε₂ := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      exact lt_of_le_of_lt (hvle.trans (min_le_right _ _)) (half_lt_self hε₂_pos)
    rcases hε₂_sub hv_in with ⟨w, hw_ball, hw_eq⟩
    refine ⟨w, ⟨Metric.ball_subset_closedBall hw_ball, fun hwA => ?_⟩, hw_eq⟩
    have hmem : S_sph.framing (s_dual, v) ∈ Set.range S_sph.core := by
      have hw_eq' : Cj.scaledEmbed w = S_sph.framing (s_dual, v) := hw_eq
      rw [← hw_eq']
      exact T.planeA_subset ⟨w, ⟨hwA, Metric.ball_subset_closedBall hw_ball⟩, rfl⟩
    exact htube_avoid 1 v hv0 hvle (Or.inr (hα1.symm ▸ hmem))
  -- Step 2: Local `C^∞` IFT on `sphereLocalFramedMap4D S_sph s₀` at `z_s := euc2ProdToEuc4 (sphereLocalCoord4D s₀, 0)`!
  let u₀ : Euc 2 := sphereLocalCoord4D s₀
  let z_s : Euc4 := euc2ProdToEuc4 (u₀, 0)
  let F_loc : Euc4 → M := sphereLocalFramedMap4D S_sph s₀
  have hparam_mem : ∀ u : Euc 2, sphereLocalParam4D s₀ u ∈ SphereS2 := fun u => by
    unfold sphereLocalParam4D; split_ifs
    · exact sphereS2HemispherePlus_mem_sphere u
    · exact sphereS2HemisphereMinus_mem_sphere _
  have hparam_coord : sphereLocalParam4D s₀ u₀ = s₀.1 := by
    have hsq : s₀.1 0 ^ 2 + s₀.1 1 ^ 2 + s₀.1 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp s₀.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    unfold sphereLocalParam4D u₀ sphereLocalCoord4D
    split_ifs with h2
    · have hden_pos : 0 < 1 + s₀.1 2 := by linarith
      let u : Euc 2 := WithLp.toLp 2 ![s₀.1 0 / (1 + s₀.1 2), s₀.1 1 / (1 + s₀.1 2)]
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 = (1 - s₀.1 2) / (1 + s₀.1 2) := by
        dsimp [u]; field_simp [hden_pos.ne']; nlinarith [hsq]
      have hst : stereoDenom u = 2 / (1 + s₀.1 2) := by
        unfold stereoDenom; rw [add_assoc, hu_sq]; field_simp [hden_pos.ne']; ring
      ext i; fin_cases i
      · change 2 * u 0 / stereoDenom u = s₀.1 0
        rw [hst]; change 2 * (s₀.1 0 / (1 + s₀.1 2)) / (2 / (1 + s₀.1 2)) = s₀.1 0; field_simp [hden_pos.ne']
      · change 2 * u 1 / stereoDenom u = s₀.1 1
        rw [hst]; change 2 * (s₀.1 1 / (1 + s₀.1 2)) / (2 / (1 + s₀.1 2)) = s₀.1 1; field_simp [hden_pos.ne']
      · change (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = s₀.1 2
        have hnum : 1 - u 0 ^ 2 - u 1 ^ 2 = 2 * s₀.1 2 / (1 + s₀.1 2) := by
          have : 1 - u 0 ^ 2 - u 1 ^ 2 = 1 - (u 0 ^ 2 + u 1 ^ 2) := by ring
          rw [this, hu_sq]; field_simp [hden_pos.ne']; ring
        rw [hnum, hst]; field_simp [hden_pos.ne']
    · push Not at h2
      have hden_pos : 0 < 1 - s₀.1 2 := by linarith
      let u : Euc 2 := WithLp.toLp 2 ![s₀.1 0 / (1 - s₀.1 2), s₀.1 1 / (1 - s₀.1 2)]
      have hu_sq : u 0 ^ 2 + u 1 ^ 2 = (1 + s₀.1 2) / (1 - s₀.1 2) := by
        dsimp [u]; field_simp [hden_pos.ne']; nlinarith [hsq]
      have hst : stereoDenom u = 2 / (1 - s₀.1 2) := by
        unfold stereoDenom; rw [add_assoc, hu_sq]; field_simp [hden_pos.ne']; ring
      have harg : (WithLp.toLp 2 ![(WithLp.toLp 2 ![s₀.1 0 / (1 - s₀.1 2), -(s₀.1 1 / (1 - s₀.1 2))] : Euc 2) 0,
          -((WithLp.toLp 2 ![s₀.1 0 / (1 - s₀.1 2), -(s₀.1 1 / (1 - s₀.1 2))] : Euc 2) 1)] : Euc 2) = u := by
        ext i; fin_cases i <;> simp [u]
      change sphereS2HemisphereMinus _ = s₀.1
      rw [harg]
      ext i; fin_cases i
      · change 2 * u 0 / stereoDenom u = s₀.1 0
        rw [hst]; change 2 * (s₀.1 0 / (1 - s₀.1 2)) / (2 / (1 - s₀.1 2)) = s₀.1 0; field_simp [hden_pos.ne']
      · change 2 * u 1 / stereoDenom u = s₀.1 1
        rw [hst]; change 2 * (s₀.1 1 / (1 - s₀.1 2)) / (2 / (1 - s₀.1 2)) = s₀.1 1; field_simp [hden_pos.ne']
      · change (u 0 ^ 2 + u 1 ^ 2 - 1) / stereoDenom u = s₀.1 2
        have hnum : u 0 ^ 2 + u 1 ^ 2 - 1 = 2 * s₀.1 2 / (1 - s₀.1 2) := by
          rw [hu_sq]; field_simp [hden_pos.ne']; ring
        rw [hnum, hst]; field_simp [hden_pos.ne']
  let sParam : Euc 2 → SphereS2 := fun u => ⟨sphereLocalParam4D s₀ u, hparam_mem u⟩
  have hsParam_sm : ContDiff ℝ ∞ (sphereLocalParam4D s₀) := by
    unfold sphereLocalParam4D; split_ifs
    · exact contDiff_sphereS2HemispherePlus
    · unfold sphereS2HemisphereMinusOriented
      refine contDiff_sphereS2HemisphereMinus.comp ?_
      have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => fun i : Fin 2 => ![u 0, -u 1] i) := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
  have hsParam_cont : Continuous sParam := hsParam_sm.continuous.subtype_mk _
  have hFloc_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_loc := by
    have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) := by
      have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 => ![z 0, z 1] i) := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
    have hp2 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) := by
      have hpi : ContDiff ℝ ∞ (fun z : Euc4 => fun i : Fin 2 => ![z 2, z 3] i) := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
    exact S_sph.contMDiff_extMap.comp ((hsParam_sm.comp hp1).prodMk hp2).contMDiff
  have hFloc_eq_fr : ∀ (u : Euc 2) (v : ClosedD2), F_loc (euc2ProdToEuc4 (u, v.1)) = S_sph.framing (sParam u, v) :=
    fun u v => by
      change S_sph.extMap (sphereLocalParam4D s₀ (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v.1))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v.1))).2) = S_sph.framing (sParam u, v)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      exact S_sph.extMap_eq (sParam u) v
  have hFloc_zs : F_loc z_s = S_sph.core s₀ := by
    rw [hFloc_eq_fr u₀ ⟨0, mem_closedBall_self zero_le_one⟩]
    have hs : sParam u₀ = s₀ := Subtype.ext hparam_coord
    rw [hs]; rfl
  -- Local normal clearance `r_clear > 0` around `(u₀, 0)`!
  have hclear_s₀ : ∃ r_clear : ℝ, 0 < r_clear ∧ r_clear < 1 ∧
      ∀ (u : Euc 2) (v : ClosedD2),
        u ∈ Metric.closedBall u₀ r_clear → 0 < ‖(v : Euc 2)‖ → ‖(v : Euc 2)‖ ≤ r_clear →
        S_sph.framing (sParam u, v) ∉ Obs := by
    by_contra hno; push Not at hno
    choose u v hu_cb hv_pos hv_le hv_hit using fun n : ℕ =>
      hno (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hu_tend : Tendsto u atTop (𝓝 u₀) := by
      rw [Metric.tendsto_atTop]
      intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => lt_of_le_of_lt (Metric.mem_closedBall.mp (hu_cb n)) ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlt : 1 / ε < (n : ℝ) + 2 := by linarith
      rw [div_lt_iff₀ hε, mul_comm] at hlt; exact hlt
    have hv_tend : Tendsto v atTop (𝓝 ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [tendsto_subtype_rng]
      refine squeeze_zero_norm hv_le ?_
      exact ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have hs_tend : Tendsto (fun n => sParam (u n)) atTop (𝓝 s₀) := by
      have hs0 : sParam u₀ = s₀ := Subtype.ext hparam_coord
      rw [← hs0]; exact hsParam_cont.continuousAt.tendsto.comp hu_tend
    have hfr_tend : Tendsto (fun n => S_sph.framing (sParam (u n), v n)) atTop (𝓝 (S_sph.core s₀)) :=
      S_sph.framing.continuous.continuousAt.tendsto.comp (hs_tend.prodMk_nhds hv_tend)
    have hnot_obs : S_sph.core s₀ ∉ Obs_other := hα0 ▸ hα_avoid 0
    have hev_core : ∀ᶠ n in atTop, ∃ s : SphereS2, S_sph.framing (sParam (u n), v n) = S_sph.core s := by
      filter_upwards [hfr_tend.eventually (hObs_closed.isOpen_compl.mem_nhds hnot_obs)] with n hn
      rcases hv_hit n with hO | ⟨s, hs⟩
      · exact False.elim (hn hO)
      · exact ⟨s, hs.symm⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev_core
    choose s_seq hs_eq using fun k : ℕ => hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    obtain ⟨s_lim, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_univ.tendsto_subseq (x := s_seq) (fun _ => mem_univ _)
    have hs_eq_lim : s_lim = s₀ :=
      hS_inj (tendsto_nhds_unique (S_sph.core.continuous.continuousAt.tendsto.comp hψ_tend)
        ((hfr_tend.comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)).congr fun m => hs_eq (ψ m)))
    rw [hs_eq_lim] at hψ_tend
    obtain ⟨U_inj, hUinj_nhds, hUinj⟩ := S_sph.locally_injective (s₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hpair1 : Tendsto (fun m => (sParam (u (ψ m + N₀)), v (ψ m + N₀))) atTop
        (𝓝 (s₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      (hs_tend.prodMk_nhds hv_tend).comp ((tendsto_add_atTop_nat N₀).comp hψ_mono.tendsto_atTop)
    have hpair2 : Tendsto (fun m => (s_seq (ψ m), (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)))
        atTop (𝓝 (s₀, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
      hψ_tend.prodMk_nhds tendsto_const_nhds
    obtain ⟨m, hm1, hm2⟩ := ((hpair1.eventually hUinj_nhds).and (hpair2.eventually hUinj_nhds)).exists
    have hv0 : v (ψ m + N₀) = ⟨0, mem_closedBall_self zero_le_one⟩ :=
      congrArg Prod.snd (hUinj hm1 hm2 (hs_eq (ψ m)))
    have hpos := hv_pos (ψ m + N₀)
    rw [hv0] at hpos; simp at hpos
  obtain ⟨r_clear, hrclear_pos, hrclear_lt, hrclear_avoid⟩ := hclear_s₀
  -- Apply `C^∞` IFT to `e ∘ F_loc` at `z_s`!
  let e := chartAt Euc4 (S_sph.core s₀)
  have he_src : F_loc z_s ∈ e.source := by rw [hFloc_zs]; exact mem_chart_source Euc4 (S_sph.core s₀)
  have hcd_zs : ContDiffAt ℝ ∞ (e ∘ F_loc) z_s := by
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ F_loc) z_s :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (S_sph.core s₀))).contMDiffAt
        (e.open_source.mem_nhds he_src)).comp z_s hFloc_sm.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp hmd
  have hbij_s₀ : Function.Bijective (fderiv ℝ (e ∘ F_loc) z_s) :=
    hS_bij s₀ ⟨0, mem_closedBall_self zero_le_one⟩
  let L_eq : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ F_loc) z_s).toLinearMap hbij_s₀).toContinuousLinearEquiv
  have hfd_L : HasFDerivAt (e ∘ F_loc) (L_eq : Euc4 →L[ℝ] Euc4) z_s := by
    have hEq : (L_eq : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ F_loc) z_s := ContinuousLinearMap.ext fun _ => rfl
    rw [hEq]; exact (hcd_zs.differentiableAt (by simp)).hasFDerivAt
  let ph := hcd_zs.toOpenPartialHomeomorph (e ∘ F_loc) hfd_L (by simp)
  have hzs_ph : z_s ∈ ph.source := hcd_zs.mem_toOpenPartialHomeomorph_source hfd_L (by simp)
  obtain ⟨r_ift, hrift_pos, hrift_sub⟩ := Metric.isOpen_iff.mp
    (ph.open_source.inter (e.open_source.preimage hFloc_sm.continuous)) z_s ⟨hzs_ph, he_src⟩
  let r_loc : ℝ := min (min r_clear ε_tube) (r_ift / 3)
  have hrloc_pos : 0 < r_loc := lt_min (lt_min hrclear_pos hεtube_pos) (by positivity)
  have hrloc_rclear : r_loc ≤ r_clear := (min_le_left _ _).trans (min_le_left _ _)
  have hrloc_etube : r_loc ≤ ε_tube := (min_le_left _ _).trans (min_le_right _ _)
  have hrloc_lt1 : r_loc < 1 := lt_of_le_of_lt hrloc_rclear hrclear_lt
  let B_euc : Set Euc4 :=
    {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ Metric.ball u₀ r_loc ∧
                (euc4ToEuc2Prod w).2 ∈ Metric.ball (0 : Euc 2) r_loc}
  have hBeuc_open : IsOpen B_euc :=
    (Metric.isOpen_ball.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod_s34)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp continuous_euc4ToEuc2Prod_s34))
  have hBeuc_sub : B_euc ⊆ ph.source ∩ F_loc ⁻¹' e.source := by
    intro w ⟨hw1, hw2⟩
    apply hrift_sub; rw [Metric.mem_ball, dist_eq_norm]
    have hsub : ‖w - z_s‖ ^ 2 = ‖(euc4ToEuc2Prod w).1 - u₀‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [z_s, euc2ProdToEuc4, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    have h1 : ‖(euc4ToEuc2Prod w).1 - u₀‖ < r_loc := by simpa [Metric.mem_ball, dist_eq_norm] using hw1
    have h2 : ‖(euc4ToEuc2Prod w).2‖ < r_loc := by simpa [Metric.mem_ball, dist_zero_right] using hw2
    have hle_rift : r_loc ≤ r_ift / 3 := min_le_right _ _
    have hsq_lt : ‖w - z_s‖ ^ 2 < r_ift ^ 2 := by
      rw [hsub]; nlinarith [norm_nonneg ((euc4ToEuc2Prod w).1 - u₀), norm_nonneg (euc4ToEuc2Prod w).2, hrift_pos]
    nlinarith [norm_nonneg (w - z_s), hrift_pos]
  let W_nbhd : Set M := e.source ∩ e ⁻¹' (ph.target ∩ ph.symm ⁻¹' B_euc)
  have hW_open : IsOpen W_nbhd :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      (ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hBeuc_open)
  have hW_mem : S_sph.core s₀ ∈ W_nbhd := by
    refine ⟨mem_chart_source Euc4 (S_sph.core s₀), ?_, ?_⟩
    · rw [← hFloc_zs]; exact ph.map_source hzs_ph
    · change ph.symm (e (S_sph.core s₀)) ∈ B_euc
      have hph_zs : ph z_s = e (F_loc z_s) := rfl
      rw [← hFloc_zs, ← hph_zs, ph.left_inv hzs_ph]
      refine ⟨?_, ?_⟩
      · change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).1 ∈ Metric.ball u₀ r_loc
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact Metric.mem_ball_self hrloc_pos
      · change (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, 0))).2 ∈ Metric.ball (0 : Euc 2) r_loc
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact Metric.mem_ball_self hrloc_pos
  -- Step 3: Lift any loop `γ_loc` in `W_nbhd \ Obs`, pipe along `α` to `s_dual`, and cap via `S_dual`!
  refine ⟨W_nbhd, hW_open, hW_mem, fun γ_loc hγ_W hγ_avoid => ?_⟩
  let lift4 : BoundaryS1 → Euc4 := fun z => ph.symm (e (γ_loc z))
  have hlift4_cont : Continuous lift4 :=
    ph.continuousOn_symm.comp_continuous (e.continuousOn.comp_continuous γ_loc.continuous fun z => (hγ_W z).1)
      fun z => (hγ_W z).2.1
  have hlift4_B : ∀ z : BoundaryS1, lift4 z ∈ B_euc := fun z => (hγ_W z).2.2
  let aLift : BoundaryS1 → Euc 2 := fun z => (euc4ToEuc2Prod (lift4 z)).1
  let bLift : BoundaryS1 → Euc 2 := fun z => (euc4ToEuc2Prod (lift4 z)).2
  have haLift_cont : Continuous aLift := continuous_fst.comp (continuous_euc4ToEuc2Prod_s34.comp hlift4_cont)
  have hbLift_cont : Continuous bLift := continuous_snd.comp (continuous_euc4ToEuc2Prod_s34.comp hlift4_cont)
  have hlift_eq : ∀ z : BoundaryS1, F_loc (euc2ProdToEuc4 (aLift z, bLift z)) = γ_loc z := fun z => by
    have h4 : euc2ProdToEuc4 (aLift z, bLift z) = lift4 z := euc2ProdToEuc4_euc4ToEuc2Prod (lift4 z)
    rw [h4]
    have hsrc_l : F_loc (lift4 z) ∈ e.source := (hBeuc_sub (hlift4_B z)).2
    have hri : e (F_loc (lift4 z)) = e (γ_loc z) := ph.right_inv (hγ_W z).2.1
    rw [← e.left_inv hsrc_l, hri, e.left_inv (hγ_W z).1]
  have hbLift_ne : ∀ z : BoundaryS1, bLift z ≠ 0 := fun z h0 => by
    have hmem : γ_loc z ∈ Set.range S_sph.core := by
      refine ⟨sParam (aLift z), ?_⟩
      change S_sph.framing (sParam (aLift z), ⟨0, mem_closedBall_self zero_le_one⟩) = γ_loc z
      rw [← hFloc_eq_fr (aLift z) ⟨0, mem_closedBall_self zero_le_one⟩]
      have h0' : (0 : Euc 2) = bLift z := h0.symm
      simpa [h0'] using hlift_eq z
    exact hγ_avoid z (Or.inr hmem)
  let φ : C(BoundaryS1, BoundaryS1) :=
    ⟨fun z => ⟨‖bLift z‖⁻¹ • bLift z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr (hbLift_ne z)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hbLift_ne z))]⟩,
      by exact ((hbLift_cont.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hbLift_ne z)).smul hbLift_cont).subtype_mk _⟩
  let ε_p : ℝ := r_loc / 2
  have hεp_pos : 0 < ε_p := half_pos hrloc_pos
  have hεp_rloc : ε_p ≤ r_loc := by dsimp only [ε_p]; linarith
  have hεp_etube : ε_p ≤ ε_tube := hεp_rloc.trans hrloc_etube
  have hεp_le1 : ε_p ≤ 1 := hεp_rloc.trans hrloc_lt1.le
  let γ_in : C(BoundaryS1, M) :=
    ⟨fun z => S_sph.framing (s_dual, ⟨ε_p • (φ z : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos,
          norm_eq_one_of_boundaryS1, mul_one]; exact hεp_le1⟩),
      by
        refine S_sph.framing.continuous.comp (continuous_const.prodMk ?_)
        exact ((continuous_subtype_val.comp φ.continuous).const_smul ε_p).subtype_mk _⟩
  have hγin_chart : ∀ z : BoundaryS1,
      γ_in z ∈ Cj.scaledEmbed '' {w : Euc4 | w ∈ Metric.closedBall (0 : Euc4) 1 ∧ w ∉ DiffTop.PlaneA} :=
    fun z => htube_chart _
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]; exact hεp_pos)
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]; exact hεp_etube)
  obtain ⟨H_in, hHin_bdy, hHin_ran, hHin_disj⟩ :=
    pi1_negligible_meridian_of_sphere_dual_general S_dual pole T hchart_excl hunique
      hlatR merCenter hmerRad hmer_in hmeridian γ_in hγin_chart
  -- Step 4: Glue the 3 concentric pieces (`‖w‖ ≤ 1/3`, `1/3 ≤ ‖w‖ ≤ 2/3`, `2/3 ≤ ‖w‖ ≤ 1`)!
  let z_ref : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let uDir : ClosedD2 → BoundaryS1 := fun w =>
    ⟨if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2), by
      by_cases h : (w : Euc 2) = 0
      · simp [dite_eq_left h]
      · simp only [dite_eq_right h, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  let A1 : Set ClosedD2 := {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 3}
  let A2 : Set ClosedD2 := {w : ClosedD2 | 1 / 3 ≤ ‖(w : Euc 2)‖ ∧ ‖(w : Euc 2)‖ ≤ 2 / 3}
  let A3 : Set ClosedD2 := {w : ClosedD2 | 2 / 3 ≤ ‖(w : Euc 2)‖}
  have hA1_cl : IsClosed A1 := isClosed_le continuous_subtype_val.norm continuous_const
  have hA2_cl : IsClosed A2 := (isClosed_le continuous_const continuous_subtype_val.norm).inter
    (isClosed_le continuous_subtype_val.norm continuous_const)
  have hA3_cl : IsClosed A3 := isClosed_le continuous_const continuous_subtype_val.norm
  let scale3 : ClosedD2 → ClosedD2 := fun w =>
    ⟨if h : ‖(w : Euc 2)‖ ≤ 1 / 3 then (3 : ℝ) • (w : Euc 2) else 0, by
      by_cases h : ‖(w : Euc 2)‖ ≤ 1 / 3
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num)]; linarith
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let H1 : ClosedD2 → M := fun w => H_in (scale3 w)
  let tMid : ClosedD2 → unitInterval := fun w =>
    ⟨max 0 (min 1 (2 - 3 * ‖(w : Euc 2)‖)),
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  let H2 : ClosedD2 → M := fun w =>
    S_sph.framing (α (tMid w), ⟨ε_p • (φ (uDir w) : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos,
        norm_eq_one_of_boundaryS1, mul_one]; exact hεp_le1⟩)
  let sOut : ClosedD2 → ℝ := fun w => max 0 (min 1 (3 - 3 * ‖(w : Euc 2)‖))
  have hsOut_01 : ∀ w : ClosedD2, 0 ≤ sOut w ∧ sOut w ≤ 1 := fun w =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have haOut_mem : ∀ w : ClosedD2,
      (1 - sOut w) • aLift (uDir w) + sOut w • u₀ ∈ Metric.ball u₀ r_loc := fun w =>
    convex_ball u₀ r_loc (hlift4_B (uDir w)).1 (Metric.mem_ball_self hrloc_pos)
      (sub_nonneg.mpr (hsOut_01 w).2) (hsOut_01 w).1 (sub_add_cancel _ _)
  have hbOut_norm : ∀ w : ClosedD2,
      ‖(1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2))‖ =
        (1 - sOut w) * ‖bLift (uDir w)‖ + sOut w * ε_p := fun w => by
    have hb_eq : bLift (uDir w) = ‖bLift (uDir w)‖ • (φ (uDir w) : Euc 2) := by
      change bLift (uDir w) = ‖bLift (uDir w)‖ • (‖bLift (uDir w)‖⁻¹ • bLift (uDir w))
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hbLift_ne (uDir w))), one_smul]
    have hcomb : (1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2)) =
        ((1 - sOut w) * ‖bLift (uDir w)‖ + sOut w * ε_p) • (φ (uDir w) : Euc 2) := by
      conv_lhs => rw [hb_eq]
      rw [smul_smul, smul_smul, ← add_smul]
    rw [hcomb, norm_smul, Real.norm_eq_abs, norm_eq_one_of_boundaryS1, mul_one, abs_of_nonneg]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hsOut_01 w).2) (norm_nonneg _))
      (mul_nonneg (hsOut_01 w).1 hεp_pos.le)
  have hbOut_bounds : ∀ w : ClosedD2,
      0 < ‖(1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2))‖ ∧
      ‖(1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2))‖ ≤ r_loc := fun w => by
    rw [hbOut_norm w]
    have hb_pos : 0 < ‖bLift (uDir w)‖ := norm_pos_iff.mpr (hbLift_ne (uDir w))
    have hb_lt : ‖bLift (uDir w)‖ < r_loc := by
      simpa [Metric.mem_ball, dist_zero_right] using (hlift4_B (uDir w)).2
    have h0 := (hsOut_01 w).1; have h1 := (hsOut_01 w).2
    constructor
    · by_cases hs0 : sOut w = 0
      · rw [hs0]; linarith
      · have hs_pos : 0 < sOut w := lt_of_le_of_ne h0 (Ne.symm hs0)
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) hb_pos.le]
    · nlinarith [sub_nonneg.mpr h1]
  let a3Pt : ClosedD2 → Euc 2 := fun w => (1 - sOut w) • aLift (uDir w) + sOut w • u₀
  let b3Pt : ClosedD2 → ClosedD2 := fun w =>
    ⟨(1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2)),
      mem_closedBall_zero_iff.mpr ((hbOut_bounds w).2.trans hrloc_lt1.le)⟩
  let H3 : ClosedD2 → M := fun w => S_sph.framing (sParam (a3Pt w), b3Pt w)
  let Hfun : ClosedD2 → M := fun w =>
    if ‖(w : Euc 2)‖ ≤ 1 / 3 then H1 w
    else if ‖(w : Euc 2)‖ ≤ 2 / 3 then H2 w
    else H3 w
  have huDir_cont : ContinuousOn uDir {w : ClosedD2 | 1 / 3 ≤ ‖(w : Euc 2)‖} := by
    rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
    have hne : ∀ w ∈ {w : ClosedD2 | 1 / 3 ≤ ‖(w : Euc 2)‖}, (w : Euc 2) ≠ 0 := fun w hw h0 => by
      have : (1 / 3 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; rw [h0, norm_zero] at this; linarith
    exact ((continuous_subtype_val.norm.continuousOn.inv₀
      fun w hw => norm_ne_zero_iff.mpr (hne w hw)).smul continuous_subtype_val.continuousOn).congr
      fun w hw => by
        change (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)) =
          ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)
        rw [dite_eq_right (hne w hw)]
  have hH1_cont : ContinuousOn H1 A1 := by
    have hs3_cont : ContinuousOn scale3 A1 := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact (continuous_subtype_val.const_smul (3 : ℝ)).continuousOn.congr fun w hw => by
        have hw' : ‖(w : Euc 2)‖ ≤ 1 / 3 := hw
        change (if h : ‖(w : Euc 2)‖ ≤ 1 / 3 then (3 : ℝ) • (w : Euc 2) else 0) = (3 : ℝ) • (w : Euc 2)
        rw [dite_eq_left hw']
    exact H_in.continuous.comp_continuousOn hs3_cont
  have hH2_cont : ContinuousOn H2 A2 := by
    have hu2 : ContinuousOn uDir A2 := huDir_cont.mono (by exact fun _ hw => hw.1)
    have ht_cont : Continuous tMid :=
      (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_subtype_val.norm.const_mul (3 : ℝ))))).subtype_mk _
    have hp1 : ContinuousOn (fun w : ClosedD2 => α (tMid w)) A2 := (α.continuous.comp ht_cont).continuousOn
    have hp2 : ContinuousOn (fun w : ClosedD2 =>
        (⟨ε_p • (φ (uDir w) : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos,
            norm_eq_one_of_boundaryS1, mul_one]; exact hεp_le1⟩ : ClosedD2)) A2 := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact ((continuous_subtype_val.comp φ.continuous).comp_continuousOn hu2).const_smul ε_p
    exact S_sph.framing.continuous.comp_continuousOn (hp1.prodMk hp2)
  have hH3_cont : ContinuousOn H3 A3 := by
    have hu3 : ContinuousOn uDir A3 := huDir_cont.mono fun w hw => by
      have : (2 / 3 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; change (1 / 3 : ℝ) ≤ ‖(w : Euc 2)‖; linarith
    have hs_cont : Continuous sOut :=
      continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_subtype_val.norm.const_mul (3 : ℝ))))
    have hp1 : ContinuousOn (fun w : ClosedD2 => sParam (a3Pt w)) A3 :=
      hsParam_cont.comp_continuousOn
        (((continuous_const.sub hs_cont).continuousOn.smul (haLift_cont.comp_continuousOn hu3)).add
          (hs_cont.continuousOn.smul continuousOn_const))
    have hp2 : ContinuousOn b3Pt A3 := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      exact (((continuous_const.sub hs_cont).continuousOn.smul (hbLift_cont.comp_continuousOn hu3)).add
        (hs_cont.continuousOn.smul
          (((continuous_subtype_val.comp φ.continuous).comp_continuousOn hu3).const_smul ε_p)))
    exact S_sph.framing.continuous.comp_continuousOn (hp1.prodMk hp2)
  have hseam12 : ∀ w : ClosedD2, ‖(w : Euc 2)‖ = 1 / 3 → H1 w = H2 w := by
    intro w hw
    have hw_ne : (w : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; norm_num at hw
    have hsc : scale3 w = boundaryS1ToD2 (uDir w) := by
      ext1
      change (if h : ‖(w : Euc 2)‖ ≤ 1 / 3 then (3 : ℝ) • (w : Euc 2) else 0) =
        (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2))
      rw [dite_eq_left hw.le, dite_eq_right hw_ne, hw]; norm_num
    have ht1 : tMid w = 1 := by ext1; change max 0 (min 1 (2 - 3 * ‖(w : Euc 2)‖)) = 1; rw [hw]; norm_num
    change H_in (scale3 w) = H2 w
    rw [hsc, hHin_bdy (uDir w)]
    dsimp only [γ_in, ContinuousMap.coe_mk, H2]
    rw [ht1, hα1]
  have hseam23 : ∀ w : ClosedD2, ‖(w : Euc 2)‖ = 2 / 3 → H2 w = H3 w := by
    intro w hw
    have ht0 : tMid w = 0 := by ext1; change max 0 (min 1 (2 - 3 * ‖(w : Euc 2)‖)) = 0; rw [hw]; norm_num
    have hs1 : sOut w = 1 := by change max 0 (min 1 (3 - 3 * ‖(w : Euc 2)‖)) = 1; rw [hw]; norm_num
    dsimp only [H2, H3]
    congr 1
    refine Prod.ext ?_ ?_
    · rw [ht0, hα0]
      have ha_eq : a3Pt w = u₀ := by dsimp only [a3Pt]; rw [hs1]; simp
      rw [ha_eq]; exact (Subtype.ext hparam_coord).symm
    · ext1
      change ε_p • (φ (uDir w) : Euc 2) =
        (1 - sOut w) • bLift (uDir w) + sOut w • (ε_p • (φ (uDir w) : Euc 2))
      rw [hs1]; simp
  have hHfun_cont : Continuous Hfun := by
    have hcov : (A1 ∪ A2) ∪ A3 = Set.univ := by
      ext w; simp only [A1, A2, A3, mem_union, mem_ofPred_eq, mem_univ, iff_true]
      by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
        · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
        · exact Or.inr (le_of_not_ge h2)
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hA1_cl.union hA2_cl) hA3_cl
    · refine ContinuousOn.union_of_isClosed ?_ ?_ hA1_cl hA2_cl
      · exact hH1_cont.congr fun w hw => by
          have h1 : ‖(w : Euc 2)‖ ≤ 1 / 3 := hw; dsimp only [Hfun]; rw [ite_eq_left h1]
      · exact hH2_cont.congr fun w hw => by
          by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
          · dsimp only [Hfun]; rw [ite_eq_left h1]; exact hseam12 w (le_antisymm h1 hw.1)
          · dsimp only [Hfun]; rw [ite_eq_right h1, ite_eq_left hw.2]
    · exact hH3_cont.congr fun w hw => by
        have hnot1 : ¬ ‖(w : Euc 2)‖ ≤ 1 / 3 := by
          have : (2 / 3 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; linarith
        by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
        · dsimp only [Hfun]; rw [ite_eq_right hnot1, ite_eq_left h2]
          exact hseam23 w (le_antisymm h2 hw)
        · dsimp only [Hfun]; rw [ite_eq_right hnot1, ite_eq_right h2]
  refine ⟨⟨Hfun, hHfun_cont⟩, ?_, ?_, ?_⟩
  · intro z
    have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hz0 : (z : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
    have hnot1 : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 3 := by change ¬ ‖(z : Euc 2)‖ ≤ 1 / 3; linarith
    have hnot2 : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 2 / 3 := by change ¬ ‖(z : Euc 2)‖ ≤ 2 / 3; linarith
    change Hfun (boundaryS1ToD2 z) = γ_loc z
    dsimp only [Hfun]; rw [ite_eq_right hnot1, ite_eq_right hnot2]
    have hu : uDir (boundaryS1ToD2 z) = z := by
      ext1
      change (if h : ((boundaryS1ToD2 z : ClosedD2) : Euc 2) = 0 then z_ref.1
        else ‖((boundaryS1ToD2 z : ClosedD2) : Euc 2)‖⁻¹ • ((boundaryS1ToD2 z : ClosedD2) : Euc 2)) = (z : Euc 2)
      rw [dite_eq_right (show ((boundaryS1ToD2 z : ClosedD2) : Euc 2) ≠ 0 from hz0)]
      change ‖(z : Euc 2)‖⁻¹ • (z : Euc 2) = (z : Euc 2); rw [hz1, inv_one, one_smul]
    have hs0 : sOut (boundaryS1ToD2 z) = 0 := by
      change max 0 (min 1 (3 - 3 * ‖(z : Euc 2)‖)) = 0; rw [hz1]; norm_num
    dsimp only [H3]
    rw [← hFloc_eq_fr]
    have harg : euc2ProdToEuc4 (a3Pt (boundaryS1ToD2 z), (b3Pt (boundaryS1ToD2 z)).1) =
        euc2ProdToEuc4 (aLift z, bLift z) := by
      congr 1; apply Prod.ext
      · change (1 - sOut (boundaryS1ToD2 z)) • aLift (uDir (boundaryS1ToD2 z)) +
          sOut (boundaryS1ToD2 z) • u₀ = aLift z
        rw [hs0, hu]; simp
      · change (1 - sOut (boundaryS1ToD2 z)) • bLift (uDir (boundaryS1ToD2 z)) +
          sOut (boundaryS1ToD2 z) • (ε_p • (φ (uDir (boundaryS1ToD2 z)) : Euc 2)) = bLift z
        rw [hs0, hu]; simp
    rw [harg, hlift_eq z]
  · rintro _ ⟨w, rfl⟩
    change Hfun w ∈ _
    dsimp only [Hfun]
    by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
    · rw [ite_eq_left h1]
      rcases hHin_ran ⟨scale3 w, rfl⟩ with hC | hG
      · exact Or.inl (Or.inr hC)
      · exact Or.inr hG
    · rw [ite_eq_right h1]
      by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
      · rw [ite_eq_left h2]; exact Or.inl (Or.inl ⟨_, rfl⟩)
      · rw [ite_eq_right h2]; exact Or.inl (Or.inl ⟨_, rfl⟩)
  · rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ hmem
    change Hfun w ∈ Obs at hmem
    dsimp only [Hfun] at hmem
    by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 3
    · rw [ite_eq_left h1] at hmem
      exact Set.disjoint_left.mp hHin_disj ⟨scale3 w, rfl⟩ hmem
    · rw [ite_eq_right h1] at hmem
      by_cases h2 : ‖(w : Euc 2)‖ ≤ 2 / 3
      · rw [ite_eq_left h2] at hmem
        exact htube_avoid (tMid w) _
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]; exact hεp_pos)
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεp_pos, norm_eq_one_of_boundaryS1, mul_one]; exact hεp_etube)
          hmem
      · rw [ite_eq_right h2] at hmem
        exact hrclear_avoid (a3Pt w) (b3Pt w)
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball hrloc_rclear (haOut_mem w)))
          (hbOut_bounds w).1 ((hbOut_bounds w).2.trans hrloc_rclear) hmem

/-- Standard continuous parametrization `[0, 1] → S¹`, `t ↦ (cos(2πt), sin(2πt))`. -/
private def angleToS1 (t : unitInterval) : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * t.1), Real.sin (2 * Real.pi * t.1)], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![Real.cos (2 * Real.pi * t.1), Real.sin (2 * Real.pi * t.1)] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact Real.cos_sq_add_sin_sq (2 * Real.pi * t.1)
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (2 * Real.pi * t.1), Real.sin (2 * Real.pi * t.1)] : Euc 2)]⟩

private lemma continuous_angleToS1 : Continuous angleToS1 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
  · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)

private lemma angleToS1_zero_eq_one : angleToS1 0 = angleToS1 1 := by
  ext i; fin_cases i
  · change Real.cos (2 * Real.pi * 0) = Real.cos (2 * Real.pi * 1)
    simp [Real.cos_two_pi]
  · change Real.sin (2 * Real.pi * 0) = Real.sin (2 * Real.pi * 1)
    simp [Real.sin_two_pi]

private lemma angleToS1_surj : Function.Surjective angleToS1 := by
  intro z
  have hz_sq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
    have h1 := norm_eq_one_of_boundaryS1 z
    have hsq := EuclideanSpace.norm_sq_eq (z : Euc 2)
    rw [h1, one_pow, Fin.sum_univ_two] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    exact hsq.symm
  let w : ℂ := ⟨(z : Euc 2) 0, (z : Euc 2) 1⟩
  have hw_norm : ‖w‖ = 1 := by
    have hnsq : Complex.normSq w = 1 := by
      change (z : Euc 2) 0 * (z : Euc 2) 0 + (z : Euc 2) 1 * (z : Euc 2) 1 = 1
      nlinarith [hz_sq]
    rw [Complex.norm_def, hnsq, Real.sqrt_one]
  let θ : ℝ := if 0 ≤ Complex.arg w then Complex.arg w else Complex.arg w + 2 * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hθ_lo : 0 ≤ θ := by
    dsimp only [θ]; split_ifs with h
    · exact h
    · linarith [Complex.neg_pi_lt_arg w]
  have hθ_hi : θ ≤ 2 * Real.pi := by
    dsimp only [θ]; split_ifs with h
    · linarith [Complex.arg_le_pi w]
    · linarith
  let t : unitInterval := ⟨θ / (2 * Real.pi),
    div_nonneg hθ_lo (by positivity), (div_le_one (by positivity)).mpr hθ_hi⟩
  refine ⟨t, ?_⟩
  have h2pi_t : 2 * Real.pi * t.1 = θ := mul_div_cancel₀ θ (by positivity)
  have hcos : Real.cos θ = (z : Euc 2) 0 := by
    have hc := Complex.cos_arg (show w ≠ 0 by intro h0; rw [h0, norm_zero] at hw_norm; exact zero_ne_one hw_norm)
    rw [hw_norm, div_one] at hc
    dsimp only [θ]; split_ifs
    · exact hc
    · rw [Real.cos_add_two_pi]; exact hc
  have hsin : Real.sin θ = (z : Euc 2) 1 := by
    have hs := Complex.sin_arg w
    rw [hw_norm, div_one] at hs
    dsimp only [θ]; split_ifs
    · exact hs
    · rw [Real.sin_add_two_pi]; exact hs
  apply Subtype.ext; ext i; fin_cases i
  · change Real.cos (2 * Real.pi * t.1) = (z : Euc 2) 0; rw [h2pi_t, hcos]
  · change Real.sin (2 * Real.pi * t.1) = (z : Euc 2) 1; rw [h2pi_t, hsin]

private lemma angleToS1_eq_iff (t₁ t₂ : unitInterval) (h : angleToS1 t₁ = angleToS1 t₂) :
    t₁ = t₂ ∨ (t₁ = 0 ∧ t₂ = 1) ∨ (t₁ = 1 ∧ t₂ = 0) := by
  have hcos : Real.cos (2 * Real.pi * t₁.1) = Real.cos (2 * Real.pi * t₂.1) :=
    congrArg (fun u : BoundaryS1 => (u : Euc 2) 0) h
  have hsin : Real.sin (2 * Real.pi * t₁.1) = Real.sin (2 * Real.pi * t₂.1) :=
    congrArg (fun u : BoundaryS1 => (u : Euc 2) 1) h
  have hexp : Complex.exp ((2 * Real.pi * t₁.1 : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * t₂.1 : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hre : (2 * Real.pi * t₁.1 : ℝ) = (2 * Real.pi * t₂.1 : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat,
      mul_one, mul_zero, zero_mul, add_zero, sub_zero] at him
    linarith
  have hdiff : t₁.1 - t₂.1 = (k : ℝ) := by
    have hpi : 0 < 2 * Real.pi := by positivity
    nlinarith
  have hk_lo : -1 ≤ (k : ℝ) := by linarith [t₁.2.1, t₂.2.2]
  have hk_hi : (k : ℝ) ≤ 1 := by linarith [t₁.2.2, t₂.2.1]
  have hk_int : -1 ≤ k ∧ k ≤ 1 := ⟨by exact_mod_cast hk_lo, by exact_mod_cast hk_hi⟩
  rcases (show k = 0 ∨ k = 1 ∨ k = -1 by omega) with rfl | rfl | rfl
  · left; exact Subtype.ext (by simp at hdiff; linarith)
  · right; right
    have h1 : t₁.1 - t₂.1 = 1 := by simpa using hdiff
    exact ⟨Subtype.ext (show t₁.1 = 1 by linarith [t₁.2.2, t₂.2.1]),
           Subtype.ext (show t₂.1 = 0 by linarith [t₁.2.2, t₂.2.1])⟩
  · right; left
    have h1 : t₁.1 - t₂.1 = -1 := by simpa using hdiff
    exact ⟨Subtype.ext (show t₁.1 = 0 by linarith [t₁.2.1, t₂.2.2]),
           Subtype.ext (show t₂.1 = 1 by linarith [t₁.2.1, t₂.2.2])⟩

/-- **Controlled `C⁰`-Close Loop Homotopy in Any Open Subset of a 4-Manifold**:
Given any continuous loop `γ₀ : C(BoundaryS1, M)` in an open subset `W ⊆ M`, there exists `ε > 0`
such that EVERY continuous loop `γ₁ : C(BoundaryS1, M)` within `< ε` of `γ₀` is homotopic to `γ₀`
inside `W` via a homotopy `H : C(unitInterval × BoundaryS1, M)` staying within `< δ` of `γ₀`! -/
theorem exists_close_loop_homotopy_manifold
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {W : Set M} (hW : IsOpen W)
    (γ₀ : C(BoundaryS1, M)) (hγ₀_W : ∀ z : BoundaryS1, γ₀ z ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ γ₁ : C(BoundaryS1, M), (∀ z : BoundaryS1, dist (γ₁ z) (γ₀ z) < ε) →
        ∃ H : C(unitInterval × BoundaryS1, M),
          (∀ z : BoundaryS1, H (0, z) = γ₀ z) ∧
          (∀ z : BoundaryS1, H (1, z) = γ₁ z) ∧
          (∀ s z, H (s, z) ∈ W) ∧
          (∀ s z, ∃ z₀ : BoundaryS1, dist (r (H (s, z))) (r (γ₀ z₀)) < δ (r (H (s, z)))) := by
  classical
  let g₀ : unitInterval → M := fun t => γ₀ (angleToS1 t)
  have hg₀_cont : Continuous g₀ := γ₀.continuous.comp continuous_angleToS1
  have hchart_at : ∀ t : unitInterval, ∃ R : ℝ, 0 < R ∧
      Metric.ball (chartAt Euc4 (g₀ t) (g₀ t)) R ⊆ (chartAt Euc4 (g₀ t)).target ∧
      ∀ v ∈ Metric.ball (chartAt Euc4 (g₀ t) (g₀ t)) R,
        (chartAt Euc4 (g₀ t)).symm v ∈ (chartAt Euc4 (g₀ t)).source ∩ W ∧
        dist (r ((chartAt Euc4 (g₀ t)).symm v)) (r (g₀ t)) < δ (r ((chartAt Euc4 (g₀ t)).symm v)) := by
    intro t
    let e := chartAt Euc4 (g₀ t)
    let U : Set M := e.source ∩ W ∩ {y : M | dist (r y) (r (g₀ t)) < δ (r y)}
    have hU_open : IsOpen U :=
      (e.open_source.inter hW).inter
        (isOpen_lt (hr.dist continuous_const) (δ.continuous_toFun.comp hr))
    have hg₀_U : g₀ t ∈ U :=
      ⟨⟨mem_chart_source Euc4 (g₀ t), hγ₀_W (angleToS1 t)⟩,
        by change dist (r (g₀ t)) (r (g₀ t)) < δ (r (g₀ t)); rw [dist_self]; exact δ.pos _⟩
    have hV_open : IsOpen (e.target ∩ e.symm ⁻¹' U) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_open
    have hV_mem : e (g₀ t) ∈ e.target ∩ e.symm ⁻¹' U :=
      ⟨e.map_source (mem_chart_source Euc4 (g₀ t)),
        by simpa [e.left_inv (mem_chart_source Euc4 (g₀ t))] using hg₀_U⟩
    obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hV_open (e (g₀ t)) hV_mem
    exact ⟨R, hR_pos, fun v hv => (hR_sub hv).1, fun v hv => (hR_sub hv).2⟩
  choose R_pt hRpt_pos hRpt_tgt hRpt_spec using hchart_at
  let U_cov : unitInterval → Set unitInterval := fun t =>
    g₀ ⁻¹' ((chartAt Euc4 (g₀ t)).source ∩
      (chartAt Euc4 (g₀ t)) ⁻¹' Metric.ball (chartAt Euc4 (g₀ t) (g₀ t)) (R_pt t / 4))
  have hUcov_open : ∀ t, IsOpen (U_cov t) := fun t =>
    ((chartAt Euc4 (g₀ t)).continuousOn.isOpen_inter_preimage
      (chartAt Euc4 (g₀ t)).open_source Metric.isOpen_ball).preimage hg₀_cont
  have hUcov_mem : ∀ t : unitInterval, t ∈ U_cov t := fun t =>
    ⟨mem_chart_source Euc4 (g₀ t), Metric.mem_ball_self (div_pos (hRpt_pos t) (by norm_num))⟩
  obtain ⟨L, hL_pos, hLeb⟩ := lebesgue_number_lemma_of_metric (isCompact_univ : IsCompact (Set.univ : Set unitInterval))
    hUcov_open (fun t _ => mem_iUnion.mpr ⟨t, hUcov_mem t⟩)
  let N : ℕ := max 2 (Nat.ceil (2 / L))
  have hN_ge2 : 2 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_inv_lt : (1 : ℝ) / N < L := by
    have h1 : 2 / L ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    rw [div_lt_iff₀ hN_pos]
    have h2 : (2 : ℝ) ≤ (N : ℝ) * L := (div_le_iff₀ hL_pos).mp h1
    linarith
  let seg (k : Fin N) : Set unitInterval :=
    {t : unitInterval | (k.1 : ℝ) / N ≤ t.1 ∧ t.1 ≤ ((k.1 : ℝ) + 1) / N}
  have hseg_cpt : ∀ k : Fin N, IsCompact (seg k) := fun k =>
    isCompact_univ.of_isClosed_subset
      ((isClosed_le continuous_const continuous_subtype_val).inter
        (isClosed_le continuous_subtype_val continuous_const)) (fun _ _ => mem_univ _)
  have hseg_chart : ∀ k : Fin N, ∃ t_k : unitInterval, seg k ⊆ U_cov t_k := fun k => by
    let t_left : unitInterval := ⟨(k.1 : ℝ) / N, div_nonneg (Nat.cast_nonneg _) hN_pos.le,
      (div_le_one hN_pos).mpr (by exact_mod_cast k.2.le)⟩
    obtain ⟨t_k, htk⟩ := hLeb t_left (mem_univ _)
    refine ⟨t_k, fun t ht => htk ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hlo : (0 : ℝ) ≤ t.1 - (k.1 : ℝ) / N := by linarith [ht.1]
    have hhi : t.1 - (k.1 : ℝ) / N ≤ (1 : ℝ) / N := by
      have : ((k.1 : ℝ) + 1) / N - (k.1 : ℝ) / N = (1 : ℝ) / N := by ring
      linarith [ht.2]
    rw [abs_of_nonneg hlo]; exact lt_of_le_of_lt hhi hN_inv_lt
  choose t_k hseg_sub using hseg_chart
  let ek : Fin N → OpenPartialHomeomorph M Euc4 := fun k => chartAt Euc4 (g₀ (t_k k))
  let ck : Fin N → Euc4 := fun k => ek k (g₀ (t_k k))
  let Rk : Fin N → ℝ := fun k => R_pt (t_k k)
  have hRk_pos : ∀ k, 0 < Rk k := fun k => hRpt_pos (t_k k)
  -- Segment metric margin `ε_seg k` keeping `g₁(seg k)` inside `ek k ⁻¹' ball (ck k) (Rk k / 4)`.
  have hseg_margin : ∀ k : Fin N, ∃ εs > 0, ∀ t ∈ seg k, ∀ y : M, dist y (g₀ t) < εs →
      y ∈ (ek k).source ∧ dist (ek k y) (ck k) < Rk k / 4 := fun k => by
    let O : Set M := (ek k).source ∩ (ek k) ⁻¹' Metric.ball (ck k) (Rk k / 4)
    have hO_open : IsOpen O := (ek k).continuousOn.isOpen_inter_preimage (ek k).open_source Metric.isOpen_ball
    have hsub : g₀ '' seg k ⊆ O := by rintro _ ⟨t, ht, rfl⟩; exact hseg_sub k ht
    obtain ⟨εs, hεs_pos, hεs⟩ := lebesgue_number_lemma_of_metric ((hseg_cpt k).image hg₀_cont)
      (fun _ : Unit => hO_open) (fun y hy => mem_iUnion.mpr ⟨(), hsub hy⟩)
    exact ⟨εs, hεs_pos, fun t ht y hy => by
      obtain ⟨_, hball⟩ := hεs (g₀ t) ⟨t, ht, rfl⟩
      exact hball hy⟩
  choose ε_seg hεseg_pos hεseg_spec using hseg_margin
  -- Vertex points `v_k = k / N` and previous segment `prev k = (k - 1) mod N`.
  let vk : Fin N → unitInterval := fun k => ⟨(k.1 : ℝ) / N, div_nonneg (Nat.cast_nonneg _) hN_pos.le,
    (div_le_one hN_pos).mpr (by exact_mod_cast k.2.le)⟩
  let prevIdx (k : Fin N) : Fin N :=
    if h : 0 < k.1 then ⟨k.1 - 1, by omega⟩ else ⟨N - 1, by omega⟩
  have hvk_in_k : ∀ k : Fin N, vk k ∈ seg k := fun k => by
    refine ⟨le_rfl, ?_⟩
    change (k.1 : ℝ) / N ≤ ((k.1 : ℝ) + 1) / N
    exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
  have hvk_eq_prev_end : ∀ k : Fin N,
      ∃ t_end ∈ seg (prevIdx k), g₀ t_end = g₀ (vk k) ∧
        t_end.1 = ((prevIdx k).1 + 1 : ℝ) / N := fun k => by
    by_cases h0 : 0 < k.1
    · refine ⟨vk k, ?_, rfl, ?_⟩
      · have hpr : (prevIdx k).1 = k.1 - 1 := by simp [prevIdx, h0]
        have hcast : ((k.1 - 1 : ℕ) : ℝ) + 1 = (k.1 : ℝ) := by exact_mod_cast Nat.sub_add_cancel h0
        refine ⟨?_, ?_⟩
        · change ((prevIdx k).1 : ℝ) / N ≤ (k.1 : ℝ) / N
          rw [hpr]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
        · change (k.1 : ℝ) / N ≤ (((prevIdx k).1 : ℝ) + 1) / N
          rw [hpr, hcast]
      · have hpr : (prevIdx k).1 = k.1 - 1 := by simp [prevIdx, h0]
        have hcast : ((k.1 - 1 : ℕ) : ℝ) + 1 = (k.1 : ℝ) := by exact_mod_cast Nat.sub_add_cancel h0
        change (k.1 : ℝ) / N = (((prevIdx k).1 : ℝ) + 1) / N
        rw [hpr, hcast]
    · have hk0 : k.1 = 0 := by omega
      have hpr : (prevIdx k).1 = N - 1 := by simp [prevIdx, h0]
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
      refine ⟨1, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · change ((prevIdx k).1 : ℝ) / N ≤ 1
          rw [hpr]; exact (div_le_one hN_pos).mpr (by linarith)
        · change (1 : ℝ) ≤ (((prevIdx k).1 : ℝ) + 1) / N
          rw [hpr, hcast, div_self hN_pos.ne']
      · have hvk0 : vk k = 0 := Subtype.ext (by change (k.1 : ℝ) / N = 0; rw [hk0]; simp)
        rw [hvk0]; exact (congrArg γ₀ angleToS1_zero_eq_one).symm
      · change (1 : ℝ) = (((prevIdx k).1 : ℝ) + 1) / N
        rw [hpr, hcast, div_self hN_pos.ne']
  have hvk_src : ∀ k : Fin N, g₀ (vk k) ∈ (ek k).source ∧ g₀ (vk k) ∈ (ek (prevIdx k)).source := fun k => by
    refine ⟨(hseg_sub k (hvk_in_k k)).1, ?_⟩
    obtain ⟨t_end, ht_end, hEq, _⟩ := hvk_eq_prev_end k
    rw [← hEq]; exact (hseg_sub (prevIdx k) ht_end).1
  -- Vertex margin `ρ_v k` and `ε_v k` keeping straight-line path `α_k` inside BOTH `ek k` and `ek (prevIdx k)`!
  have hvertex_margin : ∀ k : Fin N, ∃ ρv > 0, ∃ εv > 0,
      Metric.ball (ek k (g₀ (vk k))) ρv ⊆ (ek k).target ∧
      (∀ w ∈ Metric.ball (ek k (g₀ (vk k))) ρv,
        (ek k).symm w ∈ (ek k).source ∩ (ek (prevIdx k)).source ∧
        dist (ek k ((ek k).symm w)) (ek k (g₀ (vk k))) < Rk k / 4 ∧
        dist (ek (prevIdx k) ((ek k).symm w)) (ek (prevIdx k) (g₀ (vk k))) < Rk (prevIdx k) / 4) ∧
      (∀ y : M, dist y (g₀ (vk k)) < εv →
        y ∈ (ek k).source ∧ dist (ek k y) (ek k (g₀ (vk k))) < ρv) := by
    intro k
    let pk := g₀ (vk k)
    let V : Set M := (ek k).source ∩ (ek (prevIdx k)).source ∩
      (ek k) ⁻¹' Metric.ball (ek k pk) (Rk k / 4) ∩
      (ek (prevIdx k)) ⁻¹' Metric.ball (ek (prevIdx k) pk) (Rk (prevIdx k) / 4)
    have hV_open : IsOpen V := by
      have h1 : IsOpen ((ek k).source ∩ (ek k) ⁻¹' Metric.ball (ek k pk) (Rk k / 4)) :=
        (ek k).continuousOn.isOpen_inter_preimage (ek k).open_source Metric.isOpen_ball
      have h2 : IsOpen ((ek (prevIdx k)).source ∩
          (ek (prevIdx k)) ⁻¹' Metric.ball (ek (prevIdx k) pk) (Rk (prevIdx k) / 4)) :=
        (ek (prevIdx k)).continuousOn.isOpen_inter_preimage (ek (prevIdx k)).open_source Metric.isOpen_ball
      have hEq : V = ((ek k).source ∩ (ek k) ⁻¹' Metric.ball (ek k pk) (Rk k / 4)) ∩
          ((ek (prevIdx k)).source ∩
            (ek (prevIdx k)) ⁻¹' Metric.ball (ek (prevIdx k) pk) (Rk (prevIdx k) / 4)) := by
        ext y; simp only [V, mem_inter_iff]; tauto
      rw [hEq]; exact h1.inter h2
    have hpk_V : pk ∈ V := ⟨⟨hvk_src k, Metric.mem_ball_self (div_pos (hRk_pos k) (by norm_num))⟩,
      Metric.mem_ball_self (div_pos (hRk_pos (prevIdx k)) (by norm_num))⟩
    have hW_open : IsOpen ((ek k).target ∩ (ek k).symm ⁻¹' V) :=
      (ek k).continuousOn_symm.isOpen_inter_preimage (ek k).open_target hV_open
    have hW_mem : ek k pk ∈ (ek k).target ∩ (ek k).symm ⁻¹' V :=
      ⟨(ek k).map_source (hvk_src k).1,
        by change (ek k).symm (ek k pk) ∈ V; rw [(ek k).left_inv (hvk_src k).1]; exact hpk_V⟩
    obtain ⟨ρv, hρv_pos, hρv_sub⟩ := Metric.isOpen_iff.mp hW_open (ek k pk) hW_mem
    have hU_open : IsOpen ((ek k).source ∩ (ek k) ⁻¹' Metric.ball (ek k pk) ρv) :=
      (ek k).continuousOn.isOpen_inter_preimage (ek k).open_source Metric.isOpen_ball
    obtain ⟨εv, hεv_pos, hεv_sub⟩ := Metric.isOpen_iff.mp hU_open pk ⟨(hvk_src k).1, Metric.mem_ball_self hρv_pos⟩
    exact ⟨ρv, hρv_pos, εv, hεv_pos, fun w hw => (hρv_sub hw).1,
      fun w hw => ⟨(hρv_sub hw).2.1.1, (hρv_sub hw).2.1.2, (hρv_sub hw).2.2⟩,
      fun y hy => hεv_sub hy⟩
  choose ρ_v hρv_pos ε_v hεv_pos hρv_tgt hρv_spec hεv_spec using hvertex_margin
  have hfin_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let ε : ℝ := min ((Finset.univ : Finset (Fin N)).inf' hfin_ne ε_seg)
                   ((Finset.univ : Finset (Fin N)).inf' hfin_ne ε_v)
  have hε_pos : 0 < ε :=
    lt_min ((Finset.lt_inf'_iff hfin_ne).mpr fun k _ => hεseg_pos k)
           ((Finset.lt_inf'_iff hfin_ne).mpr fun k _ => hεv_pos k)
  refine ⟨ε, hε_pos, fun γ₁ hγ₁ => ?_⟩
  let g₁ : unitInterval → M := fun t => γ₁ (angleToS1 t)
  have hg₁_cont : Continuous g₁ := γ₁.continuous.comp continuous_angleToS1
  have hdist_g : ∀ t : unitInterval, dist (g₁ t) (g₀ t) < ε := fun t => hγ₁ (angleToS1 t)
  have hdist_seg : ∀ k : Fin N, ∀ t ∈ seg k, g₁ t ∈ (ek k).source ∧ dist (ek k (g₁ t)) (ck k) < Rk k / 4 :=
    fun k t ht => hεseg_spec k t ht (g₁ t)
      (lt_of_lt_of_le (hdist_g t) ((min_le_left _ _).trans (Finset.inf'_le ε_seg (Finset.mem_univ k))))
  -- Step 1: Straight-line vertex paths `α k : unitInterval → M` in chart `ek k`.
  have hvk_g1 : ∀ k : Fin N, g₁ (vk k) ∈ (ek k).source ∧ dist (ek k (g₁ (vk k))) (ek k (g₀ (vk k))) < ρ_v k :=
    fun k => hεv_spec k (g₁ (vk k))
      (lt_of_lt_of_le (hdist_g (vk k)) ((min_le_right _ _).trans (Finset.inf'_le ε_v (Finset.mem_univ k))))
  let αVec (k : Fin N) (s : unitInterval) : Euc4 :=
    (1 - s.1) • ek k (g₀ (vk k)) + s.1 • ek k (g₁ (vk k))
  have hαVec_ball : ∀ k s, αVec k s ∈ Metric.ball (ek k (g₀ (vk k))) (ρ_v k) := fun k s => by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : αVec k s - ek k (g₀ (vk k)) = s.1 • (ek k (g₁ (vk k)) - ek k (g₀ (vk k))) := by
      dsimp only [αVec]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    have hlt : ‖ek k (g₁ (vk k)) - ek k (g₀ (vk k))‖ < ρ_v k := by
      simpa [dist_eq_norm] using (hvk_g1 k).2
    nlinarith [s.2.1, s.2.2, norm_nonneg (ek k (g₁ (vk k)) - ek k (g₀ (vk k)))]
  let α (k : Fin N) (s : unitInterval) : M := (ek k).symm (αVec k s)
  have hα_cont : ∀ k : Fin N, Continuous (α k) := fun k =>
    (ek k).continuousOn_symm.comp_continuous
      (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const))
      fun s => hρv_tgt k (hαVec_ball k s)
  have hα_zero : ∀ k, α k 0 = g₀ (vk k) := fun k => by
    change (ek k).symm ((1 - (0 : ℝ)) • ek k (g₀ (vk k)) + (0 : ℝ) • ek k (g₁ (vk k))) = g₀ (vk k)
    simp [(ek k).left_inv (hvk_src k).1]
  have hα_one : ∀ k, α k 1 = g₁ (vk k) := fun k => by
    change (ek k).symm ((1 - (1 : ℝ)) • ek k (g₀ (vk k)) + (1 : ℝ) • ek k (g₁ (vk k))) = g₁ (vk k)
    simp [(ek k).left_inv (hvk_g1 k).1]
  let nextIdx (k : Fin N) : Fin N :=
    if h : k.1 + 1 < N then ⟨k.1 + 1, h⟩ else ⟨0, by omega⟩
  have hprev_next : ∀ k : Fin N, prevIdx (nextIdx k) = k := fun k => by
    by_cases h : k.1 + 1 < N
    · ext; simp [nextIdx, prevIdx, h]
    · have hk : k.1 = N - 1 := by omega
      apply Fin.ext
      dsimp only [nextIdx, prevIdx]
      rw [dite_eq_right h, dite_eq_right (Nat.not_lt_zero 0)]
      exact hk.symm
  let vr (k : Fin N) : unitInterval := ⟨((k.1 : ℝ) + 1) / N, div_nonneg (by positivity) hN_pos.le,
    (div_le_one hN_pos).mpr (by exact_mod_cast k.2)⟩
  have hvr_mem : ∀ k : Fin N, vr k ∈ seg k := fun k =>
    ⟨div_le_div_of_nonneg_right (by linarith) hN_pos.le, le_rfl⟩
  have hvr_g0 : ∀ k : Fin N, g₀ (vr k) = g₀ (vk (nextIdx k)) := fun k => by
    by_cases h : k.1 + 1 < N
    · congr 1; ext; simp [vr, vk, nextIdx, h]
    · have hk : k.1 + 1 = N := by omega
      have hvr1 : vr k = 1 := Subtype.ext (by change ((k.1 : ℝ) + 1) / N = 1; norm_cast; rw [hk]; exact div_self (by positivity))
      have hvk0 : vk (nextIdx k) = 0 := Subtype.ext (by simp [vk, nextIdx, h])
      rw [hvr1, hvk0]; exact (congrArg γ₀ angleToS1_zero_eq_one).symm
  have hvr_g1 : ∀ k : Fin N, g₁ (vr k) = g₁ (vk (nextIdx k)) := fun k => by
    by_cases h : k.1 + 1 < N
    · congr 1; ext; simp [vr, vk, nextIdx, h]
    · have hk : k.1 + 1 = N := by omega
      have hvr1 : vr k = 1 := Subtype.ext (by change ((k.1 : ℝ) + 1) / N = 1; norm_cast; rw [hk]; exact div_self (by positivity))
      have hvk0 : vk (nextIdx k) = 0 := Subtype.ext (by simp [vk, nextIdx, h])
      rw [hvr1, hvk0]; exact (congrArg γ₁ angleToS1_zero_eq_one).symm
  have hα_in_k : ∀ k s, α k s ∈ (ek k).source ∧ dist (ek k (α k s)) (ek k (g₀ (vk k))) < Rk k / 4 := fun k s =>
    ⟨(hρv_spec k _ (hαVec_ball k s)).1.1, (hρv_spec k _ (hαVec_ball k s)).2.1⟩
  have hα_next_in_k : ∀ k s,
      α (nextIdx k) s ∈ (ek k).source ∧ dist (ek k (α (nextIdx k) s)) (ek k (g₀ (vr k))) < Rk k / 4 := fun k s => by
    have hsp := hρv_spec (nextIdx k) _ (hαVec_ball (nextIdx k) s)
    rw [hprev_next k] at hsp
    rw [hvr_g0 k]
    exact ⟨hsp.1.2, hsp.2.2⟩
  -- Step 2: Define the 2-phase homotopy `Hk` on each segment `seg k` in chart `ek k`.
  let lam (k : Fin N) (t : unitInterval) : ℝ := max 0 (min 1 ((N : ℝ) * t.1 - (k.1 : ℝ)))
  have hlam_01 : ∀ k t, 0 ≤ lam k t ∧ lam k t ≤ 1 := fun k t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hlam_cont : ∀ k, Continuous (lam k) := fun k =>
    continuous_const.max (continuous_const.min ((continuous_const.mul continuous_subtype_val).sub continuous_const))
  have hlam_left : ∀ k, lam k (vk k) = 0 := fun k => by
    change max 0 (min 1 ((N : ℝ) * ((k.1 : ℝ) / N) - (k.1 : ℝ))) = 0
    rw [mul_div_cancel₀ _ hN_pos.ne', sub_self]; norm_num
  have hlam_right : ∀ k, lam k (vr k) = 1 := fun k => by
    change max 0 (min 1 ((N : ℝ) * (((k.1 : ℝ) + 1) / N) - (k.1 : ℝ))) = 1
    rw [mul_div_cancel₀ _ hN_pos.ne']; norm_num
  let uMid (k : Fin N) (s t : unitInterval) : Euc4 :=
    ek k (g₀ t) + (1 - lam k t) • (ek k (α k s) - ek k (g₀ (vk k))) +
      lam k t • (ek k (α (nextIdx k) s) - ek k (g₀ (vr k)))
  have huMid_ball : ∀ k s, ∀ t ∈ seg k, uMid k s t ∈ Metric.ball (ck k) (Rk k) := fun k s t ht => by
    rw [Metric.mem_ball, dist_eq_norm]
    have h0 : ‖ek k (g₀ t) - ck k‖ < Rk k / 4 := by simpa [dist_eq_norm] using (hseg_sub k ht).2
    have h1 : ‖ek k (α k s) - ek k (g₀ (vk k))‖ < Rk k / 4 := by simpa [dist_eq_norm] using (hα_in_k k s).2
    have h2 : ‖ek k (α (nextIdx k) s) - ek k (g₀ (vr k))‖ < Rk k / 4 := by
      simpa [dist_eq_norm] using (hα_next_in_k k s).2
    have hEq : uMid k s t - ck k = (ek k (g₀ t) - ck k) +
        (1 - lam k t) • (ek k (α k s) - ek k (g₀ (vk k))) +
        lam k t • (ek k (α (nextIdx k) s) - ek k (g₀ (vr k))) := by dsimp only [uMid]; abel
    rw [hEq]
    have ht1 := norm_add_le ((ek k (g₀ t) - ck k) + (1 - lam k t) • (ek k (α k s) - ek k (g₀ (vk k))))
      (lam k t • (ek k (α (nextIdx k) s) - ek k (g₀ (vr k))))
    have ht2 := norm_add_le (ek k (g₀ t) - ck k) ((1 - lam k t) • (ek k (α k s) - ek k (g₀ (vk k))))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlam_01 k t).1] at ht1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hlam_01 k t).2)] at ht2
    nlinarith [(hlam_01 k t).1, (hlam_01 k t).2, hRk_pos k]
  let halfClamp (s : unitInterval) : unitInterval :=
    ⟨min 1 (2 * s.1), le_min zero_le_one (by linarith [s.2.1]), min_le_left _ _⟩
  let uSeg (k : Fin N) (p : unitInterval × unitInterval) : Euc4 :=
    if p.1.1 ≤ 1 / 2 then uMid k (halfClamp p.1) p.2
    else (2 - 2 * p.1.1) • uMid k 1 p.2 + (2 * p.1.1 - 1) • ek k (g₁ p.2)
  have huSeg_ball : ∀ k (p : unitInterval × unitInterval), p.2 ∈ seg k →
      uSeg k p ∈ Metric.ball (ck k) (Rk k) := fun k p hp => by
    dsimp only [uSeg]; split_ifs with hs
    · exact huMid_ball k (halfClamp p.1) p.2 hp
    · have h1 := huMid_ball k 1 p.2 hp
      have h2 : ek k (g₁ p.2) ∈ Metric.ball (ck k) (Rk k) :=
        Metric.ball_subset_ball (by linarith [hRk_pos k]) (hdist_seg k p.2 hp).2
      have ha : 0 ≤ 2 - 2 * p.1.1 := by linarith [p.1.2.2]
      have hb : 0 ≤ 2 * p.1.1 - 1 := by linarith
      have hab : (2 - 2 * p.1.1) + (2 * p.1.1 - 1) = 1 := by ring
      exact (convex_ball (ck k) (Rk k)) h1 h2 ha hb hab
  let Hk (k : Fin N) (p : unitInterval × unitInterval) : M := (ek k).symm (uSeg k p)
  have hHk_cont : ∀ k : Fin N, ContinuousOn (Hk k) (Set.univ ×ˢ seg k) := fun k => by
    have hhalf_cont : Continuous halfClamp :=
      Continuous.subtype_mk (continuous_const.min (continuous_const.mul continuous_subtype_val)) _
    have hg0_ek : ContinuousOn (fun t : unitInterval => ek k (g₀ t)) (seg k) :=
      (ek k).continuousOn.comp hg₀_cont.continuousOn fun t ht => (hseg_sub k ht).1
    have hg1_ek : ContinuousOn (fun t : unitInterval => ek k (g₁ t)) (seg k) :=
      (ek k).continuousOn.comp hg₁_cont.continuousOn fun t ht => (hdist_seg k t ht).1
    have hα1_ek : Continuous (fun s : unitInterval => ek k (α k s)) :=
      (ek k).continuousOn.comp_continuous (hα_cont k) fun s => (hα_in_k k s).1
    have hα2_ek : Continuous (fun s : unitInterval => ek k (α (nextIdx k) s)) :=
      (ek k).continuousOn.comp_continuous (hα_cont (nextIdx k)) fun s => (hα_next_in_k k s).1
    have huMid_cont : ContinuousOn (fun q : unitInterval × unitInterval => uMid k q.1 q.2) (Set.univ ×ˢ seg k) := by
      have h1 : ContinuousOn (fun q : unitInterval × unitInterval => ek k (g₀ q.2)) (Set.univ ×ˢ seg k) :=
        hg0_ek.comp continuousOn_snd fun _ hq => (by exact hq.2)
      have h2 : ContinuousOn (fun q : unitInterval × unitInterval =>
          (1 - lam k q.2) • (ek k (α k q.1) - ek k (g₀ (vk k)))) (Set.univ ×ˢ seg k) :=
        ((continuous_const.sub ((hlam_cont k).comp continuous_snd)).smul
          ((hα1_ek.comp continuous_fst).sub continuous_const)).continuousOn
      have h3 : ContinuousOn (fun q : unitInterval × unitInterval =>
          lam k q.2 • (ek k (α (nextIdx k) q.1) - ek k (g₀ (vr k)))) (Set.univ ×ˢ seg k) :=
        (((hlam_cont k).comp continuous_snd).smul
          ((hα2_ek.comp continuous_fst).sub continuous_const)).continuousOn
      exact (h1.add h2).add h3
    let S_lo : Set (unitInterval × unitInterval) := {p | p.1.1 ≤ 1 / 2}
    let S_hi : Set (unitInterval × unitInterval) := {p | 1 / 2 ≤ p.1.1}
    have hSlo_cl : IsClosed S_lo := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hShi_cl : IsClosed S_hi := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    have huSeg_cont : ContinuousOn (uSeg k) (Set.univ ×ˢ seg k) := by
      have hcov : Set.univ ×ˢ seg k = ((Set.univ ×ˢ seg k) ∩ S_lo) ∪ ((Set.univ ×ˢ seg k) ∩ S_hi) := by
        ext p; simp only [S_lo, S_hi, mem_union, mem_inter_iff, mem_ofPred_eq]; constructor
        · intro hp; rcases le_total p.1.1 (1 / 2) with h | h
          · exact Or.inl ⟨hp, h⟩
          · exact Or.inr ⟨hp, h⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      rw [hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_
        ((isClosed_univ.prod (hseg_cpt k).isClosed).inter hSlo_cl)
        ((isClosed_univ.prod (hseg_cpt k).isClosed).inter hShi_cl)
      · exact (huMid_cont.comp (hhalf_cont.prodMap continuous_id).continuousOn
            (fun p hp => ⟨mem_univ _, (by exact hp.1.2)⟩)).congr fun p hp => by
          have hp2 : p.1.1 ≤ 1 / 2 := hp.2
          dsimp only [uSeg]; rw [ite_eq_left hp2]; rfl
      · have hc_hi : ContinuousOn (fun p : unitInterval × unitInterval =>
            (2 - 2 * p.1.1) • uMid k 1 p.2 + (2 * p.1.1 - 1) • ek k (g₁ p.2)) ((Set.univ ×ˢ seg k) ∩ S_hi) :=
          (((continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).continuousOn.smul
              (huMid_cont.comp (continuousOn_const.prodMk continuousOn_snd) fun p hp => ⟨mem_univ _, (by exact hp.1.2)⟩)).add
            (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub continuous_const).continuousOn.smul
              (hg1_ek.comp continuousOn_snd fun p hp => hp.1.2)))
        refine hc_hi.congr fun p hp => ?_
        dsimp only [uSeg]
        by_cases hs : p.1.1 ≤ 1 / 2
        · have heq : p.1.1 = 1 / 2 := le_antisymm hs hp.2
          have hhc : halfClamp p.1 = 1 := Subtype.ext (by change min 1 (2 * p.1.1) = 1; rw [heq]; norm_num)
          rw [ite_eq_left hs, hhc, heq]; norm_num
        · rw [ite_eq_right hs]
    exact (ek k).continuousOn_symm.comp huSeg_cont fun p hp => hRpt_tgt (t_k k) (huSeg_ball k p hp.2)
  have hHk_left : ∀ k s, Hk k (s, vk k) = if s.1 ≤ 1 / 2 then α k (halfClamp s) else g₁ (vk k) := fun k s => by
    dsimp only [Hk, uSeg]
    split_ifs with hs
    · have hu : uMid k (halfClamp s) (vk k) = ek k (α k (halfClamp s)) := by
        dsimp only [uMid]; rw [hlam_left k]; simp
      rw [hu, (ek k).left_inv (hα_in_k k (halfClamp s)).1]
    · have hu : uMid k 1 (vk k) = ek k (g₁ (vk k)) := by
        dsimp only [uMid]; rw [hlam_left k, hα_one k]; simp
      rw [hu]
      have hcomb : (2 - 2 * s.1) • ek k (g₁ (vk k)) + (2 * s.1 - 1) • ek k (g₁ (vk k)) = ek k (g₁ (vk k)) := by
        rw [← add_smul]; ring_nf; exact one_smul _ _
      rw [hcomb, (ek k).left_inv (hvk_g1 k).1]
  have hHk_right : ∀ k s, Hk k (s, vr k) =
      if s.1 ≤ 1 / 2 then α (nextIdx k) (halfClamp s) else g₁ (vk (nextIdx k)) := fun k s => by
    dsimp only [Hk, uSeg]
    split_ifs with hs
    · have hu : uMid k (halfClamp s) (vr k) = ek k (α (nextIdx k) (halfClamp s)) := by
        dsimp only [uMid]; rw [hlam_right k]; simp
      rw [hu, (ek k).left_inv (hα_next_in_k k (halfClamp s)).1]
    · have hu : uMid k 1 (vr k) = ek k (g₁ (vr k)) := by
        dsimp only [uMid]; rw [hlam_right k, hα_one (nextIdx k), ← hvr_g1 k]; simp
      rw [hu]
      have hcomb : (2 - 2 * s.1) • ek k (g₁ (vr k)) + (2 * s.1 - 1) • ek k (g₁ (vr k)) = ek k (g₁ (vr k)) := by
        rw [← add_smul]; ring_nf; exact one_smul _ _
      rw [hcomb, (ek k).left_inv (hdist_seg k (vr k) (hvr_mem k)).1, hvr_g1 k]
  -- Step 3: Paste `Hk` across the finite closed cover `{univ ×ˢ seg k}` into `Htilde : unitInterval × unitInterval → M`.
  have hcov_I : ∀ t : unitInterval, ∃ k : Fin N, t ∈ seg k := fun t => by
    by_cases h1 : t.1 = 1
    · refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
      · have hcast : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
        rw [h1]; exact (div_le_one hN_pos).mpr hcast
      · have hcast : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
        rw [h1, hcast, div_self hN_pos.ne']
    · have hlt : t.1 < 1 := lt_of_le_of_ne t.2.2 h1
      let m := Nat.floor ((N : ℝ) * t.1)
      have hm_lt : m < N := (Nat.floor_lt (mul_nonneg hN_pos.le t.2.1)).mpr (by nlinarith)
      refine ⟨⟨m, hm_lt⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hN_pos, mul_comm]; exact Nat.floor_le (mul_nonneg hN_pos.le t.2.1)
      · rw [le_div_iff₀ hN_pos, mul_comm]; exact (Nat.lt_floor_add_one _).le
  have hHk_agree : ∀ k₁ k₂ : Fin N, ∀ s t, t ∈ seg k₁ → t ∈ seg k₂ → Hk k₁ (s, t) = Hk k₂ (s, t) := by
    intro k₁ k₂ s t h1 h2
    by_cases heq : k₁ = k₂
    · rw [heq]
    · have hlt_or : k₁.1 < k₂.1 ∨ k₂.1 < k₁.1 := Nat.lt_or_gt_of_ne (fun h => heq (Fin.ext h))
      rcases hlt_or with hlt | hlt
      · have hle_nat : k₁.1 + 1 ≤ k₂.1 := hlt
        have hle_r : ((k₁.1 : ℝ) + 1) / N ≤ (k₂.1 : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) hN_pos.le
        have ht_eq : t.1 = ((k₁.1 : ℝ) + 1) / N := le_antisymm h1.2 (hle_r.trans h2.1)
        have hk2_eq : k₂ = nextIdx k₁ := by
          have hk1_lt : k₁.1 + 1 < N := lt_of_le_of_lt hle_nat k₂.2
          have h12 : ((k₁.1 : ℝ) + 1) / N = (k₂.1 : ℝ) / N := le_antisymm hle_r (ht_eq ▸ h2.1)
          have hnat : k₁.1 + 1 = k₂.1 := by exact_mod_cast (div_left_inj' hN_pos.ne').mp h12
          exact Fin.ext (by simp [nextIdx, hnat])
        have ht_vr : t = vr k₁ := Subtype.ext ht_eq
        have ht_vk : t = vk k₂ := Subtype.ext (by rw [ht_eq, hk2_eq]; simp [vk, nextIdx, lt_of_le_of_lt hle_nat k₂.2])
        have hL : Hk k₁ (s, t) = Hk k₁ (s, vr k₁) := by rw [ht_vr]
        have hR : Hk k₂ (s, t) = Hk k₂ (s, vk k₂) := by rw [ht_vk]
        rw [hL, hR, hHk_right k₁ s, hHk_left k₂ s, hk2_eq]
      · have hle_nat : k₂.1 + 1 ≤ k₁.1 := hlt
        have hle_r : ((k₂.1 : ℝ) + 1) / N ≤ (k₁.1 : ℝ) / N :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle_nat) hN_pos.le
        have ht_eq : t.1 = ((k₂.1 : ℝ) + 1) / N := le_antisymm h2.2 (hle_r.trans h1.1)
        have hk1_eq : k₁ = nextIdx k₂ := by
          have hk2_lt : k₂.1 + 1 < N := lt_of_le_of_lt hle_nat k₁.2
          have h12 : ((k₂.1 : ℝ) + 1) / N = (k₁.1 : ℝ) / N := le_antisymm hle_r (ht_eq ▸ h1.1)
          have hnat : k₂.1 + 1 = k₁.1 := by exact_mod_cast (div_left_inj' hN_pos.ne').mp h12
          exact Fin.ext (by simp [nextIdx, hnat])
        have ht_vr : t = vr k₂ := Subtype.ext ht_eq
        have ht_vk : t = vk k₁ := Subtype.ext (by rw [ht_eq, hk1_eq]; simp [vk, nextIdx, lt_of_le_of_lt hle_nat k₁.2])
        have hL : Hk k₁ (s, t) = Hk k₁ (s, vk k₁) := by rw [ht_vk]
        have hR : Hk k₂ (s, t) = Hk k₂ (s, vr k₂) := by rw [ht_vr]
        rw [hL, hR, hHk_left k₁ s, hHk_right k₂ s, hk1_eq]
  let Htilde : unitInterval × unitInterval → M := fun p => Hk (Classical.choose (hcov_I p.2)) p
  have hHtilde_eq : ∀ k (p : unitInterval × unitInterval), p.2 ∈ seg k → Htilde p = Hk k p := fun k p hp =>
    hHk_agree _ k p.1 p.2 (Classical.choose_spec (hcov_I p.2)) hp
  have hHtilde_cont : Continuous Htilde := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : Htilde ⁻¹' C = ⋃ k : Fin N, ((Set.univ ×ˢ seg k) ∩ (Hk k) ⁻¹' C) := by
      ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_prod, mem_univ, true_and]
      constructor
      · intro hp
        obtain ⟨k, hk⟩ := hcov_I p.2
        exact ⟨k, hk, by rwa [← hHtilde_eq k p hk]⟩
      · rintro ⟨k, hk, hp⟩
        rwa [hHtilde_eq k p hk]
    rw [hpre]
    exact isClosed_iUnion_of_finite fun k =>
      (hHk_cont k).preimage_isClosed_of_isClosed (isClosed_univ.prod (hseg_cpt k).isClosed) hC
  have hHtilde_per : ∀ s : unitInterval, Htilde (s, 0) = Htilde (s, 1) := fun s => by
    let k0 : Fin N := ⟨0, by omega⟩
    let kL : Fin N := ⟨N - 1, by omega⟩
    have h0_vk : (0 : unitInterval) = vk k0 := Subtype.ext (by simp [vk, k0])
    have h1_vr : (1 : unitInterval) = vr kL := Subtype.ext (by
      change (1 : ℝ) = (((N - 1 : ℕ) : ℝ) + 1) / N
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ N)
      rw [hcast, div_self hN_pos.ne'])
    have hnext_kL : nextIdx kL = k0 := by
      ext; simp [nextIdx, kL, k0, show ¬ (N - 1 + 1 < N) by omega]
    rw [hHtilde_eq k0 (s, 0) (h0_vk ▸ hvk_in_k k0), hHtilde_eq kL (s, 1) (h1_vr ▸ hvr_mem kL),
      h0_vk, h1_vr, hHk_left k0 s, hHk_right kL s, hnext_kL]
  -- Step 4: Descend `Htilde` across compact-to-T2 quotient map `(s, t) ↦ (s, angleToS1 t)`.
  let qMap : unitInterval × unitInterval → unitInterval × BoundaryS1 := fun p => (p.1, angleToS1 p.2)
  have hq_cont : Continuous qMap := continuous_fst.prodMk (continuous_angleToS1.comp continuous_snd)
  have hq_surj : Function.Surjective qMap := fun ⟨s, z⟩ => by
    obtain ⟨t, ht⟩ := angleToS1_surj z; exact ⟨(s, t), Prod.ext rfl ht⟩
  let Hfun : unitInterval × BoundaryS1 → M := fun q => Htilde (q.1, Classical.choose (angleToS1_surj q.2))
  have hHfun_comp : ∀ s t, Hfun (s, angleToS1 t) = Htilde (s, t) := fun s t => by
    let t' := Classical.choose (angleToS1_surj (angleToS1 t))
    have ht' : angleToS1 t' = angleToS1 t := Classical.choose_spec (angleToS1_surj (angleToS1 t))
    change Htilde (s, t') = Htilde (s, t)
    rcases angleToS1_eq_iff t' t ht' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h]
    · rw [h1, h2]; exact hHtilde_per s
    · rw [h1, h2]; exact (hHtilde_per s).symm
  have hHfun_cont : Continuous Hfun := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre_eq : Hfun ⁻¹' C = qMap '' (Htilde ⁻¹' C) := by
      ext ⟨s, z⟩
      constructor
      · intro hmem
        obtain ⟨t, rfl⟩ := angleToS1_surj z
        exact ⟨(s, t), by simpa [hHfun_comp s t] using hmem, rfl⟩
      · rintro ⟨⟨s', t'⟩, ht', hq⟩
        rcases Prod.mk.inj hq with ⟨rfl, rfl⟩
        simpa [hHfun_comp s' t'] using ht'
    rw [hpre_eq]
    exact ((isCompact_univ.of_isClosed_subset (hC.preimage hHtilde_cont) (fun _ _ => mem_univ _)).image
      hq_cont).isClosed
  refine ⟨⟨Hfun, hHfun_cont⟩, ?_, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨t, rfl⟩ := angleToS1_surj z
    change Hfun (0, angleToS1 t) = γ₀ (angleToS1 t)
    rw [hHfun_comp 0 t]
    obtain ⟨k, hk⟩ := hcov_I t
    rw [hHtilde_eq k (0, t) hk]
    change (ek k).symm (uSeg k (0, t)) = g₀ t
    have hhc : halfClamp 0 = 0 := Subtype.ext (by simp [halfClamp])
    have hu : uSeg k (0, t) = ek k (g₀ t) := by
      have h0le : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      dsimp only [uSeg]; rw [ite_eq_left h0le, hhc]
      dsimp only [uMid]; rw [hα_zero k, hα_zero (nextIdx k), hvr_g0 k]; simp
    rw [hu, (ek k).left_inv (hseg_sub k hk).1]
  · intro z
    obtain ⟨t, rfl⟩ := angleToS1_surj z
    change Hfun (1, angleToS1 t) = γ₁ (angleToS1 t)
    rw [hHfun_comp 1 t]
    obtain ⟨k, hk⟩ := hcov_I t
    rw [hHtilde_eq k (1, t) hk]
    change (ek k).symm (uSeg k (1, t)) = g₁ t
    have hu : uSeg k (1, t) = ek k (g₁ t) := by
      have h1not : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      dsimp only [uSeg]; rw [ite_eq_right h1not]
      change (2 - 2 * (1 : ℝ)) • uMid k 1 t + (2 * (1 : ℝ) - 1) • ek k (g₁ t) = ek k (g₁ t)
      norm_num
    rw [hu, (ek k).left_inv (hdist_seg k t hk).1]
  · intro s z
    obtain ⟨t, rfl⟩ := angleToS1_surj z
    change Hfun (s, angleToS1 t) ∈ W
    rw [hHfun_comp s t]
    obtain ⟨k, hk⟩ := hcov_I t
    rw [hHtilde_eq k (s, t) hk]
    exact (hRpt_spec (t_k k) _ (huSeg_ball k (s, t) hk)).1.2
  · intro s z
    obtain ⟨t, rfl⟩ := angleToS1_surj z
    obtain ⟨k, hk⟩ := hcov_I t
    refine ⟨angleToS1 (t_k k), ?_⟩
    change dist (r (Hfun (s, angleToS1 t))) (r (g₀ (t_k k))) < δ (r (Hfun (s, angleToS1 t)))
    rw [hHfun_comp s t, hHtilde_eq k (s, t) hk]
    exact (hRpt_spec (t_k k) _ (huSeg_ball k (s, t) hk)).2

/-- Every point `y ∈ SphereS2` lies in the image of `Metric.closedBall (0 : Euc 2) 1` under either
`sphereS2HemispherePlus` (when `0 ≤ y.1 2`) or `sphereS2HemisphereMinus` (when `y.1 2 < 0`). -/
private lemma sphereS2_mem_hemisphere_closedBall (y : SphereS2) :
    ∃ u ∈ Metric.closedBall (0 : Euc 2) 1,
      sphereS2HemispherePlus u = y.1 ∨ sphereS2HemisphereMinus u = y.1 := by
  have hynorm : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hysq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hynorm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  refine ⟨sphereLocalCoord y, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hsq_le : ‖sphereLocalCoord y‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      unfold sphereLocalCoord
      split_ifs with h2
      · have hden : 0 < 1 + y.1 2 := by linarith
        change (y.1 0 / (1 + y.1 2)) ^ 2 + (y.1 1 / (1 + y.1 2)) ^ 2 ≤ 1
        rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hden)]
        nlinarith [hysq]
      · push Not at h2
        have hden : 0 < 1 - y.1 2 := by linarith
        change (y.1 0 / (1 - y.1 2)) ^ 2 + (y.1 1 / (1 - y.1 2)) ^ 2 ≤ 1
        rw [div_pow, div_pow, ← add_div, div_le_one (sq_pos_of_pos hden)]
        nlinarith [hysq]
    nlinarith [norm_nonneg (sphereLocalCoord y)]
  · have heq := sphereLocalHemisphere_apply_coord y
    unfold sphereLocalHemisphere at heq
    split_ifs at heq
    · exact Or.inl heq
    · exact Or.inr heq

/-- Closed-ball disc surgical replacement: given a continuous disc `D : C(ClosedD2, M)`, pairwise
disjoint closed balls `closedBall (u k) (ρ k) ⊆ OpenD2` (`k : Fin m`), and cap discs `H k` matching
`D` on `∂B(u k, ρ k)`, pastes them into a single continuous disc `D' : C(ClosedD2, M)`. -/
private theorem paste_disc_meridional_caps
    {M : Type*} [TopologicalSpace M]
    (D : C(ClosedD2, M))
    {m : ℕ} (u : Fin m → Euc 2) (ρ : Fin m → ℝ) (hρ : ∀ k, 0 < ρ k)
    (hB_in_open : ∀ k, Metric.closedBall (u k) (ρ k) ⊆ OpenD2)
    (hB_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (Metric.closedBall (u k₁) (ρ k₁)) (Metric.closedBall (u k₂) (ρ k₂))))
    (H : Fin m → C(ClosedD2, M))
    (hH_bdy : ∀ (k : Fin m) (z : BoundaryS1),
      H k (boundaryS1ToD2 z) =
        D ⟨u k + ρ k • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩) :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ x : ClosedD2, (∀ k : Fin m, (x : Euc 2) ∉ Metric.ball (u k) (ρ k)) → D' x = D x) ∧
      (∀ (k : Fin m) (x : ClosedD2), (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k) →
        D' x ∈ Set.range (H k)) := by
  classical
  let A_k : Fin m → Set ClosedD2 := fun k => {x : ClosedD2 | (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k)}
  let A_out : Set ClosedD2 := {x : ClosedD2 | (x : Euc 2) ∉ ⋃ k : Fin m, Metric.ball (u k) (ρ k)}
  have hA_k_cl : ∀ k : Fin m, IsClosed (A_k k) := fun k =>
    Metric.isClosed_closedBall.preimage continuous_subtype_val
  have hA_out_cl : IsClosed A_out :=
    (isOpen_iUnion fun k => Metric.isOpen_ball).isClosed_compl.preimage continuous_subtype_val
  let rescalePt (k : Fin m) (x : ClosedD2) : ClosedD2 :=
    ⟨if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0, by
      by_cases h : x ∈ A_k k
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hρ k), inv_mul_le_iff₀ (hρ k), mul_one]
        simpa [A_k, Metric.mem_closedBall, dist_eq_norm] using h
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  have hrescale_cont : ∀ k : Fin m, ContinuousOn (rescalePt k) (A_k k) := fun k => by
    rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
    refine ((continuous_subtype_val.sub (continuous_const (y := u k))).const_smul (ρ k)⁻¹).continuousOn.congr fun x hx => ?_
    change (if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0) = (ρ k)⁻¹ • ((x : Euc 2) - u k)
    rw [dite_eq_left hx]
  let g_k (k : Fin m) (x : ClosedD2) : M := H k (rescalePt k x)
  have hg_k_cont : ∀ k : Fin m, ContinuousOn (g_k k) (A_k k) := fun k =>
    (H k).continuous.comp_continuousOn (hrescale_cont k)
  let D'fun : ClosedD2 → M := fun x =>
    if h : ∃ k : Fin m, x ∈ A_k k then g_k (Classical.choose h) x else D x
  have hD'_on_Ak : ∀ (k : Fin m) (x : ClosedD2), x ∈ A_k k → D'fun x = g_k k x := fun k x hxk => by
    have hex : ∃ j : Fin m, x ∈ A_k j := ⟨k, hxk⟩
    dsimp only [D'fun]; rw [dite_eq_left hex]
    have hch_eq : Classical.choose hex = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hB_pw hne) (Classical.choose_spec hex) hxk
    rw [hch_eq]
  have hD'_on_out : ∀ x ∈ A_out, D'fun x = D x := fun x hx => by
    by_cases hex : ∃ k : Fin m, x ∈ A_k k
    · rcases hex with ⟨k, hxk⟩
      rw [hD'_on_Ak k x hxk]
      have hnot_ball : (x : Euc 2) ∉ Metric.ball (u k) (ρ k) := fun hb => hx (mem_iUnion.mpr ⟨k, hb⟩)
      have hdist_eq : ‖(x : Euc 2) - u k‖ = ρ k := by
        have hle : ‖(x : Euc 2) - u k‖ ≤ ρ k := by simpa [A_k, Metric.mem_closedBall, dist_eq_norm] using hxk
        have hge : ρ k ≤ ‖(x : Euc 2) - u k‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hnot_ball
        exact le_antisymm hle hge
      let z : BoundaryS1 := ⟨(ρ k)⁻¹ • ((x : Euc 2) - u k), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (hρ k), hdist_eq, inv_mul_cancel₀ (hρ k).ne']⟩
      have hres : rescalePt k x = boundaryS1ToD2 z := by
        ext1
        change (if h : x ∈ A_k k then (ρ k)⁻¹ • ((x : Euc 2) - u k) else 0) = (ρ k)⁻¹ • ((x : Euc 2) - u k)
        rw [dite_eq_left hxk]
      have hpt : (⟨u k + ρ k • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρ k), norm_eq_one_of_boundaryS1, mul_one]))⟩ : ClosedD2) = x := by
        ext1
        change u k + ρ k • ((ρ k)⁻¹ • ((x : Euc 2) - u k)) = (x : Euc 2)
        rw [smul_smul, mul_inv_cancel₀ (hρ k).ne', one_smul, add_sub_cancel]
      change H k (rescalePt k x) = D x
      rw [hres, hH_bdy k z, hpt]
    · dsimp only [D'fun]; rw [dite_eq_right hex]
  have hD'_cont : Continuous D'fun := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre : D'fun ⁻¹' C = (A_out ∩ D ⁻¹' C) ∪ ⋃ k : Fin m, (A_k k ∩ g_k k ⁻¹' C) := by
      ext x
      constructor
      · intro hxC
        by_cases hex : ∃ k : Fin m, x ∈ A_k k
        · rcases hex with ⟨k, hxk⟩
          right; refine mem_iUnion.mpr ⟨k, hxk, ?_⟩
          change g_k k x ∈ C; rw [← hD'_on_Ak k x hxk]; exact hxC
        · left
          have hxout : x ∈ A_out := by
            change (x : Euc 2) ∉ ⋃ k : Fin m, Metric.ball (u k) (ρ k)
            intro hmem
            rcases mem_iUnion.mp hmem with ⟨k, hbk⟩
            have hbk' : (x : Euc 2) ∈ Metric.ball (u k) (ρ k) := hbk
            have hcl : (x : Euc 2) ∈ Metric.closedBall (u k) (ρ k) := Metric.ball_subset_closedBall hbk'
            exact hex ⟨k, hcl⟩
          exact ⟨hxout, by change D x ∈ C; rw [← hD'_on_out x hxout]; exact hxC⟩
      · rintro (⟨hxout, hxC⟩ | hxU)
        · change D'fun x ∈ C; rw [hD'_on_out x hxout]; exact hxC
        · rcases mem_iUnion.mp hxU with ⟨k, hxk, hxC⟩
          change D'fun x ∈ C; rw [hD'_on_Ak k x hxk]; exact hxC
    rw [hpre]
    refine (hA_out_cl.inter (hC.preimage D.continuous)).union (isClosed_iUnion_of_finite fun k => ?_)
    exact (hg_k_cont k).preimage_isClosed_of_isClosed (hA_k_cl k) hC
  refine ⟨⟨D'fun, hD'_cont⟩, ?_, ?_, ?_⟩
  · intro z
    have hz_out : boundaryS1ToD2 z ∈ A_out := fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨k, hbk⟩
      have hbk' : (z : Euc 2) ∈ Metric.ball (u k) (ρ k) := hbk
      have hin : (z : Euc 2) ∈ OpenD2 := hB_in_open k (Metric.ball_subset_closedBall hbk')
      have hlt : ‖(z : Euc 2)‖ < 1 := mem_ball_zero_iff.mp hin
      linarith [norm_eq_one_of_boundaryS1 z]
    exact hD'_on_out (boundaryS1ToD2 z) hz_out
  · intro x hx
    exact hD'_on_out x (fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨k, hbk⟩
      have hbk' : (x : Euc 2) ∈ Metric.ball (u k) (ρ k) := hbk
      exact hx k hbk')
  · intro k x hxk
    change D'fun x ∈ Set.range (H k)
    rw [hD'_on_Ak k x hxk]
    exact ⟨rescalePt k x, rfl⟩

/-- Glue an interior disc `D_in : C(ClosedD2, M)` (on `‖w‖ ≤ 1/2`) with a boundary homotopy
`H_hom : C(unitInterval × BoundaryS1, M)` (on `1/2 ≤ ‖w‖ ≤ 1`, from `H_hom (0, z) = γ z` on `‖w‖ = 1`
to `H_hom (1, z) = D_in (boundaryS1ToD2 z)` on `‖w‖ = 1/2`) into a single continuous disc! -/
private theorem glue_disc_and_boundary_homotopy
    {M : Type*} [TopologicalSpace M]
    (D_in : C(ClosedD2, M)) (γ : C(BoundaryS1, M))
    (H_hom : C(unitInterval × BoundaryS1, M))
    (hH0 : ∀ z : BoundaryS1, H_hom (0, z) = γ z)
    (hH1 : ∀ z : BoundaryS1, H_hom (1, z) = D_in (boundaryS1ToD2 z)) :
    ∃ D_out : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_out (boundaryS1ToD2 z) = γ z) ∧
      (∀ w : ClosedD2, D_out w ∈ Set.range D_in ∨ D_out w ∈ Set.range H_hom) := by
  let z_ref : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  let A_in : Set ClosedD2 := {w : ClosedD2 | ‖(w : Euc 2)‖ ≤ 1 / 2}
  let A_out : Set ClosedD2 := {w : ClosedD2 | 1 / 2 ≤ ‖(w : Euc 2)‖}
  have hAin_cl : IsClosed A_in := isClosed_le continuous_subtype_val.norm continuous_const
  have hAout_cl : IsClosed A_out := isClosed_le continuous_const continuous_subtype_val.norm
  let doubleIn : ClosedD2 → ClosedD2 := fun w =>
    ⟨if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0, by
      by_cases h : ‖(w : Euc 2)‖ ≤ 1 / 2
      · rw [dite_eq_left h, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith
      · rw [dite_eq_right h]; exact mem_closedBall_self zero_le_one⟩
  let uDir : ClosedD2 → BoundaryS1 := fun w =>
    ⟨if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2), by
      by_cases h : (w : Euc 2) = 0
      · rw [dite_eq_left h]; exact z_ref.2
      · rw [dite_eq_right h, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  let sRad : ClosedD2 → unitInterval := fun w =>
    ⟨max 0 (min 1 (2 - 2 * ‖(w : Euc 2)‖)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let Dfun : ClosedD2 → M := fun w =>
    if ‖(w : Euc 2)‖ ≤ 1 / 2 then D_in (doubleIn w) else H_hom (sRad w, uDir w)
  have h1_cont : ContinuousOn (fun w : ClosedD2 => D_in (doubleIn w)) A_in := by
    refine D_in.continuous.comp_continuousOn ?_
    rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
    exact (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr fun w hw => by
      have h1 : ‖(w : Euc 2)‖ ≤ 1 / 2 := hw
      change (if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0) = (2 : ℝ) • (w : Euc 2)
      rw [dite_eq_left h1]
  have h2_cont : ContinuousOn (fun w : ClosedD2 => H_hom (sRad w, uDir w)) A_out := by
    have hu_cont : ContinuousOn uDir A_out := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      have hne : ∀ w ∈ A_out, (w : Euc 2) ≠ 0 := fun w hw h0 => by
        have h1 : (1 / 2 : ℝ) ≤ ‖(w : Euc 2)‖ := hw; rw [h0, norm_zero] at h1; linarith
      exact ((continuous_subtype_val.norm.continuousOn.inv₀
        fun w hw => norm_ne_zero_iff.mpr (hne w hw)).smul continuous_subtype_val.continuousOn).congr
        fun w hw => by
          change (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)) =
            ‖(w : Euc 2)‖⁻¹ • (w : Euc 2)
          rw [dite_eq_right (hne w hw)]
    have hs_cont : Continuous sRad :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)))) _
    exact H_hom.continuous.comp_continuousOn (hs_cont.continuousOn.prodMk hu_cont)
  have hseam : ∀ w : ClosedD2, ‖(w : Euc 2)‖ = 1 / 2 → D_in (doubleIn w) = H_hom (sRad w, uDir w) := by
    intro w hw
    have hw_ne : (w : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw; norm_num at hw
    have hd_eq : doubleIn w = boundaryS1ToD2 (uDir w) := by
      ext1
      change (if h : ‖(w : Euc 2)‖ ≤ 1 / 2 then (2 : ℝ) • (w : Euc 2) else 0) =
        (if h : (w : Euc 2) = 0 then z_ref.1 else ‖(w : Euc 2)‖⁻¹ • (w : Euc 2))
      rw [dite_eq_left hw.le, dite_eq_right hw_ne, hw]; norm_num
    have hs1 : sRad w = 1 := Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖(w : Euc 2)‖)) = 1; rw [hw]; norm_num)
    rw [hd_eq, hs1, hH1 (uDir w)]
  have hDfun_cont : Continuous Dfun := by
    have hcov : A_in ∪ A_out = Set.univ := by
      ext w; simp only [A_in, A_out, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hAin_cl hAout_cl
    · exact h1_cont.congr fun w hw => by
        have h1 : ‖(w : Euc 2)‖ ≤ 1 / 2 := hw; dsimp only [Dfun]; rw [ite_eq_left h1]
    · exact h2_cont.congr fun w hw => by
        by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 2
        · dsimp only [Dfun]; rw [ite_eq_left h1]; exact hseam w (le_antisymm h1 hw)
        · dsimp only [Dfun]; rw [ite_eq_right h1]
  refine ⟨⟨Dfun, hDfun_cont⟩, ?_, ?_⟩
  · intro z
    have hz1 : ‖(z : Euc 2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hz_ne : (z : Euc 2) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
    have hnot : ¬ ‖(boundaryS1ToD2 z : Euc 2)‖ ≤ 1 / 2 := by change ¬ ‖(z : Euc 2)‖ ≤ 1 / 2; linarith
    change Dfun (boundaryS1ToD2 z) = γ z
    dsimp only [Dfun]; rw [ite_eq_right hnot]
    have hs0 : sRad (boundaryS1ToD2 z) = 0 :=
      Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖(z : Euc 2)‖)) = 0; rw [hz1]; norm_num)
    have hu : uDir (boundaryS1ToD2 z) = z := by
      ext1
      change (if h : (z : Euc 2) = 0 then z_ref.1 else ‖(z : Euc 2)‖⁻¹ • (z : Euc 2)) = (z : Euc 2)
      rw [dite_eq_right hz_ne, hz1, inv_one, one_smul]
    rw [hs0, hu, hH0 z]
  · intro w
    change Dfun w ∈ Set.range D_in ∨ Dfun w ∈ Set.range H_hom
    dsimp only [Dfun]
    by_cases h1 : ‖(w : Euc 2)‖ ≤ 1 / 2
    · rw [ite_eq_left h1]; exact Or.inl ⟨doubleIn w, rfl⟩
    · rw [ite_eq_right h1]; exact Or.inr ⟨(sRad w, uDir w), rfl⟩

/-- **Geometric Input Package for Universal Two-Scale `1`-Connectedness on
`M \ (⋃ i, (sph i).core ∪ ⋃ k, colCore k)`** (BKKPR Theorem 20.1 Steps 3–4). -/
structure SphereCollarDualSystem
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ_det : ControlRadius) (ιs κ : Type) where
  sph : ιs → CInfFramedSphere M ∅
  sph_inj : ∀ i, Function.Injective (sph i).core
  sph_bij : ∀ (i : ιs) (s : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((sph i).framing (s, v)) ∘ sphereLocalFramedMap4D (sph i) s)
        (euc2ProdToEuc4 (sphereLocalCoord4D s, v.1)))
  sph_small : ∀ i, HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (sph i).framing)
  sph_lf : LocallyFinite (fun i => Set.range (sph i).core)
  sph_inter_finite : ∀ i j, i ≠ j → (Set.range (sph i).core ∩ Set.range (sph j).core).Finite
  colTube : κ → BoundaryS1 × Q3Open (1 + 1 / 64) → M
  colTube_open : ∀ k, Topology.IsOpenEmbedding (colTube k)
  colTube_pw : Pairwise (Disjoint on fun k => Set.range (colTube k))
  colTube_lf : LocallyFinite (fun k => Set.range (colTube k))
  colTube_small : ∀ k, HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (colTube k))
  dual : ιs → CInfFramedSphere M ∅
  dual_small : ∀ i, HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (dual i).framing)
  s_dual : ιs → SphereS2
  pole : ιs → SphereS2
  dual_hit : ∀ i, (sph i).core (s_dual i) = (dual i).core (pole i)
  chart : ∀ i, SmoothTransverseChart r (chainControlRadius δ_det 4 (by omega)) ∅
    (Set.range (sph i).core) (Set.range (dual i).core) ((sph i).core (s_dual i))
  chart_excl : ∀ i,
    ((⋃ j, Set.range (sph j).core) ∪
      (⋃ k, colTube k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1})) ∩
      (chart i).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 ⊆
      (chart i).chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1)
  dual_unique : ∀ (i : ιs) (x : SphereS2),
    (dual i).core x ∈
      ((⋃ j, Set.range (sph j).core) ∪
        (⋃ k, colTube k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1})) →
    x = pole i
  latR : ιs → ℝ
  latR_pos : ∀ i, 0 < latR i
  merCenter : ιs → Euc 2
  merRad : ιs → ℝ
  merRad_pos : ∀ i, 0 < merRad i
  mer_in : ∀ i, ‖merCenter i‖ ^ 2 + (merRad i) ^ 2 ≤ 1
  meridian : ∀ (i : ιs) (z : BoundaryS1),
    (dual i).core (puncturedSphereCap (pole i) (latR_pos i) (boundaryS1ToD2 z)) =
      (chart i).chart.scaledEmbed (euc2ProdToEuc4 (merCenter i, merRad i • (z : Euc 2)))
  path_to_dual : ∀ (i : ιs) (s₀ : SphereS2),
    (sph i).core s₀ ∉
      ((⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (sph j).core) ∪
        (⋃ k, colTube k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1})) →
    ∃ α : C(unitInterval, SphereS2),
      α 0 = s₀ ∧ α 1 = s_dual i ∧
      ∀ t : unitInterval, (sph i).core (α t) ∉
        ((⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (sph j).core) ∪
          (⋃ k, colTube k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1}))

namespace SphereCollarDualSystem

def colCore
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ιs κ : Type}
    (S : SphereCollarDualSystem r δ_det ιs κ) (k : κ) : Set M :=
  S.colTube k '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1}

def ObsCol
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ιs κ : Type}
    (S : SphereCollarDualSystem r δ_det ιs κ) : Set M :=
  ⋃ k : κ, S.colCore k

def ObsSph
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ιs κ : Type}
    (S : SphereCollarDualSystem r δ_det ιs κ) : Set M :=
  ⋃ i : ιs, Set.range (S.sph i).core

def ObsAll
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ιs κ : Type}
    (S : SphereCollarDualSystem r δ_det ιs κ) : Set M :=
  S.ObsSph ∪ S.ObsCol

lemma isCompact_colCore
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ιs κ : Type}
    (S : SphereCollarDualSystem r δ_det ιs κ) (k : κ) :
    IsCompact (S.colCore k) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace (Q3Closed 1) := isCompact_iff_compactSpace.mp (isCompact_Q3Closed 1)
  let inc : BoundaryS1 × Q3Closed 1 → BoundaryS1 × Q3Open (1 + 1 / 64) :=
    fun p => (p.1, ⟨p.2.1, lt_of_le_of_lt (show q3Gauge p.2.1 ≤ 1 from p.2.2) (by norm_num)⟩)
  have hinc_cont : Continuous inc :=
    continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) _)
  have hEq : S.colCore k = Set.range (S.colTube k ∘ inc) := by
    ext m; constructor
    · rintro ⟨⟨θ, y⟩, hy, rfl⟩; exact ⟨(θ, ⟨y.1, hy⟩), rfl⟩
    · rintro ⟨⟨θ, y⟩, rfl⟩; exact ⟨inc (θ, y), y.2, rfl⟩
  rw [hEq]
  exact isCompact_range ((S.colTube_open k).continuous.comp hinc_cont)

lemma isClosed_ObsCol
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ιs κ : Type}
    (S : SphereCollarDualSystem r δ_det ιs κ) :
    IsClosed S.ObsCol := by
  have hlf : LocallyFinite S.colCore := S.colTube_lf.subset fun k _ ⟨p, _, hp⟩ => hp ▸ ⟨p, rfl⟩
  exact hlf.isClosed_iUnion fun k => (S.isCompact_colCore k).isClosed

lemma isClosed_ObsSph
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ιs κ : Type}
    (S : SphereCollarDualSystem r δ_det ιs κ) :
    IsClosed S.ObsSph := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  exact S.sph_lf.isClosed_iUnion fun i => (isCompact_range (S.sph i).core.continuous).isClosed

lemma isClosed_ObsAll
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ιs κ : Type}
    (S : SphereCollarDualSystem r δ_det ιs κ) :
    IsClosed S.ObsAll := S.isClosed_ObsSph.union S.isClosed_ObsCol

end SphereCollarDualSystem

/-- **UNIVERSAL TWO-SCALE `1`-CONNECTEDNESS ON `M \ (S ∪ T ∪ ⋃_k col_k)`
(`isDeltaEtaOneConnected_compl_spheres_and_collars_4d`)**:
Given a tight loop-filling ambient 4-manifold `(M, r)` at `δ_tiny := chainControlRadius δ_det 4 _`
and ANY `S : SphereCollarDualSystem r δ_det ιs κ`, unconditionally proves **`one_connected_compl_all`**
on `M \ (⋃ i, (sph i).core ∪ ⋃ k, colCore k)` for **EVERY** target control radius `ρ` satisfying
`∀ t, δ_det t ≤ chainControlRadius ρ 2 _ t` — with **ZERO scale loss**! -/
theorem isDeltaEtaOneConnected_compl_spheres_and_collars_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_det : ControlRadius} {ιs κ : Type}
    (S : SphereCollarDualSystem r δ_det ιs κ)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) < chainControlRadius δ_det 4 (by omega) (r (G u))) :
    ∀ ρ : ControlRadius,
      (∀ t : HalfLine, δ_det t ≤ chainControlRadius ρ 2 (by omega) t) →
      IsDeltaEtaOneConnected
        (fun x : {y : M // y ∉ S.ObsAll} => r x.1)
        (chainControlRadius ρ 2 (by omega)) ρ := by
  classical
  let δ_tiny : ControlRadius := chainControlRadius δ_det 4 (by omega)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  intro ρ hδρ γ_sub hγ_small
  let γ : C(BoundaryS1, M) := ⟨fun z => (γ_sub z).1, continuous_subtype_val.comp γ_sub.continuous⟩
  have hγ_avoid : ∀ z : BoundaryS1, γ z ∉ S.ObsAll := fun z => (γ_sub z).2
  -- Step 1: Fill `γ` in `M` with `< δ_tiny` proximity (`hfill_M`), then avoid ALL codim-3 collars!
  obtain ⟨D₀, hD₀_bdy, hD₀_near⟩ := hfill_M γ
  have hD₀_bdy_col : Disjoint (Set.range (fun z : BoundaryS1 => D₀ (boundaryS1ToD2 z))) S.ObsCol := by
    rw [Set.disjoint_left]; rintro _ ⟨z, rfl⟩ hmem
    change D₀ (boundaryS1ToD2 z) ∈ S.ObsCol at hmem
    rw [hD₀_bdy z] at hmem; exact hγ_avoid z (Or.inr hmem)
  obtain ⟨D₁, hD₁_noCol, hD₁_bdy_0, hD₁_move⟩ :=
    exists_disc_avoid_codim3_circleTubes_4d S.colTube S.colTube_open S.colTube_pw S.colTube_lf D₀ hD₀_bdy_col
  have hD₁_bdy : ∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = γ z := fun z => (hD₁_bdy_0 z).trans (hD₀_bdy z)
  -- Define the OPEN 2-hop proximity neighborhood `W_2hop` around `γ`!
  let W_2hop : Set M := {x : M | ∃ (y₀ : M) (z : BoundaryS1),
    dist (r x) (r y₀) < δ_tiny (r x) ∧ dist (r y₀) (r (γ z)) < δ_tiny (r y₀)}
  have hW2hop_open : IsOpen W_2hop := by
    have hEq : W_2hop = ⋃ (y₀ : M), ⋃ (z : BoundaryS1),
        if dist (r y₀) (r (γ z)) < δ_tiny (r y₀) then {x : M | dist (r x) (r y₀) < δ_tiny (r x)} else ∅ := by
      ext x; simp only [W_2hop, mem_ofPred_eq, mem_iUnion]
      constructor
      · rintro ⟨y₀, z, h1, h2⟩; exact ⟨y₀, z, by rw [ite_eq_left h2]; exact h1⟩
      · rintro ⟨y₀, z, hx⟩; by_cases h2 : dist (r y₀) (r (γ z)) < δ_tiny (r y₀)
        · rw [ite_eq_left h2] at hx; exact ⟨y₀, z, hx, h2⟩
        · rw [ite_eq_right h2] at hx; exact False.elim hx
    rw [hEq]
    refine isOpen_iUnion fun y₀ => isOpen_iUnion fun z => ?_
    split_ifs
    · exact isOpen_lt (hr.dist continuous_const) (δ_tiny.continuous_toFun.comp hr)
    · exact isOpen_empty
  have hD₁_W2 : ∀ u : ClosedD2, D₁ u ∈ W_2hop := fun u => by
    obtain ⟨z, hz⟩ := hD₀_near u
    rcases hD₁_move u with hEq | ⟨k, h0k, h1k⟩
    · refine ⟨D₀ u, z, ?_, hz⟩
      rw [hEq, dist_self]; exact δ_tiny.pos _
    · exact ⟨D₀ u, z, S.colTube_small k (D₁ u) h1k (D₀ u) h0k, hz⟩
  -- Step 2: Obtain the close-loop homotopy margin `ε_hom > 0` for `γ` in `(S.ObsAll)ᶜ`!
  obtain ⟨ε_hom, hεhom_pos, hHom_of_close⟩ :=
    exists_close_loop_homotopy_manifold hr (δ := δ_tiny) S.isClosed_ObsAll.isOpen_compl γ hγ_avoid
  -- Step 3: Smooth `D₁` (radially extended to `Euc 2`) inside open `W_2hop ∩ S.ObsColᶜ` within `< ε_hom / 2`!
  let retr : Euc 2 → ClosedD2 := fun x =>
    ⟨(1 / max 1 ‖x‖) • x, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
      have hd : 0 < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [abs_of_pos (div_pos zero_lt_one hd), one_div, inv_mul_le_iff₀ hd, mul_one]
      exact le_max_right _ _⟩
  have hretr_cont : Continuous retr := by
    refine Continuous.subtype_mk ?_ _
    have hne : ∀ x : Euc 2, max (1 : ℝ) ‖x‖ ≠ 0 := fun x =>
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    exact (continuous_const.div (continuous_const.max continuous_norm) hne).smul continuous_id
  have hretr_id : ∀ x (hx : x ∈ Metric.closedBall (0 : Euc 2) 1), retr x = ⟨x, hx⟩ := fun x hx => by
    ext1; change (1 / max (1 : ℝ) ‖x‖) • x = x
    rw [max_eq_left (mem_closedBall_zero_iff.mp hx), div_one, one_smul]
  let D₁_ext : Euc 2 → M := fun x => D₁ (retr x)
  have hD₁ext_cont : Continuous D₁_ext := D₁.continuous.comp hretr_cont
  have hD₁ext_W : D₁_ext '' Metric.closedBall (0 : Euc 2) 1 ⊆ W_2hop ∩ S.ObsColᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · change D₁ (retr x) ∈ W_2hop; exact hD₁_W2 (retr x)
    · exact Set.disjoint_left.mp hD₁_noCol ⟨retr x, rfl⟩
  -- Also find an open neighborhood `V_bdy ⊆ S.ObsAllᶜ` around `γ '' BoundaryS1` with margin `ε_bdy > 0`.
  obtain ⟨ε_bdy, hεbdy_pos, hεbdy⟩ := lebesgue_number_lemma_of_metric (isCompact_range γ.continuous)
    (fun _ : Unit => S.isClosed_ObsAll.isOpen_compl)
    (fun _ ⟨z, hz⟩ => mem_iUnion.mpr ⟨(), hz ▸ hγ_avoid z⟩)
  let ε_sm : ℝ := min (ε_hom / 2) (ε_bdy / 2)
  have hεsm_pos : 0 < ε_sm := lt_min (half_pos hεhom_pos) (half_pos hεbdy_pos)
  obtain ⟨D_sm, V, hV_open, hCB_V, _, hDsm_cont, hDsm_sm, _, hDsm_W, hDsm_close⟩ :=
    exists_rel_smooth_approx_manifold (k := 2) (n := 4) hD₁ext_cont (isCompact_closedBall (0 : Euc 2) 1)
      (hW2hop_open.inter S.isClosed_ObsCol.isOpen_compl) hD₁ext_W
      isClosed_empty isOpen_empty Subset.rfl (fun _ h => False.elim h) hεsm_pos
  have hDsm_bdy_dist : ∀ z : BoundaryS1, dist (D_sm z.1) (γ z) < ε_sm := fun z => by
    have hz1 : (z : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1 :=
      mem_closedBall_zero_iff.mpr (le_of_eq (norm_eq_one_of_boundaryS1 z))
    have heq : D₁_ext z.1 = γ z := by
      change D₁ (retr z.1) = γ z; rw [hretr_id z.1 hz1]; exact hD₁_bdy z
    rw [← heq]; exact hDsm_close z.1 hz1
  have hDsm_bdy_avoid : ∀ z : BoundaryS1, D_sm z.1 ∈ S.ObsAllᶜ := fun z => by
    obtain ⟨_, hball⟩ := hεbdy (γ z) ⟨z, rfl⟩
    exact hball (lt_of_lt_of_le (hDsm_bdy_dist z) ((min_le_right _ _).trans (by linarith)))
  -- Step 4: Choose `r_in ∈ (1/2, 1)` where `D_sm` avoids `S.ObsAll` on `{r_in ≤ ‖x‖ ≤ 1}` AND cover `D_sm '' D²`
  -- by an open set `V_cov` meeting only finitely many spheres `S_hit : Finset σ`!
  obtain ⟨δ_an, hδan_pos, hδan⟩ := lebesgue_number_lemma_of_metric (isCompact_sphere (0 : Euc 2) 1)
    (fun _ : Unit => S.isClosed_ObsAll.isOpen_compl.preimage hDsm_cont)
    (fun x hx => mem_iUnion.mpr ⟨(), hDsm_bdy_avoid ⟨x, hx⟩⟩)
  let r_in : ℝ := max (3 / 4) (1 - δ_an / 2)
  have hrin_gt : 1 / 2 < r_in := lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 3 / 4) (le_max_left _ _)
  have hrin_lt1 : r_in < 1 := max_lt (by norm_num) (by linarith)
  let A_ring : Set (Euc 2) := {x : Euc 2 | r_in ≤ ‖x‖ ∧ ‖x‖ ≤ 1}
  have hAring_cpt : IsCompact A_ring :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hx => mem_closedBall_zero_iff.mpr hx.2)
  have hDsm_ring : D_sm '' A_ring ⊆ S.ObsAllᶜ := by
    rintro _ ⟨x, ⟨hxlo, hxhi⟩, rfl⟩
    have hx_ne : x ≠ 0 := fun h0 => by rw [h0, norm_zero] at hxlo; linarith
    let z : Euc 2 := ‖x‖⁻¹ • x
    have hz_sph : z ∈ Metric.sphere (0 : Euc 2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (norm_pos_iff.mpr hx_ne), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne)]
    obtain ⟨_, hball⟩ := hδan z hz_sph
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x - z = (1 - ‖x‖⁻¹) • x := by dsimp only [z]; module
    rw [hsub, norm_smul, Real.norm_eq_abs]
    have h1le : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ (norm_pos_iff.mpr hx_ne)).mpr hxhi
    rw [abs_of_nonpos (sub_nonpos.mpr h1le), neg_sub, sub_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx_ne), one_mul]
    have h2 : 1 - δ_an / 2 ≤ r_in := le_max_right _ _
    linarith
  -- Finite-sphere open cover `V_cov` of compact `D_sm '' closedBall 0 1`.
  have hDsm_cpt : IsCompact (D_sm '' Metric.closedBall (0 : Euc 2) 1) :=
    (isCompact_closedBall (0 : Euc 2) 1).image hDsm_cont
  have hlf_open : ∀ m : M, ∃ U : Set M, IsOpen U ∧ m ∈ U ∧
      {i : ιs | (Set.range (S.sph i).core ∩ U).Nonempty}.Finite := fun m => by
    obtain ⟨U₀, hU₀_nhds, hU₀_fin⟩ := S.sph_lf m
    obtain ⟨U, hU_sub, hU_open, hmU⟩ := _root_.mem_nhds_iff.mp hU₀_nhds
    exact ⟨U, hU_open, hmU, hU₀_fin.subset fun i ⟨y, hy1, hy2⟩ => ⟨y, hy1, hU_sub hy2⟩⟩
  choose U_lf hUlf_open hUlf_mem hUlf_fin using hlf_open
  obtain ⟨F_cov, _, hFcov_fin, hFcov_sub⟩ := hDsm_cpt.elim_finite_subcover_image
    (fun m _ => hUlf_open m) (fun m hm => mem_iUnion₂.mpr ⟨m, hm, hUlf_mem m⟩)
  let V_cov : Set M := ⋃ m ∈ F_cov, U_lf m
  have hVcov_open : IsOpen V_cov := isOpen_biUnion fun m _ => hUlf_open m
  have hS_hit_fin : {i : ιs | (Set.range (S.sph i).core ∩ V_cov).Nonempty}.Finite := by
    have hsub : {i : ιs | (Set.range (S.sph i).core ∩ V_cov).Nonempty} ⊆
        ⋃ m ∈ F_cov, {i : ιs | (Set.range (S.sph i).core ∩ U_lf m).Nonempty} := by
      rintro i ⟨y, hy1, hy2⟩
      rcases mem_iUnion₂.mp hy2 with ⟨m, hmF, hym⟩
      exact mem_iUnion₂.mpr ⟨m, hmF, y, hy1, hym⟩
    exact (hFcov_fin.biUnion fun m _ => hUlf_fin m).subset hsub
  let S_hit : Finset ιs := hS_hit_fin.toFinset
  -- Step 5: Relative transverse smooth perturbation `D_tr` on `closedBall 0 r₁ ⊂ ball 0 r₂ ⊆ V`!
  let r₁ : ℝ := (2 * r_in + 1) / 3
  let r₂ : ℝ := (r_in + 2) / 3
  have hrin_lt_r1 : r_in < r₁ := by dsimp only [r₁]; linarith
  have hr1_lt_r2 : r₁ < r₂ := by dsimp only [r₁, r₂]; linarith
  have hr2_lt1 : r₂ < 1 := by dsimp only [r₂]; linarith
  have hV_r2 : Metric.closedBall (0 : Euc 2) r₂ ⊆ V :=
    (Metric.closedBall_subset_closedBall hr2_lt1.le).trans hCB_V
  -- Metric margins keeping `D_tr '' closedBall 0 1 ⊆ W_2hop ∩ S.ObsColᶜ ∩ V_cov` and `D_tr '' A_ring ⊆ S.ObsAllᶜ`.
  obtain ⟨ε_open, hεopen_pos, hεopen⟩ := lebesgue_number_lemma_of_metric hDsm_cpt
    (fun _ : Unit => (hW2hop_open.inter S.isClosed_ObsCol.isOpen_compl).inter hVcov_open)
    (fun y hy => mem_iUnion.mpr ⟨(), ⟨by
      rcases hy with ⟨x, hx, rfl⟩; exact hDsm_W x hx, hFcov_sub hy⟩⟩)
  obtain ⟨ε_ring, hεring_pos, hεring⟩ := lebesgue_number_lemma_of_metric (hAring_cpt.image hDsm_cont)
    (fun _ : Unit => S.isClosed_ObsAll.isOpen_compl)
    (fun y hy => mem_iUnion.mpr ⟨(), hDsm_ring hy⟩)
  let ε_pert : ℝ := min ε_open ε_ring
  have hεpert_pos : 0 < ε_pert := lt_min hεopen_pos hεring_pos
  -- Build the `2 * S_hit.card` hemisphere surface family covering all `i ∈ S_hit`!
  let nS : ℕ := S_hit.card
  let eS : Fin nS ≃ S_hit := (Fintype.equivFinOfCardEq (Fintype.card_coe S_hit)).symm
  let B : ℕ := 2 * nS
  let surf : Fin B → Euc 2 → M := fun j u =>
    if j.1 % 2 = 0 then (S.sph (eS ⟨j.1 / 2, by omega⟩).1).extMap (sphereS2HemispherePlus u, (0 : Euc 2))
    else (S.sph (eS ⟨j.1 / 2, by omega⟩).1).extMap (sphereS2HemisphereMinus u, (0 : Euc 2))
  have hsurf_sm : ∀ j : Fin B, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j) := fun j => by
    dsimp only [surf]; split_ifs
    · exact (S.sph _).contMDiff_extMap.comp (contDiff_sphereS2HemispherePlus.prodMk contDiff_const).contMDiff
    · exact (S.sph _).contMDiff_extMap.comp (contDiff_sphereS2HemisphereMinus.prodMk contDiff_const).contMDiff
  let P_pts : Set M := ⋃ i ∈ S_hit, ⋃ j ∈ S_hit,
    if i = j then (∅ : Set M) else Set.range (S.sph i).core ∩ Set.range (S.sph j).core
  have hP_fin : P_pts.Finite := by
    refine S_hit.finite_toSet.biUnion fun i _ => S_hit.finite_toSet.biUnion fun j _ => ?_
    split_ifs with hij
    · exact Set.finite_empty
    · exact S.sph_inter_finite i j hij
  obtain ⟨D_tr, hDtr_sm, hDtr_fix, hDtr_close, hDtr_trans, hDtr_noP, _⟩ :=
    exists_rel_transverse_smooth_pert_2_4 hr1_lt_r2 hV_open hV_r2 hDsm_sm hsurf_sm hP_fin
      (C := 0) (K_c := Fin.elim0) (curve := Fin.elim0) (fun c => Fin.elim0 c) (fun c => Fin.elim0 c) hεpert_pos
  have hDtr_W : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, D_tr x ∈ (W_2hop ∩ S.ObsColᶜ) ∩ V_cov := fun x hx => by
    obtain ⟨_, hball⟩ := hεopen (D_sm x) ⟨x, hx, rfl⟩
    exact hball (lt_of_lt_of_le (hDtr_close x) (min_le_left _ _))
  have hDtr_ring : ∀ x ∈ A_ring, D_tr x ∈ S.ObsAllᶜ := fun x hx => by
    obtain ⟨_, hball⟩ := hεring (D_sm x) ⟨x, hx, rfl⟩
    exact hball (lt_of_lt_of_le (hDtr_close x) (min_le_right _ _))
  have hDtr_bdy_eq : ∀ z : BoundaryS1, D_tr z.1 = D_sm z.1 := fun z =>
    hDtr_fix z.1 (fun hb => by
      have hlt : ‖(z : Euc 2)‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hb
      linarith [norm_eq_one_of_boundaryS1 z])
  -- Step 6: Finiteness of all crossings `X_hit := {x ∈ closedBall 0 1 | D_tr x ∈ S.ObsSph}`!
  have hX_sub_r1 : ∀ x ∈ Metric.closedBall (0 : Euc 2) 1, D_tr x ∈ S.ObsSph →
      x ∈ Metric.ball (0 : Euc 2) r₁ := fun x hx hhit => by
    rw [Metric.mem_ball, dist_zero_right]
    by_contra hge; push Not at hge
    have hx_ring : x ∈ A_ring := ⟨by linarith, mem_closedBall_zero_iff.mp hx⟩
    exact hDtr_ring x hx_ring (Or.inl hhit)
  have hX_fin : {x : Euc 2 | x ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr x ∈ S.ObsSph}.Finite := by
    have hsub : {x : Euc 2 | x ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr x ∈ S.ObsSph} ⊆
        ⋃ j : Fin B, Prod.fst '' {p : Euc 2 × Euc 2 |
          p.1 ∈ Metric.closedBall (0 : Euc 2) r₁ ∧ p.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr p.1 = surf j p.2} := by
      rintro x ⟨hx1, hsph⟩
      have hxr1 : x ∈ Metric.closedBall (0 : Euc 2) r₁ := Metric.ball_subset_closedBall (hX_sub_r1 x hx1 hsph)
      rcases mem_iUnion.mp hsph with ⟨i, s, hsi⟩
      have hi_hit : i ∈ S_hit := hS_hit_fin.mem_toFinset.mpr ⟨D_tr x, ⟨s, hsi⟩, (hDtr_W x hx1).2⟩
      let idx : Fin nS := eS.symm ⟨i, hi_hit⟩
      have hidx_eq : (eS idx).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, hi_hit⟩)
      obtain ⟨u, hu1, hpm⟩ := sphereS2_mem_hemisphere_closedBall s
      rcases hpm with hplus | hminus
      · let j : Fin B := ⟨2 * idx.1, by omega⟩
        refine mem_iUnion.mpr ⟨j, (x, u), ⟨hxr1, hu1, ?_⟩, rfl⟩
        have hmod : j.1 % 2 = 0 := Nat.mul_mod_right 2 idx.1
        have hdiv : (⟨j.1 / 2, by omega⟩ : Fin nS) = idx := Fin.ext (by change 2 * idx.1 / 2 = idx.1; omega)
        dsimp only [surf]; rw [ite_eq_left hmod, hdiv, hidx_eq, hplus]
        rw [← hsi]; exact ((S.sph i).extMap_eq s ⟨0, mem_closedBall_self zero_le_one⟩).symm
      · let j : Fin B := ⟨2 * idx.1 + 1, by omega⟩
        refine mem_iUnion.mpr ⟨j, (x, u), ⟨hxr1, hu1, ?_⟩, rfl⟩
        have hmod : ¬ (j.1 % 2 = 0) := by change ¬ ((2 * idx.1 + 1) % 2 = 0); omega
        have hdiv : (⟨j.1 / 2, by omega⟩ : Fin nS) = idx := Fin.ext (by change (2 * idx.1 + 1) / 2 = idx.1; omega)
        dsimp only [surf]; rw [ite_eq_right hmod, hdiv, hidx_eq, hminus]
        rw [← hsi]; exact ((S.sph i).extMap_eq s ⟨0, mem_closedBall_self zero_le_one⟩).symm
    refine (Set.finite_iUnion fun j : Fin B => Set.Finite.image Prod.fst ?_).subset hsub
    exact finite_manifold_transverse_intersections (show 2 + 2 = 4 by omega)
      (isCompact_closedBall (0 : Euc 2) r₁) hV_open
      ((Metric.closedBall_subset_closedBall hr1_lt_r2.le).trans hV_r2) hDtr_sm
      (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (fun _ _ => mem_univ _) (hsurf_sm j).contMDiffOn
      (hDtr_trans j)
  -- Step 7: Enumerate the finite crossings `x_hit : Fin m → Euc 2` and cap each via `exists_meridional_cap_for_sphere_crossing`!
  let Xfin : Finset (Euc 2) := hX_fin.toFinset
  let m : ℕ := Xfin.card
  let eX : Fin m ≃ Xfin := (Fintype.equivFinOfCardEq (Fintype.card_coe Xfin)).symm
  let x_hit : Fin m → Euc 2 := fun k => (eX k).1
  have hx_hit_inj : Function.Injective x_hit := fun k₁ k₂ h => eX.injective (Subtype.ext h)
  have hx_hit_mem : ∀ k : Fin m, x_hit k ∈ Metric.closedBall (0 : Euc 2) 1 ∧ D_tr (x_hit k) ∈ S.ObsSph :=
    fun k => hX_fin.mem_toFinset.mp (eX k).2
  have hx_hit_ball : ∀ k : Fin m, x_hit k ∈ Metric.ball (0 : Euc 2) r₁ :=
    fun k => hX_sub_r1 (x_hit k) (hx_hit_mem k).1 (hx_hit_mem k).2
  have hhit_data : ∀ k : Fin m, ∃ (i : ιs) (s₀ : SphereS2),
      D_tr (x_hit k) = (S.sph i).core s₀ ∧
      (S.sph i).core s₀ ∉
        ((⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (S.sph j).core) ∪ S.ObsCol) := fun k => by
    rcases mem_iUnion.mp (hx_hit_mem k).2 with ⟨i, s₀, hs₀⟩
    refine ⟨i, s₀, hs₀.symm, ?_⟩
    rintro (hother | hcol)
    · rcases mem_iUnion₂.mp hother with ⟨j, hji, s₁, hs₁⟩
      have hi_hit : i ∈ S_hit := hS_hit_fin.mem_toFinset.mpr ⟨D_tr (x_hit k), ⟨s₀, hs₀⟩, (hDtr_W (x_hit k) (hx_hit_mem k).1).2⟩
      have hj_hit : j ∈ S_hit := hS_hit_fin.mem_toFinset.mpr
        ⟨D_tr (x_hit k), ⟨s₁, hs₁.trans hs₀⟩, (hDtr_W (x_hit k) (hx_hit_mem k).1).2⟩
      have hP_mem : D_tr (x_hit k) ∈ P_pts := by
        refine mem_iUnion₂.mpr ⟨i, hi_hit, mem_iUnion₂.mpr ⟨j, hj_hit, ?_⟩⟩
        rw [ite_eq_right (Ne.symm hji)]
        exact ⟨⟨s₀, hs₀⟩, ⟨s₁, hs₁.trans hs₀⟩⟩
      exact hDtr_noP (x_hit k) (Metric.ball_subset_closedBall (hx_hit_ball k)) hP_mem
    · exact (hDtr_W (x_hit k) (hx_hit_mem k).1).1.2 (hs₀ ▸ hcol)
  choose hit_i hit_s hhit_eq hhit_notOther using hhit_data
  -- Apply `exists_meridional_cap_for_sphere_crossing` at each `k : Fin m`!
  have hnbhd_each : ∀ k : Fin m, ∃ W_k : Set M, IsOpen W_k ∧ D_tr (x_hit k) ∈ W_k ∧
      ∀ γ_loc : C(BoundaryS1, M),
        (∀ z : BoundaryS1, γ_loc z ∈ W_k) → (∀ z : BoundaryS1, γ_loc z ∉ S.ObsAll) →
        ∃ H : C(ClosedD2, M),
          (∀ z : BoundaryS1, H (boundaryS1ToD2 z) = γ_loc z) ∧
          Set.range H ⊆ Set.range (S.sph (hit_i k)).framing ∪ (S.chart (hit_i k)).chart.imgBall ∪
            Set.range (S.dual (hit_i k)).core ∧
          Disjoint (Set.range H) S.ObsAll := fun k => by
    let i := hit_i k
    let Obs_other_i : Set M := (⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (S.sph j).core) ∪ S.ObsCol
    have hObs_eq : Obs_other_i ∪ Set.range (S.sph i).core = S.ObsAll := by
      ext y; simp only [Obs_other_i, SphereCollarDualSystem.ObsAll, SphereCollarDualSystem.ObsSph,
        mem_union, mem_iUnion, mem_ofPred_eq]
      constructor
      · rintro ((⟨j, _, hj⟩ | hc) | hi)
        · exact Or.inl ⟨j, hj⟩
        · exact Or.inr hc
        · exact Or.inl ⟨i, hi⟩
      · rintro (⟨j, hj⟩ | hc)
        · by_cases hji : j = i
          · exact Or.inr (hji ▸ hj)
          · exact Or.inl (Or.inl ⟨j, hji, hj⟩)
        · exact Or.inl (Or.inr hc)
    have hObs_other_cl : IsClosed Obs_other_i := by
      have hlf_o : LocallyFinite (fun j : ιs => if j ≠ i then Set.range (S.sph j).core else ∅) :=
        S.sph_lf.subset fun j => by split_ifs <;> [exact Subset.rfl; exact empty_subset _]
      have hEq_u : (⋃ j ∈ ({j : ιs | j ≠ i} : Set ιs), Set.range (S.sph j).core) =
          ⋃ j : ιs, if j ≠ i then Set.range (S.sph j).core else ∅ := by
        ext y; simp only [mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨j, hj, hy⟩; exact ⟨j, by rw [ite_eq_left hj]; exact hy⟩
        · rintro ⟨j, hy⟩; by_cases hj : j ≠ i
          · rw [ite_eq_left hj] at hy; exact ⟨j, hj, hy⟩
          · rw [ite_eq_right hj] at hy; exact False.elim hy
      dsimp only [Obs_other_i]
      rw [hEq_u]
      exact (hlf_o.isClosed_iUnion fun j => by
        split_ifs
        · exact (isCompact_range (S.sph j).core.continuous).isClosed
        · exact isClosed_empty).union S.isClosed_ObsCol
    obtain ⟨α, hα0, hα1, hα_avoid⟩ := S.path_to_dual i (hit_s k) (hhit_notOther k)
    have hchart_excl_i :
        (Obs_other_i ∪ Set.range (S.sph i).core) ∩ (S.chart i).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 1 ⊆
          (S.chart i).chart.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) 1) := by
      rw [hObs_eq]; exact S.chart_excl i
    have hdual_uniq_i : ∀ x : SphereS2, (S.dual i).core x ∈ Obs_other_i ∪ Set.range (S.sph i).core → x = S.pole i :=
      fun x hx => S.dual_unique i x (by change (S.dual i).core x ∈ S.ObsAll; rw [← hObs_eq]; exact hx)
    obtain ⟨W_k, hWk_open, hWk_mem, hWk_cap⟩ :=
      exists_meridional_cap_for_sphere_crossing (S.sph i) (S.dual i) (S.sph_inj i) (S.sph_bij i)
        hObs_other_cl (hit_s k) (S.s_dual i) (S.pole i) (S.dual_hit i) (S.chart i)
        hchart_excl_i hdual_uniq_i
        (S.latR_pos i) (S.merCenter i) (S.merRad_pos i) (S.mer_in i) (S.meridian i) α hα0 hα1 hα_avoid
    refine ⟨W_k, hWk_open, (hhit_eq k).symm ▸ hWk_mem, fun γ_loc hγW hγav => ?_⟩
    obtain ⟨H, hHb, hHran, hHdisj⟩ := hWk_cap γ_loc hγW (fun z hmem => hγav z (hObs_eq ▸ hmem))
    exact ⟨H, hHb, hHran, hObs_eq ▸ hHdisj⟩
  choose W_k hWk_open hWk_mem hWk_cap using hnbhd_each
  -- Choose pairwise disjoint closed balls `closedBall (x_hit k) (ρ_k) ⊆ OpenD2` mapped by `D_tr` into `W_k`!
  have hDtr_cont_on : ContinuousOn D_tr (Metric.closedBall (0 : Euc 2) 1) :=
    hDtr_sm.continuousOn.mono hCB_V
  let D_tr_disc : C(ClosedD2, M) :=
    ⟨fun w => D_tr w.1, continuousOn_iff_continuous_domRestrict.mp hDtr_cont_on⟩
  have hrad_each : ∀ k : Fin m, ∃ ρk : ℝ, 0 < ρk ∧
      Metric.closedBall (x_hit k) ρk ⊆ Metric.ball (0 : Euc 2) r₁ ∧
      (∀ k' : Fin m, k' ≠ k → 2 * ρk < dist (x_hit k) (x_hit k')) ∧
      D_tr '' Metric.closedBall (x_hit k) ρk ⊆ W_k k := fun k => by
    have hDtr_at : ContinuousAt D_tr (x_hit k) :=
      hDtr_sm.continuousOn.continuousAt (hV_open.mem_nhds (hCB_V (hx_hit_mem k).1))
    obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball (x_hit k) (hx_hit_ball k)
    obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.isOpen_iff.mp (hWk_open k) (D_tr (x_hit k)) (hWk_mem k)
    obtain ⟨ρ₃, hρ₃_pos, hρ₃⟩ := Metric.continuousAt_iff.mp hDtr_at ρ₂ hρ₂_pos
    let S_ne : Finset (Fin m) := Finset.univ.filter (fun k' => k' ≠ k)
    have hsep : ∃ d_sep > 0, ∀ k' : Fin m, k' ≠ k → d_sep ≤ dist (x_hit k) (x_hit k') := by
      by_cases hne : S_ne.Nonempty
      · refine ⟨S_ne.inf' hne (fun k' => dist (x_hit k) (x_hit k')), ?_, fun k' hk' =>
            Finset.inf'_le (fun j => dist (x_hit k) (x_hit j)) (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'⟩)⟩
        exact (Finset.lt_inf'_iff hne).mpr fun k' hk' =>
          dist_pos.mpr fun hEq => (Finset.mem_filter.mp hk').2 (hx_hit_inj hEq.symm)
      · exact ⟨1, zero_lt_one, fun k' hk' =>
          False.elim (hne ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩⟩)⟩
    obtain ⟨d_sep, hdsep_pos, hdsep⟩ := hsep
    let ρk : ℝ := min (min (ρ₁ / 2) (ρ₃ / 2)) (d_sep / 3)
    have hρk_pos : 0 < ρk := lt_min (lt_min (half_pos hρ₁_pos) (half_pos hρ₃_pos)) (by positivity)
    refine ⟨ρk, hρk_pos, ?_, ?_, ?_⟩
    · exact (Metric.closedBall_subset_ball (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
        (by linarith))).trans hρ₁
    · intro k' hk'
      have h1 : ρk ≤ d_sep / 3 := min_le_right _ _
      have h2 := hdsep k' hk'
      linarith
    · rintro _ ⟨y, hy, rfl⟩
      apply hρ₂; apply hρ₃
      have h1 : dist y (x_hit k) ≤ ρk := Metric.mem_closedBall.mp hy
      have h2 : ρk ≤ ρ₃ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      linarith
  choose ρ_k hρk_pos hρk_in hρk_sep hρk_W using hrad_each
  have hB_in_open : ∀ k : Fin m, Metric.closedBall (x_hit k) (ρ_k k) ⊆ OpenD2 := fun k =>
    (hρk_in k).trans (Metric.ball_subset_ball (hr1_lt_r2.trans hr2_lt1).le)
  have hB_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (Metric.closedBall (x_hit k₁) (ρ_k k₁)) (Metric.closedBall (x_hit k₂) (ρ_k k₂))) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro y hy1 hy2
    have h1 : dist y (x_hit k₁) ≤ ρ_k k₁ := Metric.mem_closedBall.mp hy1
    have h2 : dist y (x_hit k₂) ≤ ρ_k k₂ := Metric.mem_closedBall.mp hy2
    have htri : dist (x_hit k₁) (x_hit k₂) ≤ dist (x_hit k₁) y + dist y (x_hit k₂) := dist_triangle _ _ _
    rw [dist_comm (x_hit k₁) y] at htri
    have hs1 := hρk_sep k₁ k₂ hne.symm
    have hs2 := hρk_sep k₂ k₁ hne
    rw [dist_comm] at hs2
    linarith
  -- Construct meridional cap `H_k` on each `∂B(x_hit k, ρ_k k)`!
  have hcap_each : ∀ k : Fin m, ∃ H : C(ClosedD2, M),
      (∀ z : BoundaryS1, H (boundaryS1ToD2 z) =
        D_tr_disc ⟨x_hit k + ρ_k k • (z : Euc 2),
          Metric.ball_subset_closedBall (hB_in_open k (by
            rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos (hρk_pos k), norm_eq_one_of_boundaryS1, mul_one]))⟩) ∧
      Set.range H ⊆ Set.range (S.sph (hit_i k)).framing ∪ (S.chart (hit_i k)).chart.imgBall ∪
        Set.range (S.dual (hit_i k)).core ∧
      Disjoint (Set.range H) S.ObsAll := fun k => by
    let ptFn : BoundaryS1 → ClosedD2 := fun z =>
      ⟨x_hit k + ρ_k k • (z : Euc 2),
        Metric.ball_subset_closedBall (hB_in_open k (by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_eq_abs, abs_of_pos (hρk_pos k), norm_eq_one_of_boundaryS1, mul_one]))⟩
    let γ_loc : C(BoundaryS1, M) :=
      ⟨fun z => D_tr_disc (ptFn z),
        D_tr_disc.continuous.comp (Continuous.subtype_mk
          (continuous_const.add (continuous_subtype_val.const_smul (ρ_k k))) _)⟩
    refine hWk_cap k γ_loc (fun z => ?_) (fun z hmem => ?_)
    · exact hρk_W k ⟨(ptFn z).1, by
        rw [Metric.mem_closedBall, dist_eq_norm]
        change ‖x_hit k + ρ_k k • (z : Euc 2) - x_hit k‖ ≤ ρ_k k
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hρk_pos k),
          norm_eq_one_of_boundaryS1, mul_one], rfl⟩
    · rcases hmem with hsph | hcol
      · have hxmem : (ptFn z).1 ∈ Xfin := hX_fin.mem_toFinset.mpr ⟨(ptFn z).2, hsph⟩
        let k' : Fin m := eX.symm ⟨(ptFn z).1, hxmem⟩
        have hk'_eq : x_hit k' = (ptFn z).1 := congrArg Subtype.val (eX.apply_symm_apply ⟨(ptFn z).1, hxmem⟩)
        by_cases hkk : k' = k
        · rw [hkk] at hk'_eq
          have h0 : ρ_k k • (z : Euc 2) = 0 := by
            have := congrArg (fun v : Euc 2 => v - x_hit k) hk'_eq.symm
            simpa [ptFn] using this
          have hnorm : ρ_k k = 0 := by
            have := congrArg norm h0
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρk_pos k), norm_eq_one_of_boundaryS1, mul_one, norm_zero] at this
            exact this
          linarith [hρk_pos k]
        · have h1 : (ptFn z).1 ∈ Metric.closedBall (x_hit k) (ρ_k k) := by
            rw [Metric.mem_closedBall, dist_eq_norm]
            change ‖x_hit k + ρ_k k • (z : Euc 2) - x_hit k‖ ≤ ρ_k k
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (hρk_pos k),
              norm_eq_one_of_boundaryS1, mul_one]
          have h2 : (ptFn z).1 ∈ Metric.closedBall (x_hit k') (ρ_k k') := by
            rw [← hk'_eq]; exact Metric.mem_closedBall_self (hρk_pos k').le
          exact Set.disjoint_left.mp (hB_pw hkk) h2 h1
      · exact (hDtr_W (ptFn z).1 (ptFn z).2).1.2 hcol
  choose H_k hHk_bdy hHk_ran hHk_disj using hcap_each
  obtain ⟨D_cap, hDcap_bdy, hDcap_out, hDcap_in⟩ :=
    paste_disc_meridional_caps D_tr_disc x_hit ρ_k hρk_pos hB_in_open hB_pw H_k hHk_bdy
  -- Step 8: Glue `D_cap` with boundary homotopy `H_hom` (connecting `D_cap|_{S¹} = D_sm|_{S¹}` to `γ` in `ObsAllᶜ`)!
  let γ_tr : C(BoundaryS1, M) := ⟨fun z => D_cap (boundaryS1ToD2 z),
    D_cap.continuous.comp continuous_boundaryS1ToD2⟩
  have hγtr_close : ∀ z : BoundaryS1, dist (γ_tr z) (γ z) < ε_hom := fun z => by
    change dist (D_cap (boundaryS1ToD2 z)) (γ z) < ε_hom
    rw [hDcap_bdy z]; change dist (D_tr z.1) (γ z) < ε_hom
    rw [hDtr_bdy_eq z]
    exact lt_of_lt_of_le (hDsm_bdy_dist z) ((min_le_left _ _).trans (by linarith))
  obtain ⟨H_hom, hH0, hH1, hH_avoid, hH_near⟩ := hHom_of_close γ_tr hγtr_close
  obtain ⟨D_final, hDfin_bdy, hDfin_cases⟩ := glue_disc_and_boundary_homotopy D_cap γ H_hom hH0 hH1
  -- Verify `D_final` avoids `S.ObsAll` everywhere!
  have hDcap_avoid : ∀ w : ClosedD2, D_cap w ∉ S.ObsAll := fun w hmem => by
    by_cases hex : ∃ k : Fin m, (w : Euc 2) ∈ Metric.ball (x_hit k) (ρ_k k)
    · rcases hex with ⟨k, hwk⟩
      exact Set.disjoint_left.mp (hHk_disj k) (hDcap_in k w (Metric.ball_subset_closedBall hwk)) hmem
    · push Not at hex
      rw [hDcap_out w hex] at hmem
      rcases hmem with hsph | hcol
      · have hwX : (w : Euc 2) ∈ Xfin := hX_fin.mem_toFinset.mpr ⟨w.2, hsph⟩
        let k : Fin m := eX.symm ⟨(w : Euc 2), hwX⟩
        have hkeq : x_hit k = (w : Euc 2) := congrArg Subtype.val (eX.apply_symm_apply ⟨(w : Euc 2), hwX⟩)
        exact hex k (hkeq ▸ Metric.mem_ball_self (hρk_pos k))
      · exact (hDtr_W w.1 w.2).1.2 hcol
  have hDfin_avoid : ∀ w : ClosedD2, D_final w ∉ S.ObsAll := fun w => by
    rcases hDfin_cases w with ⟨u, hu⟩ | ⟨⟨s, z⟩, hsz⟩
    · rw [← hu]; exact hDcap_avoid u
    · rw [← hsz]; exact hH_avoid s z
  -- Verify 4-step `< δ_tiny` proximity of EVERY `D_final w` to `γ` → `< δ_det ≤ chainControlRadius ρ 2 _`!
  have hDfin_near : ∀ w : ClosedD2, ∃ z : BoundaryS1,
      dist (r (D_final w)) (r (γ z)) < chainControlRadius ρ 2 (by omega) (r (D_final w)) := fun w => by
    have h4step : ∀ (x₀ x₁ x₂ x₃ x₄ : HalfLine),
        dist x₀ x₁ < δ_tiny x₀ → dist x₁ x₂ < δ_tiny x₁ →
        dist x₂ x₃ < δ_tiny x₂ → dist x₃ x₄ < δ_tiny x₃ →
        dist x₀ x₄ < chainControlRadius ρ 2 (by omega) x₀ := fun x₀ x₁ x₂ x₃ x₄ h1 h2 h3 h4 =>
      lt_of_lt_of_le (four_step_proximity_lt_delta h1 h2 h3 h4) (hδρ x₀)
    rcases hDfin_cases w with ⟨u, hu⟩ | ⟨⟨s, z⟩, hsz⟩
    · rw [← hu]
      by_cases hex : ∃ k : Fin m, (u : Euc 2) ∈ Metric.ball (x_hit k) (ρ_k k)
      · rcases hex with ⟨k, huk⟩
        let y := D_cap u
        let i := hit_i k
        let q_k := D_tr (x_hit k)
        let p_dual := (S.sph i).core (S.s_dual i)
        obtain ⟨y₀, z, hy1, hy2⟩ := (hDtr_W (x_hit k) (hx_hit_mem k).1).1.1
        have hqk_fr : q_k ∈ Set.range (S.sph i).framing := by
          rw [show q_k = (S.sph i).core (hit_s k) from hhit_eq k]
          exact ⟨(hit_s k, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        have hpd_fr : p_dual ∈ Set.range (S.sph i).framing :=
          ⟨(S.s_dual i, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        have hpd_chart : p_dual ∈ (S.chart i).chart.imgBall :=
          (S.chart i).chart.scaledEmbed_subset_imgBall
            (by linarith [(S.chart i).scale_four, (S.chart i).chart.scale_pos])
            ⟨0, mem_closedBall_self zero_le_one, (S.chart i).center_eq⟩
        have hpd_dual : p_dual ∈ Set.range (S.dual i).framing := by
          change (S.sph i).core (S.s_dual i) ∈ Set.range (S.dual i).framing
          rw [S.dual_hit i]
          exact ⟨(S.pole i, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        have hy_ran := hHk_ran k (hDcap_in k u (Metric.ball_subset_closedBall huk))
        rcases hy_ran with (hyS | hyC) | hyD
        · refine ⟨z, h4step (r y) (r q_k) (r y₀) (r (γ z)) (r (γ z))
            (S.sph_small i y hyS q_k hqk_fr) hy1 hy2 (by rw [dist_self]; exact δ_tiny.pos _)⟩
        · refine ⟨z, h4step (r y) (r p_dual) (r q_k) (r y₀) (r (γ z))
            ((S.chart i).imgBall_small y hyC p_dual hpd_chart)
            (S.sph_small i p_dual hpd_fr q_k hqk_fr) hy1 hy2⟩
        · have hyD_fr : y ∈ Set.range (S.dual i).framing := (S.dual i).range_core_subset hyD
          refine ⟨z, h4step (r y) (r p_dual) (r q_k) (r y₀) (r (γ z))
            (S.dual_small i y hyD_fr p_dual hpd_dual)
            (S.sph_small i p_dual hpd_fr q_k hqk_fr) hy1 hy2⟩
      · push Not at hex
        rw [hDcap_out u hex]
        obtain ⟨y₀, z, hy1, hy2⟩ := (hDtr_W u.1 u.2).1.1
        exact ⟨z, h4step (r (D_tr u.1)) (r y₀) (r (γ z)) (r (γ z)) (r (γ z))
          hy1 hy2 (by rw [dist_self]; exact δ_tiny.pos _) (by rw [dist_self]; exact δ_tiny.pos _)⟩
    · rw [← hsz]
      obtain ⟨z₀, hz₀⟩ := hH_near s z
      exact ⟨z₀, lt_of_lt_of_le hz₀ ((chainControlRadius_le_self δ_det (by omega) _).trans (hδρ _))⟩
  let D_sub : C(ClosedD2, {y : M // y ∉ S.ObsAll}) :=
    ⟨fun w => ⟨D_final w, hDfin_avoid w⟩, Continuous.subtype_mk D_final.continuous hDfin_avoid⟩
  refine ⟨D_sub, fun z => Subtype.ext (hDfin_bdy z), ?_⟩
  exact hasControlDiameter_of_three_step_loopFill hγ_small hDfin_near

end Part2SphereCollarOneConnected

/-! ## Part 3 — Explicit Polynomial Ellipsoid Dual `modelEllipsoidSphere4D`, Collar-Glued Open-Fix
Whitney Moves, and BKKPR Steps 3–4 Assembly → Purely Topological Geometric Transversality -/

section Part3EllipsoidDualAndDETAssembly

/-! ### Part 3A — Explicit `C^∞` Embedded Framed Ellipsoid Dual to `whitneyInnerParam` in `ℝ⁴` -/

/-- Explicit polynomial `C^∞` framed ellipsoid embedding `Euc 3 × Euc 2 → Euc 4` around the inner
Whitney disc `whitneyInnerParam`:
`(w, v) ↦ ((1/32) v₀, 5/2 - (1 + v₁/32) w₂, 4 (1 + v₁/32) w₀, 4 (1 + v₁/32) w₁)`.
Globally embedded on `S² × D²`, 100% disjoint (even its full framed tube!) from BOTH
`whitneyModelOuterCollar` and `{x₁ = 1 ∧ x₂ = 0}`, meeting `whitneyInnerParam` in ONE orthogonal
transverse point `(0, 3/2, 0, 0)` (determinant `+1`), and meeting the extended parabolic arch
`{x₁ = 2 - 2 x₀², x₃ = 0}` in TWO opposite-sign transverse points `(0, 2, ±2√3, 0)` strictly outside
`whitneyModelOuterCollar`! -/
def modelEllipsoidExt (p : Euc 3 × Euc 2) : Euc4 :=
  WithLp.toLp 2 ![
    (1 / 32 : ℝ) * p.2 0,
    5 / 2 - (1 + (1 / 32 : ℝ) * p.2 1) * p.1 2,
    4 * (1 + (1 / 32 : ℝ) * p.2 1) * p.1 0,
    4 * (1 + (1 / 32 : ℝ) * p.2 1) * p.1 1]

lemma contDiff_modelEllipsoidExt : ContDiff ℝ ∞ modelEllipsoidExt := by
  have hcoord3 : ∀ j : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).contDiff.comp contDiff_fst)
  have hcoord2 : ∀ j : Fin 2, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).contDiff.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).contDiff.comp contDiff_snd)
  have hc : ∀ i : Fin 4, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => modelEllipsoidExt p i) := by
    intro i; fin_cases i
    · exact contDiff_const.mul (hcoord2 0)
    · exact contDiff_const.sub ((contDiff_const.add (contDiff_const.mul (hcoord2 1))).mul (hcoord3 2))
    · exact (contDiff_const.mul (contDiff_const.add (contDiff_const.mul (hcoord2 1)))).mul (hcoord3 0)
    · exact (contDiff_const.mul (contDiff_const.add (contDiff_const.mul (hcoord2 1)))).mul (hcoord3 1)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp (contDiff_pi.mpr hc)

lemma modelEllipsoidExt_injOn :
    Set.InjOn modelEllipsoidExt (SphereS2 ×ˢ ClosedD2) := by
  rintro ⟨w₁, v₁⟩ ⟨hw₁, hv₁⟩ ⟨w₂, v₂⟩ ⟨hw₂, hv₂⟩ hEq
  have h0 := congrArg (fun x : Euc4 => x 0) hEq
  have h1 := congrArg (fun x : Euc4 => x 1) hEq
  have h2 := congrArg (fun x : Euc4 => x 2) hEq
  have h3 := congrArg (fun x : Euc4 => x 3) hEq
  simp only [modelEllipsoidExt, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3
  have hw1_sq : w₁ 0 ^ 2 + w₁ 1 ^ 2 + w₁ 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hw₁)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hw2_sq : w₂ 0 ^ 2 + w₂ 1 ^ 2 + w₂ 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hw₂)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hv1_le : |v₁ 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v₁ (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp hv₁)
  have hv2_le : |v₂ 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v₂ (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp hv₂)
  set s₁ : ℝ := 1 + (1 / 32 : ℝ) * v₁ 1
  set s₂ : ℝ := 1 + (1 / 32 : ℝ) * v₂ 1
  have hs1_pos : 0 < s₁ := by
    have hlo : -1 ≤ v₁ 1 := (abs_le.mp hv1_le).1
    dsimp only [s₁]; linarith
  have hs2_pos : 0 < s₂ := by
    have hlo : -1 ≤ v₂ 1 := (abs_le.mp hv2_le).1
    dsimp only [s₂]; linarith
  have hs_sq : s₁ ^ 2 = s₂ ^ 2 := by
    have hq1 : (5 / 2 - (5 / 2 - s₁ * w₁ 2)) ^ 2 + ((4 * s₁ * w₁ 0) / 4) ^ 2 + ((4 * s₁ * w₁ 1) / 4) ^ 2 = s₁ ^ 2 := by
      have : (5 / 2 - (5 / 2 - s₁ * w₁ 2)) ^ 2 + ((4 * s₁ * w₁ 0) / 4) ^ 2 + ((4 * s₁ * w₁ 1) / 4) ^ 2 =
          s₁ ^ 2 * (w₁ 0 ^ 2 + w₁ 1 ^ 2 + w₁ 2 ^ 2) := by ring
      rw [this, hw1_sq, mul_one]
    have hq2 : (5 / 2 - (5 / 2 - s₂ * w₂ 2)) ^ 2 + ((4 * s₂ * w₂ 0) / 4) ^ 2 + ((4 * s₂ * w₂ 1) / 4) ^ 2 = s₂ ^ 2 := by
      have : (5 / 2 - (5 / 2 - s₂ * w₂ 2)) ^ 2 + ((4 * s₂ * w₂ 0) / 4) ^ 2 + ((4 * s₂ * w₂ 1) / 4) ^ 2 =
          s₂ ^ 2 * (w₂ 0 ^ 2 + w₂ 1 ^ 2 + w₂ 2 ^ 2) := by ring
      rw [this, hw2_sq, mul_one]
    rw [← hq1, ← hq2, h1, h2, h3]
  have hs_eq : s₁ = s₂ := by nlinarith
  have hv_eq : v₁ = v₂ := by
    ext i; fin_cases i
    · change v₁ 0 = v₂ 0; linarith
    · change v₁ 1 = v₂ 1
      have : (1 : ℝ) + (1 / 32 : ℝ) * v₁ 1 = 1 + (1 / 32 : ℝ) * v₂ 1 := hs_eq
      linarith
  have hw_eq : w₁ = w₂ := by
    ext i; fin_cases i
    · have : 4 * s₁ * w₁ 0 = 4 * s₁ * w₂ 0 := by rw [← hs_eq] at h2; exact h2
      exact mul_left_cancel₀ (by positivity) this
    · have : 4 * s₁ * w₁ 1 = 4 * s₁ * w₂ 1 := by rw [← hs_eq] at h3; exact h3
      exact mul_left_cancel₀ (by positivity) this
    · have : s₁ * w₁ 2 = s₁ * w₂ 2 := by rw [← hs_eq] at h1; linarith
      exact mul_left_cancel₀ hs1_pos.ne' this
  exact Prod.ext hw_eq hv_eq

/-- The canonical globally embedded smooth framed ellipsoid 2-sphere `modelEllipsoidSphere4D` in `ℝ⁴`. -/
def modelEllipsoidSphere4D : CInfFramedSphere Euc4 ∅ where
  framing := ⟨fun p => modelEllipsoidExt (p.1.1, p.2.1),
    contDiff_modelEllipsoidExt.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
  disjoint_K := Set.disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p _ q _ h => by
    have hp_mem : (p.1.1, p.2.1) ∈ SphereS2 ×ˢ ClosedD2 := ⟨p.1.2, p.2.2⟩
    have hq_mem : (q.1.1, q.2.1) ∈ SphereS2 ×ˢ ClosedD2 := ⟨q.1.2, q.2.2⟩
    have h' : modelEllipsoidExt (p.1.1, p.2.1) = modelEllipsoidExt (q.1.1, q.2.1) := h
    have hinj := modelEllipsoidExt_injOn hp_mem hq_mem h'
    exact Prod.ext (Subtype.ext (Prod.mk.inj hinj).1) (Subtype.ext (Prod.mk.inj hinj).2)⟩
  extMap := modelEllipsoidExt
  contMDiff_extMap := contDiff_modelEllipsoidExt.contMDiff
  extMap_eq := fun _ _ => rfl

lemma modelEllipsoidSphere4D_framing_inj :
    Function.Injective modelEllipsoidSphere4D.framing := fun p q h => by
  have hp_mem : (p.1.1, p.2.1) ∈ SphereS2 ×ˢ ClosedD2 := ⟨p.1.2, p.2.2⟩
  have hq_mem : (q.1.1, q.2.1) ∈ SphereS2 ×ˢ ClosedD2 := ⟨q.1.2, q.2.2⟩
  have h' : modelEllipsoidExt (p.1.1, p.2.1) = modelEllipsoidExt (q.1.1, q.2.1) := h
  have hinj := modelEllipsoidExt_injOn hp_mem hq_mem h'
  exact Prod.ext (Subtype.ext (Prod.mk.inj hinj).1) (Subtype.ext (Prod.mk.inj hinj).2)

/-- The ENTIRE framed ellipsoid tube `Set.range modelEllipsoidSphere4D.framing` is 100% DISJOINT
from `whitneyModelOuterCollar`! -/
theorem modelEllipsoidSphere4D_disjoint_outerCollar :
    Disjoint (Set.range modelEllipsoidSphere4D.framing) whitneyModelOuterCollar := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨w, v⟩, rfl⟩ ⟨⟨_, hx1_abs, hx23_le⟩, hx01_ge⟩
  simp only [modelEllipsoidSphere4D, modelEllipsoidExt, ContinuousMap.coe_mk, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hx1_abs hx23_le hx01_ge
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hv0_le : |v.1 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
  have hv1_le : |v.1 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
  set s : ℝ := 1 + (1 / 32 : ℝ) * v.1 1
  have hs_lo : 31 / 32 ≤ s := by have := (abs_le.mp hv1_le).1; dsimp only [s]; linarith
  have hs_hi : s ≤ 33 / 32 := by have := (abs_le.mp hv1_le).2; dsimp only [s]; linarith
  have hs2_ge : (31 / 32 : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
  have hw01_le : w.1 0 ^ 2 + w.1 1 ^ 2 ≤ 1 / 15 := by
    have h1 : 16 * s ^ 2 * (w.1 0 ^ 2 + w.1 1 ^ 2) ≤ 1 := by
      have : (4 * s * w.1 0) ^ 2 + (4 * s * w.1 1) ^ 2 = 16 * s ^ 2 * (w.1 0 ^ 2 + w.1 1 ^ 2) := by ring
      linarith
    have h15 : (15 : ℝ) ≤ 16 * s ^ 2 := by nlinarith [hs2_ge]
    nlinarith [sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
  have hw2_sq : 14 / 15 ≤ w.1 2 ^ 2 := by linarith
  by_cases hw2_pos : 0 ≤ w.1 2
  · have hw2_ge : 9 / 10 ≤ w.1 2 := by nlinarith only [hw2_sq, hw2_pos]
    have hw2_le1 : w.1 2 ≤ 1 := by
      have hsq1 : w.1 2 ^ 2 ≤ 1 := by nlinarith only [hw_sq, sq_nonneg (w.1 0), sq_nonneg (w.1 1)]
      nlinarith only [hsq1, hw2_pos]
    have h1_sub_w2 : 1 - w.1 2 ≤ 1 / 28 := by
      have hfac : (1 - w.1 2) * (1 + w.1 2) = w.1 0 ^ 2 + w.1 1 ^ 2 := by nlinarith only [hw_sq]
      nlinarith only [hfac, hw01_le, hw2_ge]
    have hdiff1 : |5 / 2 - s * w.1 2 - 3 / 2| ≤ 1 / 14 := by
      have hEq : 5 / 2 - s * w.1 2 - 3 / 2 = (1 - w.1 2) - (1 / 32 : ℝ) * v.1 1 * w.1 2 := by
        dsimp only [s]; ring
      rw [hEq, abs_le]
      have hv1_lo : -1 ≤ v.1 1 := (abs_le.mp hv1_le).1
      have hv1_hi : v.1 1 ≤ 1 := (abs_le.mp hv1_le).2
      have hprod_lo : -((1 / 32 : ℝ) * 1) ≤ (1 / 32 : ℝ) * v.1 1 * w.1 2 := by
        nlinarith only [hv1_lo, hw2_pos, hw2_le1]
      have hprod_hi : (1 / 32 : ℝ) * v.1 1 * w.1 2 ≤ (1 / 32 : ℝ) * 1 := by
        nlinarith only [hv1_hi, hw2_pos, hw2_le1]
      constructor <;> linarith only [h1_sub_w2, hw2_le1, hprod_lo, hprod_hi]
    have hdiff0 : ((1 / 32 : ℝ) * v.1 0) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by
      have hv0_lo : -1 ≤ v.1 0 := (abs_le.mp hv0_le).1
      have hv0_hi : v.1 0 ≤ 1 := (abs_le.mp hv0_le).2
      nlinarith only [hv0_lo, hv0_hi]
    have hdiff1_sq : (5 / 2 - s * w.1 2 - 3 / 2) ^ 2 ≤ (1 / 14 : ℝ) ^ 2 := by
      have hd1_lo := (abs_le.mp hdiff1).1
      have hd1_hi := (abs_le.mp hdiff1).2
      nlinarith only [hd1_lo, hd1_hi]
    linarith only [hx01_ge, hdiff0, hdiff1_sq]
  · push Not at hw2_pos
    have hw2_le : w.1 2 ≤ -(9 / 10 : ℝ) := by nlinarith only [hw2_sq, hw2_pos]
    have hx1_gt3 : 3 < 5 / 2 - s * w.1 2 := by nlinarith only [hs_lo, hw2_le]
    have hx1_le3 : 5 / 2 - s * w.1 2 ≤ 3 := (abs_le.mp hx1_abs).2
    linarith only [hx1_gt3, hx1_le3]

/-- The entire framed ellipsoid tube avoids the flat sheet `{x₁ = 1 ∧ x₂ = 0}` (`x₁ ≥ 47/32 > 1`). -/
theorem modelEllipsoidSphere4D_disjoint_sheetB :
    Disjoint (Set.range modelEllipsoidSphere4D.framing) {x : Euc4 | x 1 = 1 ∧ x 2 = 0} := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨w, v⟩, rfl⟩ ⟨hx1, _⟩
  simp only [modelEllipsoidSphere4D, modelEllipsoidExt, ContinuousMap.coe_mk, WithLp.ofLp_toLp,
    Matrix.cons_val_one, Matrix.cons_val_zero] at hx1
  have hw2_le1 : w.1 2 ≤ 1 := by
    have := PiLp.norm_apply_le w.1 (2 : Fin 3)
    rw [mem_sphere_zero_iff_norm.mp w.2, Real.norm_eq_abs] at this
    exact (abs_le.mp this).2
  have hv1_le : |v.1 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v.2)
  have hs_le : 1 + (1 / 32 : ℝ) * v.1 1 ≤ 33 / 32 := by have := (abs_le.mp hv1_le).2; linarith
  have hs_pos : 0 ≤ 1 + (1 / 32 : ℝ) * v.1 1 := by have := (abs_le.mp hv1_le).1; linarith
  nlinarith

/-- `modelEllipsoidSphere4D.core` meets the inner Whitney disc core `whitneyInnerParam (u, 0)` in
EXACTLY ONE point: `w = northPoleS2`, `u = 0`, at `(0, 3/2, 0, 0)`! -/
theorem modelEllipsoidSphere4D_inter_innerDisc_unique (w : SphereS2) (u : ClosedD2) :
    modelEllipsoidSphere4D.core w = whitneyInnerParam (u, ⟨0, mem_closedBall_self zero_le_one⟩) ↔
      w = northPoleS2 ∧ u = ⟨0, mem_closedBall_self zero_le_one⟩ := by
  constructor
  · intro hEq
    have h0 := congrArg (fun x : Euc4 => x 0) hEq
    have h1 := congrArg (fun x : Euc4 => x 1) hEq
    have h2 := congrArg (fun x : Euc4 => x 2) hEq
    have h3 := congrArg (fun x : Euc4 => x 3) hEq
    simp only [FramedImmersedSphere.core, modelEllipsoidSphere4D, modelEllipsoidExt, whitneyInnerParam,
      ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, mul_one] at h0 h1 h2 h3
    have hw0 : w.1 0 = 0 := by linarith
    have hw1 : w.1 1 = 0 := by linarith
    have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hu1_le : |u.1 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le u.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp u.2)
    have hw2_eq : w.1 2 = 1 := by
      have hsq1 : w.1 2 ^ 2 = 1 := by rw [hw0, hw1] at hw_sq; linarith
      rcases sq_eq_one_iff.mp hsq1 with h | h
      · exact h
      · exfalso; rw [h] at h1; linarith [(abs_le.mp hu1_le).2]
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · ext i; fin_cases i
      · exact hw0
      · exact hw1
      · exact hw2_eq
    · ext i; fin_cases i
      · change u.1 0 = 0; linarith
      · change u.1 1 = 0; rw [hw2_eq] at h1; linarith
  · rintro ⟨rfl, rfl⟩
    ext i; fin_cases i <;>
      simp [FramedImmersedSphere.core, modelEllipsoidSphere4D, modelEllipsoidExt, whitneyInnerParam, northPoleS2]
    norm_num

/-- `modelEllipsoidSphere4D.core` meets the extended parabolic arch `{x₁ = 2 - 2 x₀², x₃ = 0}` in
EXACTLY TWO points `(0, 2, ±2√3, 0)` (both strictly outside `whitneyModelOuterCollar`)! -/
theorem modelEllipsoidSphere4D_inter_archSheet_iff (w : SphereS2) (s t : ℝ) :
    modelEllipsoidSphere4D.core w = WithLp.toLp 2 ![s, 2 - 2 * s ^ 2, t, (0 : ℝ)] ↔
      s = 0 ∧ w.1 1 = 0 ∧ w.1 2 = 1 / 2 ∧
        ((w.1 0 = Real.sqrt 3 / 2 ∧ t = 2 * Real.sqrt 3) ∨
         (w.1 0 = -(Real.sqrt 3 / 2) ∧ t = -(2 * Real.sqrt 3))) := by
  have hw_sq : w.1 0 ^ 2 + w.1 1 ^ 2 + w.1 2 ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ => r ^ 2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  constructor
  · intro hEq
    have h0 := congrArg (fun x : Euc4 => x 0) hEq
    have h1 := congrArg (fun x : Euc4 => x 1) hEq
    have h2 := congrArg (fun x : Euc4 => x 2) hEq
    have h3 := congrArg (fun x : Euc4 => x 3) hEq
    simp only [FramedImmersedSphere.core, modelEllipsoidSphere4D, modelEllipsoidExt,
      ContinuousMap.coe_mk, WithLp.ofLp_toLp, PiLp.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, mul_one] at h0 h1 h2 h3
    have hs0 : s = 0 := h0.symm
    have hw1 : w.1 1 = 0 := by linarith
    have hw2 : w.1 2 = 1 / 2 := by rw [hs0] at h1; linarith
    have hw0_sq : w.1 0 ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      rw [hw1, hw2] at hw_sq; linarith
    refine ⟨hs0, hw1, hw2, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw0_sq with hpos | hneg
    · left; exact ⟨hpos, by rw [hpos] at h2; linarith⟩
    · right; exact ⟨hneg, by rw [hneg] at h2; linarith⟩
  · rintro ⟨rfl, hw1, hw2, (⟨hw0, rfl⟩ | ⟨hw0, rfl⟩)⟩
    · ext i; fin_cases i <;>
        simp [FramedImmersedSphere.core, modelEllipsoidSphere4D, modelEllipsoidExt, hw0, hw1, hw2] <;> ring
    · ext i; fin_cases i <;>
        simp [FramedImmersedSphere.core, modelEllipsoidSphere4D, modelEllipsoidExt, hw0, hw1, hw2] <;> ring

/-! ### Part 3B — Open-Neighborhood-Fixing Collar-Glued Simultaneous Whitney Moves -/

/-- **Open-Neighborhood-Fixing Collar-Glued Simultaneous Whitney Moves
(`simultaneous_whitney_openFix_of_collar_glued_flat_discs`)**:
Refines `ControlledHandleTrading5D.simultaneous_whitney_of_collar_glued_flat_discs` by using
`InvarianceOfDomain4D.isOpenEmbedding_of_continuous_injective_manifold` and returning an explicit
**OPEN** neighborhood `U_fix ⊇ Set.range p` (namely `(⋃ k, Set.range (col k).collarMap ∪ Set.range (W_int k).map)ᶜ`)
fixed pointwise at ALL times `t : unitInterval`!
Consequently, near every distinguished intersection point `p x`, the smooth transverse product
charts of `A (perm x)` and `B x` are preserved **IDENTICALLY** for `BKKPR20_Step5`! -/
theorem simultaneous_whitney_openFix_of_collar_glued_flat_discs
    {M ι₁ ι₂ κ : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M] [DecidableEq ι₂]
    {A : ι₂ → Set M} {B : ι₁ → Set M}
    (perm : ι₁ ≃ ι₂) (p : ι₁ → M)
    (hp_in : ∀ x, p x ∈ A (perm x) ∩ B x)
    {K_W : Set M}
    (hA_sub : ∀ y, A y ⊆ K_W) (hB_sub : ∀ x, B x ⊆ K_W)
    (b_int : κ → FramedDiskBoundary M K_W)
    (col : ∀ k : κ, WhitneyOuterCollarData (b_int k))
    (hCol_pw : Pairwise (Disjoint on fun k => Set.range (col k).collarMap))
    (hCol_lf : LocallyFinite (fun k => Set.range (col k).collarMap))
    (hCol_disj_p : ∀ k, Disjoint (Set.range (col k).collarMap) (Set.range p))
    (pairX : κ → ι₁) (pairY : κ → ι₂)
    (hCol_A : ∀ k, A (pairY k) ∩ Set.range (col k).collarMap =
      (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetA})
    (hCol_B : ∀ k, B (pairX k) ∩ Set.range (col k).collarMap =
      (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetB})
    (hCol_otherA : ∀ k y, y ≠ pairY k → Disjoint (A y) (Set.range (col k).collarMap))
    (hCol_otherB : ∀ k x, x ≠ pairX k → Disjoint (B x) (Set.range (col k).collarMap))
    (hExcess_cover : ∀ x y m, m ∈ A y ∩ B x → ¬ (perm x = y ∧ m = p x) →
      ∃ k, pairX k = x ∧ pairY k = y ∧ m ∈ Set.range (col k).collarMap)
    (W_int : ∀ k : κ, FlatFramedDiskEmbedding (b_int k))
    (hW_pw : Pairwise (Disjoint on fun k => Set.range (W_int k).map))
    (hW_lf : LocallyFinite (fun k => Set.range (W_int k).map)) :
    ∃ (U_fix : Set M) (F : GlobalIsotopy M),
      IsOpen U_fix ∧ Set.range p ⊆ U_fix ∧
      (∀ t m, m ∈ U_fix → F.homeo t m = m) ∧
      (∀ x y, ((F.homeo 1) '' A y) ∩ B x = if perm x = y then {p x} else ∅) := by
  classical
  have hIoD : ∀ (U : Set (Euc 4)), IsOpen U → ∀ f : U → M,
      Continuous f → Function.Injective f → Topology.IsOpenEmbedding f :=
    fun _ hU _ hf_cont hf_inj =>
      Poincare4DModern.DiffTop.isOpenEmbedding_of_continuous_injective_manifold hU hf_cont hf_inj
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace whitneyModelOuterCollar := isCompact_iff_compactSpace.mp
    (isCompact_whitneyModelBox.of_isClosed_subset isClosed_whitneyModelOuterCollar fun _ hx => hx.1)
  let K_box : κ → Set M := fun k => Set.range (col k).collarMap ∪ Set.range (W_int k).map
  have hK_lf : LocallyFinite K_box := fun m => by
    obtain ⟨V₁, hV₁, hf₁⟩ := hCol_lf m
    obtain ⟨V₂, hV₂, hf₂⟩ := hW_lf m
    refine ⟨V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, (hf₁.union hf₂).subset fun k ⟨z, hzK, hzV₁, hzV₂⟩ => ?_⟩
    rcases hzK with hC | hW
    · exact Or.inl ⟨z, hC, hzV₁⟩
    · exact Or.inr ⟨z, hW, hzV₂⟩
  have hK_closed_each : ∀ k : κ, IsClosed (K_box k) := fun k =>
    (isCompact_range (col k).continuous_collarMap).isClosed.union
      (isCompact_range (W_int k).isEmbedding.continuous).isClosed
  let U_fix : Set M := (⋃ k : κ, K_box k)ᶜ
  have hUfix_open : IsOpen U_fix := (hK_lf.isClosed_iUnion hK_closed_each).isOpen_compl
  have hp_sub_Ufix : Set.range p ⊆ U_fix := by
    rintro _ ⟨x, rfl⟩ hmem
    rcases mem_iUnion.mp hmem with ⟨k, hC | hW⟩
    · exact Set.disjoint_left.mp (hCol_disj_p k) hC ⟨x, rfl⟩
    · exact Set.disjoint_left.mp (W_int k).disjoint_obstacle hW (hB_sub x (hp_in x).2)
  have hbox_each : ∀ k : κ, ∃ (U_box : Set M) (F_box : GlobalIsotopy M),
      IsOpen U_box ∧ U_box ⊆ K_box k ∧
      (∀ t m, m ∉ U_box → F_box.homeo t m = m) ∧
      (∀ A' B' : Set M, A' ⊆ K_W → B' ⊆ K_W →
        A' ∩ Set.range (col k).collarMap =
          (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetA} →
        B' ∩ Set.range (col k).collarMap =
          (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetB} →
        ((F_box.homeo 1) '' A') ∩ B' = (A' ∩ B') \ Set.range (col k).collarMap) :=
    fun k => glueFlatInnerDiscToWhitneyBox hIoD (col k) (W_int k)
  choose U_box F_box hU_open hU_sub hF_fix hF_sep using hbox_each
  have hK_pw : Pairwise (Disjoint on K_box) := by
    intro k₁ k₂ hne
    refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨hCol_pw hne, ?_⟩,
      Set.disjoint_union_right.mpr ⟨?_, hW_pw hne⟩⟩
    · rw [Set.disjoint_left]
      rintro m ⟨z, rfl⟩ hmW₂
      by_cases hz : z.1 ∈ whitneyModelOuterOpen
      · exact Set.disjoint_left.mp (W_int k₂).disjoint_obstacle hmW₂ ((col k₁).outerOpen_subset_K ⟨z, hz, rfl⟩)
      · have hz_eq : z.1 0 ^ 2 + (z.1 1 - 3 / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 :=
          le_antisymm (le_of_not_gt fun h => hz ⟨z.2.1, h⟩) z.2.2
        have hz_in : z.1 ∈ Set.range whitneyInnerParam := by
          rw [whitneyInnerParam_range_eq]; exact ⟨z.2.1, hz_eq.le⟩
        rcases hz_in with ⟨p₀, hp₀⟩
        have hp_att : p₀ ∈ attachingRegion := (whitneyInnerParam_attaching_iff p₀).mpr (hp₀.symm ▸ hz_eq)
        have hmW₁ : (col k₁).collarMap z ∈ Set.range (W_int k₁).map := by
          have hsub : z = ⟨whitneyInnerParam p₀, whitneyInnerParam_mem_outerCollar_of_attaching ⟨p₀, hp_att⟩⟩ :=
            Subtype.ext hp₀.symm
          rw [hsub, ← (col k₁).agrees_b_int ⟨p₀, hp_att⟩, ← (W_int k₁).agrees_boundary ⟨p₀, hp_att⟩]
          exact ⟨p₀, rfl⟩
        exact Set.disjoint_left.mp (hW_pw hne) hmW₁ hmW₂
    · rw [Set.disjoint_left]
      rintro m hmW₁ ⟨z, rfl⟩
      by_cases hz : z.1 ∈ whitneyModelOuterOpen
      · exact Set.disjoint_left.mp (W_int k₁).disjoint_obstacle hmW₁ ((col k₂).outerOpen_subset_K ⟨z, hz, rfl⟩)
      · have hz_eq : z.1 0 ^ 2 + (z.1 1 - 3 / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 :=
          le_antisymm (le_of_not_gt fun h => hz ⟨z.2.1, h⟩) z.2.2
        have hz_in : z.1 ∈ Set.range whitneyInnerParam := by
          rw [whitneyInnerParam_range_eq]; exact ⟨z.2.1, hz_eq.le⟩
        rcases hz_in with ⟨p₀, hp₀⟩
        have hp_att : p₀ ∈ attachingRegion := (whitneyInnerParam_attaching_iff p₀).mpr (hp₀.symm ▸ hz_eq)
        have hmW₂ : (col k₂).collarMap z ∈ Set.range (W_int k₂).map := by
          have hsub : z = ⟨whitneyInnerParam p₀, whitneyInnerParam_mem_outerCollar_of_attaching ⟨p₀, hp_att⟩⟩ :=
            Subtype.ext hp₀.symm
          rw [hsub, ← (col k₂).agrees_b_int ⟨p₀, hp_att⟩, ← (W_int k₂).agrees_boundary ⟨p₀, hp_att⟩]
          exact ⟨p₀, rfl⟩
        exact Set.disjoint_left.mp (hW_pw hne) hmW₁ hmW₂
  have hU_pw : Pairwise (Disjoint on U_box) := fun k₁ k₂ hne => (hK_pw hne).mono (hU_sub k₁) (hU_sub k₂)
  let F : GlobalIsotopy M :=
    locallyFinitePasteGlobalIsotopy K_box U_box hK_lf hU_sub hU_pw F_box hF_fix
  have hF_fix_U : ∀ t m, m ∈ U_fix → F.homeo t m = m := fun t m hm =>
    locallyFinitePasteGlobalIsotopy_outside K_box U_box hK_lf hU_sub hU_pw F_box hF_fix t m
      (fun k hmU => hm (mem_iUnion.mpr ⟨k, hU_sub k hmU⟩))
  refine ⟨U_fix, F, hUfix_open, hp_sub_Ufix, hF_fix_U, fun x y => ?_⟩
  ext m
  constructor
  · rintro ⟨⟨a, haA, rfl⟩, hfaB⟩
    by_cases hex : ∃ k, a ∈ U_box k
    · rcases hex with ⟨k, haU⟩
      have hfa_eq : F.homeo 1 a = (F_box k).homeo 1 a :=
        locallyFinitePasteGlobalIsotopy_in K_box U_box hK_lf hU_sub hU_pw F_box hF_fix k 1 a haU
      have hfaU : (F_box k).homeo 1 a ∈ U_box k := by
        by_contra hnot
        have hfix := hF_fix k 1 ((F_box k).homeo 1 a) hnot
        have heq : (F_box k).homeo 1 a = a := ((F_box k).homeo 1).injective hfix
        rw [heq] at hnot
        exact hnot haU
      have haCol : a ∈ Set.range (col k).collarMap := by
        rcases hU_sub k haU with hC | hW
        · exact hC
        · exact False.elim (Set.disjoint_left.mp (W_int k).disjoint_obstacle hW (hA_sub y haA))
      have hfaCol : (F_box k).homeo 1 a ∈ Set.range (col k).collarMap := by
        rcases hU_sub k hfaU with hC | hW
        · exact hC
        · exact False.elim (Set.disjoint_left.mp (W_int k).disjoint_obstacle hW (hB_sub x (hfa_eq ▸ hfaB)))
      have hy_eq : y = pairY k := by
        by_contra hne; exact Set.disjoint_left.mp (hCol_otherA k y hne) haA haCol
      have hx_eq : x = pairX k := by
        by_contra hne; exact Set.disjoint_left.mp (hCol_otherB k x hne) (hfa_eq ▸ hfaB) hfaCol
      subst hy_eq; subst hx_eq
      have hmem : (F_box k).homeo 1 a ∈ ((F_box k).homeo 1 '' A (pairY k)) ∩ B (pairX k) :=
        ⟨⟨a, haA, rfl⟩, hfa_eq ▸ hfaB⟩
      rw [hF_sep k (A (pairY k)) (B (pairX k)) (hA_sub _) (hB_sub _) (hCol_A k) (hCol_B k)] at hmem
      exact False.elim (hmem.2 hfaCol)
    · push Not at hex
      have hfa_eq : F.homeo 1 a = a :=
        locallyFinitePasteGlobalIsotopy_outside K_box U_box hK_lf hU_sub hU_pw F_box hF_fix 1 a hex
      rw [hfa_eq] at hfaB ⊢
      by_cases hgood : perm x = y ∧ a = p x
      · rcases hgood with ⟨hxy, rfl⟩; simp [hxy]
      · obtain ⟨k, hkx, hky, haCol⟩ := hExcess_cover x y a ⟨haA, hfaB⟩ hgood
        subst hkx; subst hky
        have haU : a ∈ U_box k := by
          by_contra hnotU
          have hfix := hF_fix k 1 a hnotU
          have hmem : a ∈ ((F_box k).homeo 1 '' A (pairY k)) ∩ B (pairX k) :=
            ⟨⟨a, haA, hfix⟩, hfaB⟩
          rw [hF_sep k (A (pairY k)) (B (pairX k)) (hA_sub _) (hB_sub _) (hCol_A k) (hCol_B k)] at hmem
          exact hmem.2 haCol
        exact False.elim (hex k haU)
  · intro hm
    by_cases hxy : perm x = y
    · rw [ite_eq_left hxy, Set.mem_singleton_iff] at hm
      subst hm; subst hxy
      refine ⟨⟨p x, (hp_in x).1, hF_fix_U 1 (p x) (hp_sub_Ufix ⟨x, rfl⟩)⟩, (hp_in x).2⟩
    · rw [ite_eq_right hxy] at hm; exact False.elim hm

/-! ### Part 3C — BKKPR Steps 3–4 Master Input & Purely Topological Geometric Transversality -/

/-- **BKKPR Theorem 20.1 Steps 3–4 Assembly Input (`BKKPR20Step34Input`)**:
Combines:
- The framed belt/attaching 2-spheres `{S x, T y}`, thickened codim-3 collars `colTube k`, and
  framed geometric duals `{Ŝ x, T̂ y}` inside `S_sys : SphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) κ`,
- Tight ambient loop-filling `hfill_M` at `δ_tiny := chainControlRadius δ_det 4 _`,
- The collar-gluing data `col k : WhitneyOuterCollarData (b_int k)` covering all excess intersections
  between `S x` and `T y` outside `{p x}`,
- The smooth framed inner Whitney discs `discCInf k` and ellipsoid-tubed framed dual spheres
  `dualCInf k` in `M \ K_W` with their algebraic duality certificates, signs, and transverse charts! -/
structure BKKPR20Step34Input
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ_det : ControlRadius) (ι₁ ι₂ κ : Type) [DecidableEq ι₂] where
  continuous_r : Continuous r
  proper_r : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine)
  orient : SmoothOrientation4D M
  S_sys : SphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) κ
  hfill_M : ∀ γ : C(BoundaryS1, M),
    ∃ G : C(ClosedD2, M),
      (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
      ∀ u : ClosedD2, ∃ z : BoundaryS1,
        dist (r (G u)) (r (γ z)) < chainControlRadius δ_det 4 (by omega) (r (G u))
  perm : ι₁ ≃ ι₂
  p : ι₁ → M
  hp_in : ∀ x, p x ∈ Set.range (S_sys.sph (Sum.inr (perm x))).core ∩
                     Set.range (S_sys.sph (Sum.inl x)).core
  pairX : κ → ι₁
  pairY : κ → ι₂
  K_W : Set M
  b_int : κ → FramedDiskBoundary M K_W
  col : ∀ k : κ, WhitneyOuterCollarData (b_int k)
  K_W_eq : K_W = S_sys.ObsSph ∪
    ⋃ k : κ, (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelOuterOpen}
  col_range_eq : ∀ k : κ, Set.range (col k).collarMap = S_sys.colCore k
  col_disj_p : ∀ k : κ, Disjoint (Set.range (col k).collarMap) (Set.range p)
  col_A : ∀ k : κ, Set.range (S_sys.sph (Sum.inr (pairY k))).core ∩ Set.range (col k).collarMap =
    (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetA}
  col_B : ∀ k : κ, Set.range (S_sys.sph (Sum.inl (pairX k))).core ∩ Set.range (col k).collarMap =
    (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetB}
  col_otherA : ∀ k y, y ≠ pairY k →
    Disjoint (Set.range (S_sys.sph (Sum.inr y)).core) (Set.range (col k).collarMap)
  col_otherB : ∀ k x, x ≠ pairX k →
    Disjoint (Set.range (S_sys.sph (Sum.inl x)).core) (Set.range (col k).collarMap)
  excess_cover : ∀ x y m,
    m ∈ Set.range (S_sys.sph (Sum.inr y)).core ∩ Set.range (S_sys.sph (Sum.inl x)).core →
    ¬ (perm x = y ∧ m = p x) →
    ∃ k : κ, pairX k = x ∧ pairY k = y ∧ m ∈ Set.range (col k).collarMap
  discCInf : ∀ k : κ, CInfFramedDisc (b_int k)
  disc_small : ∀ k : κ, HasControlDiameter r δ_det (Set.range (discCInf k).framing)
  disc_bijective_fderiv : ∀ (k : κ) (q : StandardHandle),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((discCInf k).extMap (handleToEuc4 q)) ∘ (discCInf k).extMap)
        (handleToEuc4 q))
  disc_dp_open : ∀ (k : κ) (x y : ClosedD2), x ≠ y →
    (discCInf k).core x = (discCInf k).core y → (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  disc_finite_dp : ∀ k : κ,
    {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ (discCInf k).core q.1 = (discCInf k).core q.2}.Finite
  disc_disjoint_bdy_ne : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
    Disjoint (Set.range (discCInf k₁).framing) (Set.range (b_int k₂).map)
  disc_int_disjoint_bdy : ∀ k : κ,
    Disjoint ((discCInf k).framing '' handleInterior) (Set.range (b_int k).map)
  dualCInf : κ → CInfFramedSphere M K_W
  dual_small : ∀ k : κ, HasControlDiameter r δ_det (Set.range (dualCInf k).framing)
  dual_disjoint_bdy : ∀ k₁ k₂ : κ,
    Disjoint (Set.range (dualCInf k₁).framing) (Set.range (b_int k₂).map)
  dual_bijective_fderiv : ∀ (k : κ) (x : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((dualCInf k).framing (x, v)) ∘ sphereLocalFramedMap4D (dualCInf k) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  locally_finite : LocallyFinite (fun k : κ =>
    Set.range (discCInf k).framing ∪ Set.range (dualCInf k).framing)
  diag_dual : ∀ k : κ,
    SignedDeltaAlgebraicallyDual r δ_det (K_W ∪ ⋃ l : κ, Set.range (b_int l).map)
      (discCInf k).core (dualCInf k).core
  off_diag_trivial : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
    SignedDeltaAlgebraicallyTrivial r δ_det (K_W ∪ ⋃ l : κ, Set.range (b_int l).map)
      (discCInf k₁).core (dualCInf k₂).core
  dual_off_diag_trivial : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
    SignedDeltaAlgebraicallyTrivial r δ_det (K_W ∪ ⋃ l : κ, Set.range (b_int l).map)
      (dualCInf k₁).core (dualCInf k₂).core
  dual_self_trivial : ∀ k : κ,
    SignedSelfIntersectionTrivial r δ_det (K_W ∪ ⋃ l : κ, Set.range (b_int l).map)
      (dualCInf k).core
  diag_sign_eq : ∀ (k : κ) (q : (diag_dual k).points),
    signToInt ((diag_dual k).sign q) =
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
        (sphereLocalCoreMap4D (dualCInf k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)
  off_diag_sign_eq : ∀ (k₁ k₂ : κ) (hne : k₁ ≠ k₂) (q : (off_diag_trivial k₁ k₂ hne).points),
    signToInt ((off_diag_trivial k₁ k₂ hne).sign q) =
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
        (sphereLocalCoreMap4D (dualCInf k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)
  dual_off_diag_sign_eq : ∀ (k₁ k₂ : κ) (hne : k₁ ≠ k₂) (q : (dual_off_diag_trivial k₁ k₂ hne).points),
    signToInt ((dual_off_diag_trivial k₁ k₂ hne).sign q) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k₁) q.1.1)
        (sphereLocalCoreMap4D (dualCInf k₂) q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
  dual_self_sign_eq : ∀ (k : κ) (q : {q : SphereS2 × SphereS2 |
      q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2}),
    signToInt ((dual_self_trivial k).sign q) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k) q.1.1)
        (sphereLocalCoreMap4D (dualCInf k) q.1.2)
        (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)
  diag_charts : ∀ (k : κ) (q : (diag_dual k).points),
    SmoothTransverseChart r δ_det (K_W ∪ ⋃ l : κ, Set.range (b_int l).map)
      (Set.range (discCInf k).core) (Set.range (dualCInf k).core) ((discCInf k).core q.1.1)
  off_diag_charts : ∀ (k₁ k₂ : κ) (hne : k₁ ≠ k₂) (q : (off_diag_trivial k₁ k₂ hne).points),
    SmoothTransverseChart r δ_det (K_W ∪ ⋃ l : κ, Set.range (b_int l).map)
      (Set.range (discCInf k₁).core) (Set.range (dualCInf k₂).core) ((discCInf k₁).core q.1.1)
  dual_off_diag_charts : ∀ (k₁ k₂ : κ) (hne : k₁ ≠ k₂) (q : (dual_off_diag_trivial k₁ k₂ hne).points),
    SmoothTransverseChart r δ_det (K_W ∪ ⋃ l : κ, Set.range (b_int l).map)
      (Set.range (dualCInf k₁).core) (Set.range (dualCInf k₂).core) ((dualCInf k₁).core q.1.1)
  dual_self_charts : ∀ (k : κ) (q : {q : SphereS2 × SphereS2 |
      q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2}),
    SmoothTransverseChart r δ_det (K_W ∪ ⋃ l : κ, Set.range (b_int l).map)
      (Set.range (dualCInf k).core) (Set.range (dualCInf k).core) ((dualCInf k).core q.1.1)

lemma BKKPR20Step34Input.K_W_union_bdy_eq_ObsAll
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ κ : Type} [DecidableEq ι₂]
    (Inp : BKKPR20Step34Input r δ_det ι₁ ι₂ κ) :
    Inp.K_W ∪ ⋃ k : κ, Set.range (Inp.b_int k).map = Inp.S_sys.ObsAll := by
  ext m
  simp only [Inp.K_W_eq, SphereCollarDualSystem.ObsAll, SphereCollarDualSystem.ObsCol,
    mem_union, mem_iUnion]
  constructor
  · rintro ((hS | ⟨k, z, _, rfl⟩) | ⟨k, q, rfl⟩)
    · exact Or.inl hS
    · right; refine ⟨k, ?_⟩; rw [← Inp.col_range_eq k]; exact ⟨z, rfl⟩
    · right; refine ⟨k, ?_⟩; rw [← Inp.col_range_eq k, (Inp.col k).agrees_b_int q]; exact ⟨_, rfl⟩
  · rintro (hS | ⟨k, hk⟩)
    · exact Or.inl (Or.inl hS)
    · rw [← Inp.col_range_eq k] at hk
      rcases hk with ⟨z, rfl⟩
      by_cases hz : z.1 ∈ whitneyModelOuterOpen
      · exact Or.inl (Or.inr ⟨k, z, hz, rfl⟩)
      · right; refine ⟨k, ?_⟩
        have hz_eq : z.1 0 ^ 2 + (z.1 1 - 3 / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 :=
          le_antisymm (le_of_not_gt fun h => hz ⟨z.2.1, h⟩) z.2.2
        have hz_in : z.1 ∈ Set.range whitneyInnerParam := by
          rw [whitneyInnerParam_range_eq]; exact ⟨z.2.1, hz_eq.le⟩
        rcases hz_in with ⟨p₀, hp₀⟩
        have hp_att : p₀ ∈ attachingRegion := (whitneyInnerParam_attaching_iff p₀).mpr (hp₀.symm ▸ hz_eq)
        refine ⟨⟨p₀, hp_att⟩, ?_⟩
        rw [(Inp.col k).agrees_b_int ⟨p₀, hp_att⟩]
        congr 1; exact Subtype.ext hp₀

/-- **Unconditional `TwoScaleGenuineSmoothCInfDETInput` Assembly From `BKKPR20Step34Input`**:
Automatically discharges `isClosed_K_union_bdy`, `pairwise_disjoint_boundary`, `one_connected_all`,
AND universal `one_connected_compl_all` via Part 2B (`isDeltaEtaOneConnected_compl_spheres_and_collars_4d`)! -/
def mkTwoScaleGenuineSmoothCInfDETInput_of_bkkpr20_step34
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ κ : Type} [DecidableEq ι₂]
    (Inp : BKKPR20Step34Input r δ_det ι₁ ι₂ κ) :
    TwoScaleGenuineSmoothCInfDETInput r δ_det Inp.K_W κ where
  K_closed := Inp.S_sys.ObsSph
  isClosed_K_closed := Inp.S_sys.isClosed_ObsSph
  K_closed_subset := by rw [Inp.K_W_eq]; exact subset_union_left
  orient := Inp.orient
  proper_r := Inp.proper_r
  continuous_r := Inp.continuous_r
  boundary := Inp.b_int
  isClosed_K_union_bdy := by rw [Inp.K_W_union_bdy_eq_ObsAll]; exact Inp.S_sys.isClosed_ObsAll
  pairwise_disjoint_boundary := fun k₁ k₂ hne => by
    have hpw : Disjoint (Set.range (Inp.col k₁).collarMap) (Set.range (Inp.col k₂).collarMap) := by
      rw [Inp.col_range_eq k₁, Inp.col_range_eq k₂]
      exact (Inp.S_sys.colTube_pw hne).mono
        (fun _ ⟨p, _, hp⟩ => hp ▸ ⟨p, rfl⟩) (fun _ ⟨p, _, hp⟩ => hp ▸ ⟨p, rfl⟩)
    refine hpw.mono ?_ ?_
    · rintro _ ⟨q, rfl⟩; rw [(Inp.col k₁).agrees_b_int q]; exact ⟨_, rfl⟩
    · rintro _ ⟨q, rfl⟩; rw [(Inp.col k₂).agrees_b_int q]; exact ⟨_, rfl⟩
  one_connected_all := fun ρ hδρ γ hγ => by
    obtain ⟨G, hGb, hGnear⟩ := Inp.hfill_M γ
    refine ⟨G, hGb, hasControlDiameter_of_three_step_loopFill hγ fun u => ?_⟩
    obtain ⟨z, hz⟩ := hGnear u
    exact ⟨z, lt_of_lt_of_le hz ((chainControlRadius_le_self δ_det (by omega) _).trans (hδρ _))⟩
  one_connected_compl_all := fun ρ hδρ => by
    have h1c := isDeltaEtaOneConnected_compl_spheres_and_collars_4d Inp.continuous_r Inp.S_sys Inp.hfill_M ρ hδρ
    have hEq := Inp.K_W_union_bdy_eq_ObsAll
    let eSub : {y : M // y ∉ Inp.K_W ∪ ⋃ i : κ, Set.range (Inp.b_int i).map} ≃ₜ
               {y : M // y ∉ Inp.S_sys.ObsAll} :=
      Homeomorph.subtype (Homeomorph.refl M)
        (fun y => iff_of_eq (congrArg (fun T : Set M => y ∉ T) hEq))
    intro γ hγ
    let γ' : C(BoundaryS1, {y : M // y ∉ Inp.S_sys.ObsAll}) :=
      ⟨fun z => eSub (γ z), eSub.continuous.comp γ.continuous⟩
    have hγ' : HasControlDiameter (fun x : {y : M // y ∉ Inp.S_sys.ObsAll} => r x.1)
        (chainControlRadius ρ 2 (by omega)) (Set.range γ') := by
      rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
      exact hγ (γ z₁) ⟨z₁, rfl⟩ (γ z₂) ⟨z₂, rfl⟩
    obtain ⟨F', hF'_bdy, hF'_small⟩ := h1c γ' hγ'
    refine ⟨⟨fun u => eSub.symm (F' u), eSub.symm.continuous.comp F'.continuous⟩, fun z => ?_, ?_⟩
    · change eSub.symm (F' (boundaryS1ToD2 z)) = γ z
      rw [hF'_bdy z]; exact eSub.symm_apply_apply (γ z)
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      exact hF'_small (F' u) ⟨u, rfl⟩ (F' v) ⟨v, rfl⟩
  discCInf := Inp.discCInf
  disc_small := Inp.disc_small
  disc_bijective_fderiv := Inp.disc_bijective_fderiv
  disc_dp_open := Inp.disc_dp_open
  disc_finite_dp := Inp.disc_finite_dp
  disc_disjoint_bdy_ne := Inp.disc_disjoint_bdy_ne
  disc_int_disjoint_bdy := Inp.disc_int_disjoint_bdy
  dualCInf := Inp.dualCInf
  dual_small := Inp.dual_small
  dual_disjoint_bdy := Inp.dual_disjoint_bdy
  dual_bijective_fderiv := Inp.dual_bijective_fderiv
  locally_finite := Inp.locally_finite
  diag_dual := Inp.diag_dual
  off_diag_trivial := Inp.off_diag_trivial
  dual_off_diag_trivial := Inp.dual_off_diag_trivial
  dual_self_trivial := Inp.dual_self_trivial
  diag_sign_eq := Inp.diag_sign_eq
  off_diag_sign_eq := Inp.off_diag_sign_eq
  dual_off_diag_sign_eq := Inp.dual_off_diag_sign_eq
  dual_self_sign_eq := Inp.dual_self_sign_eq
  diag_charts := Inp.diag_charts
  off_diag_charts := Inp.off_diag_charts
  dual_off_diag_charts := Inp.dual_off_diag_charts
  dual_self_charts := Inp.dual_self_charts

/-- **HEADLINE BKKPR STEPS 3–4 THEOREM (`exists_geometric_transverse_isotopy_of_twoScaleDET`)**:
Given `hDET : TwoScaleGenuineSmoothCInfDETStatement` and a scale-parametric `BKKPR20Step34Input`
family (at ANY target `ε : ControlRadius`, yielding the required `δ_det`), invokes DET to obtain
locally flat framed inner Whitney discs `W_int k`, glues them via 4D Invariance of Domain to the
outer collars `col k`, and produces a **PURELY TOPOLOGICAL** global ambient isotopy
`F : GlobalIsotopy M` fixing an **OPEN** neighborhood `U_fix ⊇ Set.range p` pointwise at all times
and making `{S x}` and `{F.homeo 1 '' T y}` **GEOMETRICALLY TRANSVERSE**:
`∀ x y, ((F.homeo 1) '' T y) ∩ S x = if perm x = y then {p x} else ∅`!
ZERO `hB_charts`/`hA_charts`/`hexcess` hypotheses on the output of DET, and ZERO smooth structure
on the resulting collar-twisted 5-manifold `W'`! -/
theorem exists_geometric_transverse_isotopy_of_twoScaleDET
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det ε : ControlRadius} {ι₁ ι₂ κ : Type} [DecidableEq ι₂]
    (Inp : BKKPR20Step34Input r δ_det ι₁ ι₂ κ)
    (hDET_inst : Nonempty (FlatFramedDiskFamilyOutput r Inp.K_W κ Inp.b_int ε)) :
    ∃ (U_fix : Set M) (F : GlobalIsotopy M),
      IsOpen U_fix ∧ Set.range Inp.p ⊆ U_fix ∧
      (∀ t m, m ∈ U_fix → F.homeo t m = m) ∧
      (∀ x y, ((F.homeo 1) '' Set.range (Inp.S_sys.sph (Sum.inr y)).core) ∩
                Set.range (Inp.S_sys.sph (Sum.inl x)).core =
        if Inp.perm x = y then {Inp.p x} else ∅) := by
  obtain ⟨O⟩ := hDET_inst
  have hCol_pw : Pairwise (Disjoint on fun k => Set.range (Inp.col k).collarMap) := fun k₁ k₂ hne => by
    change Disjoint (Set.range (Inp.col k₁).collarMap) (Set.range (Inp.col k₂).collarMap)
    rw [Inp.col_range_eq k₁, Inp.col_range_eq k₂]
    exact (Inp.S_sys.colTube_pw hne).mono
      (fun _ ⟨q, _, hq⟩ => hq ▸ ⟨q, rfl⟩) (fun _ ⟨q, _, hq⟩ => hq ▸ ⟨q, rfl⟩)
  have hCol_lf : LocallyFinite (fun k => Set.range (Inp.col k).collarMap) :=
    Inp.S_sys.colTube_lf.subset fun k m hm => by
      rw [Inp.col_range_eq k] at hm; rcases hm with ⟨q, _, rfl⟩; exact ⟨q, rfl⟩
  have hA_sub : ∀ y, Set.range (Inp.S_sys.sph (Sum.inr y)).core ⊆ Inp.K_W := fun y m hm => by
    rw [Inp.K_W_eq]; exact Or.inl (mem_iUnion.mpr ⟨Sum.inr y, hm⟩)
  have hB_sub : ∀ x, Set.range (Inp.S_sys.sph (Sum.inl x)).core ⊆ Inp.K_W := fun x m hm => by
    rw [Inp.K_W_eq]; exact Or.inl (mem_iUnion.mpr ⟨Sum.inl x, hm⟩)
  exact simultaneous_whitney_openFix_of_collar_glued_flat_discs Inp.perm Inp.p Inp.hp_in
    hA_sub hB_sub Inp.b_int Inp.col hCol_pw hCol_lf Inp.col_disj_p Inp.pairX Inp.pairY
    Inp.col_A Inp.col_B Inp.col_otherA Inp.col_otherB Inp.excess_cover
    O.embedding O.pairwise_disjoint O.locally_finite

/-- Direct `TwoScaleGenuineSmoothCInfDETStatement`-driven wrapper selecting `δ_det` from `hDET`. -/
theorem exists_geometric_transverse_isotopy_from_DET_statement
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (ε : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι₁ ι₂ κ : Type} [DecidableEq ι₂]
    (buildInput : ∀ δ_det : ControlRadius,
      Σ (r : M → HalfLine), BKKPR20Step34Input r δ_det ι₁ ι₂ κ) :
    ∃ δ_det : ControlRadius,
      let Inp := (buildInput δ_det).2
      ∃ (U_fix : Set M) (F : GlobalIsotopy M),
        IsOpen U_fix ∧ Set.range Inp.p ⊆ U_fix ∧
        (∀ t m, m ∈ U_fix → F.homeo t m = m) ∧
        (∀ x y, ((F.homeo 1) '' Set.range (Inp.S_sys.sph (Sum.inr y)).core) ∩
                  Set.range (Inp.S_sys.sph (Sum.inl x)).core =
          if Inp.perm x = y then {Inp.p x} else ∅) := by
  obtain ⟨δ_det, hδ⟩ := hDET ε
  refine ⟨δ_det, ?_⟩
  exact exists_geometric_transverse_isotopy_of_twoScaleDET (buildInput δ_det).2
    (hδ (buildInput δ_det).1 (buildInput δ_det).2.K_W κ
      (mkTwoScaleGenuineSmoothCInfDETInput_of_bkkpr20_step34 (buildInput δ_det).2))

end Part3EllipsoidDualAndDETAssembly

/-! ## Part 4 — Concrete Non-Vacuity Witnesses on `ℝ⁴` -/

section Part4NonVacuity

/-- **Non-Vacuity Witness 1 (Zero-Sard Codimension-3 Collar Avoidance on `ℝ⁴`)**:
A concrete flat 2-disc `u ↦ (5 u₀, 3/2 + 5 u₁, 0, 0)` cutting straight through `whitneyModelOuterCollar`
(with boundary outside `whitneyModelBox`) is deformed rel boundary completely off `whitneyModelOuterCollar`
using ONLY `whitneyCollarTubeParam` and `exists_disc_avoid_codim3_circleTube_4d`! -/
theorem nonvacuity_avoid_whitneyModelOuterCollar_euc4 :
    let F₀ : C(ClosedD2, Euc 4) :=
      ⟨fun u => WithLp.toLp 2 ![5 * (u : Euc 2) 0, 3 / 2 + 5 * (u : Euc 2) 1, (0 : ℝ), (0 : ℝ)], by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)
        · exact continuous_const.add (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))
        · exact continuous_const
        · exact continuous_const⟩
    ∃ F' : C(ClosedD2, Euc 4),
      Disjoint (Set.range F') whitneyModelOuterCollar ∧
      (∀ z : BoundaryS1, F' (boundaryS1ToD2 z) = F₀ (boundaryS1ToD2 z)) := by
  intro F₀
  let Φ : BoundaryS1 × Q3Open (1 + 1 / 64) → Euc 4 := fun p => whitneyCollarTubeParam (p.1, p.2.1)
  have hCore_eq : Φ '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1} =
      whitneyModelOuterCollar := by
    rw [← whitneyCollarTubeParam_image_Q3Closed_one]
    ext x; constructor
    · rintro ⟨⟨θ, y⟩, hy, rfl⟩; exact ⟨(θ, y.1), ⟨mem_univ _, hy⟩, rfl⟩
    · rintro ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩
      exact ⟨(θ, ⟨y, lt_of_le_of_lt (show q3Gauge y ≤ 1 from hy) (by norm_num)⟩), hy, rfl⟩
  have hF₀_bdy : Disjoint (Set.range (fun z : BoundaryS1 => F₀ (boundaryS1ToD2 z)))
      (Φ '' {p : BoundaryS1 × Q3Open (1 + 1 / 64) | q3Gauge p.2.1 ≤ 1}) := by
    rw [hCore_eq, Set.disjoint_left]
    rintro _ ⟨z, rfl⟩ ⟨⟨h0, h1, _⟩, _⟩
    have h0b : |5 * (z : Euc 2) 0| ≤ 3 / 2 := h0
    have h1b : |3 / 2 + 5 * (z : Euc 2) 1| ≤ 3 := h1
    have hz_sq : (z : Euc 2) 0 ^ 2 + (z : Euc 2) 1 ^ 2 = 1 := by
      have h := congrArg (fun r : ℝ => r ^ 2) (norm_eq_one_of_boundaryS1 z)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have h0' : |(z : Euc 2) 0| ≤ 3 / 10 := by
      have h := abs_le.mp h0b; rw [abs_le]; constructor <;> linarith
    have h1' : |(z : Euc 2) 1| ≤ 9 / 10 := by
      have h := abs_le.mp h1b; rw [abs_le]; constructor <;> linarith
    nlinarith [(abs_le.mp h0').1, (abs_le.mp h0').2, (abs_le.mp h1').1, (abs_le.mp h1').2]
  obtain ⟨F', hF'_no, _, _, hF'_bdy⟩ :=
    exists_disc_avoid_codim3_circleTube_4d Φ isOpenEmbedding_whitneyCollarTubeParam F₀ hF₀_bdy
  exact ⟨F', hCore_eq ▸ hF'_no, hF'_bdy⟩

/-- **Non-Vacuity Witness 2 (`modelEllipsoidSphere4D` Exact Incidence & Disjointness on `ℝ⁴`)**:
Simultaneously witnesses:
1. `modelEllipsoidSphere4D` is globally embedded (`Function.Injective framing`) and completely
   disjoint from `whitneyModelOuterCollar` and `{x₁ = 1 ∧ x₂ = 0}`,
2. Meets `whitneyInnerParam` at the unique point `(0, 3/2, 0, 0)`,
3. Meets the extended arch `{x₁ = 2 - 2 x₀², x₃ = 0}` at BOTH opposite points `(0, 2, ±2√3, 0)`! -/
theorem nonvacuity_modelEllipsoidSphere4D_euc4 :
    Function.Injective modelEllipsoidSphere4D.framing ∧
    Disjoint (Set.range modelEllipsoidSphere4D.framing) whitneyModelOuterCollar ∧
    Disjoint (Set.range modelEllipsoidSphere4D.framing) {x : Euc4 | x 1 = 1 ∧ x 2 = 0} ∧
    modelEllipsoidSphere4D.core northPoleS2 = whitneyInnerParam (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩) ∧
    (∃ w : SphereS2, modelEllipsoidSphere4D.core w = WithLp.toLp 2 ![(0 : ℝ), 2, 2 * Real.sqrt 3, 0]) ∧
    (∃ w : SphereS2, modelEllipsoidSphere4D.core w = WithLp.toLp 2 ![(0 : ℝ), 2, -(2 * Real.sqrt 3), 0]) := by
  refine ⟨modelEllipsoidSphere4D_framing_inj, modelEllipsoidSphere4D_disjoint_outerCollar,
    modelEllipsoidSphere4D_disjoint_sheetB,
    (modelEllipsoidSphere4D_inter_innerDisc_unique northPoleS2 ⟨0, mem_closedBall_self zero_le_one⟩).mpr ⟨rfl, rfl⟩,
    ?_, ?_⟩
  · let w₁ : SphereS2 := ⟨WithLp.toLp 2 ![Real.sqrt 3 / 2, (0 : ℝ), 1 / 2], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![Real.sqrt 3 / 2, (0 : ℝ), 1 / 2] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sqrt 3 / 2, (0 : ℝ), 1 / 2] : Euc 3)]⟩
    refine ⟨w₁, ?_⟩
    have harch := (modelEllipsoidSphere4D_inter_archSheet_iff w₁ 0 (2 * Real.sqrt 3)).mpr
      ⟨rfl, by simp [w₁], by simp [w₁], Or.inl ⟨by simp [w₁], rfl⟩⟩
    simpa using harch
  · let w₂ : SphereS2 := ⟨WithLp.toLp 2 ![-(Real.sqrt 3 / 2), (0 : ℝ), 1 / 2], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![-(Real.sqrt 3 / 2), (0 : ℝ), 1 / 2] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [neg_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-(Real.sqrt 3 / 2), (0 : ℝ), 1 / 2] : Euc 3)]⟩
    refine ⟨w₂, ?_⟩
    have harch := (modelEllipsoidSphere4D_inter_archSheet_iff w₂ 0 (-(2 * Real.sqrt 3))).mpr
      ⟨rfl, by simp [w₂], by simp [w₂], Or.inr ⟨by simp [w₂], rfl⟩⟩
    simpa using harch

end Part4NonVacuity

end Poincare4DModern.Outer
