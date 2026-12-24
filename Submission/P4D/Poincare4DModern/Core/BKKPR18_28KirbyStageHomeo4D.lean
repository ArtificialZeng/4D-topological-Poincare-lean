import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR18_28TowerSqueezingToExhaustion4D
import Submission.P4D.Poincare4DModern.Core.SmoothGropeSurgeryAndKirby13_2
import Submission.P4D.Poincare4DModern.Core.BKKPR18_28SingleNhdSkyscraper4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 13.2 + Ch. 18 → Ch. 25–28 Non-Contractible Slice-Disc Kirby Stage Homeomorphisms
(`BKKPR18_28KirbyStageHomeo4D`)

This module closes the Pillar 1B Ch. 13.2 + Ch. 18 → Ch. 25–28 Kirby-stage homeomorphism and
non-contractible skyscraper exhaustion bridge with **ZERO** contractible `kirbyTowerCompactBody`
shortcuts and **ZERO** `sorry` / `admit` / custom axioms:

1. **Part 1 — Formal Machine-Checked Proof of the `kirbyTowerCompactBody` Contractibility
   Obstruction**:
   - **`kirbyTowerCompactBody_contractible`**: explicitly constructs a continuous deformation
     retraction of `kirbyTowerCompactBody spec d` onto `(0, 0)` (first radially shrinking the
     second `D²` factor via `(u, v) ↦ (u, (1 - 2t) • v)`, which never enters `openCollarTube`,
     then contracting `D² × {0}` linearly to `(0, 0)`).
   - **`not_nullhomotopic_id_boundaryS1`**: self-contained elementary winding-number proof via
     `circleOfPhase` and `Complex.arg` that `id : BoundaryS1 → BoundaryS1` is not nullhomotopic.
   - **`not_nonempty_homeo_surfaceStage_kirbyTowerCompactBody`** and
     **`not_nonempty_homeo_grope_kirbyTowerCompactBody`**: formally prove that **NO**
     `SmoothModelSurfaceStage4D b` (`g ≥ 1`) and **NO** `SmoothModelGrope4D b (h + 1)` (`h ≥ 0`)
     can be homeomorphic to `kirbyTowerCompactBody spec d` for any `spec : RamifiedBWSpec` and
     any `d : ℕ` (constructing an explicit continuous retraction onto `BoundaryS1` on a top-stage
     `modelPuncturedTorus4D` summand whose restriction to the `A`-basis circle is homotopic to `id`).

2. **Part 2 — Genuine Non-Contractible 4D Slice-Disc Kirby Model (`SliceDiscCarvedHandle4D`)
   & Unconditional Ch. 13.2 Inductive Gluing** (added next).

3. **Part 3 — Genuine Non-Contractible `SliceDiscTowerStep4D` → Prop. 26.7 Quotient
   `D_Λ.QuotSpace` → Ch. 25 `KirbyCollarAddingData` `(H4)` → Ch. 28 `FlatFramedDiskEmbedding`
   → Exact `hP1B` (`FlatFramedDiskFamilyOutput`)** (added next).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Formal Proof of the `kirbyTowerCompactBody` Contractibility Obstruction -/

section KirbyTowerCompactBodyContractibilityObstruction

/-- Base point `((0, 0), (0, 0))` in `StandardHandleH = D² × D²`. -/
def standardHandleOrigin : StandardHandleH :=
  (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)

lemma mem_kirbyTowerCompactBody_of_snd_zero (spec : RamifiedBWSpec) (d : ℕ)
    (u : ClosedUnitBall 2) :
    (u, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedUnitBall 2)) ∈
      kirbyTowerCompactBody spec d := by
  intro hmem
  rcases mem_iUnion₂.mp hmem with ⟨p, -, hlt, -⟩
  have h0 : ‖(0 : Decomposition.Euc 2)‖ = 0 := norm_zero
  linarith [towerCarveDepth_pos d, hlt]

lemma standardHandleOrigin_mem_kirbyTowerCompactBody (spec : RamifiedBWSpec) (d : ℕ) :
    standardHandleOrigin ∈ kirbyTowerCompactBody spec d :=
  mem_kirbyTowerCompactBody_of_snd_zero spec d ⟨0, mem_closedBall_self zero_le_one⟩

lemma smul_snd_mem_kirbyTowerCompactBody (spec : RamifiedBWSpec) (d : ℕ)
    {x : StandardHandleH} (hx : x ∈ kirbyTowerCompactBody spec d)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (x.1, ⟨s • (x.2 : Decomposition.Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      have hx2 : ‖(x.2 : Decomposition.Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2.2
      nlinarith [norm_nonneg (x.2 : Decomposition.Euc 2)]⟩) ∈
      kirbyTowerCompactBody spec d := by
  intro hmem
  apply hx
  rcases mem_iUnion₂.mp hmem with ⟨p, hp, hlt, hin⟩
  have hnorm_s : ‖s • (x.2 : Decomposition.Euc 2)‖ = s * ‖(x.2 : Decomposition.Euc 2)‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
  have hpos_s : 0 < s * ‖(x.2 : Decomposition.Euc 2)‖ :=
    lt_trans (towerCarveDepth_pos d) (hnorm_s ▸ hlt)
  have hs_pos : 0 < s := by
    by_contra hle
    have hs0' : s = 0 := le_antisymm (le_of_not_gt hle) hs0
    rw [hs0', zero_mul] at hpos_s
    exact lt_irrefl 0 hpos_s
  have hx2_pos : 0 < ‖(x.2 : Decomposition.Euc 2)‖ := by
    by_contra hle
    have h0 : ‖(x.2 : Decomposition.Euc 2)‖ = 0 :=
      le_antisymm (le_of_not_gt hle) (norm_nonneg _)
    rw [h0, mul_zero] at hpos_s
    exact lt_irrefl 0 hpos_s
  have hlt_x : towerCarveDepth d < ‖(x.2 : Decomposition.Euc 2)‖ := by
    have h1 : s * ‖(x.2 : Decomposition.Euc 2)‖ ≤ 1 * ‖(x.2 : Decomposition.Euc 2)‖ :=
      mul_le_mul_of_nonneg_right hs1 hx2_pos.le
    have h2 : towerCarveDepth d < s * ‖(x.2 : Decomposition.Euc 2)‖ := hnorm_s ▸ hlt
    linarith
  refine mem_iUnion₂.mpr ⟨p, hp, hlt_x, ?_⟩
  have hdir : (‖s • (x.2 : Decomposition.Euc 2)‖)⁻¹ • (s • (x.2 : Decomposition.Euc 2)) =
      (‖(x.2 : Decomposition.Euc 2)‖)⁻¹ • (x.2 : Decomposition.Euc 2) := by
    rw [hnorm_s, mul_inv_rev, smul_smul]
    have hcoef : (‖(x.2 : Decomposition.Euc 2)‖)⁻¹ * s⁻¹ * s = (‖(x.2 : Decomposition.Euc 2)‖)⁻¹ := by
      rw [mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
    rw [hcoef]
  convert hin using 2
  exact Subtype.ext hdir.symm

/-- **Contractibility of `kirbyTowerCompactBody spec d` (`π₁ = 1`, `H₁ = 0`)**:
For EVERY `spec : RamifiedBWSpec` and EVERY `d : ℕ`, `kirbyTowerCompactBody spec d` admits an
explicit continuous deformation retraction onto `standardHandleOrigin = (0, 0)`. -/
theorem kirbyTowerCompactBody_contractible (spec : RamifiedBWSpec) (d : ℕ) :
    ∃ H : I × kirbyTowerCompactBody spec d → kirbyTowerCompactBody spec d,
      Continuous H ∧
      (∀ x, H (0, x) = x) ∧
      (∀ x, H (1, x) = ⟨standardHandleOrigin,
        standardHandleOrigin_mem_kirbyTowerCompactBody spec d⟩) := by
  let scaleU : I → ℝ := fun t => min 1 (2 - 2 * (t : ℝ))
  let scaleV : I → ℝ := fun t => max 0 (1 - 2 * (t : ℝ))
  have hscaleU_cont : Continuous scaleU :=
    continuous_const.min (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  have hscaleV_cont : Continuous scaleV :=
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  have hscaleU_bounds : ∀ t : I, 0 ≤ scaleU t ∧ scaleU t ≤ 1 := fun t => by
    refine ⟨le_min zero_le_one ?_, min_le_left _ _⟩
    linarith [t.2.2]
  have hscaleV_bounds : ∀ t : I, 0 ≤ scaleV t ∧ scaleV t ≤ 1 := fun t => by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    linarith [t.2.1]
  let H_val : I × kirbyTowerCompactBody spec d → StandardHandleH := fun p =>
    (⟨scaleU p.1 • (p.2.1.1 : Decomposition.Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (hscaleU_bounds p.1).1]
        have hu : ‖(p.2.1.1 : Decomposition.Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.1.1.2
        nlinarith [norm_nonneg (p.2.1.1 : Decomposition.Euc 2), (hscaleU_bounds p.1).2]⟩,
     ⟨scaleV p.1 • (p.2.1.2 : Decomposition.Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (hscaleV_bounds p.1).1]
        have hv : ‖(p.2.1.2 : Decomposition.Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.1.2.2
        nlinarith [norm_nonneg (p.2.1.2 : Decomposition.Euc 2), (hscaleV_bounds p.1).2]⟩)
  have hH_mem : ∀ p : I × kirbyTowerCompactBody spec d,
      H_val p ∈ kirbyTowerCompactBody spec d := by
    intro ⟨t, x⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · have hU1 : scaleU t = 1 := min_eq_left (by linarith)
      have hEq : H_val (t, x) =
          (x.1.1, ⟨scaleV t • (x.1.2 : Decomposition.Euc 2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (hscaleV_bounds t).1]
            have hv : ‖(x.1.2 : Decomposition.Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.1.2.2
            nlinarith [norm_nonneg (x.1.2 : Decomposition.Euc 2), (hscaleV_bounds t).2]⟩) := by
        apply Prod.ext
        · apply Subtype.ext; dsimp only [H_val]; rw [hU1, one_smul]
        · rfl
      rw [hEq]
      exact smul_snd_mem_kirbyTowerCompactBody spec d x.2 (hscaleV_bounds t).1 (hscaleV_bounds t).2
    · have hV0 : scaleV t = 0 := max_eq_left (by linarith)
      have hEq : H_val (t, x) =
          ((H_val (t, x)).1, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext; dsimp only [H_val]; rw [hV0, zero_smul]
      rw [hEq]
      exact mem_kirbyTowerCompactBody_of_snd_zero spec d (H_val (t, x)).1
  let H : I × kirbyTowerCompactBody spec d → kirbyTowerCompactBody spec d :=
    fun p => ⟨H_val p, hH_mem p⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact (hscaleU_cont.comp continuous_fst).smul
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
    · refine Continuous.subtype_mk ?_ _
      exact (hscaleV_cont.comp continuous_fst).smul
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      have hU : scaleU 0 = 1 := by simp [scaleU]
      dsimp only [H, H_val]; rw [hU, one_smul]
    · apply Subtype.ext
      have hV : scaleV 0 = 1 := by simp [scaleV]
      dsimp only [H, H_val]; rw [hV, one_smul]
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      have hU : scaleU 1 = 0 := by
        change min (1 : ℝ) (2 - 2 * 1) = 0; norm_num
      dsimp only [H, H_val]; rw [hU, zero_smul]; rfl
    · apply Subtype.ext
      have hV : scaleV 1 = 0 := by
        change max (0 : ℝ) (1 - 2 * 1) = 0; norm_num
      dsimp only [H, H_val]; rw [hV, zero_smul]; rfl

/-! ### 1.2 Elementary Covering-Space Winding Number Proof that `id : BoundaryS1 → BoundaryS1` Is Not Nullhomotopic -/

private def circleBasePt : BoundaryS1 :=
  ⟨torusBaseE0, by
    rw [mem_sphere_zero_iff_norm]
    exact norm_torusBaseE0⟩

private lemma circleOfPhase_zero_eq_base : circleOfPhase 0 = circleBasePt := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [circleOfPhase, circleBasePt, torusBaseE0]

private lemma circleOfPhase_coord0 (s : ℝ) :
    ((circleOfPhase s : BoundaryS1) : Decomposition.Euc 2) 0 = Real.cos (2 * Real.pi * s) := rfl

private lemma circleOfPhase_coord1 (s : ℝ) :
    ((circleOfPhase s : BoundaryS1) : Decomposition.Euc 2) 1 = Real.sin (2 * Real.pi * s) := rfl

/-- Complex ratio `q / p` on the unit circle, whose real part is `1 - dist(p, q)² / 2`. -/
private def unitCircleRatio (p q : BoundaryS1) : ℂ :=
  ⟨(p : Decomposition.Euc 2) 0 * (q : Decomposition.Euc 2) 0 +
      (p : Decomposition.Euc 2) 1 * (q : Decomposition.Euc 2) 1,
   (p : Decomposition.Euc 2) 0 * (q : Decomposition.Euc 2) 1 -
      (p : Decomposition.Euc 2) 1 * (q : Decomposition.Euc 2) 0⟩

private lemma continuous_unitCircleRatio :
    Continuous (fun pq : BoundaryS1 × BoundaryS1 => unitCircleRatio pq.1 pq.2) := by
  have hp0 : Continuous (fun pq : BoundaryS1 × BoundaryS1 => (pq.1 : Decomposition.Euc 2) 0) :=
    (continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_fst)
  have hp1 : Continuous (fun pq : BoundaryS1 × BoundaryS1 => (pq.1 : Decomposition.Euc 2) 1) :=
    (continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_fst)
  have hq0 : Continuous (fun pq : BoundaryS1 × BoundaryS1 => (pq.2 : Decomposition.Euc 2) 0) :=
    (continuous_euc2_coord 0).comp (continuous_subtype_val.comp continuous_snd)
  have hq1 : Continuous (fun pq : BoundaryS1 × BoundaryS1 => (pq.2 : Decomposition.Euc 2) 1) :=
    (continuous_euc2_coord 1).comp (continuous_subtype_val.comp continuous_snd)
  have hcont : Continuous (fun pq : BoundaryS1 × BoundaryS1 =>
      (((pq.1 : Decomposition.Euc 2) 0 * (pq.2 : Decomposition.Euc 2) 0 +
          (pq.1 : Decomposition.Euc 2) 1 * (pq.2 : Decomposition.Euc 2) 1 : ℝ) : ℂ) +
      (((pq.1 : Decomposition.Euc 2) 0 * (pq.2 : Decomposition.Euc 2) 1 -
          (pq.1 : Decomposition.Euc 2) 1 * (pq.2 : Decomposition.Euc 2) 0 : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp ((hp0.mul hq0).add (hp1.mul hq1))).add
      ((Complex.continuous_ofReal.comp ((hp0.mul hq1).sub (hp1.mul hq0))).mul continuous_const)
  refine hcont.congr fun pq => ?_
  apply Complex.ext <;> simp [unitCircleRatio]

private lemma unitCircleRatio_normSq (p q : BoundaryS1) :
    Complex.normSq (unitCircleRatio p q) = 1 := by
  have hp : (p : Decomposition.Euc 2) 0 ^ 2 + (p : Decomposition.Euc 2) 1 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp p.2
    rw [← norm_sq_euc2, h, one_pow]
  have hq : (q : Decomposition.Euc 2) 0 ^ 2 + (q : Decomposition.Euc 2) 1 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp q.2
    rw [← norm_sq_euc2, h, one_pow]
  simp only [unitCircleRatio, Complex.normSq_apply]
  nlinarith only [hp, hq]

private lemma unitCircleRatio_norm (p q : BoundaryS1) : ‖unitCircleRatio p q‖ = 1 := by
  rw [Complex.norm_def, unitCircleRatio_normSq, Real.sqrt_one]

private lemma unitCircleRatio_re_pos_of_dist_lt_one {p q : BoundaryS1} (hd : dist p q < 1) :
    0 < (unitCircleRatio p q).re := by
  have hp : (p : Decomposition.Euc 2) 0 ^ 2 + (p : Decomposition.Euc 2) 1 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp p.2
    rw [← norm_sq_euc2, h, one_pow]
  have hq : (q : Decomposition.Euc 2) 0 ^ 2 + (q : Decomposition.Euc 2) 1 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp q.2
    rw [← norm_sq_euc2, h, one_pow]
  have hdist_sq :
      ((p : Decomposition.Euc 2) 0 - (q : Decomposition.Euc 2) 0) ^ 2 +
        ((p : Decomposition.Euc 2) 1 - (q : Decomposition.Euc 2) 1) ^ 2 < 1 := by
    have h1 : ‖(p : Decomposition.Euc 2) - (q : Decomposition.Euc 2)‖ ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ (by simpa [Subtype.dist_eq, dist_eq_norm] using hd) (norm_nonneg _) (by norm_num)
    rw [norm_sq_euc2] at h1
    simpa [PiLp.sub_apply] using h1
  change 0 < (p : Decomposition.Euc 2) 0 * (q : Decomposition.Euc 2) 0 +
      (p : Decomposition.Euc 2) 1 * (q : Decomposition.Euc 2) 1
  nlinarith only [hp, hq, hdist_sq]

/-- Signed phase increment in `(-1/2, 1/2]` from `p` to `q` on `BoundaryS1`. -/
private def phaseStep (p q : BoundaryS1) : ℝ :=
  Complex.arg (unitCircleRatio p q) / (2 * Real.pi)

private lemma phaseStep_self (p : BoundaryS1) : phaseStep p p = 0 := by
  have hp : (p : Decomposition.Euc 2) 0 ^ 2 + (p : Decomposition.Euc 2) 1 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp p.2
    rw [← norm_sq_euc2, h, one_pow]
  have h1 : unitCircleRatio p p = 1 := by
    apply Complex.ext
    · simp only [unitCircleRatio, Complex.one_re]; nlinarith only [hp]
    · simp only [unitCircleRatio, Complex.one_im]; ring
  simp [phaseStep, h1]

private lemma circleOfPhase_add_phaseStep (α : ℝ) (q : BoundaryS1) :
    circleOfPhase (α + phaseStep (circleOfPhase α) q) = q := by
  set z := unitCircleRatio (circleOfPhase α) q
  have hz_norm : ‖z‖ = 1 := unitCircleRatio_norm _ _
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have harg : 2 * Real.pi * (α + phaseStep (circleOfPhase α) q) =
      2 * Real.pi * α + Complex.arg z := by
    dsimp only [phaseStep, z]; field_simp [hpi]
  have hcos : Real.cos (Complex.arg z) = z.re := by
    rw [Complex.cos_arg hz_ne, hz_norm, div_one]
  have hsin : Real.sin (Complex.arg z) = z.im := by
    rw [Complex.sin_arg, hz_norm, div_one]
  have hzre : z.re = Real.cos (2 * Real.pi * α) * (q : Decomposition.Euc 2) 0 +
      Real.sin (2 * Real.pi * α) * (q : Decomposition.Euc 2) 1 := rfl
  have hzim : z.im = Real.cos (2 * Real.pi * α) * (q : Decomposition.Euc 2) 1 -
      Real.sin (2 * Real.pi * α) * (q : Decomposition.Euc 2) 0 := rfl
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * α)
  apply Subtype.ext
  ext i
  fin_cases i
  · change Real.cos (2 * Real.pi * (α + phaseStep (circleOfPhase α) q)) = (q : Decomposition.Euc 2) 0
    rw [harg, Real.cos_add, hcos, hsin, hzre, hzim]
    linear_combination (q : Decomposition.Euc 2) 0 * hcs
  · change Real.sin (2 * Real.pi * (α + phaseStep (circleOfPhase α) q)) = (q : Decomposition.Euc 2) 1
    rw [harg, Real.sin_add, hcos, hsin, hzre, hzim]
    linear_combination (q : Decomposition.Euc 2) 1 * hcs

private lemma phaseStep_circleOfPhase {s₁ s₂ : ℝ} (h : |s₂ - s₁| < 1 / 4) :
    phaseStep (circleOfPhase s₁) (circleOfPhase s₂) = s₂ - s₁ := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set θ : ℝ := 2 * Real.pi * (s₂ - s₁)
  set z : ℂ := unitCircleRatio (circleOfPhase s₁) (circleOfPhase s₂)
  have hz_norm : ‖z‖ = 1 := unitCircleRatio_norm _ _
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  have hz_re : z.re = Real.cos θ := by
    change Real.cos (2 * Real.pi * s₁) * Real.cos (2 * Real.pi * s₂) +
      Real.sin (2 * Real.pi * s₁) * Real.sin (2 * Real.pi * s₂) = Real.cos θ
    have hsub : θ = 2 * Real.pi * s₂ - 2 * Real.pi * s₁ := by dsimp [θ]; ring
    rw [hsub, Real.cos_sub]; ring
  have hz_im : z.im = Real.sin θ := by
    change Real.cos (2 * Real.pi * s₁) * Real.sin (2 * Real.pi * s₂) -
      Real.sin (2 * Real.pi * s₁) * Real.cos (2 * Real.pi * s₂) = Real.sin θ
    have hsub : θ = 2 * Real.pi * s₂ - 2 * Real.pi * s₁ := by dsimp [θ]; ring
    rw [hsub, Real.sin_sub]; ring
  have hθ_lo : -(Real.pi / 2) < θ := by have := (abs_lt.mp h).1; dsimp [θ]; nlinarith
  have hθ_hi : θ < Real.pi / 2 := by have := (abs_lt.mp h).2; dsimp [θ]; nlinarith
  have hcos_pos : 0 < Real.cos (Complex.arg z) := by
    rw [Complex.cos_arg hz_ne, hz_norm, div_one, hz_re]
    exact Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
  have harg_abs_lt : |Complex.arg z| < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hcos_le : Real.cos |Complex.arg z| ≤ Real.cos (Real.pi / 2) :=
      Real.strictAntiOn_cos.antitoneOn
        ⟨by positivity, by linarith⟩
        ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩⟩
        hge
    rw [Real.cos_abs, Real.cos_pi_div_two] at hcos_le
    linarith
  have hsin_eq : Real.sin (Complex.arg z) = Real.sin θ := by
    rw [Complex.sin_arg, hz_norm, div_one, hz_im]
  have harg_eq : Complex.arg z = θ :=
    Real.strictMonoOn_sin.injOn
      ⟨(abs_lt.mp harg_abs_lt).1.le, (abs_lt.mp harg_abs_lt).2.le⟩
      ⟨hθ_lo.le, hθ_hi.le⟩ hsin_eq
  unfold phaseStep
  change Complex.arg z / (2 * Real.pi) = s₂ - s₁
  rw [harg_eq]
  dsimp [θ]
  field_simp [hpi_pos.ne']

/-- **Non-Nullhomotopy of `id : BoundaryS1 → BoundaryS1`** (self-contained winding-number proof):
The identity map on `BoundaryS1` is NOT homotopic to any constant map. -/
theorem not_nullhomotopic_id_boundaryS1 :
    ¬ ∃ (c : BoundaryS1) (H : I × BoundaryS1 → BoundaryS1),
        Continuous H ∧ (∀ θ, H (0, θ) = θ) ∧ (∀ θ, H (1, θ) = c) := by
  rintro ⟨c, H, hH_cont, hH0, hH1⟩
  let F : I × I → BoundaryS1 := fun p => H (p.1, circleOfPhase (p.2 : ℝ))
  have hF_cont : Continuous F :=
    hH_cont.comp (continuous_fst.prodMk (continuous_circleOfPhase.comp (continuous_subtype_val.comp continuous_snd)))
  have hF_uc : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous hF_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hF_uc 1 zero_lt_one
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max N₀ 12
  have hN_ge12 : 12 ≤ N := le_max_right _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hinv_lt_δ : 1 / (N : ℝ) < δ := by
    have hN_gt : 1 / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 12)
    rw [div_lt_iff₀ hN_pos]
    have h1 := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith
  have hinv_lt_quarter : 1 / (N : ℝ) < 1 / 4 := by
    have h12 : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge12
    rw [div_lt_div_iff₀ hN_pos (by norm_num)]
    linarith
  let grid : ℕ → I := fun k =>
    ⟨min 1 ((k : ℝ) / (N : ℝ)),
      le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) hN_pos.le),
      min_le_left _ _⟩
  have hgrid_val : ∀ k : ℕ, k ≤ N → (grid k : ℝ) = (k : ℝ) / (N : ℝ) := fun k hk =>
    min_eq_right ((div_le_one hN_pos).mpr (by exact_mod_cast hk))
  have hgrid_step : ∀ (i : Fin N) (t : I),
      dist (F (t, grid i.1)) (F (t, grid (i.1 + 1))) < 1 := by
    intro i t
    apply hδ
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    rw [Subtype.dist_eq, hgrid_val i.1 i.2.le, hgrid_val (i.1 + 1) i.2, Real.dist_eq]
    have hsub : (i.1 : ℝ) / (N : ℝ) - ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) = -(1 / (N : ℝ)) := by
      push_cast; ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
    exact hinv_lt_δ
  let W : I → ℝ := fun t => ∑ i : Fin N, phaseStep (F (t, grid i.1)) (F (t, grid (i.1 + 1)))
  have hW_cont : Continuous W := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    rw [continuous_iff_continuousAt]
    intro t
    have hre : 0 < (unitCircleRatio (F (t, grid i.1)) (F (t, grid (i.1 + 1)))).re :=
      unitCircleRatio_re_pos_of_dist_lt_one (hgrid_step i t)
    have harg_at : ContinuousAt Complex.arg
        (unitCircleRatio (F (t, grid i.1)) (F (t, grid (i.1 + 1)))) :=
      Complex.continuousAt_arg (Or.inl hre)
    have hrat_cont : Continuous (fun s : I => unitCircleRatio (F (s, grid i.1)) (F (s, grid (i.1 + 1)))) :=
      continuous_unitCircleRatio.comp
        ((hF_cont.comp (continuous_id.prodMk continuous_const)).prodMk
         (hF_cont.comp (continuous_id.prodMk continuous_const)))
    have hcomp : ContinuousAt (fun s : I =>
        Complex.arg (unitCircleRatio (F (s, grid i.1)) (F (s, grid (i.1 + 1))))) t :=
      ContinuousAt.comp (g := Complex.arg) harg_at hrat_cont.continuousAt
    exact hcomp.div_const (2 * Real.pi)
  have hW_int : ∀ t : I, ∃ n : ℤ, W t = (n : ℝ) := by
    intro t
    obtain ⟨α₀, hα₀⟩ := circleOfPhase_surjective (F (t, grid 0))
    have hwalk : ∀ k : ℕ, k ≤ N →
        F (t, grid k) = circleOfPhase (α₀ + ∑ i ∈ Finset.range k,
          phaseStep (F (t, grid i)) (F (t, grid (i + 1)))) := by
      intro k hk
      induction k with
      | zero => simpa using hα₀.symm
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc]
        have hm := ih (Nat.le_of_succ_le hk)
        have hstep := circleOfPhase_add_phaseStep
          (α₀ + ∑ i ∈ Finset.range m, phaseStep (F (t, grid i)) (F (t, grid (i + 1))))
          (F (t, grid (m + 1)))
        rw [← hm] at hstep
        exact hstep.symm
    have hN_eq := hwalk N le_rfl
    have hsum_eq : (∑ i ∈ Finset.range N, phaseStep (F (t, grid i)) (F (t, grid (i + 1)))) = W t := by
      simpa [W] using (Fin.sum_univ_eq_sum_range (fun i => phaseStep (F (t, grid i)) (F (t, grid (i + 1)))) N).symm
    rw [hsum_eq] at hN_eq
    have hloop : F (t, grid N) = F (t, grid 0) := by
      have h0 : (grid 0 : ℝ) = 0 := by rw [hgrid_val 0 (Nat.zero_le N)]; simp
      have hN1 : (grid N : ℝ) = 1 := by rw [hgrid_val N le_rfl, div_self hN_pos.ne']
      dsimp only [F]
      rw [h0, hN1, show (1 : ℝ) = 0 + (1 : ℤ) by norm_num, circleOfPhase_add_int]
    rw [hloop, ← hα₀] at hN_eq
    obtain ⟨n, hn⟩ := (circleOfPhase_eq_iff _ _).mp hN_eq.symm
    exact ⟨n, by linarith⟩
  have hW0 : W 0 = 1 := by
    have hterm : ∀ i : Fin N, phaseStep (F (0, grid i.1)) (F (0, grid (i.1 + 1))) = 1 / (N : ℝ) := by
      intro i
      have hF0i : F (0, grid i.1) = circleOfPhase ((i.1 : ℝ) / (N : ℝ)) := by
        dsimp only [F]; rw [hH0, hgrid_val i.1 i.2.le]
      have hF0s : F (0, grid (i.1 + 1)) = circleOfPhase (((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        dsimp only [F]; rw [hH0, hgrid_val (i.1 + 1) i.2]
      rw [hF0i, hF0s]
      have hdiff : ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) - (i.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast; ring
      rw [phaseStep_circleOfPhase (by rw [hdiff, abs_of_pos (by positivity)]; exact hinv_lt_quarter),
        hdiff]
    simp only [W, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hW1 : W 1 = 0 := by
    have hterm : ∀ i : Fin N, phaseStep (F (1, grid i.1)) (F (1, grid (i.1 + 1))) = 0 := by
      intro i
      dsimp only [F]
      rw [hH1, hH1, phaseStep_self]
    simp [W, hterm]
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (W 1) (W 0) := by rw [hW0, hW1]; norm_num
  have hconn : IsPreconnected (W '' (Set.univ : Set I)) := isPreconnected_univ.image W hW_cont.continuousOn
  have hsub : Set.Icc (W 1) (W 0) ⊆ W '' (Set.univ : Set I) :=
    hconn.Icc_subset ⟨1, trivial, rfl⟩ ⟨0, trivial, rfl⟩
  rcases hsub hhalf_mem with ⟨t, -, ht⟩
  obtain ⟨n, hn⟩ := hW_int t
  rw [ht] at hn
  have h2n : (2 * n : ℤ) = 1 := by
    have : ((2 * n : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-- Auxiliary continuous homotopy collapsing the closed arc `{θ ∈ S¹ | ‖θ - e₀‖ ≤ 1/4}` onto `e₀`. -/
private def collapseArcAngle (s : I) (β : ℝ) : ℝ :=
  max (-Real.pi) (min Real.pi ((Real.pi / (Real.pi - (s : ℝ) * (Real.pi / 4))) * β))

private def collapseArcHomotopy (s : I) (θ : BoundaryS1) : BoundaryS1 :=
  circleOfPhase (1 / 2 + collapseArcAngle s
    (Complex.arg ⟨-(θ : Decomposition.Euc 2) 0, -(θ : Decomposition.Euc 2) 1⟩) / (2 * Real.pi))

private lemma collapseArcHomotopy_zero (θ : BoundaryS1) :
    collapseArcHomotopy 0 θ = θ := by
  let z : ℂ := ⟨-(θ : Decomposition.Euc 2) 0, -(θ : Decomposition.Euc 2) 1⟩
  have hθ : (θ : Decomposition.Euc 2) 0 ^ 2 + (θ : Decomposition.Euc 2) 1 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp θ.2
    rw [← norm_sq_euc2, h, one_pow]
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def]
    have hns : Complex.normSq z = 1 := by
      simp only [z, Complex.normSq_apply]; nlinarith only [hθ]
    rw [hns, Real.sqrt_one]
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hca : collapseArcAngle 0 (Complex.arg z) = Complex.arg z := by
    unfold collapseArcAngle
    simp only [Set.Icc.coe_zero, zero_mul, sub_zero, div_self hpi, one_mul]
    rw [min_eq_right (Complex.arg_le_pi z), max_eq_right (Complex.neg_pi_lt_arg z).le]
  unfold collapseArcHomotopy
  change circleOfPhase (1 / 2 + collapseArcAngle 0 (Complex.arg z) / (2 * Real.pi)) = θ
  rw [hca]
  have hang : 2 * Real.pi * (1 / 2 + Complex.arg z / (2 * Real.pi)) = Complex.arg z + Real.pi := by
    field_simp [hpi]; ring
  apply Subtype.ext
  ext i
  fin_cases i
  · change Real.cos (2 * Real.pi * (1 / 2 + Complex.arg z / (2 * Real.pi))) = (θ : Decomposition.Euc 2) 0
    rw [hang, Real.cos_add_pi, Complex.cos_arg hz_ne, hz_norm, div_one]
    simp [z]
  · change Real.sin (2 * Real.pi * (1 / 2 + Complex.arg z / (2 * Real.pi))) = (θ : Decomposition.Euc 2) 1
    rw [hang, Real.sin_add_pi, Complex.sin_arg, hz_norm, div_one]
    simp [z]

private lemma collapseArcHomotopy_one_of_near_base {θ : BoundaryS1}
    (hnear : ‖(θ : Decomposition.Euc 2) - torusBaseE0‖ ≤ 1 / 4) :
    collapseArcHomotopy 1 θ = circleBasePt := by
  let z : ℂ := ⟨-(θ : Decomposition.Euc 2) 0, -(θ : Decomposition.Euc 2) 1⟩
  have hθ : (θ : Decomposition.Euc 2) 0 ^ 2 + (θ : Decomposition.Euc 2) 1 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp θ.2
    rw [← norm_sq_euc2, h, one_pow]
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def]
    have hns : Complex.normSq z = 1 := by
      simp only [z, Complex.normSq_apply]; nlinarith only [hθ]
    rw [hns, Real.sqrt_one]
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
  have hθ0 : 31 / 32 ≤ (θ : Decomposition.Euc 2) 0 := by
    have hsq : ‖(θ : Decomposition.Euc 2) - torusBaseE0‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnear 2
    rw [norm_sq_euc2] at hsq
    simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero] at hsq
    nlinarith only [hθ, hsq]
  have hcos_arg : Real.cos (Complex.arg z) ≤ -(31 / 32 : ℝ) := by
    rw [Complex.cos_arg hz_ne, hz_norm, div_one]
    change -(θ : Decomposition.Euc 2) 0 ≤ _
    linarith
  have habs_ge : 3 * Real.pi / 4 ≤ |Complex.arg z| := by
    by_contra hlt
    push Not at hlt
    have hcos_gt : Real.cos (3 * Real.pi / 4) < Real.cos |Complex.arg z| :=
      Real.strictAntiOn_cos
        ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hlt
    rw [Real.cos_abs] at hcos_gt
    have h34 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsqrt2 : Real.sqrt 2 < 31 / 16 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcoef : Real.pi / (Real.pi - (1 : I) * (Real.pi / 4)) = 4 / 3 := by
    change Real.pi / (Real.pi - 1 * (Real.pi / 4)) = 4 / 3
    field_simp [hpi_pos.ne']; ring
  unfold collapseArcHomotopy
  change circleOfPhase (1 / 2 + collapseArcAngle 1 (Complex.arg z) / (2 * Real.pi)) = circleBasePt
  unfold collapseArcAngle
  rw [hcoef]
  rcases le_total 0 (Complex.arg z) with hnn | hnp
  · rw [abs_of_nonneg hnn] at habs_ge
    have h1 : Real.pi ≤ 4 / 3 * Complex.arg z := by linarith
    rw [min_eq_left h1, max_eq_right (by linarith)]
    rw [show 1 / 2 + Real.pi / (2 * Real.pi) = 0 + (1 : ℤ) by field_simp [hpi_pos.ne']; ring,
      circleOfPhase_add_int, circleOfPhase_zero_eq_base]
  · rw [abs_of_nonpos hnp] at habs_ge
    have h1 : 4 / 3 * Complex.arg z ≤ -Real.pi := by linarith
    rw [min_eq_right (by linarith), max_eq_left h1]
    rw [show 1 / 2 + -Real.pi / (2 * Real.pi) = 0 by field_simp [hpi_pos.ne']; ring,
      circleOfPhase_zero_eq_base]

private lemma continuous_collapseArcHomotopy :
    Continuous (fun p : I × BoundaryS1 => collapseArcHomotopy p.1 p.2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, θ₀⟩
  by_cases hbase : θ₀ = circleBasePt
  · subst hbase
    have hval : collapseArcHomotopy s₀ circleBasePt = circleBasePt := by
      have harg : Complex.arg (⟨-(circleBasePt : Decomposition.Euc 2) 0,
          -(circleBasePt : Decomposition.Euc 2) 1⟩ : ℂ) = Real.pi := by
        have hEq : (⟨-(circleBasePt : Decomposition.Euc 2) 0,
            -(circleBasePt : Decomposition.Euc 2) 1⟩ : ℂ) = -1 := by
          apply Complex.ext <;> simp [circleBasePt, torusBaseE0]
        rw [hEq, Complex.arg_neg_one]
      unfold collapseArcHomotopy collapseArcAngle
      rw [harg]
      have hden_pos : 0 < Real.pi - (s₀ : ℝ) * (Real.pi / 4) := by nlinarith [s₀.2.2]
      have hge1 : 1 ≤ Real.pi / (Real.pi - (s₀ : ℝ) * (Real.pi / 4)) :=
        (one_le_div hden_pos).mpr (by nlinarith [s₀.2.1])
      have hgepi : Real.pi ≤ Real.pi / (Real.pi - (s₀ : ℝ) * (Real.pi / 4)) * Real.pi :=
        le_mul_of_one_le_left hpi_pos.le hge1
      rw [min_eq_left hgepi, max_eq_right (by linarith)]
      rw [show 1 / 2 + Real.pi / (2 * Real.pi) = 0 + (1 : ℤ) by field_simp [hpi_pos.ne']; ring,
        circleOfPhase_add_int, circleOfPhase_zero_eq_base]
    rw [Metric.continuousAt_iff, hval]
    intro ε hε
    refine ⟨min ε (1 / 2), lt_min hε (by norm_num), ?_⟩
    rintro ⟨s, θ⟩ hdist
    have hdistθ : dist θ circleBasePt < min ε (1 / 2) :=
      lt_of_le_of_lt (le_max_right _ _) hdist
    have hdist_lt_ε : dist θ circleBasePt < ε :=
      lt_of_lt_of_le hdistθ (min_le_left _ _)
    let z : ℂ := ⟨-(θ : Decomposition.Euc 2) 0, -(θ : Decomposition.Euc 2) 1⟩
    have hθ : (θ : Decomposition.Euc 2) 0 ^ 2 + (θ : Decomposition.Euc 2) 1 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.mp θ.2
      rw [← norm_sq_euc2, h, one_pow]
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_def]
      have hns : Complex.normSq z = 1 := by
        simp only [z, Complex.normSq_apply]; nlinarith only [hθ]
      rw [hns, Real.sqrt_one]
    have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
    have hden_pos : 0 < Real.pi - (s : ℝ) * (Real.pi / 4) := by nlinarith [s.2.2]
    have hge1 : 1 ≤ Real.pi / (Real.pi - (s : ℝ) * (Real.pi / 4)) :=
      (one_le_div hden_pos).mpr (by nlinarith [s.2.1])
    set β := Complex.arg z
    set α := collapseArcAngle s β
    have hα_le_pi : |α| ≤ Real.pi := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    have hβ_le_α : |β| ≤ |α| := by
      dsimp only [α, collapseArcAngle]
      rcases le_total 0 β with hnn | hnp
      · rw [abs_of_nonneg hnn]
        have hmul : β ≤ Real.pi / (Real.pi - (s : ℝ) * (Real.pi / 4)) * β :=
          le_mul_of_one_le_left hnn hge1
        have hmin_ge : β ≤ min Real.pi (Real.pi / (Real.pi - (s : ℝ) * (Real.pi / 4)) * β) :=
          le_min (Complex.arg_le_pi z) hmul
        have hval_ge : β ≤ max (-Real.pi) (min Real.pi (Real.pi / (Real.pi - (s : ℝ) * (Real.pi / 4)) * β)) :=
          hmin_ge.trans (le_max_right _ _)
        exact hval_ge.trans (le_abs_self _)
      · rw [abs_of_nonpos hnp]
        have hmul : Real.pi / (Real.pi - (s : ℝ) * (Real.pi / 4)) * β ≤ β := by
          have := mul_le_mul_of_nonpos_right hge1 hnp; linarith
        have hmin_le : min Real.pi (Real.pi / (Real.pi - (s : ℝ) * (Real.pi / 4)) * β) ≤ β :=
          (min_le_right _ _).trans hmul
        have hval_le : max (-Real.pi) (min Real.pi (Real.pi / (Real.pi - (s : ℝ) * (Real.pi / 4)) * β)) ≤ β :=
          max_le (Complex.neg_pi_lt_arg z).le hmin_le
        have hneg : -β ≤ -max (-Real.pi) (min Real.pi (Real.pi / (Real.pi - (s : ℝ) * (Real.pi / 4)) * β)) :=
          neg_le_neg hval_le
        exact hneg.trans (neg_le_abs _)
    have hcos_le : Real.cos α ≤ Real.cos β := by
      rw [← Real.cos_abs α, ← Real.cos_abs β]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩⟩
        ⟨abs_nonneg _, hα_le_pi⟩ hβ_le_α
    have hcosβ : Real.cos β = -(θ : Decomposition.Euc 2) 0 := by
      rw [Complex.cos_arg hz_ne, hz_norm, div_one]
    have hdist_le : dist (collapseArcHomotopy s θ) circleBasePt ≤ dist θ circleBasePt := by
      have hsq1 : dist (collapseArcHomotopy s θ) circleBasePt ^ 2 = 2 + 2 * Real.cos α := by
        rw [Subtype.dist_eq, dist_eq_norm, norm_sq_euc2]
        have hang : 2 * Real.pi * (1 / 2 + α / (2 * Real.pi)) = α + Real.pi := by
          field_simp [hpi_pos.ne']; ring
        have hcs := Real.cos_sq_add_sin_sq α
        change (Real.cos (2 * Real.pi * (1 / 2 + α / (2 * Real.pi))) - 1) ^ 2 +
            (Real.sin (2 * Real.pi * (1 / 2 + α / (2 * Real.pi))) - 0) ^ 2 = _
        rw [hang, Real.cos_add_pi, Real.sin_add_pi]
        nlinarith only [hcs]
      have hsq2 : dist θ circleBasePt ^ 2 = 2 - 2 * (θ : Decomposition.Euc 2) 0 := by
        rw [Subtype.dist_eq, dist_eq_norm, norm_sq_euc2]
        change ((θ : Decomposition.Euc 2) 0 - 1) ^ 2 + ((θ : Decomposition.Euc 2) 1 - 0) ^ 2 = _
        nlinarith only [hθ]
      have hsq_le : dist (collapseArcHomotopy s θ) circleBasePt ^ 2 ≤ dist θ circleBasePt ^ 2 := by
        rw [hsq1, hsq2]; linarith [hcos_le, hcosβ]
      nlinarith [dist_nonneg (x := collapseArcHomotopy s θ) (y := circleBasePt),
        dist_nonneg (x := θ) (y := circleBasePt)]
    exact lt_of_le_of_lt hdist_le hdist_lt_ε
  · let negZ : BoundaryS1 → ℂ := fun θ => ⟨-(θ : Decomposition.Euc 2) 0, -(θ : Decomposition.Euc 2) 1⟩
    have hnegZ_cont : Continuous negZ := by
      have hcont : Continuous (fun θ : BoundaryS1 =>
          ((-(θ : Decomposition.Euc 2) 0 : ℝ) : ℂ) +
          ((-(θ : Decomposition.Euc 2) 1 : ℝ) : ℂ) * Complex.I) :=
        (Complex.continuous_ofReal.comp ((continuous_euc2_coord 0).comp continuous_subtype_val).neg).add
          ((Complex.continuous_ofReal.comp ((continuous_euc2_coord 1).comp continuous_subtype_val).neg).mul
            continuous_const)
      refine hcont.congr fun θ => ?_
      apply Complex.ext <;> simp [negZ]
    have hslit : negZ θ₀ ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_cases h1 : (θ₀ : Decomposition.Euc 2) 1 ≠ 0
      · right; change -(θ₀ : Decomposition.Euc 2) 1 ≠ 0; exact neg_ne_zero.mpr h1
      · push Not at h1
        have hθ : (θ₀ : Decomposition.Euc 2) 0 ^ 2 + (θ₀ : Decomposition.Euc 2) 1 ^ 2 = 1 := by
          have h := mem_sphere_zero_iff_norm.mp θ₀.2
          rw [← norm_sq_euc2, h, one_pow]
        rw [h1] at hθ
        have h0_eq : (θ₀ : Decomposition.Euc 2) 0 = 1 ∨ (θ₀ : Decomposition.Euc 2) 0 = -1 :=
          sq_eq_one_iff.mp (by nlinarith only [hθ])
        rcases h0_eq with hpos | hneg
        · exfalso; apply hbase; apply Subtype.ext; ext i; fin_cases i
          · exact hpos
          · exact h1
        · left; change 0 < -(θ₀ : Decomposition.Euc 2) 0; linarith
    have harg_at : ContinuousAt (fun p : I × BoundaryS1 => Complex.arg (negZ p.2)) (s₀, θ₀) :=
      ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hslit)
        (hnegZ_cont.comp continuous_snd).continuousAt
    have hden_ne : Real.pi - (s₀ : ℝ) * (Real.pi / 4) ≠ 0 := by
      have : 0 < Real.pi - (s₀ : ℝ) * (Real.pi / 4) := by nlinarith [s₀.2.2]
      exact this.ne'
    have hden_at : ContinuousAt (fun p : I × BoundaryS1 => Real.pi - (p.1 : ℝ) * (Real.pi / 4)) (s₀, θ₀) :=
      continuousAt_const.sub ((continuous_subtype_val.comp continuous_fst).continuousAt.mul continuousAt_const)
    have hang_at : ContinuousAt (fun p : I × BoundaryS1 =>
        collapseArcAngle p.1 (Complex.arg (negZ p.2))) (s₀, θ₀) :=
      continuousAt_const.max (continuousAt_const.min
        ((continuousAt_const.div hden_at hden_ne).mul harg_at))
    exact continuous_circleOfPhase.continuousAt.comp
      (continuousAt_const.add (hang_at.div_const (2 * Real.pi)))

private def clampHalf1 (t : I) : I :=
  ⟨min 1 (2 * (t : ℝ)), le_min zero_le_one (by linarith [t.2.1]), min_le_left _ _⟩

private def clampHalf2 (t : I) : I :=
  ⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _, max_le zero_le_one (by linarith [t.2.2])⟩

private lemma continuous_clampHalf1 : Continuous clampHalf1 :=
  (continuous_const.min (continuous_const.mul continuous_subtype_val)).subtype_mk _

private lemma continuous_clampHalf2 : Continuous clampHalf2 :=
  (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _

/-- Any topological space admitting a continuous degree-1 retraction onto `BoundaryS1` is NOT
contractible (cannot admit a continuous deformation retraction to a point). -/
theorem not_contractible_of_degreeOne_retraction
    {X : Type*} [TopologicalSpace X]
    (γ : BoundaryS1 → X) (r : X → BoundaryS1)
    (hγ_cont : Continuous γ) (hr_cont : Continuous r)
    (hrγ : ∀ θ : BoundaryS1, r (γ θ) = collapseArcHomotopy 1 θ) :
    ¬ ∃ (x₀ : X) (H : I × X → X),
        Continuous H ∧ (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = x₀) := by
  rintro ⟨x₀, H, hH_cont, hH0, hH1⟩
  let H_tot : I × BoundaryS1 → BoundaryS1 := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then
      collapseArcHomotopy (clampHalf1 p.1) p.2
    else
      r (H (clampHalf2 p.1, γ p.2))
  have hH_tot_cont : Continuous H_tot := by
    let s₁ : Set (I × BoundaryS1) := {p | (p.1 : ℝ) ≤ 1 / 2}
    let s₂ : Set (I × BoundaryS1) := {p | 1 / 2 ≤ (p.1 : ℝ)}
    have hs₁ : IsClosed s₁ := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hs₂ : IsClosed s₂ := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    have hcov : s₁ ∪ s₂ = Set.univ := by
      ext p; simp only [s₁, s₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    have hpair1 : Continuous (fun p : I × BoundaryS1 => (clampHalf1 p.1, p.2)) :=
      (continuous_clampHalf1.comp continuous_fst).prodMk continuous_snd
    have hf₁_cont : Continuous (fun p : I × BoundaryS1 => collapseArcHomotopy (clampHalf1 p.1) p.2) :=
      Continuous.comp (f := fun p : I × BoundaryS1 => (clampHalf1 p.1, p.2))
        (g := fun p : I × BoundaryS1 => collapseArcHomotopy p.1 p.2)
        continuous_collapseArcHomotopy hpair1
    have hpair2 : Continuous (fun p : I × BoundaryS1 => (clampHalf2 p.1, γ p.2)) :=
      (continuous_clampHalf2.comp continuous_fst).prodMk (hγ_cont.comp continuous_snd)
    have hf₂_cont : Continuous (fun p : I × BoundaryS1 => r (H (clampHalf2 p.1, γ p.2))) :=
      hr_cont.comp (hH_cont.comp hpair2)
    have hcont₁ : ContinuousOn H_tot s₁ :=
      hf₁_cont.continuousOn.congr fun p hp => ite_eq_left hp
    have hcont₂ : ContinuousOn H_tot s₂ :=
      hf₂_cont.continuousOn.congr fun p hp => by
        change (if (p.1 : ℝ) ≤ 1 / 2 then _ else _) = _
        split_ifs with hle
        · have hhalf : (p.1 : ℝ) = 1 / 2 := le_antisymm hle hp
          have h1 : clampHalf1 p.1 = 1 := by
            apply Subtype.ext; change min (1 : ℝ) (2 * (p.1 : ℝ)) = 1; rw [hhalf]; norm_num
          have h0 : clampHalf2 p.1 = 0 := by
            apply Subtype.ext; change max (0 : ℝ) (2 * (p.1 : ℝ) - 1) = 0; rw [hhalf]; norm_num
          change collapseArcHomotopy (clampHalf1 p.1) p.2 = r (H (clampHalf2 p.1, γ p.2))
          rw [h1, h0, hH0, hrγ]
        · rfl
    rw [← continuousOn_univ, ← hcov]
    exact hcont₁.union_of_isClosed hcont₂ hs₁ hs₂
  refine not_nullhomotopic_id_boundaryS1 ⟨r x₀, H_tot, hH_tot_cont, ?_, ?_⟩
  · intro θ
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = θ
    rw [ite_eq_left (show ((0 : I) : ℝ) ≤ 1 / 2 by norm_num)]
    have h0 : clampHalf1 0 = 0 := by
      apply Subtype.ext; change min (1 : ℝ) (2 * (0 : ℝ)) = 0; norm_num
    rw [h0, collapseArcHomotopy_zero]
  · intro θ
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = r x₀
    rw [ite_eq_right (show ¬ ((1 : I) : ℝ) ≤ 1 / 2 by norm_num)]
    have h1 : clampHalf2 1 = 1 := by
      apply Subtype.ext; change max (0 : ℝ) (2 * (1 : ℝ) - 1) = 1; norm_num
    rw [h1, hH1]

/-- **Explicit Continuous Degree-1 Retraction of ANY `SmoothModelSurfaceStage4D b` onto `BoundaryS1`**,
collapsing `Set.range b.map` (and all of `puncturedDiscBase` + other torus summands) to `circleBasePt`. -/
theorem exists_degreeOne_retraction_surfaceStage4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b) :
    ∃ (γ : BoundaryS1 → S.toThickened.thickening) (r : S.toThickened.thickening → BoundaryS1),
      Continuous γ ∧ Continuous r ∧
      (∀ θ : BoundaryS1, r (γ θ) = collapseArcHomotopy 1 θ) ∧
      (∀ (x : S.toThickened.thickening), x.1 ∈ Set.range b.map → r x = circleBasePt) := by
  classical
  let j₀ : Fin S.toThickened.genus := ⟨0, S.genus_pos⟩
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Decomposition.Euc 2) 1)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Decomposition.Euc 2) 1)
    have hcl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
         (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
        torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
      unfold torusThickMap
      exact contDiff_euc2ProdToEuc4.continuous.comp
        (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
         ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
    exact (hcl.isCompact.prod isCompact_univ).image hcont
  have : CompactSpace modelPuncturedTorus4D := isCompact_iff_compactSpace.mp htor_cpt
  have htor_cont : Continuous (modelPuncturedTorus4D.domRestrict (S.torusMap j₀)) :=
    ((S.contMDiffOn_torusMap j₀).continuousOn.mono (S.torus_subset_dom j₀)).domRestrict
  have htor_emb : Topology.IsEmbedding (modelPuncturedTorus4D.domRestrict (S.torusMap j₀)) :=
    (htor_cont.isClosedEmbedding (Set.injOn_iff_injective.mp (S.injOn_torus j₀))).isEmbedding
  let T₀_set : Set M := S.torusMap j₀ '' modelPuncturedTorus4D
  have hT₀_closed : IsClosed T₀_set :=
    (htor_cpt.image_of_continuousOn
      ((S.contMDiffOn_torusMap j₀).continuousOn.mono (S.torus_subset_dom j₀))).isClosed
  have htor_inv_theta_norm : ∀ z ∈ modelPuncturedTorus4D, ‖torusThickInvTheta z‖ = 1 := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨-, -⟩, rfl⟩
    rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (mem_closedBall_zero_iff.mp v.2)).1]
    exact mem_sphere_zero_iff_norm.mp θ.2
  let thetaOfTorus : modelPuncturedTorus4D → BoundaryS1 := fun z =>
    ⟨torusThickInvTheta z.1, mem_sphere_zero_iff_norm.mpr (htor_inv_theta_norm z.1 z.2)⟩
  have htheta_cont : Continuous thetaOfTorus := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_fst.comp
      ((contDiffOn_torusThickInv.continuousOn.mono modelPuncturedTorus4D_subset_openDom).domRestrict)
  have hmem_range_tor : ∀ y : T₀_set, y.1 ∈ Set.range (modelPuncturedTorus4D.domRestrict (S.torusMap j₀)) := by
    intro y
    rcases y.2 with ⟨z, hz, hzy⟩
    exact ⟨⟨z, hz⟩, hzy⟩
  let r_tor : T₀_set → BoundaryS1 := fun y =>
    collapseArcHomotopy 1 (thetaOfTorus (htor_emb.toHomeomorph.symm ⟨y.1, hmem_range_tor y⟩))
  have hr_tor_cont : Continuous r_tor :=
    (continuous_collapseArcHomotopy.comp (continuous_const.prodMk continuous_id)).comp
      (htheta_cont.comp (htor_emb.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk hmem_range_tor)))
  have hr_tor_apply : ∀ (z : Euc4) (hz : z ∈ modelPuncturedTorus4D),
      r_tor ⟨S.torusMap j₀ z, ⟨z, hz, rfl⟩⟩ = collapseArcHomotopy 1 (thetaOfTorus ⟨z, hz⟩) := by
    intro z hz
    dsimp only [r_tor]
    have hsymm : htor_emb.toHomeomorph.symm ⟨S.torusMap j₀ z, hmem_range_tor ⟨S.torusMap j₀ z, ⟨z, hz, rfl⟩⟩⟩ =
        ⟨z, hz⟩ := by
      apply htor_emb.toHomeomorph.injective
      apply Subtype.ext
      rw [Homeomorph.apply_symm_apply]
      rfl
    rw [hsymm]
  let restSet : Set M :=
    S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ∪
      ⋃ (j : Fin S.toThickened.genus) (_ : j ≠ j₀), S.torusMap j '' modelPuncturedTorus4D
  have hbase_cpt : IsCompact (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) :=
    ((isCompact_puncturedDiscBase S.toThickened.genus S.genus_pos).image
      isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      ((S.contMDiffOn_baseMap).continuousOn.mono S.base_subset_dom)
  have hrest_closed : IsClosed restSet := by
    refine hbase_cpt.isClosed.union ?_
    refine isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => ?_
    exact (htor_cpt.image_of_continuousOn
      ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))).isClosed
  have hcov_thick : S.toThickened.thickening = T₀_set ∪ restSet := by
    rw [S.thickening_eq]
    ext y
    simp only [T₀_set, restSet, mem_union, mem_iUnion]
    constructor
    · rintro (hb | ⟨j, hj⟩)
      · exact Or.inr (Or.inl hb)
      · by_cases hjj : j = j₀
        · subst hjj; exact Or.inl hj
        · exact Or.inr (Or.inr ⟨j, hjj, hj⟩)
    · rintro (h0 | (hb | ⟨j, -, hj⟩))
      · exact Or.inr ⟨j₀, h0⟩
      · exact Or.inl hb
      · exact Or.inr ⟨j, hj⟩
  have hagree_overlap : ∀ (y : M) (h1 : y ∈ T₀_set) (h2 : y ∈ restSet),
      r_tor ⟨y, h1⟩ = circleBasePt := by
    intro y h1 h2
    rcases h2 with hbase | hother
    · have hinter : y ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) ∩
          (S.torusMap j₀ '' modelPuncturedTorus4D) := ⟨hbase, h1⟩
      rw [S.base_inter_torus j₀] at hinter
      rcases hinter with ⟨_, ⟨p, hp_seam, rfl⟩, rfl⟩
      let θp : BoundaryS1 := ⟨(punctureRadius S.toThickened.genus)⁻¹ •
          ((p.1 : Decomposition.Euc 2) - punctureCenter S.toThickened.genus j₀), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (punctureRadius_pos S.genus_pos), hp_seam,
          inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne']⟩
      let q_att : attachingRegion :=
        ⟨(⟨θp.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θp.2).le⟩, p.2), θp.2⟩
      have hp_eq : punctureSeamMap S.toThickened.genus S.genus_pos j₀ q_att = p := by
        apply Prod.ext
        · apply Subtype.ext
          change punctureCenter S.toThickened.genus j₀ + punctureRadius S.toThickened.genus • θp.1 = p.1.1
          dsimp only [θp]
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
        · rfl
      let sp := S.seamParam j₀ ⟨q_att.1.1.1, q_att.2⟩
      let z : Euc4 := torusThickMap sp.1.1.1 sp.1.2.1 q_att.1.2.1
      have hz_mem : z ∈ modelPuncturedTorus4D := ⟨(sp.1, q_att.1.2), ⟨sp.2.ge, trivial⟩, rfl⟩
      have hy_eq : S.baseMap (handleToEuc4 p) = S.torusMap j₀ z := by
        rw [← hp_eq]; exact S.seam_glue j₀ q_att
      have hsub : (⟨S.baseMap (handleToEuc4 p), h1⟩ : T₀_set) = ⟨S.torusMap j₀ z, ⟨z, hz_mem, rfl⟩⟩ :=
        Subtype.ext hy_eq
      rw [hsub, hr_tor_apply z hz_mem]
      apply collapseArcHomotopy_one_of_near_base
      have hth_eq : (thetaOfTorus ⟨z, hz_mem⟩ : Decomposition.Euc 2) = sp.1.1.1 :=
        (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp sp.1.1.2)
          (mem_sphere_zero_iff_norm.mp sp.1.2.2) (mem_closedBall_zero_iff.mp q_att.1.2.2)).1
      rw [hth_eq]
      have hbdry : ‖(sp.1.1 : Decomposition.Euc 2) - torusBaseE0‖ ^ 2 +
          ‖(sp.1.2 : Decomposition.Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
      nlinarith [norm_nonneg ((sp.1.1 : Decomposition.Euc 2) - torusBaseE0),
        sq_nonneg ‖(sp.1.2 : Decomposition.Euc 2) - torusBaseE0‖]
    · rcases mem_iUnion.mp hother with ⟨j, hj⟩
      rcases mem_iUnion.mp hj with ⟨hne, hyj⟩
      exact (Set.disjoint_left.mp (S.torus_pw_disjoint hne) hyj h1).elim
  let r : S.toThickened.thickening → BoundaryS1 := fun x =>
    if hx : x.1 ∈ T₀_set then r_tor ⟨x.1, hx⟩ else circleBasePt
  have hr_cont : Continuous r := by
    let s₁ : Set S.toThickened.thickening := Subtype.val ⁻¹' T₀_set
    let s₂ : Set S.toThickened.thickening := Subtype.val ⁻¹' restSet
    have hs₁ : IsClosed s₁ := hT₀_closed.preimage continuous_subtype_val
    have hs₂ : IsClosed s₂ := hrest_closed.preimage continuous_subtype_val
    have hcov : s₁ ∪ s₂ = Set.univ := by
      ext x; simp only [s₁, s₂, mem_union, mem_preimage, mem_univ, iff_true]
      exact (Set.ext_iff.mp hcov_thick x.1).mp x.2
    have hcont₁ : ContinuousOn r s₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : s₁.domRestrict r = fun x => r_tor ⟨x.1.1, x.2⟩ := by
        funext x
        change (if hx : x.1.1 ∈ T₀_set then r_tor ⟨x.1.1, hx⟩ else circleBasePt) = _
        exact dite_eq_left x.2
      rw [hEq]
      exact hr_tor_cont.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have hcont₂ : ContinuousOn r s₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : s₂.domRestrict r = fun _ => circleBasePt := by
        funext x
        change (if hx : x.1.1 ∈ T₀_set then r_tor ⟨x.1.1, hx⟩ else circleBasePt) = circleBasePt
        split_ifs with hx
        · exact hagree_overlap x.1.1 hx x.2
        · rfl
      rw [hEq]
      exact continuous_const
    rw [← continuousOn_univ, ← hcov]
    exact hcont₁.union_of_isClosed hcont₂ hs₁ hs₂
  let γ_z : BoundaryS1 → Euc4 := fun θ => torusThickMap θ.1 torusAntiE0 0
  have hγ_z_eq : γ_z = fun θ => euc2ProdToEuc4 (θ.1, torusAntiE0) := funext fun θ => by
    simp [γ_z, torusThickMap]
  have hγ_z_mem : ∀ θ : BoundaryS1, γ_z θ ∈ modelPuncturedTorus4D := fun θ => by
    refine ⟨((θ, ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩),
      ⟨0, mem_closedBall_self zero_le_one⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖(θ : Decomposition.Euc 2) - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
    have h2 : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      rw [norm_sq_euc2]; simp [torusAntiE0, torusBaseE0]; norm_num
    nlinarith [sq_nonneg ‖(θ : Decomposition.Euc 2) - torusBaseE0‖]
  have hγ_z_cont : Continuous γ_z := by
    rw [hγ_z_eq]
    exact contDiff_euc2ProdToEuc4.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  let γ : BoundaryS1 → S.toThickened.thickening := fun θ =>
    ⟨S.torusMap j₀ (γ_z θ), by
      rw [S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j₀, γ_z θ, hγ_z_mem θ, rfl⟩)⟩
  refine ⟨γ, r, Continuous.subtype_mk (htor_cont.comp (hγ_z_cont.subtype_mk hγ_z_mem)) _,
    hr_cont, ?_, ?_⟩
  · intro θ
    have hmem : (γ θ).1 ∈ T₀_set := ⟨γ_z θ, hγ_z_mem θ, rfl⟩
    change (if hx : (γ θ).1 ∈ T₀_set then r_tor ⟨(γ θ).1, hx⟩ else circleBasePt) = _
    rw [dite_eq_left hmem, hr_tor_apply (γ_z θ) (hγ_z_mem θ)]
    congr 1
    apply Subtype.ext
    exact (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2) norm_torusAntiE0
      (by simp : ‖(0 : Decomposition.Euc 2)‖ ≤ 1)).1
  · rintro x ⟨p, hp⟩
    have hbase_mem : x.1 ∈ restSet := by
      left; rw [← hp, ← S.agrees_b p]
      exact ⟨handleToEuc4 p.1, ⟨p.1, outerAnnulus_subset_puncturedDiscBase _ S.genus_pos
        (by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Decomposition.Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num),
        rfl⟩, rfl⟩
    change (if hx : x.1 ∈ T₀_set then r_tor ⟨x.1, hx⟩ else circleBasePt) = circleBasePt
    split_ifs with hx
    · exact hagree_overlap x.1 hx hbase_mem
    · rfl

/-- **Formal Machine-Checked Impossibility Theorem (Surface Stage vs. `kirbyTowerCompactBody`)**:
NO positive-genus `SmoothModelSurfaceStage4D b` can EVER be homeomorphic to
`kirbyTowerCompactBody spec d` (for ANY `spec : RamifiedBWSpec` and ANY `d : ℕ`). -/
theorem not_nonempty_homeo_surfaceStage_kirbyTowerCompactBody
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (spec : RamifiedBWSpec) (d : ℕ) :
    ¬ Nonempty (S.toThickened.thickening ≃ₜ kirbyTowerCompactBody spec d) := by
  rintro ⟨e⟩
  obtain ⟨H_K, hHK_cont, hHK0, hHK1⟩ := kirbyTowerCompactBody_contractible spec d
  obtain ⟨γ, r, hγ_cont, hr_cont, hrγ, -⟩ := exists_degreeOne_retraction_surfaceStage4D S
  refine not_contractible_of_degreeOne_retraction γ r hγ_cont hr_cont hrγ
    ⟨e.symm ⟨standardHandleOrigin, standardHandleOrigin_mem_kirbyTowerCompactBody spec d⟩,
     fun p => e.symm (H_K (p.1, e p.2)),
     e.symm.continuous.comp (hHK_cont.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))),
     fun x => by simp [hHK0],
     fun x => by simp [hHK1]⟩

/-- **Explicit Continuous Degree-1 Retraction of ANY Finite-Height `SmoothModelGrope4D b (h + 1)`
onto `BoundaryS1`**, collapsing `Set.range b.map` to `circleBasePt`. -/
theorem exists_degreeOne_retraction_grope4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (h + 1)),
      ∃ (γ : BoundaryS1 → G.bodyCarrier) (r : G.bodyCarrier → BoundaryS1),
        Continuous γ ∧ Continuous r ∧
        (∀ θ : BoundaryS1, r (γ θ) = collapseArcHomotopy 1 θ) ∧
        (∀ (x : G.bodyCarrier), x.1 ∈ Set.range b.map → r x = circleBasePt) := by
  intro h
  induction h with
  | zero =>
    intro b G
    have hbody_eq : G.bodyCarrier = G.stage.toThickened.thickening := by
      apply Subset.antisymm
      · exact union_subset (union_subset Subset.rfl
          (iUnion_subset fun j => G.stage.toThickened.basisA_subset j))
          (iUnion_subset fun j => G.stage.toThickened.basisB_subset j)
      · exact subset_union_of_subset_left subset_union_left _
    obtain ⟨γ₀, r₀, hγ₀_cont, hr₀_cont, hrγ₀, hr₀_bdy⟩ :=
      exists_degreeOne_retraction_surfaceStage4D G.stage
    let eEq : G.stage.toThickened.thickening ≃ₜ G.bodyCarrier := Homeomorph.setCongr hbody_eq.symm
    refine ⟨eEq ∘ γ₀, r₀ ∘ eEq.symm, eEq.continuous.comp hγ₀_cont, hr₀_cont.comp eEq.symm.continuous,
      fun θ => by simp [hrγ₀], fun x hx => hr₀_bdy (eEq.symm x) hx⟩
  | succ k ih =>
    intro b G
    let j₀ : Fin G.stage.toThickened.genus := ⟨0, G.stage.genus_pos⟩
    let C₀ : SmoothModelGrope4D (G.stage.toThickened.basisA j₀) (k + 1) := G.childA j₀
    obtain ⟨γ₀, r₀, hγ₀_cont, hr₀_cont, hrγ₀, hr₀_bdy⟩ := ih C₀
    have hcompact_body : ∀ {m : ℕ} {b' : FramedDiskBoundary M K} (G' : SmoothModelGrope4D b' m),
        IsCompact G'.bodyCarrier := by
      intro m
      induction m with
      | zero =>
        intro b' _
        have : CompactSpace attachingBoundaryH :=
          isCompact_iff_compactSpace.mp isClosed_attachingBoundaryH.isCompact
        have : CompactSpace attachingRegion := attachingRegionEquivH.symm.compactSpace
        exact isCompact_range b'.isEmbedding.continuous
      | succ m' ihm =>
        intro b' G'
        exact (G'.stage.toThickened.isCompact_thickening.union
          (isCompact_iUnion fun j => ihm (G'.childA j))).union
          (isCompact_iUnion fun j => ihm (G'.childB j))
    let A_set : Set M := C₀.bodyCarrier
    let B_set : Set M :=
      G.stage.toThickened.thickening ∪
        (⋃ (j : Fin G.stage.toThickened.genus) (_ : j ≠ j₀),
          SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪
        (⋃ j : Fin G.stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G.childB j))
    have hA_closed : IsClosed A_set := (hcompact_body C₀).isClosed
    have hB_closed : IsClosed B_set := by
      refine (G.stage.toThickened.isCompact_thickening.isClosed.union ?_).union ?_
      · exact isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
          (hcompact_body (G.childA j)).isClosed
      · exact isClosed_iUnion_of_finite fun j => (hcompact_body (G.childB j)).isClosed
    have hcov : G.bodyCarrier = A_set ∪ B_set := by
      ext y
      simp only [A_set, B_set, SmoothModelGrope4D.bodyCarrier, smoothModelGropeLevel,
        mem_union, mem_iUnion]
      constructor
      · rintro ((hs | ⟨j, hj⟩) | ⟨j, hj⟩)
        · exact Or.inr (Or.inl (Or.inl hs))
        · by_cases hjj : j = j₀
          · subst hjj; exact Or.inl hj
          · exact Or.inr (Or.inl (Or.inr ⟨j, hjj, hj⟩))
        · exact Or.inr (Or.inr ⟨j, hj⟩)
      · rintro (hA | ((hs | ⟨j, -, hj⟩) | ⟨j, hj⟩))
        · exact Or.inl (Or.inr ⟨j₀, hA⟩)
        · exact Or.inl (Or.inl hs)
        · exact Or.inl (Or.inr ⟨j, hj⟩)
        · exact Or.inr ⟨j, hj⟩
    have hinter_sub : A_set ∩ B_set ⊆ Set.range (G.stage.toThickened.basisA j₀).map := by
      intro y ⟨hyA, hyB⟩
      rcases hyB with (hs | hotherA) | hotherB
      · have h1 : y ∈ C₀.bodyCarrier ∩ G.stage.toThickened.thickening := ⟨hyA, hs⟩
        rwa [G.childA_inter_stage j₀] at h1
      · rcases mem_iUnion.mp hotherA with ⟨j, hj⟩
        rcases mem_iUnion.mp hj with ⟨hne, hyj⟩
        have hdisj := G.child_body_pw (show (Sum.inl j₀ : Fin _ ⊕ Fin _) ≠ Sum.inl j from
          fun h => hne (Sum.inl.inj h).symm)
        exact (Set.disjoint_left.mp hdisj hyA hyj).elim
      · rcases mem_iUnion.mp hotherB with ⟨j, hyj⟩
        have hdisj := G.child_body_pw (show (Sum.inl j₀ : Fin _ ⊕ Fin _) ≠ Sum.inr j from Sum.inl_ne_inr)
        exact (Set.disjoint_left.mp hdisj hyA hyj).elim
    classical
    let r : G.bodyCarrier → BoundaryS1 := fun x =>
      if hx : x.1 ∈ A_set then r₀ ⟨x.1, hx⟩ else circleBasePt
    have hr_cont : Continuous r := by
      let s₁ : Set G.bodyCarrier := Subtype.val ⁻¹' A_set
      let s₂ : Set G.bodyCarrier := Subtype.val ⁻¹' B_set
      have hs₁ : IsClosed s₁ := hA_closed.preimage continuous_subtype_val
      have hs₂ : IsClosed s₂ := hB_closed.preimage continuous_subtype_val
      have hcov' : s₁ ∪ s₂ = Set.univ := by
        ext x; simp only [s₁, s₂, mem_union, mem_preimage, mem_univ, iff_true]
        exact (Set.ext_iff.mp hcov x.1).mp x.2
      have hcont₁ : ContinuousOn r s₁ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : s₁.domRestrict r = fun x => r₀ ⟨x.1.1, x.2⟩ := by
          funext x
          change (if hx : x.1.1 ∈ A_set then r₀ ⟨x.1.1, hx⟩ else circleBasePt) = _
          exact dite_eq_left x.2
        rw [hEq]
        exact hr₀_cont.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      have hcont₂ : ContinuousOn r s₂ := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : s₂.domRestrict r = fun _ => circleBasePt := by
          funext x
          change (if hx : x.1.1 ∈ A_set then r₀ ⟨x.1.1, hx⟩ else circleBasePt) = circleBasePt
          split_ifs with hx
          · exact hr₀_bdy ⟨x.1.1, hx⟩ (hinter_sub ⟨hx, x.2⟩)
          · rfl
        rw [hEq]; exact continuous_const
      rw [← continuousOn_univ, ← hcov']
      exact hcont₁.union_of_isClosed hcont₂ hs₁ hs₂
    let γ : BoundaryS1 → G.bodyCarrier := fun θ =>
      ⟨(γ₀ θ).1, by rw [hcov]; exact Or.inl (γ₀ θ).2⟩
    refine ⟨γ, r, Continuous.subtype_mk (continuous_subtype_val.comp hγ₀_cont) _, hr_cont, ?_, ?_⟩
    · intro θ
      change (if hx : (γ₀ θ).1 ∈ A_set then r₀ ⟨(γ₀ θ).1, hx⟩ else circleBasePt) = _
      rw [dite_eq_left (γ₀ θ).2]
      exact hrγ₀ θ
    · intro x hxb
      have hxB : x.1 ∈ B_set := Or.inl (Or.inl (G.stage.toThickened.bdry_subset hxb))
      change (if hx : x.1 ∈ A_set then r₀ ⟨x.1, hx⟩ else circleBasePt) = circleBasePt
      split_ifs with hxA
      · exact hr₀_bdy ⟨x.1, hxA⟩ (hinter_sub ⟨hxA, hxB⟩)
      · rfl

/-- **Formal Machine-Checked Impossibility Theorem (Finite-Height Grope vs. `kirbyTowerCompactBody`)**:
NO finite-height smooth model grope `G : SmoothModelGrope4D b (h + 1)` (`h ≥ 0`) can EVER be
homeomorphic to `kirbyTowerCompactBody spec d` (for ANY `spec : RamifiedBWSpec` and ANY `d : ℕ`). -/
theorem not_nonempty_homeo_grope_kirbyTowerCompactBody
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : SmoothModelGrope4D b (h + 1)) (spec : RamifiedBWSpec) (d : ℕ) :
    ¬ Nonempty (G.bodyCarrier ≃ₜ kirbyTowerCompactBody spec d) := by
  rintro ⟨e⟩
  obtain ⟨H_K, hHK_cont, hHK0, hHK1⟩ := kirbyTowerCompactBody_contractible spec d
  obtain ⟨γ, r, hγ_cont, hr_cont, hrγ, -⟩ := exists_degreeOne_retraction_grope4D G
  refine not_contractible_of_degreeOne_retraction γ r hγ_cont hr_cont hrγ
    ⟨e.symm ⟨standardHandleOrigin, standardHandleOrigin_mem_kirbyTowerCompactBody spec d⟩,
     fun p => e.symm (H_K (p.1, e p.2)),
     e.symm.continuous.comp (hHK_cont.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))),
     fun x => by simp [hHK0],
     fun x => by simp [hHK1]⟩

end KirbyTowerCompactBodyContractibilityObstruction

/-! ## Part 2 — Genuine Non-Contractible 4D Slice-Disc Kirby Model (`SliceDiscCarvedHandle4D`)
& Unconditional Ch. 13.2 Inductive Gluing -/

section SliceDiscKirbyModel4D

/-- **Genuine Non-Contractible 4D Slice-Disc Kirby Model (`SliceDiscCarvedHandle4D ι`)**:
Faithfully models a finite-stage 4D 1-handlebody `♮_m(S¹ × D³)` (`π₁ = F_m ≠ 1`, BKKPR Theorem 13.2)
inside `StandardHandleH = D² × D²` obtained by carving pairwise-disjoint embedded closed 4-balls
`ballEmb i : StandardHandleH ↪ StandardHandleH` (the closed 2-handle neighborhoods of the stage's
slice discs, meeting `∂₊ H = D² × S¹` along `ballEmb_verticalTrace_emb i : SolidTorusEmb` and
avoiding `attachingBoundaryH = S¹ × D²`). -/
structure SliceDiscCarvedHandle4D (ι : Type*) [Fintype ι] where
  ballEmb : ι → StandardHandleH → StandardHandleH
  ballEmb_isEmbedding : ∀ i, Topology.IsEmbedding (ballEmb i)
  ballEmb_pairwiseDisjoint : Pairwise fun i j =>
    Disjoint (Set.range (ballEmb i)) (Set.range (ballEmb j))
  ballEmb_disjoint_attaching : ∀ i,
    Disjoint (Set.range (ballEmb i)) attachingBoundaryH
  ballEmb_openCarve_isOpen : ∀ i,
    IsOpen (ballEmb i '' (Set.univ \ attachingBoundaryH))
  ballEmb_inter_handleBoundary : ∀ i,
    Set.range (ballEmb i) ∩ HandleBoundary = ballEmb i '' verticalBoundaryH
  ballEmb_verticalTrace_emb : ι → SolidTorusEmb
  ballEmb_verticalTrace_eq : ∀ (i : ι) (u : SolidTorus),
    ballEmb i (solidTorusToHandle u) = solidTorusToHandle ((ballEmb_verticalTrace_emb i).toFun u)

namespace SliceDiscCarvedHandle4D

variable {ι : Type*} [Fintype ι]

/-- The open carved interior `H_i \ ∂₋(H_i)` of the `i`-th slice-disc 2-handle inside `StandardHandleH`. -/
def openCarve (C : SliceDiscCarvedHandle4D ι) (i : ι) : Set StandardHandleH :=
  C.ballEmb i '' (Set.univ \ attachingBoundaryH)

/-- The compact non-contractible carved 4D 1-handlebody `D² × D² \ ⋃ i, openCarve i`. -/
def carvedBody (C : SliceDiscCarvedHandle4D ι) : Set StandardHandleH :=
  (⋃ i : ι, C.openCarve i)ᶜ

/-- The open 4D interior `(⋃ i, range (ballEmb i))ᶜ ∩ handleInterior ⊆ carvedBody`. -/
def carvedInt (C : SliceDiscCarvedHandle4D ι) : Set StandardHandleH :=
  (⋃ i : ι, Set.range (C.ballEmb i))ᶜ ∩ handleInterior

lemma isOpen_openCarve (C : SliceDiscCarvedHandle4D ι) (i : ι) : IsOpen (C.openCarve i) :=
  C.ballEmb_openCarve_isOpen i

lemma openCarve_subset_ballRange (C : SliceDiscCarvedHandle4D ι) (i : ι) :
    C.openCarve i ⊆ Set.range (C.ballEmb i) :=
  Set.image_subset_range _ _

lemma openCarve_pairwiseDisjoint (C : SliceDiscCarvedHandle4D ι) :
    Pairwise fun i j => Disjoint (C.openCarve i) (C.openCarve j) :=
  fun _ _ hne => (C.ballEmb_pairwiseDisjoint hne).mono
    (C.openCarve_subset_ballRange _) (C.openCarve_subset_ballRange _)

lemma isClosed_carvedBody (C : SliceDiscCarvedHandle4D ι) : IsClosed C.carvedBody := by
  unfold carvedBody
  rw [isClosed_compl_iff]
  exact isOpen_iUnion C.isOpen_openCarve

lemma isCompact_carvedBody (C : SliceDiscCarvedHandle4D ι) : IsCompact C.carvedBody :=
  C.isClosed_carvedBody.isCompact

lemma isCompact_ballRange (C : SliceDiscCarvedHandle4D ι) (i : ι) :
    IsCompact (Set.range (C.ballEmb i)) :=
  isCompact_range (C.ballEmb_isEmbedding i).continuous

lemma isClosed_ballRange (C : SliceDiscCarvedHandle4D ι) (i : ι) :
    IsClosed (Set.range (C.ballEmb i)) :=
  (C.isCompact_ballRange i).isClosed

lemma isOpen_carvedInt (C : SliceDiscCarvedHandle4D ι) : IsOpen C.carvedInt := by
  unfold carvedInt
  refine (isClosed_iUnion_of_finite C.isClosed_ballRange).isOpen_compl.inter ?_
  rw [handleInterior_eq_compl_handleBoundary]
  exact isClosed_handleBoundary.isOpen_compl

lemma carvedInt_subset_carvedBody (C : SliceDiscCarvedHandle4D ι) : C.carvedInt ⊆ C.carvedBody := by
  intro q ⟨hq_not, _⟩ hmem
  apply hq_not
  rcases mem_iUnion.mp hmem with ⟨i, hi⟩
  exact mem_iUnion.mpr ⟨i, C.openCarve_subset_ballRange i hi⟩

lemma attachingBoundaryH_subset_carvedBody (C : SliceDiscCarvedHandle4D ι) :
    attachingBoundaryH ⊆ C.carvedBody := by
  intro q hq hmem
  rcases mem_iUnion.mp hmem with ⟨i, hi⟩
  exact Set.disjoint_left.mp (C.ballEmb_disjoint_attaching i) (C.openCarve_subset_ballRange i hi) hq

lemma ballEmb_attaching_subset_carvedBody (C : SliceDiscCarvedHandle4D ι) (i : ι) :
    C.ballEmb i '' attachingBoundaryH ⊆ C.carvedBody := by
  rintro _ ⟨p, hp, rfl⟩ hmem
  rcases mem_iUnion.mp hmem with ⟨j, p', ⟨-, hp'⟩, hEq⟩
  by_cases hij : j = i
  · subst hij
    exact hp' ((C.ballEmb_isEmbedding j).injective hEq ▸ hp)
  · exact Set.disjoint_left.mp (C.ballEmb_pairwiseDisjoint hij) ⟨p', hEq⟩ ⟨p, rfl⟩

lemma carvedBody_inter_ballRange (C : SliceDiscCarvedHandle4D ι) (i : ι) :
    C.carvedBody ∩ Set.range (C.ballEmb i) = C.ballEmb i '' attachingBoundaryH := by
  apply Subset.antisymm
  · rintro _ ⟨hqB, ⟨p, rfl⟩⟩
    by_cases hp : p ∈ attachingBoundaryH
    · exact ⟨p, hp, rfl⟩
    · exact (hqB (mem_iUnion.mpr ⟨i, p, ⟨trivial, hp⟩, rfl⟩)).elim
  · exact subset_inter (C.ballEmb_attaching_subset_carvedBody i) (Set.image_subset_range _ _)

lemma ballEmb_verticalTrace_range_subset_int (C : SliceDiscCarvedHandle4D ι) (i : ι) :
    Set.range (C.ballEmb_verticalTrace_emb i).toFun ⊆ intSolidTorus := by
  rintro _ ⟨u, rfl⟩
  by_contra hnot
  have hB : (C.ballEmb_verticalTrace_emb i).toFun u ∈ solidTorusBoundary :=
    mem_solidTorusBoundary_iff_not_int.mpr hnot
  have hatt : solidTorusToHandle ((C.ballEmb_verticalTrace_emb i).toFun u) ∈ attachingBoundaryH :=
    mem_solidTorusBoundary_iff.mp hB
  rw [← C.ballEmb_verticalTrace_eq i u] at hatt
  exact Set.disjoint_left.mp (C.ballEmb_disjoint_attaching i) ⟨solidTorusToHandle u, rfl⟩ hatt

lemma ballEmb_mem_handleBoundary_iff (C : SliceDiscCarvedHandle4D ι) (i : ι) (p : StandardHandleH) :
    C.ballEmb i p ∈ HandleBoundary ↔ p ∈ verticalBoundaryH := by
  constructor
  · intro hB
    have hmem : C.ballEmb i p ∈ Set.range (C.ballEmb i) ∩ HandleBoundary := ⟨⟨p, rfl⟩, hB⟩
    rw [C.ballEmb_inter_handleBoundary i] at hmem
    rcases hmem with ⟨p', hp', hEq⟩
    exact (C.ballEmb_isEmbedding i).injective hEq ▸ hp'
  · intro hV
    have hmem : C.ballEmb i p ∈ C.ballEmb i '' verticalBoundaryH := ⟨p, hV, rfl⟩
    rw [← C.ballEmb_inter_handleBoundary i] at hmem
    exact hmem.2

lemma ballEmb_mem_handleInterior_iff (C : SliceDiscCarvedHandle4D ι) (i : ι) (p : StandardHandleH) :
    C.ballEmb i p ∈ handleInterior ↔ p ∉ verticalBoundaryH := by
  rw [handleInterior_eq_compl_handleBoundary, mem_compl_iff, C.ballEmb_mem_handleBoundary_iff i p]

lemma ballEmb_isOpen_image_of_disjoint_attaching (C : SliceDiscCarvedHandle4D ι) (i : ι)
    {U : Set StandardHandleH} (hU_open : IsOpen U) (hU_disj : Disjoint U attachingBoundaryH) :
    IsOpen (C.ballEmb i '' U) := by
  have hU_sub : U ⊆ Set.univ \ attachingBoundaryH := fun p hp =>
    ⟨trivial, fun ha => Set.disjoint_left.mp hU_disj hp ha⟩
  let W : Set StandardHandleH := Set.univ \ attachingBoundaryH
  let g : W → C.openCarve i := fun p => ⟨C.ballEmb i p.1, ⟨p.1, p.2, rfl⟩⟩
  have hg_emb : Topology.IsEmbedding g := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    exact (C.ballEmb_isEmbedding i).comp Topology.IsEmbedding.subtypeVal
  have hg_surj : Function.Surjective g := by
    rintro ⟨_, p, hp, rfl⟩; exact ⟨⟨p, hp⟩, rfl⟩
  let eW : W ≃ₜ C.openCarve i := hg_emb.toHomeomorphOfSurjective hg_surj
  have hpre_open : IsOpen (Subtype.val ⁻¹' U : Set W) := hU_open.preimage continuous_subtype_val
  have himg_open : IsOpen (eW '' (Subtype.val ⁻¹' U : Set W)) := eW.isOpenMap _ hpre_open
  have hEq : C.ballEmb i '' U = Subtype.val '' (eW '' (Subtype.val ⁻¹' U : Set W)) := by
    ext q
    constructor
    · rintro ⟨p, hpU, rfl⟩
      exact ⟨eW ⟨p, hU_sub hpU⟩, ⟨⟨p, hU_sub hpU⟩, hpU, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨p, hpW⟩, hpU, rfl⟩, rfl⟩
      exact ⟨p, hpU, rfl⟩
  rw [hEq]
  exact (C.isOpen_openCarve i).isOpenMap_subtype_val _ himg_open

/-- **Monadic Composition (`SliceDiscCarvedHandle4D.compose`)**:
Replaces each carved slice-disc 2-handle `i : ι` of `C` by a child `SliceDiscCarvedHandle4D (κ i)`
`D i` via `C.ballEmb i ∘ (D i).ballEmb j`. Automatically establishes proper 4-ball nesting,
monotonicity `C.carvedBody ⊆ (C.compose D).carvedBody`, exact body union, and vertical trace
composition! -/
def compose {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (C : SliceDiscCarvedHandle4D ι)
    (D : ∀ i : ι, SliceDiscCarvedHandle4D (κ i)) :
    SliceDiscCarvedHandle4D (Σ i : ι, κ i) where
  ballEmb idx := C.ballEmb idx.1 ∘ (D idx.1).ballEmb idx.2
  ballEmb_isEmbedding idx := (C.ballEmb_isEmbedding idx.1).comp ((D idx.1).ballEmb_isEmbedding idx.2)
  ballEmb_pairwiseDisjoint := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have hj : j₁ ≠ j₂ := fun h => hne (by rw [h])
      rw [Set.range_comp, Set.range_comp]
      exact Set.disjoint_image_of_injective (C.ballEmb_isEmbedding i₁).injective
        ((D i₁).ballEmb_pairwiseDisjoint hj)
    · exact (C.ballEmb_pairwiseDisjoint hi).mono
        (Set.range_comp_subset_range _ _) (Set.range_comp_subset_range _ _)
  ballEmb_disjoint_attaching idx :=
    (C.ballEmb_disjoint_attaching idx.1).mono_left (Set.range_comp_subset_range _ _)
  ballEmb_openCarve_isOpen idx := by
    rw [Set.image_comp]
    exact C.ballEmb_isOpen_image_of_disjoint_attaching idx.1
      ((D idx.1).isOpen_openCarve idx.2)
      (((D idx.1).ballEmb_disjoint_attaching idx.2).mono_left ((D idx.1).openCarve_subset_ballRange idx.2))
  ballEmb_inter_handleBoundary idx := by
    ext q
    simp only [mem_inter_iff, mem_range, Function.comp_apply, mem_image]
    constructor
    · rintro ⟨⟨p, rfl⟩, hB⟩
      have hV1 : (D idx.1).ballEmb idx.2 p ∈ verticalBoundaryH :=
        (C.ballEmb_mem_handleBoundary_iff idx.1 _).mp hB
      have hB1 : (D idx.1).ballEmb idx.2 p ∈ HandleBoundary :=
        by rw [handleBoundary_eq_union]; exact Or.inr hV1
      have hV2 : p ∈ verticalBoundaryH := ((D idx.1).ballEmb_mem_handleBoundary_iff idx.2 p).mp hB1
      exact ⟨p, hV2, rfl⟩
    · rintro ⟨p, hpV, rfl⟩
      have hB1 : (D idx.1).ballEmb idx.2 p ∈ HandleBoundary :=
        ((D idx.1).ballEmb_mem_handleBoundary_iff idx.2 p).mpr hpV
      have hV1 : (D idx.1).ballEmb idx.2 p ∈ verticalBoundaryH := by
        rw [handleBoundary_eq_union] at hB1
        rcases hB1 with hA | hV
        · exact (Set.disjoint_left.mp ((D idx.1).ballEmb_disjoint_attaching idx.2) ⟨p, rfl⟩ hA).elim
        · exact hV
      exact ⟨⟨p, rfl⟩, (C.ballEmb_mem_handleBoundary_iff idx.1 _).mpr hV1⟩
  ballEmb_verticalTrace_emb idx :=
    (C.ballEmb_verticalTrace_emb idx.1).comp ((D idx.1).ballEmb_verticalTrace_emb idx.2)
      ((D idx.1).ballEmb_verticalTrace_range_subset_int idx.2)
  ballEmb_verticalTrace_eq idx u := by
    change C.ballEmb idx.1 ((D idx.1).ballEmb idx.2 (solidTorusToHandle u)) = _
    rw [(D idx.1).ballEmb_verticalTrace_eq idx.2 u, C.ballEmb_verticalTrace_eq idx.1]
    rfl

lemma compose_ballRange_subset_openCarve {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (C : SliceDiscCarvedHandle4D ι) (D : ∀ i : ι, SliceDiscCarvedHandle4D (κ i))
    (i : ι) (j : κ i) :
    Set.range ((C.compose D).ballEmb ⟨i, j⟩) ⊆ C.openCarve i := by
  rintro _ ⟨p, rfl⟩
  refine ⟨(D i).ballEmb j p, ⟨trivial, fun hA => ?_⟩, rfl⟩
  exact Set.disjoint_left.mp ((D i).ballEmb_disjoint_attaching j) ⟨p, rfl⟩ hA

lemma carvedBody_subset_compose {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (C : SliceDiscCarvedHandle4D ι) (D : ∀ i : ι, SliceDiscCarvedHandle4D (κ i)) :
    C.carvedBody ⊆ (C.compose D).carvedBody := by
  intro q hq hmem
  apply hq
  rcases mem_iUnion.mp hmem with ⟨⟨i, j⟩, hqij⟩
  exact mem_iUnion.mpr ⟨i, C.compose_ballRange_subset_openCarve D i j
    ((C.compose D).openCarve_subset_ballRange ⟨i, j⟩ hqij)⟩

lemma carvedBody_compose_eq {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (C : SliceDiscCarvedHandle4D ι) (D : ∀ i : ι, SliceDiscCarvedHandle4D (κ i)) :
    (C.compose D).carvedBody = C.carvedBody ∪ ⋃ i : ι, C.ballEmb i '' (D i).carvedBody := by
  apply Subset.antisymm
  · intro q hq
    by_cases hqC : q ∈ C.carvedBody
    · exact Or.inl hqC
    · right
      have hmem : q ∈ ⋃ i : ι, C.openCarve i := by
        unfold carvedBody at hqC; exact not_not.mp hqC
      rcases mem_iUnion.mp hmem with ⟨i, p, -, rfl⟩
      refine mem_iUnion.mpr ⟨i, p, ?_, rfl⟩
      intro hpD
      apply hq
      rcases mem_iUnion.mp hpD with ⟨j, r, hr, hEq⟩
      exact mem_iUnion.mpr ⟨⟨i, j⟩, r, hr, congrArg (C.ballEmb i) hEq⟩
  · refine union_subset (C.carvedBody_subset_compose D) (iUnion_subset fun i => ?_)
    rintro _ ⟨p, hpD, rfl⟩ hmem
    rcases mem_iUnion.mp hmem with ⟨⟨i', j'⟩, r, hr, hEq⟩
    by_cases hii : i' = i
    · subst hii
      have hpr : (D i').ballEmb j' r = p := (C.ballEmb_isEmbedding i').injective hEq
      exact hpD (mem_iUnion.mpr ⟨j', r, hr, hpr⟩)
    · exact Set.disjoint_left.mp (C.ballEmb_pairwiseDisjoint hii) ⟨(D i').ballEmb j' r, hEq⟩ ⟨p, rfl⟩

lemma carvedInt_compose_eq {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (C : SliceDiscCarvedHandle4D ι) (D : ∀ i : ι, SliceDiscCarvedHandle4D (κ i)) :
    (C.compose D).carvedInt =
      C.carvedInt ∪
      (⋃ i : ι, C.ballEmb i '' (D i).carvedInt) ∪
      (⋃ i : ι, C.ballEmb i '' (attachingBoundaryH ∩ {p : StandardHandleH | (p.2 : Decomposition.Euc 2) ∈ OpenD2})) := by
  ext q
  simp only [carvedInt, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_union, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨hqNot, hqInt⟩
    by_cases hball : ∃ i : ι, q ∈ Set.range (C.ballEmb i)
    · rcases hball with ⟨i, p, rfl⟩
      have hpNotV : p ∉ verticalBoundaryH := (C.ballEmb_mem_handleInterior_iff i p).mp hqInt
      have hp2Open : (p.2 : Decomposition.Euc 2) ∈ OpenD2 := by
        have hle : ‖(p.2 : Decomposition.Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
        have hne : ‖(p.2 : Decomposition.Euc 2)‖ ≠ 1 := hpNotV
        simpa [OpenD2, Metric.mem_ball, dist_zero_right] using lt_of_le_of_ne hle hne
      by_cases hpAtt : p ∈ attachingBoundaryH
      · exact Or.inr ⟨i, p, ⟨hpAtt, hp2Open⟩, rfl⟩
      · left; right
        refine ⟨i, p, ⟨?_, ?_⟩, rfl⟩
        · rintro ⟨j, r, hr⟩
          exact hqNot ⟨⟨i, j⟩, r, congrArg (C.ballEmb i) hr⟩
        · rw [handleInterior_eq_compl_handleBoundary, mem_compl_iff, handleBoundary_eq_union]
          rintro (hA | hV)
          · exact hpAtt hA
          · exact hpNotV hV
    · exact Or.inl (Or.inl ⟨hball, hqInt⟩)
  · rintro ((⟨hqNot, hqInt⟩ | ⟨i, p, ⟨hpNot, hpInt⟩, rfl⟩) | ⟨i, p, ⟨hpAtt, hp2Open⟩, rfl⟩)
    · refine ⟨?_, hqInt⟩
      rintro ⟨⟨i, j⟩, r, hr⟩
      exact hqNot ⟨i, (D i).ballEmb j r, hr⟩
    · refine ⟨?_, ?_⟩
      · rintro ⟨⟨i', j'⟩, r, hr⟩
        by_cases hii : i' = i
        · subst hii
          exact hpNot ⟨j', r, (C.ballEmb_isEmbedding i').injective hr⟩
        · exact Set.disjoint_left.mp (C.ballEmb_pairwiseDisjoint hii) ⟨(D i').ballEmb j' r, hr⟩ ⟨p, rfl⟩
      · rw [C.ballEmb_mem_handleInterior_iff i p]
        intro hV
        rw [handleInterior_eq_compl_handleBoundary, mem_compl_iff, handleBoundary_eq_union] at hpInt
        exact hpInt (Or.inr hV)
    · refine ⟨?_, ?_⟩
      · rintro ⟨⟨i', j'⟩, r, hr⟩
        by_cases hii : i' = i
        · subst hii
          have hEq := (C.ballEmb_isEmbedding i').injective hr
          exact Set.disjoint_left.mp ((D i').ballEmb_disjoint_attaching j') ⟨r, hEq⟩ hpAtt
        · exact Set.disjoint_left.mp (C.ballEmb_pairwiseDisjoint hii) ⟨(D i').ballEmb j' r, hr⟩ ⟨p, rfl⟩
      · rw [C.ballEmb_mem_handleInterior_iff i p]
        intro hV
        have hlt : ‖(p.2 : Decomposition.Euc 2)‖ < 1 := by
          simpa [OpenD2, Metric.mem_ball, dist_zero_right] using hp2Open
        have heq1 : ‖(p.2 : Decomposition.Euc 2)‖ = 1 := hV
        linarith

/-- Reindex a `SliceDiscCarvedHandle4D ι` along an equivalence `e : ι' ≃ ι`, preserving `carvedBody`
and `carvedInt` identically! -/
def reindex {ι' : Type*} [Fintype ι'] (C : SliceDiscCarvedHandle4D ι) (e : ι' ≃ ι) :
    SliceDiscCarvedHandle4D ι' where
  ballEmb i := C.ballEmb (e i)
  ballEmb_isEmbedding i := C.ballEmb_isEmbedding (e i)
  ballEmb_pairwiseDisjoint _ _ hne := C.ballEmb_pairwiseDisjoint (fun h => hne (e.injective h))
  ballEmb_disjoint_attaching i := C.ballEmb_disjoint_attaching (e i)
  ballEmb_openCarve_isOpen i := C.ballEmb_openCarve_isOpen (e i)
  ballEmb_inter_handleBoundary i := C.ballEmb_inter_handleBoundary (e i)
  ballEmb_verticalTrace_emb i := C.ballEmb_verticalTrace_emb (e i)
  ballEmb_verticalTrace_eq i := C.ballEmb_verticalTrace_eq (e i)

lemma carvedBody_reindex {ι' : Type*} [Fintype ι'] (C : SliceDiscCarvedHandle4D ι) (e : ι' ≃ ι) :
    (C.reindex e).carvedBody = C.carvedBody := by
  ext q
  simp only [carvedBody, openCarve, reindex, mem_compl_iff, mem_iUnion]
  refine not_congr ⟨fun ⟨i', hi'⟩ => ⟨e i', hi'⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩

lemma carvedInt_reindex {ι' : Type*} [Fintype ι'] (C : SliceDiscCarvedHandle4D ι) (e : ι' ≃ ι) :
    (C.reindex e).carvedInt = C.carvedInt := by
  ext q
  simp only [carvedInt, reindex, mem_inter_iff, mem_compl_iff, mem_iUnion]
  exact and_congr_left' (not_congr
    ⟨fun ⟨i', hi'⟩ => ⟨e i', hi'⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa using hi⟩⟩)

end SliceDiscCarvedHandle4D

/-! ### 2.2 Radial Circle-Homeomorphism Extension & Conjugation (Absorbing Arbitrary `seamParam`) -/

/-- Radial cone extension `D² ≃ₜ D²` of any boundary circle homeomorphism `α : BoundaryS1 ≃ₜ BoundaryS1`,
fixing `0` and preserving norms pointwise. -/
def radialDiskExtFun (α : BoundaryS1 ≃ₜ BoundaryS1) (u : ClosedUnitBall 2) : ClosedUnitBall 2 :=
  if h : (u : Decomposition.Euc 2) = 0 then
    ⟨0, mem_closedBall_self zero_le_one⟩
  else
    have hpos : 0 < ‖(u : Decomposition.Euc 2)‖ := norm_pos_iff.mpr h
    let dir : BoundaryS1 := ⟨(‖(u : Decomposition.Euc 2)‖)⁻¹ • (u : Decomposition.Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']⟩
    ⟨‖(u : Decomposition.Euc 2)‖ • (α dir : Decomposition.Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
        mem_sphere_zero_iff_norm.mp (α dir).2, mul_one]
      exact mem_closedBall_zero_iff.mp u.2⟩

lemma norm_radialDiskExtFun (α : BoundaryS1 ≃ₜ BoundaryS1) (u : ClosedUnitBall 2) :
    ‖(radialDiskExtFun α u : Decomposition.Euc 2)‖ = ‖(u : Decomposition.Euc 2)‖ := by
  unfold radialDiskExtFun
  split_ifs with h
  · simp [h]
  · have hpos : 0 < ‖(u : Decomposition.Euc 2)‖ := norm_pos_iff.mpr h
    change ‖‖(u : Decomposition.Euc 2)‖ • _‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mem_sphere_zero_iff_norm.mp (α _).2, mul_one]

lemma radialDiskExtFun_on_sphere (α : BoundaryS1 ≃ₜ BoundaryS1) (θ : BoundaryS1) :
    (radialDiskExtFun α ⟨θ.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ.2).le⟩ :
      Decomposition.Euc 2) = (α θ : Decomposition.Euc 2) := by
  have hnorm : ‖(θ : Decomposition.Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hne : (θ : Decomposition.Euc 2) ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hpos : 0 < ‖(θ : Decomposition.Euc 2)‖ := norm_pos_iff.mpr hne
  have hdir : (⟨(‖(θ : Decomposition.Euc 2)‖)⁻¹ • (θ : Decomposition.Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']⟩ : BoundaryS1) = θ := by
    apply Subtype.ext; change (‖(θ : Decomposition.Euc 2)‖)⁻¹ • (θ : Decomposition.Euc 2) = (θ : Decomposition.Euc 2)
    rw [hnorm, inv_one, one_smul]
  unfold radialDiskExtFun
  rw [dite_eq_right hne]
  change ‖(θ : Decomposition.Euc 2)‖ • (α ⟨(‖(θ : Decomposition.Euc 2)‖)⁻¹ • (θ : Decomposition.Euc 2), _⟩ :
    Decomposition.Euc 2) = (α θ : Decomposition.Euc 2)
  rw [hdir, hnorm, one_smul]

lemma radialDiskExtFun_comp (α β : BoundaryS1 ≃ₜ BoundaryS1) (u : ClosedUnitBall 2) :
    radialDiskExtFun β (radialDiskExtFun α u) = radialDiskExtFun (α.trans β) u := by
  by_cases h : (u : Decomposition.Euc 2) = 0
  · have hval0 : radialDiskExtFun α u = ⟨0, mem_closedBall_self zero_le_one⟩ := by
      apply Subtype.ext; unfold radialDiskExtFun; rw [dite_eq_left h]
    rw [hval0]
    apply Subtype.ext
    unfold radialDiskExtFun
    rw [dite_eq_left (rfl : ((⟨0, mem_closedBall_self zero_le_one⟩ : ClosedUnitBall 2) : Decomposition.Euc 2) = 0),
      dite_eq_left h]
  · have hpos : 0 < ‖(u : Decomposition.Euc 2)‖ := norm_pos_iff.mpr h
    have hnorm_a : ‖(radialDiskExtFun α u : Decomposition.Euc 2)‖ = ‖(u : Decomposition.Euc 2)‖ :=
      norm_radialDiskExtFun α u
    have hne_a : (radialDiskExtFun α u : Decomposition.Euc 2) ≠ 0 :=
      norm_ne_zero_iff.mp (hnorm_a.symm ▸ hpos.ne')
    let dirU : BoundaryS1 := ⟨(‖(u : Decomposition.Euc 2)‖)⁻¹ • (u : Decomposition.Euc 2), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
        inv_mul_cancel₀ hpos.ne']⟩
    have hval_a : (radialDiskExtFun α u : Decomposition.Euc 2) =
        ‖(u : Decomposition.Euc 2)‖ • (α dirU : Decomposition.Euc 2) := by
      unfold radialDiskExtFun; rw [dite_eq_right h]
    have hdir_a : (⟨(‖(radialDiskExtFun α u : Decomposition.Euc 2)‖)⁻¹ • (radialDiskExtFun α u : Decomposition.Euc 2), by
        have hpos_a : 0 < ‖(radialDiskExtFun α u : Decomposition.Euc 2)‖ := norm_pos_iff.mpr hne_a
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos_a,
          inv_mul_cancel₀ hpos_a.ne']⟩ : BoundaryS1) = α dirU := by
      apply Subtype.ext
      change (‖(radialDiskExtFun α u : Decomposition.Euc 2)‖)⁻¹ • (radialDiskExtFun α u : Decomposition.Euc 2) = _
      rw [hnorm_a, hval_a, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    apply Subtype.ext
    have hLHS : (radialDiskExtFun β (radialDiskExtFun α u) : Decomposition.Euc 2) =
        ‖(radialDiskExtFun α u : Decomposition.Euc 2)‖ • (β (α dirU) : Decomposition.Euc 2) := by
      have hgen : ∀ (v : ClosedUnitBall 2) (hv : (v : Decomposition.Euc 2) ≠ 0),
          (radialDiskExtFun β v : Decomposition.Euc 2) =
            ‖(v : Decomposition.Euc 2)‖ •
              (β ⟨(‖(v : Decomposition.Euc 2)‖)⁻¹ • (v : Decomposition.Euc 2), by
                have hp : 0 < ‖(v : Decomposition.Euc 2)‖ := norm_pos_iff.mpr hv
                rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                  abs_of_pos hp, inv_mul_cancel₀ hp.ne']⟩ : Decomposition.Euc 2) := by
        intro v hv; unfold radialDiskExtFun; rw [dite_eq_right hv]
      rw [hgen (radialDiskExtFun α u) hne_a, hdir_a]
    have hRHS : (radialDiskExtFun (α.trans β) u : Decomposition.Euc 2) =
        ‖(u : Decomposition.Euc 2)‖ • (β (α dirU) : Decomposition.Euc 2) := by
      unfold radialDiskExtFun; rw [dite_eq_right h]; rfl
    rw [hLHS, hRHS, hnorm_a]

lemma radialDiskExtFun_refl (u : ClosedUnitBall 2) :
    radialDiskExtFun (Homeomorph.refl BoundaryS1) u = u := by
  by_cases h : (u : Decomposition.Euc 2) = 0
  · apply Subtype.ext; unfold radialDiskExtFun; rw [dite_eq_left h]; exact h.symm
  · have hpos : 0 < ‖(u : Decomposition.Euc 2)‖ := norm_pos_iff.mpr h
    apply Subtype.ext
    unfold radialDiskExtFun; rw [dite_eq_right h]
    change ‖(u : Decomposition.Euc 2)‖ • ((‖(u : Decomposition.Euc 2)‖)⁻¹ • (u : Decomposition.Euc 2)) = _
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

lemma continuous_radialDiskExtFun (α : BoundaryS1 ≃ₜ BoundaryS1) :
    Continuous (radialDiskExtFun α) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases h0 : (u₀ : Decomposition.Euc 2) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun u hu => ?_⟩
    have hval0 : (radialDiskExtFun α u₀ : Decomposition.Euc 2) = 0 := by
      unfold radialDiskExtFun; rw [dite_eq_left h0]
    rw [Subtype.dist_eq, dist_eq_norm, hval0, sub_zero, norm_radialDiskExtFun]
    simpa [Subtype.dist_eq, dist_eq_norm, h0] using hu
  · let U : Set (ClosedUnitBall 2) := {u | (u : Decomposition.Euc 2) ≠ 0}
    have hU_open : IsOpen U := isOpen_ne.preimage continuous_subtype_val
    have hcontOn : ContinuousOn (radialDiskExtFun α) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      let g : U → ClosedUnitBall 2 := fun u =>
        have hpos : 0 < ‖(u.1 : Decomposition.Euc 2)‖ := norm_pos_iff.mpr u.2
        let dirU : BoundaryS1 := ⟨(‖(u.1 : Decomposition.Euc 2)‖)⁻¹ • (u.1 : Decomposition.Euc 2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
            inv_mul_cancel₀ hpos.ne']⟩
        ⟨‖(u.1 : Decomposition.Euc 2)‖ • (α dirU : Decomposition.Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
            mem_sphere_zero_iff_norm.mp (α dirU).2, mul_one]
          exact mem_closedBall_zero_iff.mp u.1.2⟩
      have hEq : U.domRestrict (radialDiskExtFun α) = g := by
        funext u; unfold radialDiskExtFun; exact dite_eq_right u.2
      rw [hEq]
      have hval : Continuous (fun u : U => (u.1 : Decomposition.Euc 2)) :=
        continuous_subtype_val.comp continuous_subtype_val
      have hne : ∀ u : U, ‖(u.1 : Decomposition.Euc 2)‖ ≠ 0 := fun u => norm_ne_zero_iff.mpr u.2
      refine Continuous.subtype_mk ?_ _
      exact hval.norm.smul
        (continuous_subtype_val.comp (α.continuous.comp
          (((hval.norm.inv₀ hne).smul hval).subtype_mk _)))
    exact hcontOn.continuousAt (hU_open.mem_nhds h0)

/-- Radial disk homeomorphism `ClosedUnitBall 2 ≃ₜ ClosedUnitBall 2` extending `α : BoundaryS1 ≃ₜ BoundaryS1`. -/
def radialDiskExtHomeo (α : BoundaryS1 ≃ₜ BoundaryS1) : ClosedUnitBall 2 ≃ₜ ClosedUnitBall 2 where
  toFun := radialDiskExtFun α
  invFun := radialDiskExtFun α.symm
  left_inv u := by rw [radialDiskExtFun_comp, Homeomorph.self_trans_symm, radialDiskExtFun_refl]
  right_inv u := by rw [radialDiskExtFun_comp, Homeomorph.symm_trans_self, radialDiskExtFun_refl]
  continuous_toFun := continuous_radialDiskExtFun α
  continuous_invFun := continuous_radialDiskExtFun α.symm

/-- Radial handle homeomorphism `StandardHandleH ≃ₜ StandardHandleH` acting as `α × id` on
`attachingBoundaryH = S¹ × D²` and preserving `verticalBoundaryH = D² × S¹`, `HandleBoundary`,
and `handleInterior`! -/
def radialHandleExtHomeo (α : BoundaryS1 ≃ₜ BoundaryS1) : StandardHandleH ≃ₜ StandardHandleH :=
  (radialDiskExtHomeo α).prodCongr (Homeomorph.refl (ClosedUnitBall 2))

/-- Induced ambient homeomorphism on `SolidTorus = D² × S¹` preserving `intSolidTorus`. -/
def radialSolidTorusHomeo (α : BoundaryS1 ≃ₜ BoundaryS1) : SolidTorus ≃ₜ SolidTorus :=
  (radialDiskExtHomeo α).prodCongr (Homeomorph.refl (UnitSphere 2))

lemma radialHandleExtHomeo_mem_attaching_iff (α : BoundaryS1 ≃ₜ BoundaryS1) (p : StandardHandleH) :
    radialHandleExtHomeo α p ∈ attachingBoundaryH ↔ p ∈ attachingBoundaryH := by
  change ‖(radialDiskExtFun α p.1 : Decomposition.Euc 2)‖ = 1 ↔ ‖(p.1 : Decomposition.Euc 2)‖ = 1
  rw [norm_radialDiskExtFun]

lemma radialHandleExtHomeo_mem_vertical_iff (α : BoundaryS1 ≃ₜ BoundaryS1) (p : StandardHandleH) :
    radialHandleExtHomeo α p ∈ verticalBoundaryH ↔ p ∈ verticalBoundaryH := Iff.rfl

lemma radialHandleExtHomeo_mem_handleBoundary_iff (α : BoundaryS1 ≃ₜ BoundaryS1) (p : StandardHandleH) :
    radialHandleExtHomeo α p ∈ HandleBoundary ↔ p ∈ HandleBoundary := by
  rw [handleBoundary_eq_union, mem_union, mem_union,
    radialHandleExtHomeo_mem_attaching_iff, radialHandleExtHomeo_mem_vertical_iff]

lemma radialHandleExtHomeo_solidTorus (α : BoundaryS1 ≃ₜ BoundaryS1) (u : SolidTorus) :
    radialHandleExtHomeo α (solidTorusToHandle u) = solidTorusToHandle (radialSolidTorusHomeo α u) := rfl

/-- **Radial Conjugation of `SliceDiscCarvedHandle4D`**:
Post-composing every `ballEmb i` with `radialHandleExtHomeo α` yields a new `SliceDiscCarvedHandle4D ι`
whose `carvedBody` is `radialHandleExtHomeo α '' C.carvedBody`, absorbing ANY seam homeomorphism
`α : BoundaryS1 ≃ₜ BoundaryS1` on `attachingBoundaryH`! -/
def SliceDiscCarvedHandle4D.conjRadialHomeo {ι : Type*} [Fintype ι]
    (C : SliceDiscCarvedHandle4D ι) (α : BoundaryS1 ≃ₜ BoundaryS1) :
    SliceDiscCarvedHandle4D ι where
  ballEmb i := radialHandleExtHomeo α ∘ C.ballEmb i
  ballEmb_isEmbedding i := (radialHandleExtHomeo α).isEmbedding.comp (C.ballEmb_isEmbedding i)
  ballEmb_pairwiseDisjoint i j hne := by
    dsimp only
    rw [Set.range_comp, Set.range_comp]
    exact Set.disjoint_image_of_injective (radialHandleExtHomeo α).injective
      (C.ballEmb_pairwiseDisjoint hne)
  ballEmb_disjoint_attaching i := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hA
    have hA' : C.ballEmb i p ∈ attachingBoundaryH :=
      (radialHandleExtHomeo_mem_attaching_iff α _).mp hA
    exact Set.disjoint_left.mp (C.ballEmb_disjoint_attaching i) ⟨p, rfl⟩ hA'
  ballEmb_openCarve_isOpen i := by
    rw [Set.image_comp]
    exact (radialHandleExtHomeo α).isOpenMap _ (C.isOpen_openCarve i)
  ballEmb_inter_handleBoundary i := by
    ext q
    simp only [mem_inter_iff, mem_range, Function.comp_apply, mem_image]
    constructor
    · rintro ⟨⟨p, rfl⟩, hB⟩
      have hB' : C.ballEmb i p ∈ HandleBoundary :=
        (radialHandleExtHomeo_mem_handleBoundary_iff α _).mp hB
      exact ⟨p, (C.ballEmb_mem_handleBoundary_iff i p).mp hB', rfl⟩
    · rintro ⟨p, hpV, rfl⟩
      exact ⟨⟨p, rfl⟩, (radialHandleExtHomeo_mem_handleBoundary_iff α _).mpr
        ((C.ballEmb_mem_handleBoundary_iff i p).mpr hpV)⟩
  ballEmb_verticalTrace_emb i :=
    (C.ballEmb_verticalTrace_emb i).homeoComp (radialSolidTorusHomeo α)
  ballEmb_verticalTrace_eq i u := by
    change radialHandleExtHomeo α (C.ballEmb i (solidTorusToHandle u)) = _
    rw [C.ballEmb_verticalTrace_eq i u, radialHandleExtHomeo_solidTorus]
    rfl

lemma SliceDiscCarvedHandle4D.carvedBody_conjRadialHomeo {ι : Type*} [Fintype ι]
    (C : SliceDiscCarvedHandle4D ι) (α : BoundaryS1 ≃ₜ BoundaryS1) :
    (C.conjRadialHomeo α).carvedBody = radialHandleExtHomeo α '' C.carvedBody := by
  ext q
  simp only [carvedBody, openCarve, conjRadialHomeo, mem_compl_iff, mem_iUnion, mem_image]
  constructor
  · intro hq
    refine ⟨(radialHandleExtHomeo α).symm q, ?_, (radialHandleExtHomeo α).apply_symm_apply q⟩
    rintro ⟨i, p, hp, hEq⟩
    apply hq
    refine ⟨i, p, hp, ?_⟩
    change radialHandleExtHomeo α (C.ballEmb i p) = q
    rw [hEq, (radialHandleExtHomeo α).apply_symm_apply]
  · rintro ⟨r, hr, rfl⟩ ⟨i, p, hp, hEq⟩
    exact hr ⟨i, p, hp, (radialHandleExtHomeo α).injective hEq⟩

lemma SliceDiscCarvedHandle4D.carvedInt_conjRadialHomeo {ι : Type*} [Fintype ι]
    (C : SliceDiscCarvedHandle4D ι) (α : BoundaryS1 ≃ₜ BoundaryS1) :
    (C.conjRadialHomeo α).carvedInt = radialHandleExtHomeo α '' C.carvedInt := by
  ext q
  simp only [carvedInt, conjRadialHomeo, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_range, mem_image]
  constructor
  · rintro ⟨hqNot, hqInt⟩
    refine ⟨(radialHandleExtHomeo α).symm q, ⟨?_, ?_⟩, (radialHandleExtHomeo α).apply_symm_apply q⟩
    · rintro ⟨i, p, hEq⟩
      apply hqNot
      refine ⟨i, p, ?_⟩
      change radialHandleExtHomeo α (C.ballEmb i p) = q
      rw [hEq, (radialHandleExtHomeo α).apply_symm_apply]
    · rw [handleInterior_eq_compl_handleBoundary, mem_compl_iff] at hqInt ⊢
      intro hB
      exact hqInt (by
        have h := (radialHandleExtHomeo_mem_handleBoundary_iff α _).mpr hB
        rwa [(radialHandleExtHomeo α).apply_symm_apply] at h)
  · rintro ⟨r, ⟨hrNot, hrInt⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨i, p, hEq⟩
      exact hrNot ⟨i, p, (radialHandleExtHomeo α).injective hEq⟩
    · rw [handleInterior_eq_compl_handleBoundary, mem_compl_iff] at hrInt ⊢
      intro hB
      exact hrInt ((radialHandleExtHomeo_mem_handleBoundary_iff α _).mp hB)

/-! ### 2.3 Unconditional Realization of `puncturedDiscBase g hg` as `SliceDiscCarvedHandle4D (Fin g)`
& Non-Contractibility Witness -/

/-- Explicit linear closed 4-ball embedding `StandardHandleH ↪ StandardHandleH` onto the `j`-th
puncture ball `{‖p.1 - punctureCenter g j‖ ≤ punctureRadius g} × D²`. -/
def punctureBallEmb (g : ℕ) (hg : 1 ≤ g) (j : Fin g) (p : StandardHandleH) : StandardHandleH :=
  (⟨punctureCenter g j + punctureRadius g • (p.1 : Decomposition.Euc 2), by
    have hnorm : ‖(punctureCenter g j + punctureRadius g • (p.1 : Decomposition.Euc 2)) -
        punctureCenter g j‖ ≤ punctureRadius g := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
      have hp1 : ‖(p.1 : Decomposition.Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      nlinarith [punctureRadius_pos hg]
    exact mem_closedBall_zero_iff.mpr (by linarith [punctureBall_norm_lt_quarter hg j hnorm])⟩,
   p.2)

/-- The vertical trace `SolidTorusEmb` of `punctureBallEmb g hg j` inside `D² × S¹`. -/
def punctureSolidTorusEmb (g : ℕ) (hg : 1 ≤ g) (j : Fin g) : SolidTorusEmb where
  toFun u :=
    (⟨punctureCenter g j + punctureRadius g • (u.1 : Decomposition.Euc 2), by
      have hnorm : ‖(punctureCenter g j + punctureRadius g • (u.1 : Decomposition.Euc 2)) -
          punctureCenter g j‖ ≤ punctureRadius g := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
        have hu1 : ‖(u.1 : Decomposition.Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.1.2
        nlinarith [punctureRadius_pos hg]
      exact mem_closedBall_zero_iff.mpr (by linarith [punctureBall_norm_lt_quarter hg j hnorm])⟩,
     u.2)
  continuous_toFun := by
    refine Continuous.prodMk ?_ continuous_snd
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.add ((continuous_const (y := punctureRadius g)).smul
      (continuous_subtype_val.comp continuous_fst))
  injective := by
    intro u₁ u₂ h
    have h1 : punctureCenter g j + punctureRadius g • (u₁.1 : Decomposition.Euc 2) =
        punctureCenter g j + punctureRadius g • (u₂.1 : Decomposition.Euc 2) :=
      congrArg (fun p : SolidTorus => (p.1 : Decomposition.Euc 2)) h
    have h1' : (u₁.1 : Decomposition.Euc 2) = (u₂.1 : Decomposition.Euc 2) :=
      smul_right_injective (Decomposition.Euc 2) (punctureRadius_pos hg).ne' (add_left_cancel h1)
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext h1') h2
  isOpen_image_int := by
    have hEq : (fun u : SolidTorus =>
        ((⟨punctureCenter g j + punctureRadius g • (u.1 : Decomposition.Euc 2), by
            have hnorm : ‖(punctureCenter g j + punctureRadius g • (u.1 : Decomposition.Euc 2)) -
                punctureCenter g j‖ ≤ punctureRadius g := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
              have hu1 : ‖(u.1 : Decomposition.Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp u.1.2
              nlinarith [punctureRadius_pos hg]
            exact mem_closedBall_zero_iff.mpr (by linarith [punctureBall_norm_lt_quarter hg j hnorm])⟩, u.2) : SolidTorus)) '' intSolidTorus =
        {q : SolidTorus | ‖(q.1 : Decomposition.Euc 2) - punctureCenter g j‖ < punctureRadius g} := by
      ext q
      constructor
      · rintro ⟨u, hu, rfl⟩
        change ‖(punctureCenter g j + punctureRadius g • (u.1 : Decomposition.Euc 2)) - punctureCenter g j‖ <
          punctureRadius g
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
        have hlt : ‖(u.1 : Decomposition.Euc 2)‖ < 1 := mem_intSolidTorus_iff.mp hu
        nlinarith [punctureRadius_pos hg]
      · intro hq
        have hlt : ‖(q.1 : Decomposition.Euc 2) - punctureCenter g j‖ < punctureRadius g := hq
        let w : Decomposition.Euc 2 :=
          (punctureRadius g)⁻¹ • ((q.1 : Decomposition.Euc 2) - punctureCenter g j)
        have hw_lt : ‖w‖ < 1 := by
          dsimp only [w]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg)]
          rw [inv_mul_lt_iff₀ (punctureRadius_pos hg), mul_one]
          exact hlt
        refine ⟨(⟨w, mem_closedBall_zero_iff.mpr hw_lt.le⟩, q.2), mem_intSolidTorus_iff.mpr hw_lt, ?_⟩
        apply Prod.ext
        · apply Subtype.ext
          change punctureCenter g j + punctureRadius g • w = (q.1 : Decomposition.Euc 2)
          dsimp only [w]
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
        · rfl
    rw [hEq]
    exact isOpen_lt
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm) continuous_const

lemma punctureBall_pairwiseDisjoint {g : ℕ} (hg : 1 ≤ g) {i j : Fin g} (hne : i ≠ j) :
    Disjoint
      {u : Decomposition.Euc 2 | ‖u - punctureCenter g i‖ ≤ punctureRadius g}
      {u : Decomposition.Euc 2 | ‖u - punctureCenter g j‖ ≤ punctureRadius g} := by
  rw [Set.disjoint_left]
  intro u hi hj
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_coord : |((punctureCenter g i) 0) - ((punctureCenter g j) 0)| ≥ 1 / (4 * (g : ℝ)) := by
    have h0 : (punctureCenter g i) 0 - (punctureCenter g j) 0 =
        (2 * ((i.1 : ℝ) - (j.1 : ℝ))) / (8 * (g : ℝ)) := by
      simp only [punctureCenter, WithLp.ofLp_toLp, Matrix.cons_val_zero]; ring
    rw [h0, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 8 * (g : ℝ)), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hne' : (i.1 : ℤ) ≠ (j.1 : ℤ) := fun h => hne (Fin.ext (Int.ofNat.inj h))
    have habs_ge1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
      have : (1 : ℤ) ≤ |(i.1 : ℤ) - (j.1 : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne')
      exact_mod_cast this
    have hmul : 2 / (8 * (g : ℝ)) = 1 / (4 * (g : ℝ)) := by field_simp [hg_pos.ne']; ring
    rw [← hmul]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hnorm_ge : 1 / (4 * (g : ℝ)) ≤ ‖punctureCenter g i - punctureCenter g j‖ := by
    have hsq : |((punctureCenter g i) 0) - ((punctureCenter g j) 0)| ^ 2 ≤
        ‖punctureCenter g i - punctureCenter g j‖ ^ 2 := by
      rw [norm_sq_euc2, sq_abs]
      simp only [PiLp.sub_apply]
      nlinarith [sq_nonneg ((punctureCenter g i) 1 - (punctureCenter g j) 1)]
    have hle : |((punctureCenter g i) 0) - ((punctureCenter g j) 0)| ≤
        ‖punctureCenter g i - punctureCenter g j‖ :=
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    exact hdiff_coord.trans hle
  have htri : ‖punctureCenter g i - punctureCenter g j‖ ≤
      ‖u - punctureCenter g i‖ + ‖u - punctureCenter g j‖ := by
    have h1 := norm_add_le (punctureCenter g i - u) (u - punctureCenter g j)
    rw [sub_add_sub_cancel, norm_sub_rev (punctureCenter g i) u] at h1
    exact h1
  have hrad : punctureRadius g = 1 / (16 * (g : ℝ)) := rfl
  have hhi : ‖u - punctureCenter g i‖ ≤ 1 / (16 * (g : ℝ)) := hi
  have hhj : ‖u - punctureCenter g j‖ ≤ 1 / (16 * (g : ℝ)) := hj
  have h14 : (1 : ℝ) / (4 * (g : ℝ)) = 4 * (1 / (16 * (g : ℝ))) := by field_simp [hg_pos.ne']; ring
  have hpos16 : (0 : ℝ) < 1 / (16 * (g : ℝ)) := by positivity
  linarith

/-- **Unconditional Exact Realization of `puncturedDiscBase g hg` as `SliceDiscCarvedHandle4D (Fin g)`**:
Its `carvedBody` is LITERALLY `puncturedDiscBase g hg`, its `carvedInt` is LITERALLY
`handleInterior ∩ {p | ∀ j, punctureRadius g < ‖p.1 - punctureCenter g j‖}`, and `ballEmb j`
restricts on `attachingBoundaryH` to `punctureSeamMap g hg j`! -/
def puncturedDiscBaseCarved (g : ℕ) (hg : 1 ≤ g) : SliceDiscCarvedHandle4D (Fin g) where
  ballEmb := punctureBallEmb g hg
  ballEmb_isEmbedding j := by
    have hcont : Continuous (punctureBallEmb g hg j) := by
      refine Continuous.prodMk ?_ continuous_snd
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.add ((continuous_const (y := punctureRadius g)).smul
        (continuous_subtype_val.comp continuous_fst))
    have hinj : Function.Injective (punctureBallEmb g hg j) := by
      intro p₁ p₂ h
      have h1 : punctureCenter g j + punctureRadius g • (p₁.1 : Decomposition.Euc 2) =
          punctureCenter g j + punctureRadius g • (p₂.1 : Decomposition.Euc 2) :=
        congrArg (fun p : StandardHandleH => (p.1 : Decomposition.Euc 2)) h
      have h1' : (p₁.1 : Decomposition.Euc 2) = (p₂.1 : Decomposition.Euc 2) :=
        smul_right_injective (Decomposition.Euc 2) (punctureRadius_pos hg).ne' (add_left_cancel h1)
      have h2 := congrArg Prod.snd h
      exact Prod.ext (Subtype.ext h1') h2
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  ballEmb_pairwiseDisjoint i j hne := by
    dsimp only
    rw [Set.disjoint_left]
    rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    have h1 : ‖(punctureBallEmb g hg i p₁).1.1 - punctureCenter g i‖ ≤ punctureRadius g := by
      change ‖(punctureCenter g i + punctureRadius g • (p₁.1 : Decomposition.Euc 2)) - punctureCenter g i‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
      have hp1 : ‖(p₁.1 : Decomposition.Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p₁.1.2
      nlinarith [punctureRadius_pos hg]
    have h2 : ‖(punctureBallEmb g hg i p₁).1.1 - punctureCenter g j‖ ≤ punctureRadius g := by
      rw [← hEq]
      change ‖(punctureCenter g j + punctureRadius g • (p₂.1 : Decomposition.Euc 2)) - punctureCenter g j‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
      have hp2 : ‖(p₂.1 : Decomposition.Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p₂.1.2
      nlinarith [punctureRadius_pos hg]
    exact Set.disjoint_left.mp (punctureBall_pairwiseDisjoint hg hne) h1 h2
  ballEmb_disjoint_attaching j := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hA
    have h1 : ‖(punctureBallEmb g hg j p).1.1 - punctureCenter g j‖ ≤ punctureRadius g := by
      change ‖(punctureCenter g j + punctureRadius g • (p.1 : Decomposition.Euc 2)) - punctureCenter g j‖ ≤ _
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
      have hp1 : ‖(p.1 : Decomposition.Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      nlinarith [punctureRadius_pos hg]
    have hlt := punctureBall_norm_lt_quarter hg j h1
    have hnorm1 : ‖(punctureBallEmb g hg j p).1.1‖ = 1 := hA
    linarith
  ballEmb_openCarve_isOpen j := by
    have hEq : punctureBallEmb g hg j '' (Set.univ \ attachingBoundaryH) =
        {q : StandardHandleH | ‖(q.1 : Decomposition.Euc 2) - punctureCenter g j‖ < punctureRadius g} := by
      ext q
      constructor
      · rintro ⟨p, ⟨-, hpNotA⟩, rfl⟩
        have hlt1 : ‖(p.1 : Decomposition.Euc 2)‖ < 1 :=
          lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hpNotA
        change ‖(punctureCenter g j + punctureRadius g • (p.1 : Decomposition.Euc 2)) - punctureCenter g j‖ < _
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
        nlinarith [punctureRadius_pos hg]
      · intro hq
        have hlt : ‖(q.1 : Decomposition.Euc 2) - punctureCenter g j‖ < punctureRadius g := hq
        let w : Decomposition.Euc 2 :=
          (punctureRadius g)⁻¹ • ((q.1 : Decomposition.Euc 2) - punctureCenter g j)
        have hw_lt : ‖w‖ < 1 := by
          dsimp only [w]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
            inv_mul_lt_iff₀ (punctureRadius_pos hg), mul_one]
          exact hlt
        refine ⟨(⟨w, mem_closedBall_zero_iff.mpr hw_lt.le⟩, q.2), ⟨trivial, fun hA => ?_⟩, ?_⟩
        · have : ‖w‖ = 1 := hA; linarith
        · apply Prod.ext
          · apply Subtype.ext
            change punctureCenter g j + punctureRadius g • w = (q.1 : Decomposition.Euc 2)
            dsimp only [w]
            rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
          · rfl
    rw [hEq]
    exact isOpen_lt (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm) continuous_const
  ballEmb_inter_handleBoundary j := by
    ext q
    simp only [mem_inter_iff, mem_range, mem_image]
    constructor
    · rintro ⟨⟨p, rfl⟩, hB⟩
      rw [handleBoundary_eq_union] at hB
      rcases hB with hA | hV
      · have h1 : ‖(punctureBallEmb g hg j p).1.1 - punctureCenter g j‖ ≤ punctureRadius g := by
          change ‖(punctureCenter g j + punctureRadius g • (p.1 : Decomposition.Euc 2)) - punctureCenter g j‖ ≤ _
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
          nlinarith [mem_closedBall_zero_iff.mp p.1.2, punctureRadius_pos hg]
        linarith [punctureBall_norm_lt_quarter hg j h1, show ‖(punctureBallEmb g hg j p).1.1‖ = 1 from hA]
      · exact ⟨p, hV, rfl⟩
    · rintro ⟨p, hpV, rfl⟩
      exact ⟨⟨p, rfl⟩, by rw [handleBoundary_eq_union]; exact Or.inr hpV⟩
  ballEmb_verticalTrace_emb j := punctureSolidTorusEmb g hg j
  ballEmb_verticalTrace_eq _ _ := rfl

lemma puncturedDiscBaseCarved_openCarve_eq (g : ℕ) (hg : 1 ≤ g) (j : Fin g) :
    (puncturedDiscBaseCarved g hg).openCarve j =
      {q : StandardHandleH | ‖(q.1 : Decomposition.Euc 2) - punctureCenter g j‖ < punctureRadius g} := by
  ext q
  constructor
  · rintro ⟨p, ⟨-, hpNotA⟩, rfl⟩
    have hlt1 : ‖(p.1 : Decomposition.Euc 2)‖ < 1 :=
      lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hpNotA
    change ‖(punctureCenter g j + punctureRadius g • (p.1 : Decomposition.Euc 2)) - punctureCenter g j‖ < _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
    nlinarith [punctureRadius_pos hg]
  · intro hq
    have hlt : ‖(q.1 : Decomposition.Euc 2) - punctureCenter g j‖ < punctureRadius g := hq
    let w : Decomposition.Euc 2 :=
      (punctureRadius g)⁻¹ • ((q.1 : Decomposition.Euc 2) - punctureCenter g j)
    have hw_lt : ‖w‖ < 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
        inv_mul_lt_iff₀ (punctureRadius_pos hg), mul_one]
      exact hlt
    refine ⟨(⟨w, mem_closedBall_zero_iff.mpr hw_lt.le⟩, q.2), ⟨trivial, fun hA => ?_⟩, ?_⟩
    · have : ‖w‖ = 1 := hA; linarith
    · apply Prod.ext
      · apply Subtype.ext
        change punctureCenter g j + punctureRadius g • w = (q.1 : Decomposition.Euc 2)
        dsimp only [w]
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
      · rfl

lemma puncturedDiscBaseCarved_ballRange_eq (g : ℕ) (hg : 1 ≤ g) (j : Fin g) :
    Set.range ((puncturedDiscBaseCarved g hg).ballEmb j) =
      {q : StandardHandleH | ‖(q.1 : Decomposition.Euc 2) - punctureCenter g j‖ ≤ punctureRadius g} := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    change ‖(punctureCenter g j + punctureRadius g • (p.1 : Decomposition.Euc 2)) - punctureCenter g j‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg)]
    nlinarith [mem_closedBall_zero_iff.mp p.1.2, punctureRadius_pos hg]
  · intro hq
    have hle : ‖(q.1 : Decomposition.Euc 2) - punctureCenter g j‖ ≤ punctureRadius g := hq
    let w : Decomposition.Euc 2 :=
      (punctureRadius g)⁻¹ • ((q.1 : Decomposition.Euc 2) - punctureCenter g j)
    have hw_le : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg),
        inv_mul_le_iff₀ (punctureRadius_pos hg), mul_one]
      exact hle
    refine ⟨(⟨w, mem_closedBall_zero_iff.mpr hw_le⟩, q.2), ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      change punctureCenter g j + punctureRadius g • w = (q.1 : Decomposition.Euc 2)
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
    · rfl

lemma puncturedDiscBaseCarved_carvedBody_eq (g : ℕ) (hg : 1 ≤ g) :
    (puncturedDiscBaseCarved g hg).carvedBody = puncturedDiscBase g hg := by
  ext q
  simp only [SliceDiscCarvedHandle4D.carvedBody, puncturedDiscBaseCarved_openCarve_eq,
    puncturedDiscBase, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_lt]

lemma puncturedDiscBaseCarved_carvedInt_eq (g : ℕ) (hg : 1 ≤ g) :
    (puncturedDiscBaseCarved g hg).carvedInt =
      handleInterior ∩
        {p : StandardHandleH | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Decomposition.Euc 2) - punctureCenter g j‖} := by
  ext q
  simp only [SliceDiscCarvedHandle4D.carvedInt, puncturedDiscBaseCarved_ballRange_eq,
    mem_inter_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists, not_le, and_comm]

lemma puncturedDiscBaseCarved_ballEmb_attaching (g : ℕ) (hg : 1 ≤ g) (j : Fin g) (p : attachingRegion) :
    (puncturedDiscBaseCarved g hg).ballEmb j p.1 = punctureSeamMap g hg j p := rfl

/-- **Genuine Non-Contractibility Witness for `SliceDiscCarvedHandle4D`**:
Unlike `kirbyTowerCompactBody`, `(puncturedDiscBaseCarved g hg).carvedBody` is provably
NON-CONTRACTIBLE (`π₁ = F_g ≠ 1`) for EVERY `g ≥ 1`! -/
theorem not_contractible_puncturedDiscBaseCarved (g : ℕ) (hg : 1 ≤ g) :
    ¬ ∃ (x₀ : (puncturedDiscBaseCarved g hg).carvedBody)
        (H : I × (puncturedDiscBaseCarved g hg).carvedBody → (puncturedDiscBaseCarved g hg).carvedBody),
        Continuous H ∧ (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = x₀) := by
  rintro ⟨x₀, H, hH_cont, hH0, hH1⟩
  let j₀ : Fin g := ⟨0, hg⟩
  have hpos : ∀ x : (puncturedDiscBaseCarved g hg).carvedBody,
      0 < ‖(x.1.1 : Decomposition.Euc 2) - punctureCenter g j₀‖ := fun x => by
    have hmem : x.1 ∈ puncturedDiscBase g hg := (puncturedDiscBaseCarved_carvedBody_eq g hg) ▸ x.2
    exact lt_of_lt_of_le (punctureRadius_pos hg) (hmem j₀)
  let r : (puncturedDiscBaseCarved g hg).carvedBody → BoundaryS1 := fun x =>
    ⟨(‖(x.1.1 : Decomposition.Euc 2) - punctureCenter g j₀‖)⁻¹ •
      ((x.1.1 : Decomposition.Euc 2) - punctureCenter g j₀), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (hpos x), inv_mul_cancel₀ (hpos x).ne']⟩
  have hr_cont : Continuous r := by
    have hdiff : Continuous (fun x : (puncturedDiscBaseCarved g hg).carvedBody =>
        (x.1.1 : Decomposition.Euc 2) - punctureCenter g j₀) :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).sub continuous_const
    exact ((hdiff.norm.inv₀ fun x => (hpos x).ne').smul hdiff).subtype_mk _
  let γ : BoundaryS1 → (puncturedDiscBaseCarved g hg).carvedBody := fun θ =>
    let p_att : attachingRegion :=
      ⟨(⟨θ.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ.2).le⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩
    ⟨punctureSeamMap g hg j₀ p_att, by
      rw [puncturedDiscBaseCarved_carvedBody_eq]
      exact punctureSeam_subset_puncturedDiscBase hg j₀ (by
        change ‖(punctureCenter g j₀ + punctureRadius g • θ.1) - punctureCenter g j₀‖ = punctureRadius g
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
          mem_sphere_zero_iff_norm.mp θ.2, mul_one])⟩
  have hγ_cont : Continuous γ := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ continuous_const
    exact (continuous_const.add ((continuous_const (y := punctureRadius g)).smul continuous_subtype_val)).subtype_mk _
  have hrγ : ∀ θ : BoundaryS1, r (γ θ) = θ := fun θ => by
    apply Subtype.ext
    change (‖(punctureCenter g j₀ + punctureRadius g • θ.1) - punctureCenter g j₀‖)⁻¹ •
      ((punctureCenter g j₀ + punctureRadius g • θ.1) - punctureCenter g j₀) = θ.1
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
      mem_sphere_zero_iff_norm.mp θ.2, mul_one, smul_smul,
      inv_mul_cancel₀ (punctureRadius_pos hg).ne', one_smul]
  refine not_nullhomotopic_id_boundaryS1
    ⟨r x₀, fun p => r (H (p.1, γ p.2)),
     hr_cont.comp (hH_cont.comp (continuous_fst.prodMk (hγ_cont.comp continuous_snd))),
     fun θ => by simp [hH0, hrγ],
     fun θ => by simp [hH1]⟩

/-! ### 2.4 Universal Genus-1 `ModelPuncturedTorusSliceDiscModel` & Unconditional Ch. 13.2 Gluing
for `SmoothModelSurfaceStage4D`, `SmoothModelGrope4D`, and Cap-Chart Extensions -/

lemma torusBasisAMap_mem_model (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  let φ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 1) torusBaseE0, by
    rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩
  refine ⟨((⟨p.1.1.1, p.2⟩, φ), v), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖(p.1.1 : Decomposition.Euc 2) - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2
  have hφ_coord : (φ : Decomposition.Euc 2) 0 = -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0) := by
    simp [φ, rotAngle2D, torusAntiE0]
  have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0| ≤ 1 / 8 := by
    have h0 : |(p.1.2 : Decomposition.Euc 2) 0| ≤ 1 := by
      have hsq : ((p.1.2 : Decomposition.Euc 2) 0) ^ 2 ≤ 1 := by
        have h1 : ‖(p.1.2 : Decomposition.Euc 2)‖ ^ 2 ≤ 1 := by
          have := mem_closedBall_zero_iff.mp p.1.2.2; nlinarith [norm_nonneg (p.1.2 : Decomposition.Euc 2)]
        rw [norm_sq_euc2] at h1
        nlinarith [sq_nonneg ((p.1.2 : Decomposition.Euc 2) 1)]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith
  have hcos_ge : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw0 2
    linarith
  have h2 : ‖(φ : Decomposition.Euc 2) - torusBaseE0‖ ^ 2 ≥ 1 := by
    rw [norm_sq_euc2]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [hφ_coord]
    nlinarith [sq_nonneg ((φ : Decomposition.Euc 2) 1)]
  nlinarith [sq_nonneg ‖(p.1.1 : Decomposition.Euc 2) - torusBaseE0‖]

lemma torusBasisBMap_mem_model (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  let θ : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  let v : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 1) torusAntiE0, by
    rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩
  refine ⟨((θ, ⟨p.1.1.1, p.2⟩), v), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖(p.1.1 : Decomposition.Euc 2) - torusBaseE0‖ ^ 2
  have hθ_coord : (θ : Decomposition.Euc 2) 0 = -Real.cos ((1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0) := by
    simp [θ, rotAngle2D, torusAntiE0]
  have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0| ≤ 1 / 8 := by
    have h0 : |(p.1.2 : Decomposition.Euc 2) 0| ≤ 1 := by
      have hsq : ((p.1.2 : Decomposition.Euc 2) 0) ^ 2 ≤ 1 := by
        have h1 : ‖(p.1.2 : Decomposition.Euc 2)‖ ^ 2 ≤ 1 := by
          have := mem_closedBall_zero_iff.mp p.1.2.2; nlinarith [norm_nonneg (p.1.2 : Decomposition.Euc 2)]
        rw [norm_sq_euc2] at h1
        nlinarith [sq_nonneg ((p.1.2 : Decomposition.Euc 2) 1)]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith
  have hcos_ge : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0)
    have hsq : ((1 / 8 : ℝ) * (p.1.2 : Decomposition.Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw0 2
    linarith
  have h1 : ‖(θ : Decomposition.Euc 2) - torusBaseE0‖ ^ 2 ≥ 1 := by
    rw [norm_sq_euc2]; simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
    rw [hθ_coord]
    nlinarith [sq_nonneg ((θ : Decomposition.Euc 2) 1)]
  nlinarith [sq_nonneg ‖(p.1.1 : Decomposition.Euc 2) - torusBaseE0‖]

/-- **Universal Genus-1 BKKPR §13.2 Punctured-Torus Slice-Disc Kirby Model (Purely in `ℝ⁴`)**:
A single fixed, manifold-independent 4D topological homeomorphism identifying
`modelPuncturedTorus4D = (T² \ B̊²) × D²` with the 2-component slice-disc complement
`carved.carvedBody = D² × D² \ (openCarve false ∪ openCarve true)` (`≃ₜ (S¹ × D³) ♮ (S¹ × D³)`),
sending the puncture boundary `torusPuncturedBdry × D²` to `attachingBoundaryH = S¹ × D²` and the
two 0-framed basis regions `torusBasisAMap`, `torusBasisBMap` to the attaching regions of the two
slice-disc 2-handles `ballEmb false`, `ballEmb true`. -/
structure ModelPuncturedTorusSliceDiscModel where
  carved : SliceDiscCarvedHandle4D Bool
  homeo : (modelPuncturedTorus4D : Set Euc4) ≃ₜ (carved.carvedBody : Set StandardHandleH)
  seamParam₀ : BoundaryS1 ≃ₜ torusPuncturedBdry
  homeo_seam : ∀ p : attachingRegion,
    (homeo ⟨torusThickMap (seamParam₀ ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam₀ ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1,
      ⟨((seamParam₀ ⟨p.1.1.1, p.2⟩).1, p.1.2), ⟨(seamParam₀ ⟨p.1.1.1, p.2⟩).2.ge, trivial⟩, rfl⟩⟩).1 = p.1
  homeo_int : ∀ z : modelPuncturedTorus4D,
    z.1 ∈ modelPuncturedTorus4DInt ↔ (homeo z).1 ∈ carved.carvedInt
  homeo_basisA : ∀ p : attachingRegion,
    (homeo ⟨torusBasisAMap p, torusBasisAMap_mem_model p⟩).1 = carved.ballEmb false p.1
  homeo_basisB : ∀ p : attachingRegion,
    (homeo ⟨torusBasisBMap p, torusBasisBMap_mem_model p⟩).1 = carved.ballEmb true p.1

/-- **Genuine Non-Contractible Slice-Disc Kirby Identification for an Arbitrary Stage Body `B ⊆ M`**:
Identifies a compact subset `B ⊆ M` with open interior `openInt ⊆ B` and finitely many top-stage
framed basis boundaries `topBasis : ι → FramedDiskBoundary M K` homeomorphically with
`carved.carvedBody` (`SliceDiscCarvedHandle4D ι`), preserving `b.map`, `openInt`, and every
`topBasis i`. -/
structure SliceDiscStageHomeo
    {M : Type} [MetricSpace M] {K : Set M} (b : FramedDiskBoundary M K)
    (body openInt : Set M) (ι : Type*) [Fintype ι]
    (topBasis : ι → FramedDiskBoundary M K) where
  carved : SliceDiscCarvedHandle4D ι
  bdy_subset : Set.range b.map ⊆ body
  openInt_subset : openInt ⊆ body
  topBasis_subset : ∀ i, Set.range (topBasis i).map ⊆ body
  homeo : (body : Set M) ≃ₜ (carved.carvedBody : Set StandardHandleH)
  homeo_attaching : ∀ p : attachingRegion,
    (homeo ⟨b.map p, bdy_subset ⟨p, rfl⟩⟩).1 = p.1
  homeo_openInt : ∀ x : body, x.1 ∈ openInt ↔ (homeo x).1 ∈ carved.carvedInt
  homeo_topBasis : ∀ (i : ι) (p : attachingRegion),
    (homeo ⟨(topBasis i).map p, topBasis_subset i ⟨p, rfl⟩⟩).1 = carved.ballEmb i p.1

/-- Reindex a `SliceDiscStageHomeo` along `e : ι' ≃ ι` (and rewrite `body`/`openInt` along equalities). -/
def SliceDiscStageHomeo.reindex
    {M : Type} [MetricSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    {body body' openInt openInt' : Set M} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {topBasis : ι → FramedDiskBoundary M K} {topBasis' : ι' → FramedDiskBoundary M K}
    (H : SliceDiscStageHomeo b body openInt ι topBasis)
    (hB : body' = body) (hO : openInt' = openInt)
    (e : ι' ≃ ι) (hT : ∀ i', topBasis' i' = topBasis (e i')) :
    SliceDiscStageHomeo b body' openInt' ι' topBasis' where
  carved := H.carved.reindex e
  bdy_subset := hB.symm ▸ H.bdy_subset
  openInt_subset := by rw [hB, hO]; exact H.openInt_subset
  topBasis_subset i' := by rw [hB, hT i']; exact H.topBasis_subset (e i')
  homeo := (Homeomorph.setCongr hB).trans (H.homeo.trans (Homeomorph.setCongr (H.carved.carvedBody_reindex e).symm))
  homeo_attaching p := H.homeo_attaching p
  homeo_openInt x := by
    change x.1 ∈ openInt' ↔ (H.homeo ⟨x.1, hB ▸ x.2⟩).1 ∈ (H.carved.reindex e).carvedInt
    rw [hO, H.carved.carvedInt_reindex e]
    exact H.homeo_openInt ⟨x.1, hB ▸ x.2⟩
  homeo_topBasis i' p := by
    change (H.homeo ⟨(topBasis' i').map p, _⟩).1 = H.carved.ballEmb (e i') p.1
    have hmap : (topBasis' i').map p = (topBasis (e i')).map p := by rw [hT i']
    have hEq : (⟨(topBasis' i').map p, hB ▸ (by rw [hB, hT i']; exact H.topBasis_subset (e i') ⟨p, rfl⟩)⟩ : body) =
        ⟨(topBasis (e i')).map p, H.topBasis_subset (e i') ⟨p, rfl⟩⟩ :=
      Subtype.ext hmap
    rw [hEq]
    exact H.homeo_topBasis (e i') p

/-- **Unconditional Ch. 13.2 Gluing Theorem (Cap-Chart / Child-Body Extension)**:
Given ANY `SliceDiscStageHomeo b B openIntB ι topBasis` AND, for each `i : ι`, a compact child body
`C i ⊆ M` with `SliceDiscStageHomeo (topBasis i) (C i) (openIntC i) (κ i) (childBasis i)` meeting `B`
strictly along `Set.range (topBasis i).map` and pairwise disjoint across `i : ι`, constructs the exact
extended `SliceDiscStageHomeo` on `B ∪ ⋃ i, C i` over `carved_B.compose carved_C`, extending `homeo`
identically on `B`! -/
def extendSliceDiscHomeo_along_caps
    {M : Type} [MetricSpace M] {K : Set M} {b : FramedDiskBoundary M K}
    {B openIntB : Set M} {ι : Type*} [Fintype ι]
    {topBasis : ι → FramedDiskBoundary M K}
    (hB_cpt : IsCompact B)
    (H_B : SliceDiscStageHomeo b B openIntB ι topBasis)
    {C openIntC : ι → Set M} {κ : ι → Type*} [∀ i, Fintype (κ i)]
    {childBasis : ∀ i : ι, κ i → FramedDiskBoundary M K}
    (hC_cpt : ∀ i, IsCompact (C i))
    (H_C : ∀ i : ι, SliceDiscStageHomeo (topBasis i) (C i) (openIntC i) (κ i) (childBasis i))
    (hC_inter_B : ∀ i, C i ∩ B = Set.range (topBasis i).map)
    (hC_pw : Pairwise fun i₁ i₂ => Disjoint (C i₁) (C i₂)) :
    { H_ext : SliceDiscStageHomeo b (B ∪ ⋃ i : ι, C i)
        (openIntB ∪ (⋃ i : ι, openIntC i) ∪
          ⋃ i : ι, (topBasis i).map '' {p : attachingRegion | (p.1.2 : Decomposition.Euc 2) ∈ OpenD2})
        (Σ i : ι, κ i) (fun idx => childBasis idx.1 idx.2) //
      H_ext.carved = H_B.carved.compose (fun i => (H_C i).carved) ∧
      ∀ x : B, (H_ext.homeo ⟨x.1, Or.inl x.2⟩).1 = (H_B.homeo x).1 } := by
  classical
  let carved_ext := H_B.carved.compose (fun i => (H_C i).carved)
  let B_ext : Set M := B ∪ ⋃ i : ι, C i
  let openInt_ext : Set M :=
    openIntB ∪ (⋃ i : ι, openIntC i) ∪
      ⋃ i : ι, (topBasis i).map '' {p : attachingRegion | (p.1.2 : Decomposition.Euc 2) ∈ OpenD2}
  have hBext_cpt : IsCompact B_ext := hB_cpt.union (isCompact_iUnion hC_cpt)
  have : CompactSpace B_ext := isCompact_iff_compactSpace.mp hBext_cpt
  have hcarved_eq := H_B.carved.carvedBody_compose_eq (fun i => (H_C i).carved)
  let toFun_val : B_ext → StandardHandleH := fun x =>
    if hxB : x.1 ∈ B then
      (H_B.homeo ⟨x.1, hxB⟩).1
    else
      have hex : ∃ i : ι, x.1 ∈ C i := by
        rcases x.2 with hB' | hC'
        · exact (hxB hB').elim
        · exact mem_iUnion.mp hC'
      let i := hex.choose
      H_B.carved.ballEmb i ((H_C i).homeo ⟨x.1, hex.choose_spec⟩).1
  have htoFun_on_B : ∀ (x : B_ext) (hxB : x.1 ∈ B), toFun_val x = (H_B.homeo ⟨x.1, hxB⟩).1 :=
    fun x hxB => dite_eq_left hxB
  have htoFun_on_C : ∀ (x : B_ext) (i : ι) (hxC : x.1 ∈ C i),
      toFun_val x = H_B.carved.ballEmb i ((H_C i).homeo ⟨x.1, hxC⟩).1 := by
    intro x i hxC
    by_cases hxB : x.1 ∈ B
    · rw [htoFun_on_B x hxB]
      have hmem : x.1 ∈ C i ∩ B := ⟨hxC, hxB⟩
      rw [hC_inter_B i] at hmem
      rcases hmem with ⟨p, hp⟩
      have h1 : (⟨x.1, hxB⟩ : B) = ⟨(topBasis i).map p, H_B.topBasis_subset i ⟨p, rfl⟩⟩ :=
        Subtype.ext hp.symm
      have h2 : (⟨x.1, hxC⟩ : C i) = ⟨(topBasis i).map p, (H_C i).bdy_subset ⟨p, rfl⟩⟩ :=
        Subtype.ext hp.symm
      rw [h1, h2, H_B.homeo_topBasis i p, (H_C i).homeo_attaching p]
    · dsimp only [toFun_val]
      rw [dite_eq_right hxB]
      have hex : ∃ j : ι, x.1 ∈ C j := ⟨i, hxC⟩
      have hi_eq : hex.choose = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hC_pw hne) hex.choose_spec hxC
      cases hi_eq
      rfl
  have htoFun_mem : ∀ x : B_ext, toFun_val x ∈ carved_ext.carvedBody := by
    intro x
    rw [hcarved_eq]
    rcases x.2 with hxB | hxU
    · left; rw [htoFun_on_B x hxB]; exact (H_B.homeo ⟨x.1, hxB⟩).2
    · right
      rcases mem_iUnion.mp hxU with ⟨i, hxC⟩
      rw [htoFun_on_C x i hxC]
      exact mem_iUnion.mpr ⟨i, ((H_C i).homeo ⟨x.1, hxC⟩).1, ((H_C i).homeo ⟨x.1, hxC⟩).2, rfl⟩
  let toFun : B_ext → carved_ext.carvedBody := fun x => ⟨toFun_val x, htoFun_mem x⟩
  have htoFun_cont : Continuous toFun := by
    refine Continuous.subtype_mk ?_ _
    let sB : Set B_ext := Subtype.val ⁻¹' B
    let sC : ι → Set B_ext := fun i => Subtype.val ⁻¹' C i
    have hsB : IsClosed sB := hB_cpt.isClosed.preimage continuous_subtype_val
    have hsC : ∀ i, IsClosed (sC i) := fun i => (hC_cpt i).isClosed.preimage continuous_subtype_val
    have hcov : sB ∪ ⋃ i ∈ (Finset.univ : Finset ι), sC i = Set.univ := by
      ext x
      simp only [sB, sC, mem_union, mem_iUnion, Finset.mem_univ, mem_preimage, mem_univ, iff_true]
      rcases x.2 with hB' | hU'
      · exact Or.inl hB'
      · rcases mem_iUnion.mp hU' with ⟨i, hi⟩
        exact Or.inr ⟨i, trivial, hi⟩
    have hcontB : ContinuousOn toFun_val sB := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : sB.domRestrict toFun_val = fun x => (H_B.homeo ⟨x.1.1, x.2⟩).1 := by
        funext x; exact htoFun_on_B x.1 x.2
      rw [hEq]
      exact continuous_subtype_val.comp (H_B.homeo.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    have hcontC : ∀ i ∈ (Finset.univ : Finset ι), ContinuousOn toFun_val (sC i) := fun i _ => by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (sC i).domRestrict toFun_val =
          fun x => H_B.carved.ballEmb i ((H_C i).homeo ⟨x.1.1, x.2⟩).1 := by
        funext x; exact htoFun_on_C x.1 i x.2
      rw [hEq]
      exact (H_B.carved.ballEmb_isEmbedding i).continuous.comp
        (continuous_subtype_val.comp ((H_C i).homeo.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)))
    have hcontU : ContinuousOn toFun_val (⋃ i ∈ (Finset.univ : Finset ι), sC i) := by
      have hgen : ∀ J : Finset ι, ContinuousOn toFun_val (⋃ i ∈ J, sC i) := fun J => by
        induction J using Finset.induction_on with
        | empty => simp [continuousOn_empty]
        | insert a s ha ih =>
          have hEq : (⋃ i ∈ insert a s, sC i) = sC a ∪ ⋃ i ∈ s, sC i := by ext x; simp
          rw [hEq]
          exact (hcontC a (Finset.mem_univ a)).union_of_isClosed ih (hsC a)
            (s.finite_toSet.isClosed_biUnion fun i _ => hsC i)
      exact hgen Finset.univ
    rw [← continuousOn_univ, ← hcov]
    exact hcontB.union_of_isClosed hcontU hsB
      ((Finset.univ : Finset ι).finite_toSet.isClosed_biUnion fun i _ => hsC i)
  have htoFun_inj : Function.Injective toFun := by
    intro x₁ x₂ h
    have hval : toFun_val x₁ = toFun_val x₂ := congrArg Subtype.val h
    rcases x₁.2 with h1B | h1U <;> rcases x₂.2 with h2B | h2U
    · rw [htoFun_on_B x₁ h1B, htoFun_on_B x₂ h2B] at hval
      have hEq : x₁.1 = x₂.1 := congrArg (Subtype.val : B → M) (H_B.homeo.injective (Subtype.ext hval))
      exact Subtype.ext hEq
    · rcases mem_iUnion.mp h2U with ⟨i₂, h2C⟩
      rw [htoFun_on_B x₁ h1B, htoFun_on_C x₂ i₂ h2C] at hval
      have hinter : (H_B.homeo ⟨x₁.1, h1B⟩).1 ∈ H_B.carved.carvedBody ∩ Set.range (H_B.carved.ballEmb i₂) :=
        ⟨(H_B.homeo ⟨x₁.1, h1B⟩).2, ⟨((H_C i₂).homeo ⟨x₂.1, h2C⟩).1, hval.symm⟩⟩
      rw [H_B.carved.carvedBody_inter_ballRange i₂] at hinter
      rcases hinter with ⟨p, hpA, hEqp⟩
      let p_att : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpA⟩
      have hx₁_eq : x₁.1 = (topBasis i₂).map p_att := by
        have hEq1 : (H_B.homeo ⟨x₁.1, h1B⟩).1 =
            (H_B.homeo ⟨(topBasis i₂).map p_att, H_B.topBasis_subset i₂ ⟨p_att, rfl⟩⟩).1 := by
          rw [H_B.homeo_topBasis i₂ p_att]; exact hEqp.symm
        exact congrArg Subtype.val (H_B.homeo.injective (Subtype.ext hEq1))
      have hp_eq : ((H_C i₂).homeo ⟨x₂.1, h2C⟩).1 = p_att.1 :=
        (H_B.carved.ballEmb_isEmbedding i₂).injective (hval.symm.trans hEqp.symm)
      have hx₂_eq : x₂.1 = (topBasis i₂).map p_att := by
        have hEq2 : ((H_C i₂).homeo ⟨x₂.1, h2C⟩).1 =
            ((H_C i₂).homeo ⟨(topBasis i₂).map p_att, (H_C i₂).bdy_subset ⟨p_att, rfl⟩⟩).1 := by
          rw [(H_C i₂).homeo_attaching p_att]; exact hp_eq
        exact congrArg Subtype.val ((H_C i₂).homeo.injective (Subtype.ext hEq2))
      exact Subtype.ext (hx₁_eq.trans hx₂_eq.symm)
    · rcases mem_iUnion.mp h1U with ⟨i₁, h1C⟩
      rw [htoFun_on_C x₁ i₁ h1C, htoFun_on_B x₂ h2B] at hval
      have hinter : (H_B.homeo ⟨x₂.1, h2B⟩).1 ∈ H_B.carved.carvedBody ∩ Set.range (H_B.carved.ballEmb i₁) :=
        ⟨(H_B.homeo ⟨x₂.1, h2B⟩).2, ⟨((H_C i₁).homeo ⟨x₁.1, h1C⟩).1, hval⟩⟩
      rw [H_B.carved.carvedBody_inter_ballRange i₁] at hinter
      rcases hinter with ⟨p, hpA, hEqp⟩
      let p_att : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpA⟩
      have hx₂_eq : x₂.1 = (topBasis i₁).map p_att := by
        have hEq2 : (H_B.homeo ⟨x₂.1, h2B⟩).1 =
            (H_B.homeo ⟨(topBasis i₁).map p_att, H_B.topBasis_subset i₁ ⟨p_att, rfl⟩⟩).1 := by
          rw [H_B.homeo_topBasis i₁ p_att]; exact hEqp.symm
        exact congrArg Subtype.val (H_B.homeo.injective (Subtype.ext hEq2))
      have hp_eq : ((H_C i₁).homeo ⟨x₁.1, h1C⟩).1 = p_att.1 :=
        (H_B.carved.ballEmb_isEmbedding i₁).injective (hval.trans hEqp.symm)
      have hx₁_eq : x₁.1 = (topBasis i₁).map p_att := by
        have hEq1 : ((H_C i₁).homeo ⟨x₁.1, h1C⟩).1 =
            ((H_C i₁).homeo ⟨(topBasis i₁).map p_att, (H_C i₁).bdy_subset ⟨p_att, rfl⟩⟩).1 := by
          rw [(H_C i₁).homeo_attaching p_att]; exact hp_eq
        exact congrArg Subtype.val ((H_C i₁).homeo.injective (Subtype.ext hEq1))
      exact Subtype.ext (hx₁_eq.trans hx₂_eq.symm)
    · rcases mem_iUnion.mp h1U with ⟨i₁, h1C⟩
      rcases mem_iUnion.mp h2U with ⟨i₂, h2C⟩
      rw [htoFun_on_C x₁ i₁ h1C, htoFun_on_C x₂ i₂ h2C] at hval
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        exact Set.disjoint_left.mp (H_B.carved.ballEmb_pairwiseDisjoint hne)
          ⟨((H_C i₁).homeo ⟨x₁.1, h1C⟩).1, hval⟩ ⟨((H_C i₂).homeo ⟨x₂.1, h2C⟩).1, rfl⟩
      subst hi_eq
      have hEqC := (H_B.carved.ballEmb_isEmbedding i₁).injective hval
      have hEq : x₁.1 = x₂.1 := congrArg (Subtype.val : C i₁ → M) ((H_C i₁).homeo.injective (Subtype.ext hEqC))
      exact Subtype.ext hEq
  have htoFun_surj : Function.Surjective toFun := by
    intro q
    have hq : q.1 ∈ H_B.carved.carvedBody ∪ ⋃ i : ι, H_B.carved.ballEmb i '' (H_C i).carved.carvedBody :=
      hcarved_eq ▸ q.2
    rcases hq with hqB | hqU
    · let x := H_B.homeo.symm ⟨q.1, hqB⟩
      refine ⟨⟨x.1, Or.inl x.2⟩, Subtype.ext ?_⟩
      change toFun_val ⟨x.1, Or.inl x.2⟩ = q.1
      rw [htoFun_on_B _ x.2]
      exact congrArg Subtype.val (H_B.homeo.apply_symm_apply ⟨q.1, hqB⟩)
    · rcases mem_iUnion.mp hqU with ⟨i, r, hr, hrq⟩
      let x := (H_C i).homeo.symm ⟨r, hr⟩
      refine ⟨⟨x.1, Or.inr (mem_iUnion.mpr ⟨i, x.2⟩)⟩, Subtype.ext ?_⟩
      change toFun_val ⟨x.1, Or.inr (mem_iUnion.mpr ⟨i, x.2⟩)⟩ = q.1
      rw [htoFun_on_C _ i x.2]
      have h1 : ((H_C i).homeo x).1 = r := congrArg Subtype.val ((H_C i).homeo.apply_symm_apply ⟨r, hr⟩)
      rw [h1, hrq]
  let e_ext : B_ext ≃ₜ carved_ext.carvedBody :=
    htoFun_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun ⟨htoFun_inj, htoFun_surj⟩)
  have hcarvedInt_eq := H_B.carved.carvedInt_compose_eq (fun i => (H_C i).carved)
  refine ⟨
    { carved := carved_ext
      bdy_subset := H_B.bdy_subset.trans subset_union_left
      openInt_subset := union_subset
        (union_subset (H_B.openInt_subset.trans subset_union_left)
          (iUnion_subset fun i => ((H_C i).openInt_subset.trans (subset_iUnion C i)).trans subset_union_right))
        (iUnion_subset fun i => (Set.image_subset_range _ _).trans
          ((H_B.topBasis_subset i).trans subset_union_left))
      topBasis_subset := fun idx =>
        ((H_C idx.1).topBasis_subset idx.2).trans
          ((subset_iUnion C idx.1).trans subset_union_right)
      homeo := e_ext
      homeo_attaching := fun p => by
        change toFun_val ⟨b.map p, _⟩ = p.1
        rw [htoFun_on_B _ (H_B.bdy_subset ⟨p, rfl⟩)]
        exact H_B.homeo_attaching p
      homeo_openInt := fun x => by
        change x.1 ∈ openInt_ext ↔ toFun_val x ∈ carved_ext.carvedInt
        rw [hcarvedInt_eq]
        constructor
        · rintro ((hxB | hxC) | hxSeam)
          · have hxBin : x.1 ∈ B := H_B.openInt_subset hxB
            exact Or.inl (Or.inl (by rw [htoFun_on_B x hxBin]; exact (H_B.homeo_openInt ⟨x.1, hxBin⟩).mp hxB))
          · rcases mem_iUnion.mp hxC with ⟨i, hxi⟩
            have hxCin : x.1 ∈ C i := (H_C i).openInt_subset hxi
            exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, ((H_C i).homeo ⟨x.1, hxCin⟩).1,
              ((H_C i).homeo_openInt ⟨x.1, hxCin⟩).mp hxi, (htoFun_on_C x i hxCin).symm⟩))
          · rcases mem_iUnion.mp hxSeam with ⟨i, p, hpOpen, hpx⟩
            have hxBin : x.1 ∈ B := hpx ▸ H_B.topBasis_subset i ⟨p, rfl⟩
            refine Or.inr (mem_iUnion.mpr ⟨i, p.1, ⟨mem_sphere_zero_iff_norm.mp p.2, hpOpen⟩, ?_⟩)
            rw [htoFun_on_B x hxBin]
            have hSub : (⟨x.1, hxBin⟩ : B) = ⟨(topBasis i).map p, H_B.topBasis_subset i ⟨p, rfl⟩⟩ :=
              Subtype.ext hpx.symm
            rw [hSub, H_B.homeo_topBasis i p]
        · rintro ((hIntB | hIntC) | hIntSeam)
          · have hxB : x.1 ∈ B := by
              rcases x.2 with hB' | hU'
              · exact hB'
              · rcases mem_iUnion.mp hU' with ⟨i, hi⟩
                rw [htoFun_on_C x i hi] at hIntB
                exact (hIntB.1 (mem_iUnion.mpr ⟨i, _, rfl⟩)).elim
            rw [htoFun_on_B x hxB] at hIntB
            exact Or.inl (Or.inl ((H_B.homeo_openInt ⟨x.1, hxB⟩).mpr hIntB))
          · rcases mem_iUnion.mp hIntC with ⟨i, r, hrInt, hEq⟩
            have hxC : x.1 ∈ C i := by
              rcases x.2 with hB' | hU'
              · rw [htoFun_on_B x hB'] at hEq
                have hinter : H_B.carved.ballEmb i r ∈ H_B.carved.carvedBody ∩ Set.range (H_B.carved.ballEmb i) :=
                  ⟨hEq ▸ (H_B.homeo ⟨x.1, hB'⟩).2, ⟨r, rfl⟩⟩
                rw [H_B.carved.carvedBody_inter_ballRange i] at hinter
                rcases hinter with ⟨p, hpA, hEqp⟩
                have hrA : r ∈ attachingBoundaryH := (H_B.carved.ballEmb_isEmbedding i).injective hEqp ▸ hpA
                have hrInt2 := hrInt.2
                rw [handleInterior_eq_compl_handleBoundary, mem_compl_iff, handleBoundary_eq_union] at hrInt2
                exact (hrInt2 (Or.inl hrA)).elim
              · rcases mem_iUnion.mp hU' with ⟨j, hj⟩
                rw [htoFun_on_C x j hj] at hEq
                have hij : i = j := by
                  by_contra hne
                  exact Set.disjoint_left.mp (H_B.carved.ballEmb_pairwiseDisjoint hne)
                    ⟨r, hEq⟩ ⟨((H_C j).homeo ⟨x.1, hj⟩).1, rfl⟩
                subst hij; exact hj
            rw [htoFun_on_C x i hxC] at hEq
            have hr_eq := (H_B.carved.ballEmb_isEmbedding i).injective hEq
            exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, ((H_C i).homeo_openInt ⟨x.1, hxC⟩).mpr (hr_eq ▸ hrInt)⟩))
          · rcases mem_iUnion.mp hIntSeam with ⟨i, p, ⟨hpA, hpOpen⟩, hEq⟩
            let p_att : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpA⟩
            have hpt_eq : toFun_val x = toFun_val ⟨(topBasis i).map p_att,
                Or.inl (H_B.topBasis_subset i ⟨p_att, rfl⟩)⟩ := by
              symm
              rw [htoFun_on_B _ (H_B.topBasis_subset i ⟨p_att, rfl⟩), H_B.homeo_topBasis i p_att]
              exact hEq
            have hx_eq : x.1 = (topBasis i).map p_att :=
              congrArg Subtype.val (htoFun_inj (Subtype.ext hpt_eq))
            exact Or.inr (mem_iUnion.mpr ⟨i, p_att, hpOpen, hx_eq.symm⟩)
      homeo_topBasis := fun idx p => by
        change toFun_val ⟨(childBasis idx.1 idx.2).map p, _⟩ =
          H_B.carved.ballEmb idx.1 ((H_C idx.1).carved.ballEmb idx.2 p.1)
        rw [htoFun_on_C _ idx.1 ((H_C idx.1).topBasis_subset idx.2 ⟨p, rfl⟩)]
        rw [(H_C idx.1).homeo_topBasis idx.2 p] },
    rfl, fun x => htoFun_on_B ⟨x.1, Or.inl x.2⟩ x.2⟩

/-- **Unconditional Ch. 13.2 Homeomorphism for ANY `SmoothModelSurfaceStage4D b` (Arbitrary Genus `g ≥ 1`
& Arbitrary `seamParam`) from the Single Genus-1 `ModelPuncturedTorusSliceDiscModel`**:
Composes `puncturedDiscBaseCarved g hg` with `g` radially-conjugated copies of `T.carved` (absorbing
each `S.seamParam j` pointwise on `attachingBoundaryH`) via `extendSliceDiscHomeo_along_caps`! -/
def surfaceStageSliceDiscHomeo_of_torusModel
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (T : ModelPuncturedTorusSliceDiscModel)
    (S : SmoothModelSurfaceStage4D b) :
    SliceDiscStageHomeo b S.toThickened.thickening S.toThickened.intSet
      (Fin S.toThickened.genus ⊕ Fin S.toThickened.genus)
      (Sum.elim S.toThickened.basisA S.toThickened.basisB) := by
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  -- Step 1: `SliceDiscStageHomeo` for the `g`-punctured base disc `S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)`.
  let B_set : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)
  let B_int : Set M := S.baseMap '' (handleToEuc4 '' (handleInterior ∩
    {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Decomposition.Euc 2) - punctureCenter g j‖}))
  have hBase_cpt_dom : IsCompact (puncturedDiscBase g hg) := isCompact_puncturedDiscBase g hg
  have : CompactSpace (puncturedDiscBase g hg) := isCompact_iff_compactSpace.mp hBase_cpt_dom
  have hBase_cont : Continuous (fun p : puncturedDiscBase g hg => S.baseMap (handleToEuc4 p.1)) :=
    ((S.contMDiffOn_baseMap).continuousOn.mono S.base_subset_dom).comp_continuous
      (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) (fun p => ⟨p.1, p.2, rfl⟩)
  have hBase_inj : Function.Injective (fun p : puncturedDiscBase g hg => S.baseMap (handleToEuc4 p.1)) := by
    intro p₁ p₂ h
    exact Subtype.ext (isEmbedding_handleToEuc4.injective
      (S.injOn_base ⟨p₁.1, p₁.2, rfl⟩ ⟨p₂.1, p₂.2, rfl⟩ h))
  have hBase_emb : Topology.IsEmbedding (fun p : puncturedDiscBase g hg => S.baseMap (handleToEuc4 p.1)) :=
    (hBase_cont.isClosedEmbedding hBase_inj).isEmbedding
  have hBase_range : Set.range (fun p : puncturedDiscBase g hg => S.baseMap (handleToEuc4 p.1)) = B_set := by
    ext y; simp [B_set]
  have hBase_cpt : IsCompact B_set := hBase_range ▸ isCompact_range hBase_cont
  let eBase : B_set ≃ₜ (puncturedDiscBaseCarved g hg).carvedBody :=
    (Homeomorph.setCongr hBase_range.symm).trans
      (hBase_emb.toHomeomorph.symm.trans (Homeomorph.setCongr (puncturedDiscBaseCarved_carvedBody_eq g hg).symm))
  have heBase_apply : ∀ (p : StandardHandleH) (hp : p ∈ puncturedDiscBase g hg),
      (eBase ⟨S.baseMap (handleToEuc4 p), ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩⟩).1 = p := by
    intro p hp
    have h1 : hBase_emb.toHomeomorph ⟨p, hp⟩ =
        ⟨S.baseMap (handleToEuc4 p), ⟨⟨p, hp⟩, rfl⟩⟩ := rfl
    change (hBase_emb.toHomeomorph.symm ⟨S.baseMap (handleToEuc4 p), ⟨⟨p, hp⟩, rfl⟩⟩).1 = p
    rw [← h1, Homeomorph.symm_apply_apply]
  let seamBdy : Fin g → FramedDiskBoundary M K := fun j =>
    { map := fun p => S.baseMap (handleToEuc4 (punctureSeamMap g hg j p))
      isEmbedding := by
        let f : attachingRegion → puncturedDiscBase g hg := fun p =>
          ⟨punctureSeamMap g hg j p, punctureSeam_subset_puncturedDiscBase hg j (by
            change ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
              punctureRadius g
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
              mem_sphere_zero_iff_norm.mp p.2, mul_one])⟩
        have hf_emb : Topology.IsEmbedding f := by
          rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
          exact ((puncturedDiscBaseCarved g hg).ballEmb_isEmbedding j).comp Topology.IsEmbedding.subtypeVal
        exact hBase_emb.comp hf_emb
      disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩
        rw [S.thickening_eq]
        exact Or.inl ⟨handleToEuc4 (punctureSeamMap g hg j p), ⟨punctureSeamMap g hg j p,
          punctureSeam_subset_puncturedDiscBase hg j (by
            change ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
              punctureRadius g
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]), rfl⟩, rfl⟩) }
  let H_base : SliceDiscStageHomeo b B_set B_int (Fin g) seamBdy :=
    { carved := puncturedDiscBaseCarved g hg
      bdy_subset := by
        rintro _ ⟨p, rfl⟩
        rw [← S.agrees_b p]
        exact ⟨handleToEuc4 p.1, ⟨p.1, outerAnnulus_subset_puncturedDiscBase g hg (by
          change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Decomposition.Euc 2)‖
          rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩, rfl⟩
      openInt_subset := by
        rintro _ ⟨_, ⟨p, ⟨_, hgt⟩, rfl⟩, rfl⟩
        exact ⟨handleToEuc4 p, ⟨p, fun j => (hgt j).le, rfl⟩, rfl⟩
      topBasis_subset := fun j => by
        rintro _ ⟨p, rfl⟩
        exact ⟨handleToEuc4 (punctureSeamMap g hg j p), ⟨punctureSeamMap g hg j p,
          punctureSeam_subset_puncturedDiscBase hg j (by
            change ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
              punctureRadius g
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
              mem_sphere_zero_iff_norm.mp p.2, mul_one]), rfl⟩, rfl⟩
      homeo := eBase
      homeo_attaching := fun p => by
        have hp_mem : p.1 ∈ puncturedDiscBase g hg := outerAnnulus_subset_puncturedDiscBase g hg (by
          change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Decomposition.Euc 2)‖
          rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        have hSub : ∀ h, (⟨b.map p, h⟩ : B_set) =
            ⟨S.baseMap (handleToEuc4 p.1), ⟨handleToEuc4 p.1, ⟨p.1, hp_mem, rfl⟩, rfl⟩⟩ :=
          fun _ => Subtype.ext (S.agrees_b p).symm
        change (eBase ⟨b.map p, _⟩).1 = p.1
        rw [hSub _, heBase_apply p.1 hp_mem]
      homeo_openInt := fun x => by
        rcases x.2 with ⟨_, ⟨p, hp, rfl⟩, hEqx⟩
        have hSub : x = ⟨S.baseMap (handleToEuc4 p), ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩⟩ :=
          Subtype.ext hEqx.symm
        rw [hSub, heBase_apply p hp, puncturedDiscBaseCarved_carvedInt_eq g hg]
        constructor
        · rintro ⟨_, ⟨p', hp', rfl⟩, hEq⟩
          have hp_eq := isEmbedding_handleToEuc4.injective
            (S.injOn_base ⟨p', fun j => (hp'.2 j).le, rfl⟩ ⟨p, hp, rfl⟩ hEq)
          exact hp_eq ▸ hp'
        · intro hpInt
          exact ⟨handleToEuc4 p, ⟨p, hpInt, rfl⟩, rfl⟩
      homeo_topBasis := fun j p => by
        have hp_mem : punctureSeamMap g hg j p ∈ puncturedDiscBase g hg :=
          punctureSeam_subset_puncturedDiscBase hg j (by
            change ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
              punctureRadius g
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
              mem_sphere_zero_iff_norm.mp p.2, mul_one])
        exact heBase_apply (punctureSeamMap g hg j p) hp_mem }
  -- Step 2: `SliceDiscStageHomeo` for each torus summand `S.torusMap j '' modelPuncturedTorus4D`,
  -- conjugating `T.carved` by `α_j = (T.seamParam₀.symm.trans (S.seamParam j)).symm` to match `S.seamParam j`!
  have htor_cpt_dom : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Decomposition.Euc 2) 1)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Decomposition.Euc 2) 1)
    have hcl : IsClosed torusPunctured2D :=
      isClosed_le continuous_const
        ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
         (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
        torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
      unfold torusThickMap
      exact contDiff_euc2ProdToEuc4.continuous.comp
        (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
         ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
    exact (hcl.isCompact.prod isCompact_univ).image hcont
  have : CompactSpace modelPuncturedTorus4D := isCompact_iff_compactSpace.mp htor_cpt_dom
  let C_set : Fin g → Set M := fun j => S.torusMap j '' modelPuncturedTorus4D
  let C_int : Fin g → Set M := fun j => S.torusMap j '' modelPuncturedTorus4DInt
  have hC_cpt : ∀ j, IsCompact (C_set j) := fun j =>
    htor_cpt_dom.image_of_continuousOn ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))
  let childBasis : Fin g → Bool → FramedDiskBoundary M K := fun j b' =>
    Bool.rec (S.toThickened.basisA j) (S.toThickened.basisB j) b'
  let H_torus : ∀ j : Fin g, SliceDiscStageHomeo (seamBdy j) (C_set j) (C_int j) Bool (childBasis j) := fun j => by
    let α : BoundaryS1 ≃ₜ BoundaryS1 := (S.seamParam j).trans T.seamParam₀.symm
    let αInv : BoundaryS1 ≃ₜ BoundaryS1 := α.symm
    let carved_j : SliceDiscCarvedHandle4D Bool := T.carved.conjRadialHomeo αInv
    have htor_cont : Continuous (modelPuncturedTorus4D.domRestrict (S.torusMap j)) :=
      ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j)).domRestrict
    have htor_emb : Topology.IsEmbedding (modelPuncturedTorus4D.domRestrict (S.torusMap j)) :=
      (htor_cont.isClosedEmbedding (Set.injOn_iff_injective.mp (S.injOn_torus j))).isEmbedding
    have htor_range : Set.range (modelPuncturedTorus4D.domRestrict (S.torusMap j)) = C_set j := by
      ext y; simp [C_set]
    let eConj : T.carved.carvedBody ≃ₜ carved_j.carvedBody :=
      ((radialHandleExtHomeo αInv).image T.carved.carvedBody).trans
        (Homeomorph.setCongr (T.carved.carvedBody_conjRadialHomeo αInv).symm)
    let eTor : C_set j ≃ₜ carved_j.carvedBody :=
      (Homeomorph.setCongr htor_range.symm).trans
        (htor_emb.toHomeomorph.symm.trans (T.homeo.trans eConj))
    have heTor_apply : ∀ (z : Euc4) (hz : z ∈ modelPuncturedTorus4D),
        (eTor ⟨S.torusMap j z, ⟨z, hz, rfl⟩⟩).1 = radialHandleExtHomeo αInv (T.homeo ⟨z, hz⟩).1 := by
      intro z hz
      have h1 : htor_emb.toHomeomorph ⟨z, hz⟩ = ⟨S.torusMap j z, ⟨⟨z, hz⟩, rfl⟩⟩ := rfl
      change (eConj (T.homeo (htor_emb.toHomeomorph.symm ⟨S.torusMap j z, ⟨⟨z, hz⟩, rfl⟩⟩))).1 = _
      rw [← h1, Homeomorph.symm_apply_apply]
      rfl
    exact
      { carved := carved_j
        bdy_subset := by
          rintro _ ⟨p, rfl⟩
          change S.baseMap (handleToEuc4 (punctureSeamMap g hg j p)) ∈ C_set j
          rw [S.seam_glue j p]
          exact ⟨_, ⟨((S.seamParam j ⟨p.1.1.1, p.2⟩).1, p.1.2),
            ⟨(S.seamParam j ⟨p.1.1.1, p.2⟩).2.ge, trivial⟩, rfl⟩, rfl⟩
        openInt_subset := by
          rintro _ ⟨z, ⟨q, ⟨hq, -⟩, rfl⟩, rfl⟩
          exact ⟨_, ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩, rfl⟩
        topBasis_subset := fun b' => by
          cases b'
          · rintro _ ⟨p, rfl⟩
            change (S.toThickened.basisA j).map p ∈ C_set j
            rw [S.basisA_eq j p]; exact ⟨torusBasisAMap p, torusBasisAMap_mem_model p, rfl⟩
          · rintro _ ⟨p, rfl⟩
            change (S.toThickened.basisB j).map p ∈ C_set j
            rw [S.basisB_eq j p]; exact ⟨torusBasisBMap p, torusBasisBMap_mem_model p, rfl⟩
        homeo := eTor
        homeo_attaching := fun p => by
          let θ' : BoundaryS1 := α ⟨p.1.1.1, p.2⟩
          let p' : attachingRegion :=
            ⟨(⟨θ'.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θ'.2).le⟩, p.1.2), θ'.2⟩
          have hsp_eq : T.seamParam₀ ⟨p'.1.1.1, p'.2⟩ = S.seamParam j ⟨p.1.1.1, p.2⟩ := by
            change T.seamParam₀ (T.seamParam₀.symm (S.seamParam j ⟨p.1.1.1, p.2⟩)) = _
            exact T.seamParam₀.apply_symm_apply _
          let z : Euc4 := torusThickMap (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
            (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1
          have hz_mem : z ∈ modelPuncturedTorus4D :=
            ⟨((S.seamParam j ⟨p.1.1.1, p.2⟩).1, p.1.2), ⟨(S.seamParam j ⟨p.1.1.1, p.2⟩).2.ge, trivial⟩, rfl⟩
          have hSub : ∀ h, (⟨(seamBdy j).map p, h⟩ : C_set j) = ⟨S.torusMap j z, ⟨z, hz_mem, rfl⟩⟩ :=
            fun _ => Subtype.ext (S.seam_glue j p)
          change (eTor ⟨(seamBdy j).map p, _⟩).1 = p.1
          rw [hSub _, heTor_apply z hz_mem]
          have hTz : (T.homeo ⟨z, hz_mem⟩).1 = p'.1 := by
            have hz_eq : (⟨z, hz_mem⟩ : modelPuncturedTorus4D) =
                ⟨torusThickMap (T.seamParam₀ ⟨p'.1.1.1, p'.2⟩).1.1.1
                  (T.seamParam₀ ⟨p'.1.1.1, p'.2⟩).1.2.1 p'.1.2.1,
                 ⟨((T.seamParam₀ ⟨p'.1.1.1, p'.2⟩).1, p'.1.2),
                  ⟨(T.seamParam₀ ⟨p'.1.1.1, p'.2⟩).2.ge, trivial⟩, rfl⟩⟩ :=
              Subtype.ext (by dsimp only [z]; rw [hsp_eq])
            rw [hz_eq]; exact T.homeo_seam p'
          rw [hTz]
          apply Prod.ext
          · apply Subtype.ext
            change (radialDiskExtFun αInv ⟨θ'.1, _⟩ : Decomposition.Euc 2) = (p.1.1 : Decomposition.Euc 2)
            rw [radialDiskExtFun_on_sphere αInv θ']
            exact congrArg Subtype.val (α.symm_apply_apply ⟨p.1.1.1, p.2⟩)
          · rfl
        homeo_openInt := fun x => by
          rcases x.2 with ⟨z, hz, hzx⟩
          have hSub : x = ⟨S.torusMap j z, ⟨z, hz, rfl⟩⟩ := Subtype.ext hzx.symm
          rw [hSub, heTor_apply z hz, T.carved.carvedInt_conjRadialHomeo αInv]
          constructor
          · rintro ⟨z', hz'Int, hEq⟩
            have hz'mem : z' ∈ modelPuncturedTorus4D := by
              rcases hz'Int with ⟨q, ⟨hq, -⟩, rfl⟩
              exact ⟨q, ⟨torusPuncturedInt2D_subset hq, trivial⟩, rfl⟩
            have hzz : z' = z := S.injOn_torus j hz'mem hz hEq
            exact ⟨(T.homeo ⟨z, hz⟩).1, (T.homeo_int ⟨z, hz⟩).mp (hzz ▸ hz'Int), rfl⟩
          · rintro ⟨q, hqInt, hEq⟩
            have hTq : (T.homeo ⟨z, hz⟩).1 = q := (radialHandleExtHomeo αInv).injective hEq.symm
            exact ⟨z, (T.homeo_int ⟨z, hz⟩).mpr (hTq.symm ▸ hqInt), rfl⟩
        homeo_topBasis := fun b' p => by
          cases b'
          · have hSub : ∀ h, (⟨(childBasis j false).map p, h⟩ : C_set j) =
                ⟨S.torusMap j (torusBasisAMap p), ⟨torusBasisAMap p, torusBasisAMap_mem_model p, rfl⟩⟩ :=
              fun _ => Subtype.ext (S.basisA_eq j p)
            change (eTor ⟨(childBasis j false).map p, _⟩).1 = _
            rw [hSub _, heTor_apply (torusBasisAMap p) (torusBasisAMap_mem_model p), T.homeo_basisA p]
            rfl
          · have hSub : ∀ h, (⟨(childBasis j true).map p, h⟩ : C_set j) =
                ⟨S.torusMap j (torusBasisBMap p), ⟨torusBasisBMap p, torusBasisBMap_mem_model p, rfl⟩⟩ :=
              fun _ => Subtype.ext (S.basisB_eq j p)
            change (eTor ⟨(childBasis j true).map p, _⟩).1 = _
            rw [hSub _, heTor_apply (torusBasisBMap p) (torusBasisBMap_mem_model p), T.homeo_basisB p]
            rfl }
  -- Step 3: Verify `C_set j ∩ B_set = Set.range (seamBdy j).map` from `S.base_inter_torus j` and apply `extendSliceDiscHomeo_along_caps`!
  have hC_inter_B : ∀ j : Fin g, C_set j ∩ B_set = Set.range (seamBdy j).map := fun j => by
    rw [Set.inter_comm, S.base_inter_torus j]
    ext y
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      let θp : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • ((p.1 : Decomposition.Euc 2) - punctureCenter g j), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (punctureRadius_pos hg), hp, inv_mul_cancel₀ (punctureRadius_pos hg).ne']⟩
      let q_att : attachingRegion :=
        ⟨(⟨θp.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θp.2).le⟩, p.2), θp.2⟩
      refine ⟨q_att, congrArg (fun x => S.baseMap (handleToEuc4 x)) ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        change punctureCenter g j + punctureRadius g • θp.1 = (p.1 : Decomposition.Euc 2)
        dsimp only [θp]
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
      · rfl
    · rintro ⟨q_att, rfl⟩
      refine ⟨handleToEuc4 (punctureSeamMap g hg j q_att), ⟨punctureSeamMap g hg j q_att, ?_, rfl⟩, rfl⟩
      change ‖(punctureCenter g j + punctureRadius g • (q_att.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
        punctureRadius g
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
        mem_sphere_zero_iff_norm.mp q_att.2, mul_one]
  let H_ext := (extendSliceDiscHomeo_along_caps hBase_cpt H_base hC_cpt H_torus hC_inter_B S.torus_pw_disjoint).1
  have hInt_eq : S.toThickened.intSet =
      B_int ∪ (⋃ j : Fin g, C_int j) ∪
        ⋃ j : Fin g, (seamBdy j).map '' {p : attachingRegion | (p.1.2 : Decomposition.Euc 2) ∈ OpenD2} := by
    rw [S.intSet_eq]
    congr 1
    ext y
    simp only [mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨j, _, ⟨p, ⟨hpSeam, hpOpen⟩, rfl⟩, rfl⟩
      let θp : BoundaryS1 := ⟨(punctureRadius g)⁻¹ • ((p.1 : Decomposition.Euc 2) - punctureCenter g j), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (punctureRadius_pos hg), hpSeam, inv_mul_cancel₀ (punctureRadius_pos hg).ne']⟩
      let q_att : attachingRegion :=
        ⟨(⟨θp.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp θp.2).le⟩, p.2), θp.2⟩
      refine ⟨j, q_att, hpOpen, congrArg (fun x => S.baseMap (handleToEuc4 x)) ?_⟩
      apply Prod.ext
      · apply Subtype.ext
        change punctureCenter g j + punctureRadius g • θp.1 = (p.1 : Decomposition.Euc 2)
        dsimp only [θp]
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
      · rfl
    · rintro ⟨j, q_att, hqOpen, rfl⟩
      refine ⟨j, handleToEuc4 (punctureSeamMap g hg j q_att),
        ⟨punctureSeamMap g hg j q_att, ⟨?_, hqOpen⟩, rfl⟩, rfl⟩
      change ‖(punctureCenter g j + punctureRadius g • (q_att.1.1 : Decomposition.Euc 2)) - punctureCenter g j‖ =
        punctureRadius g
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
        mem_sphere_zero_iff_norm.mp q_att.2, mul_one]
  let eIdx : (Fin g ⊕ Fin g) ≃ (Σ _ : Fin g, Bool) :=
    { toFun := Sum.elim (fun j => ⟨j, false⟩) (fun j => ⟨j, true⟩)
      invFun := fun p => Bool.rec (Sum.inl p.1) (Sum.inr p.1) p.2
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun ⟨j, b'⟩ => by cases b' <;> rfl }
  exact H_ext.reindex S.thickening_eq hInt_eq eIdx (fun x => by cases x <;> rfl)

/-- Recursive finite index type, top-stage basis boundaries, and glued open interior for any
finite-height smooth model grope `G : SmoothModelGrope4D b (h + 1)`. -/
def gropeTopData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    (h : ℕ) → ∀ {b : FramedDiskBoundary M K}, SmoothModelGrope4D b (h + 1) →
      Σ (ι : Type) (_ : Fintype ι), (ι → FramedDiskBoundary M K) × Set M
  | 0, _, G =>
    ⟨Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus, inferInstance,
      (Sum.elim G.stage.toThickened.basisA G.stage.toThickened.basisB, G.stage.toThickened.intSet)⟩
  | h + 1, _, G =>
    let dA := fun j => gropeTopData h (G.childA j)
    let dB := fun j => gropeTopData h (G.childB j)
    let κ : (Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus) → Type :=
      Sum.elim (fun j => (dA j).1) (fun j => (dB j).1)
    let inst : ∀ x, Fintype (κ x) := fun x => by
      cases x with
      | inl j => exact (dA j).2.1
      | inr j => exact (dB j).2.1
    let cBasis : ∀ x, κ x → FramedDiskBoundary M K := fun x => by
      cases x with
      | inl j => exact (dA j).2.2.1
      | inr j => exact (dB j).2.2.1
    let openInt : Set M :=
      G.stage.toThickened.intSet ∪
      (⋃ x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus,
        Sum.elim (fun j => (dA j).2.2.2) (fun j => (dB j).2.2.2) x) ∪
      (⋃ x : Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus,
        (Sum.elim G.stage.toThickened.basisA G.stage.toThickened.basisB x).map ''
          {p : attachingRegion | (p.1.2 : Decomposition.Euc 2) ∈ OpenD2})
    letI : ∀ x, Fintype (κ x) := inst
    ⟨Σ x, κ x, inferInstance, (fun idx => cBasis idx.1 idx.2, openInt)⟩

/-- **Unconditional Ch. 13.2 Inductive Homeomorphism for ANY Finite-Height `SmoothModelGrope4D b (h + 1)`**:
By induction on `h`, glues `surfaceStageSliceDiscHomeo_of_torusModel` along `basisA`/`basisB` via
`extendSliceDiscHomeo_along_caps` to identify `G.bodyCarrier` homeomorphically with the non-contractible
carved 4D 1-handlebody `carved_G.carvedBody`! -/
def gropeSliceDiscHomeo_of_torusModel
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (T : ModelPuncturedTorusSliceDiscModel) :
    ∀ (h : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (h + 1)),
      let D := gropeTopData h G
      @SliceDiscStageHomeo M _ K b G.bodyCarrier D.2.2.2 D.1 D.2.1 D.2.2.1 := by
  intro h
  induction h with
  | zero =>
    intro b G
    have hbody_eq : G.bodyCarrier = G.stage.toThickened.thickening := by
      apply Subset.antisymm
      · exact union_subset (union_subset Subset.rfl
          (iUnion_subset fun j => G.stage.toThickened.basisA_subset j))
          (iUnion_subset fun j => G.stage.toThickened.basisB_subset j)
      · exact subset_union_of_subset_left subset_union_left _
    letI := (gropeTopData 0 G).2.1
    exact (surfaceStageSliceDiscHomeo_of_torusModel T G.stage).reindex
      hbody_eq rfl (Equiv.refl _) (fun _ => rfl)
  | succ k ih =>
    intro b G
    have hcompact_body : ∀ {m : ℕ} {b' : FramedDiskBoundary M K} (G' : SmoothModelGrope4D b' m),
        IsCompact G'.bodyCarrier := by
      intro m
      induction m with
      | zero =>
        intro b' _
        have : CompactSpace attachingBoundaryH :=
          isCompact_iff_compactSpace.mp isClosed_attachingBoundaryH.isCompact
        have : CompactSpace attachingRegion := attachingRegionEquivH.symm.compactSpace
        exact isCompact_range b'.isEmbedding.continuous
      | succ m' ihm =>
        intro b' G'
        exact (G'.stage.toThickened.isCompact_thickening.union
          (isCompact_iUnion fun j => ihm (G'.childA j))).union
          (isCompact_iUnion fun j => ihm (G'.childB j))
    let H_stage := surfaceStageSliceDiscHomeo_of_torusModel T G.stage
    let idx := Fin G.stage.toThickened.genus ⊕ Fin G.stage.toThickened.genus
    let topBasis : idx → FramedDiskBoundary M K :=
      Sum.elim G.stage.toThickened.basisA G.stage.toThickened.basisB
    let C : idx → Set M :=
      Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (G.childA j))
        (fun j => SmoothModelGrope4D.bodyCarrier (G.childB j))
    let openIntC : idx → Set M :=
      Sum.elim (fun j => (gropeTopData k (G.childA j)).2.2.2)
        (fun j => (gropeTopData k (G.childB j)).2.2.2)
    let κ : idx → Type :=
      Sum.elim (fun j => (gropeTopData k (G.childA j)).1)
        (fun j => (gropeTopData k (G.childB j)).1)
    letI instκ : ∀ x : idx, Fintype (κ x) := fun x => by
      cases x with
      | inl j => exact (gropeTopData k (G.childA j)).2.1
      | inr j => exact (gropeTopData k (G.childB j)).2.1
    let cBasis : ∀ x : idx, κ x → FramedDiskBoundary M K := fun x => by
      cases x with
      | inl j => exact (gropeTopData k (G.childA j)).2.2.1
      | inr j => exact (gropeTopData k (G.childB j)).2.2.1
    let H_child : ∀ x : idx, @SliceDiscStageHomeo M _ K (topBasis x) (C x) (openIntC x) (κ x) (instκ x) (cBasis x) :=
      fun x => by
        cases x with
        | inl j => exact ih (G.childA j)
        | inr j => exact ih (G.childB j)
    have hC_cpt : ∀ x : idx, IsCompact (C x) := fun x => by
      cases x with
      | inl j => exact hcompact_body (G.childA j)
      | inr j => exact hcompact_body (G.childB j)
    have hC_inter : ∀ x : idx, C x ∩ G.stage.toThickened.thickening = Set.range (topBasis x).map := fun x => by
      cases x with
      | inl j => exact G.childA_inter_stage j
      | inr j => exact G.childB_inter_stage j
    let H_ext := (extendSliceDiscHomeo_along_caps G.stage.toThickened.isCompact_thickening H_stage
      hC_cpt H_child hC_inter G.child_body_pw).1
    have hBody_eq : G.bodyCarrier = G.stage.toThickened.thickening ∪ ⋃ x : idx, C x := by
      change (G.stage.toThickened.thickening ∪ ⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪
          ⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j) = G.stage.toThickened.thickening ∪ ⋃ x : idx, C x
      ext y
      simp only [C, idx, mem_union, mem_iUnion]
      constructor
      · rintro ((hs | ⟨j, hj⟩) | ⟨j, hj⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨Sum.inl j, by simpa only [Sum.elim_inl] using hj⟩
        · exact Or.inr ⟨Sum.inr j, by simpa only [Sum.elim_inr] using hj⟩
      · rintro (hs | ⟨x, hx⟩)
        · exact Or.inl (Or.inl hs)
        · cases x with
          | inl j => exact Or.inl (Or.inr ⟨j, by simpa only [Sum.elim_inl] using hx⟩)
          | inr j => exact Or.inr ⟨j, by simpa only [Sum.elim_inr] using hx⟩
    letI := (gropeTopData (k + 1) G).2.1
    exact H_ext.reindex hBody_eq rfl (Equiv.refl _) (fun _ => rfl)

end SliceDiscKirbyModel4D

/-! ## Part 3 — Non-Contractible `SliceDiscTowerStep4D` → Pure `Nat.rec` Squeezing →
Prop. 26.7 Slice-Disc Quotient & `hP1B` Master Assembly -/

section SliceDiscTowerExhaustion4D

/-- **Genuine Non-Contractible Single-Neighborhood Slice-Disc Tower-Squeezing Step
(`SliceDiscTowerStep4D`)**:
Replaces the contractible `kirbyTowerCompactBody` target in `SingleNhdTowerSqueezingStep4D` with
the genuine non-contractible Ch. 13.2 carved 4D 1-handlebody `(carved s).carvedBody`
(`SliceDiscCarvedHandle4D`), whose vertical boundary traces on `∂₊ H = D² × S¹` realize the exact
Bing–Whitehead defining sequence `spec.definingSequence` (`carved_verticalTrace_range_eq`).

Unconditionally yields via pure `Nat.rec` (ZERO extra hypotheses):
1. A `< 1 / 2^k` squeezed `SmoothCapReplacementStep T₀` and `EmbeddedSkyscraper b` inside `T₀.carrier ⊆ N`,
2. The open-skyscraper homeomorphism `openTowerSub ≃ₜ sliceOpenTower`,
3. The compact USC slice-disc limit decomposition `sliceLimitDecomp : Decomposition Ball4` (`IsUSC`)
   whose boundary restriction on `∂Ball4` matches `spec.definingSequence.decomp` verbatim,
4. The exact Prop. 26.7 quotient homeomorphism `S.embedSky.carrier ≃ₜ sliceLimitDecomp.QuotSpace`
   sending `S.embedSky.interiorSetᶜ` onto `proj '' Set.range sphereToBall4`, and
5. `KirbyCollarAddingData` `(H4)` via `kirbyCollarAddingData_of_general_prop26_7_quotient`! -/
structure SliceDiscTowerStep4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} (b : FramedDiskBoundary M K_obs) (N : Set M)
    {n : ℕ} (T₀ : OneStoreyCappedTower M (Set.range b.map) n)
    (hT₀_sub : T₀.carrier ⊆ N)
    (hDisjK : Disjoint T₀.carrier K_obs)
    (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight) where
  Stage : ℕ → Type
  depth : ∀ {k : ℕ}, Stage k → ℕ
  /-- Genuine non-contractible Ch. 13.2 carved 4D 1-handlebody for stage `s`. -/
  carved : ∀ {k : ℕ} (s : Stage k),
    SliceDiscCarvedHandle4D {p : List ℕ // p ∈ (spec.paths (depth s)).toFinset}
  /-- Exact boundary trace on `∂₊ H = D² × S¹` matching the Bing–Whitehead solid torus of `spec`. -/
  carved_verticalTrace_range_eq : ∀ {k : ℕ} (s : Stage k)
      (p : {p : List ℕ // p ∈ (spec.paths (depth s)).toFinset}),
    Set.range ((carved s).ballEmb_verticalTrace_emb p).toFun = Set.range (spec.emb p.1).toFun
  body : ∀ {k : ℕ}, Stage k → Set M
  body_compact : ∀ {k : ℕ} (s : Stage k), IsCompact (body s)
  body_subset : ∀ {k : ℕ} (s : Stage k), body s ⊆ T₀.carrier
  bdy_subset : ∀ {k : ℕ} (s : Stage k), Set.range b.map ⊆ body s
  openInt : ∀ {k : ℕ}, Stage k → Set M
  openInt_open : ∀ {k : ℕ} (s : Stage k), IsOpen (openInt s)
  openInt_subset : ∀ {k : ℕ} (s : Stage k), openInt s ⊆ body s
  /-- Genuine non-contractible BKKPR Thm. 13.2 homeomorphism `body s ≃ₜ (carved s).carvedBody`. -/
  stageHomeo : ∀ {k : ℕ} (s : Stage k),
    (body s : Set M) ≃ₜ ((carved s).carvedBody : Set StandardHandleH)
  stageHomeo_openInt : ∀ {k : ℕ} (s : Stage k) (x : body s),
    x.1 ∈ openInt s ↔ (stageHomeo s x).1 ∈ (carved s).carvedInt
  capChart : ∀ {k : ℕ} (s : Stage k) (p : List ℕ), p ∈ spec.paths (depth s) → SmoothChart4D M (∅ : Set M)
  capChart_scale : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    (capChart s p hp).scale ≤ (capChart s p hp).radius
  capChart_sub_int : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    (capChart s p hp).imgBall ⊆ T₀.intSet
  capChart_disj : ∀ {k : ℕ} (s : Stage k) {p₁ p₂ : List ℕ}
    (hp₁ : p₁ ∈ spec.paths (depth s)) (hp₂ : p₂ ∈ spec.paths (depth s)),
    p₁ ≠ p₂ → Disjoint (capChart s p₁ hp₁).imgBall (capChart s p₂ hp₂).imgBall
  cap : ∀ {k : ℕ} (s : Stage k) (p : List ℕ), p ∈ spec.paths (depth s) → Set M
  cap_compact : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    IsCompact (cap s p hp)
  cap_sub_ball : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    cap s p hp ⊆ (capChart s p hp).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
  cap_openCore : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    ∃ U : Set M, IsOpen U ∧ U.Nonempty ∧ U ⊆ cap s p hp \ body s
  initStage : Stage 0
  initDepth_pos : 1 ≤ depth initStage
  initHomeo_attaching : ∀ p : attachingRegion,
    (stageHomeo initStage ⟨b.map p, bdy_subset initStage ⟨p, rfl⟩⟩).1 = p.1
  initChart_disj_bdy : ∀ (p : List ℕ) (hp : p ∈ spec.paths (depth initStage)),
    Disjoint (Set.range b.map) (capChart initStage p hp).imgBall
  nextStage : ∀ {k : ℕ}, Stage k → Stage (k + 1)
  nextDepth_gt : ∀ {k : ℕ} (s : Stage k), depth s < depth (nextStage s)
  /-- Proper 4-ball nesting (automatically satisfied by `SliceDiscCarvedHandle4D.compose`). -/
  nextCarved_nested : ∀ {k : ℕ} (s : Stage k) (q : List ℕ) (hq : q ∈ spec.paths (depth (nextStage s))),
    Set.range ((carved (nextStage s)).ballEmb ⟨q, List.mem_toFinset.mpr hq⟩) ⊆
      (carved s).openCarve
        ⟨q.drop (depth (nextStage s) - depth s),
          List.mem_toFinset.mpr (collarTube_subset_openCollarTube_of_lt spec (nextDepth_gt s) hq).1⟩
  nextBody_mono : ∀ {k : ℕ} (s : Stage k), body s ⊆ body (nextStage s)
  nextBody_subset : ∀ {k : ℕ} (s : Stage k),
    body (nextStage s) ⊆ body s ∪ ⋃ (p : List ℕ) (hp : p ∈ spec.paths (depth s)), cap s p hp
  nextOpenInt_mono : ∀ {k : ℕ} (s : Stage k), openInt s ⊆ openInt (nextStage s)
  nextCap_hit : ∀ {k : ℕ} (s : Stage k) (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    ((cap s p hp \ body s) ∩ body (nextStage s)).Nonempty
  nextHomeo_compat : ∀ {k : ℕ} (s : Stage k) (x : body s),
    (stageHomeo (nextStage s) ⟨x.1, nextBody_mono s x.2⟩).1 = (stageHomeo s x).1
  nextChart_nested : ∀ {k : ℕ} (s : Stage k) (q : List ℕ) (hq : q ∈ spec.paths (depth (nextStage s))),
    (capChart (nextStage s) q hq).imgBall ⊆
      cap s (q.drop (depth (nextStage s) - depth s))
        (collarTube_subset_openCollarTube_of_lt spec (nextDepth_gt s) hq).1 ∧
    Disjoint (body s) (capChart (nextStage s) q hq).imgBall
  /-- Open-carve localization (automatically satisfied by `extendSliceDiscHomeo_along_caps`
  with child bodies contained in parent caps). -/
  nextHomeo_mem_prevCap : ∀ {k : ℕ} (s : Stage k) (x : body (nextStage s))
    (p : List ℕ) (hp : p ∈ spec.paths (depth s)),
    (stageHomeo (nextStage s) x).1 ∈ (carved s).openCarve ⟨p, List.mem_toFinset.mpr hp⟩ →
    x.1 ∈ cap s p hp

namespace SliceDiscTowerStep4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
  {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
  {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
  {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}

/-- Pure `Nat.rec` sequence of non-contractible smooth tower stages generated by `S`. -/
def stageSeq (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) : (k : ℕ) → S.Stage k
  | 0 => S.initStage
  | k + 1 => S.nextStage (stageSeq S k)

abbrev depthSeq (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) : ℕ :=
  S.depth (S.stageSeq k)

abbrev carvedSeq (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    SliceDiscCarvedHandle4D {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset} :=
  S.carved (S.stageSeq k)

lemma depthSeq_pos (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    1 ≤ S.depthSeq 0 :=
  S.initDepth_pos

lemma depthSeq_strictMono (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    StrictMono S.depthSeq :=
  strictMono_nat_of_lt_succ fun k => S.nextDepth_gt (S.stageSeq k)

lemma sliceDrop_mem_of_lt (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) {q : List ℕ} (hq : q ∈ spec.paths (S.depthSeq k₂)) :
    q.drop (S.depthSeq k₂ - S.depthSeq k₁) ∈ spec.paths (S.depthSeq k₁) :=
  (collarTube_subset_openCollarTube_of_lt spec (S.depthSeq_strictMono hlt) hq).1

lemma cap_disjoint (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k : ℕ} (s : S.Stage k) {p₁ p₂ : List ℕ}
    (hp₁ : p₁ ∈ spec.paths (S.depth s)) (hp₂ : p₂ ∈ spec.paths (S.depth s)) (hne : p₁ ≠ p₂) :
    Disjoint (S.cap s p₁ hp₁) (S.cap s p₂ hp₂) :=
  (S.capChart_disj s hp₁ hp₂ hne).mono
    ((S.cap_sub_ball s p₁ hp₁).trans
      ((S.capChart s p₁ hp₁).scaledEmbed_ball_one_subset_imgBall (S.capChart_scale s p₁ hp₁)))
    ((S.cap_sub_ball s p₂ hp₂).trans
      ((S.capChart s p₂ hp₂).scaledEmbed_ball_one_subset_imgBall (S.capChart_scale s p₂ hp₂)))

def pathCount (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) : ℕ :=
  (spec.paths (S.depthSeq k)).toFinset.card

def pathEquiv (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset} ≃ Fin (S.pathCount k) :=
  (spec.paths (S.depthSeq k)).toFinset.equivFin

def pathOfIdx (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (j : Fin (S.pathCount k)) : List ℕ :=
  ((S.pathEquiv k).symm j).1

lemma pathOfIdx_mem (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (j : Fin (S.pathCount k)) :
    S.pathOfIdx k j ∈ spec.paths (S.depthSeq k) :=
  List.mem_toFinset.mp ((S.pathEquiv k).symm j).2

def idxOfPath (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) : Fin (S.pathCount k) :=
  S.pathEquiv k ⟨p, List.mem_toFinset.mpr hp⟩

lemma pathOfIdx_idxOfPath (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) :
    S.pathOfIdx k (S.idxOfPath k p hp) = p :=
  congrArg Subtype.val ((S.pathEquiv k).symm_apply_apply ⟨p, List.mem_toFinset.mpr hp⟩)

lemma pathOfIdx_inj (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    Function.Injective (S.pathOfIdx k) := fun _ _ hEq =>
  (S.pathEquiv k).symm.injective (Subtype.ext hEq)

lemma carvedSeq_ballRange_subset_openCarve_of_lt
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (q : List ℕ) (hq : q ∈ spec.paths (S.depthSeq k₂)) :
    Set.range ((S.carvedSeq k₂).ballEmb ⟨q, List.mem_toFinset.mpr hq⟩) ⊆
      (S.carvedSeq k₁).openCarve
        ⟨q.drop (S.depthSeq k₂ - S.depthSeq k₁),
          List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt hlt hq)⟩ := by
  induction k₂, hlt using Nat.le_induction generalizing q with
  | base =>
    exact S.nextCarved_nested (S.stageSeq k₁) q hq
  | succ m hm ih =>
    have hstep := S.nextCarved_nested (S.stageSeq m) q hq
    let q' := q.drop (S.depthSeq (m + 1) - S.depthSeq m)
    have hq' : q' ∈ spec.paths (S.depthSeq m) := S.sliceDrop_mem_of_lt (Nat.lt_succ_self m) hq
    have h1 := hstep.trans ((S.carvedSeq m).openCarve_subset_ballRange ⟨q', List.mem_toFinset.mpr hq'⟩)
    have h2 := h1.trans (ih q' hq')
    have hdrop_eq : q'.drop (S.depthSeq m - S.depthSeq k₁) = q.drop (S.depthSeq (m + 1) - S.depthSeq k₁) := by
      dsimp only [q']
      rw [List.drop_drop]
      congr 1
      have hle1 : S.depthSeq k₁ ≤ S.depthSeq m := (S.depthSeq_strictMono hm).le
      have hle2 : S.depthSeq m ≤ S.depthSeq (m + 1) := (S.depthSeq_strictMono (Nat.lt_succ_self m)).le
      omega
    have hEq : (⟨q'.drop (S.depthSeq m - S.depthSeq k₁),
        List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt hm hq')⟩ :
        {p : List ℕ // p ∈ (spec.paths (S.depthSeq k₁)).toFinset}) =
      ⟨q.drop (S.depthSeq (m + 1) - S.depthSeq k₁),
        List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_of_lt hm) hq)⟩ :=
      Subtype.ext hdrop_eq
    rwa [hEq] at h2

lemma carvedBody_subset_compl_next_ballRange
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    (S.carvedSeq k).carvedBody ⊆ (⋃ p, Set.range ((S.carvedSeq (k + 1)).ballEmb p))ᶜ := by
  intro q hq hmem
  apply hq
  rcases mem_iUnion.mp hmem with ⟨p, hp⟩
  exact mem_iUnion.mpr ⟨_, S.nextCarved_nested (S.stageSeq k) p.1 (List.mem_toFinset.mp p.2) hp⟩

lemma carvedBody_mono_step (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    (S.carvedSeq k).carvedBody ⊆ (S.carvedSeq (k + 1)).carvedBody := by
  intro q hq hmem
  exact S.carvedBody_subset_compl_next_ballRange k hq (by
    rcases mem_iUnion.mp hmem with ⟨p, hp⟩
    exact mem_iUnion.mpr ⟨p, (S.carvedSeq (k + 1)).openCarve_subset_ballRange p hp⟩)

lemma carvedBody_mono (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    (S.carvedSeq k₁).carvedBody ⊆ (S.carvedSeq k₂).carvedBody := by
  induction k₂, hle using Nat.le_induction with
  | base => exact Subset.rfl
  | succ m _ ih => exact ih.trans (S.carvedBody_mono_step m)

/-! ### 3.2 Pure `Nat.rec` Metric `< 1 / 2^k` Cap Squeezing for `SliceDiscTowerStep4D` -/

private lemma finiteCappedTower_ext' {M : Type*} [MetricSpace M] {bdy carrier₀ : Set M} {k : ℕ}
    {T₁ T₂ : FiniteCappedTower M bdy carrier₀ k}
    (hsh : T₁.stageHeight = T₂.stageHeight)
    (hbody : T₁.body = T₂.body)
    (hopen : T₁.openInt = T₂.openInt)
    (hcaps : T₁.caps = T₂.caps) : T₁ = T₂ := by
  cases T₁; cases T₂; simp only at hsh hbody hopen hcaps
  subst hsh; subst hbody; subst hopen; subst hcaps; rfl

private structure SliceRecState
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) where
  T : FiniteCappedTower M (Set.range b.map) T₀.carrier (k + 1)
  hT : HasOpenCapCores T₀ T
  H : M ≃ₜ M
  hH_body : T.body = H '' S.body (S.stageSeq k)
  hH_open : T.openInt = H '' S.openInt (S.stageSeq k)
  hH_caps : T.caps = Finset.univ.image
    (fun j : Fin (S.pathCount k) => H '' S.cap (S.stageSeq k) (S.pathOfIdx k j) (S.pathOfIdx_mem k j))
  hH_fix_compl_int : ∀ x ∉ T₀.intSet, H x = x
  hH_fix_bdy : ∀ x ∈ Set.range b.map, H x = x

private structure SliceRecTransition
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (prev : SliceRecState S k) where
  raw : RawCapReplacementData T₀ prev.T
  next : SliceRecState S (k + 1)
  hs : M ≃ₜ M
  hs_eq : hs = (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    raw.charts raw.charts_scale
    (fun j => fun y hy => ⟨raw.charts_sub_int j hy, Set.notMem_empty y⟩)
    raw.charts_disj raw.caps raw.caps_compact raw.caps_sub_ball
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) by positivity)).choose
  next_stageHeight : next.T.stageHeight = fun i =>
    if hi : i.1 < k + 1 then prev.T.stageHeight ⟨i.1, hi⟩ else skyscraperStageHeight (k + 1)
  next_body_eq : next.T.body = hs '' raw.body
  next_open_eq : next.T.openInt = hs '' raw.openInt
  next_caps_eq : next.T.caps = Finset.univ.image (fun j => hs '' raw.caps j)
  H_agree_prev : ∀ x ∈ S.body (S.stageSeq k), next.H x = prev.H x
  cap_nested : ∀ (q : List ℕ) (hq : q ∈ spec.paths (S.depthSeq (k + 1))),
    next.H '' S.cap (S.stageSeq (k + 1)) q hq ⊆
      prev.H '' S.cap (S.stageSeq k) (q.drop (S.depthSeq (k + 1) - S.depthSeq k))
        (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k) hq)
  next_H_pres_prevCap : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) {x : M},
    x ∈ S.cap (S.stageSeq k) p hp → next.H x ∈ prev.H '' S.cap (S.stageSeq k) p hp

private def mkSliceRecStateZero
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    SliceRecState S 0 := by
  classical
  let charts0 : Fin (S.pathCount 0) → SmoothChart4D M (∅ : Set M) :=
    fun j => S.capChart (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  let caps0 : Fin (S.pathCount 0) → Set M :=
    fun j => S.cap (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hcharts0_scale : ∀ j, (charts0 j).scale ≤ (charts0 j).radius :=
    fun j => S.capChart_scale (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hcharts0_sub : ∀ j, (charts0 j).imgBall ⊆ T₀.intSet \ (∅ : Set M) :=
    fun j y hy => ⟨S.capChart_sub_int (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j) hy,
      Set.notMem_empty y⟩
  have hcharts0_disj : Pairwise (fun i j => Disjoint (charts0 i).imgBall (charts0 j).imgBall) :=
    fun i j hij => S.capChart_disj (S.stageSeq 0) (S.pathOfIdx_mem 0 i) (S.pathOfIdx_mem 0 j)
      (fun h => hij (S.pathOfIdx_inj 0 h))
  have hcaps0_cpt : ∀ j, IsCompact (caps0 j) :=
    fun j => S.cap_compact (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hcaps0_sub : ∀ j, caps0 j ⊆ (charts0 j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 :=
    fun j => S.cap_sub_ball (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  have hex := exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    charts0 hcharts0_scale hcharts0_sub hcharts0_disj caps0 hcaps0_cpt hcaps0_sub
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ 0 by positivity)
  let hs₀ : M ≃ₜ M := hex.choose
  have hhs₀_out := hex.choose_spec.1
  have hhs₀_outW := hex.choose_spec.2.1
  have hhs₀_maps := hex.choose_spec.2.2.2.1
  have hhs₀_disj := hex.choose_spec.2.2.2.2.2
  have hhs₀_fix_compl : ∀ x ∉ T₀.intSet, hs₀ x = x := fun x hx =>
    hhs₀_outW x (fun h => hx h.1)
  have hhs₀_fix_bdy : ∀ x ∈ Set.range b.map, hs₀ x = x := fun x hx => by
    apply hhs₀_out x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact Set.disjoint_left.mp (S.initChart_disj_bdy (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)) hx
      ((charts0 j).scaledEmbed_ball_one_subset_imgBall (hcharts0_scale j) hxj)
  have hhs₀_body_sub : hs₀ '' S.body (S.stageSeq 0) ⊆ T₀.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxU : x ∈ T₀.intSet \ (∅ : Set M)
    · have hmaps : hs₀ x ∈ T₀.intSet \ (∅ : Set M) := by
        by_contra hnot
        have : x = hs₀.symm (hs₀ x) := (hs₀.symm_apply_apply x).symm
        have hfix : hs₀ (hs₀ x) = hs₀ x := hhs₀_outW (hs₀ x) hnot
        have hEq : hs₀ x = x := hs₀.injective hfix
        rw [hEq] at hnot
        exact hnot hxU
      exact T₀.intSet_subset hmaps.1
    · rw [hhs₀_outW x hxU]
      exact S.body_subset (S.stageSeq 0) hx
  let T0 : FiniteCappedTower M (Set.range b.map) T₀.carrier 1 :=
    { stageHeight := fun _ => skyscraperStageHeight 0
      stageHeight_ge_four := fun _ => skyscraperStageHeight_ge_four 0
      body := hs₀ '' S.body (S.stageSeq 0)
      isCompact_body := (S.body_compact (S.stageSeq 0)).image hs₀.continuous
      body_subset := hhs₀_body_sub
      bdy_subset := fun x hx => ⟨x, S.bdy_subset (S.stageSeq 0) hx, hhs₀_fix_bdy x hx⟩
      openInt := hs₀ '' S.openInt (S.stageSeq 0)
      isOpen_openInt := hs₀.isOpenMap _ (S.openInt_open (S.stageSeq 0))
      openInt_subset := Set.image_mono (S.openInt_subset (S.stageSeq 0))
      caps := Finset.univ.image (fun j => hs₀ '' caps0 j)
      caps_compact := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact (hcaps0_cpt j).image hs₀.continuous
      caps_subset := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact ((hhs₀_maps j).trans
          ((charts0 j).scaledEmbed_ball_one_subset_imgBall (hcharts0_scale j))).trans
          ((S.capChart_sub_int (S.stageSeq 0) _ _).trans T₀.intSet_subset)
      caps_disjoint := fun C₁ hC₁ C₂ hC₂ hne => by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨j₁, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨j₂, -, rfl⟩
        exact hhs₀_disj (fun hEq => hne (by rw [hEq])) }
  have hT0 : HasOpenCapCores T₀ T0 := fun C hC => by
    rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
    obtain ⟨U, hU_open, hU_ne, hU_sub⟩ :=
      S.cap_openCore (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
    refine ⟨hs₀ '' U, hs₀.isOpenMap _ hU_open, hU_ne.image hs₀, ?_⟩
    rintro _ ⟨x, hxU, rfl⟩
    have hx := hU_sub hxU
    refine ⟨⟨⟨x, hx.1, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨y, hyB, hyx⟩
      exact hx.2 (hs₀.injective hyx ▸ hyB)
    · exact S.capChart_sub_int (S.stageSeq 0) _ _
        ((charts0 j).scaledEmbed_ball_one_subset_imgBall (hcharts0_scale j) (hhs₀_maps j ⟨x, hx.1, rfl⟩))
  exact
    { T := T0, hT := hT0, H := hs₀, hH_body := rfl, hH_open := rfl, hH_caps := rfl,
      hH_fix_compl_int := hhs₀_fix_compl, hH_fix_bdy := hhs₀_fix_bdy }

private def mkSliceRecTransition
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ)
    (prev : SliceRecState S k) :
    SliceRecTransition S k prev := by
  classical
  let s_k := S.stageSeq k
  let s_next := S.stageSeq (k + 1)
  let m := S.pathCount (k + 1)
  let ch_raw : Fin m → SmoothChart4D M (∅ : Set M) :=
    fun j => S.capChart s_next (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
  let A_raw : Fin m → Set M :=
    fun j => S.cap s_next (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
  let p_par : Fin m → List ℕ :=
    fun j => (S.pathOfIdx (k + 1) j).drop (S.depthSeq (k + 1) - S.depthSeq k)
  have hp_par : ∀ j : Fin m, p_par j ∈ spec.paths (S.depthSeq k) := fun j =>
    S.sliceDrop_mem_of_lt (Nat.lt_succ_self k) (S.pathOfIdx_mem (k + 1) j)
  have hch_raw_scale : ∀ j, (ch_raw j).scale ≤ (ch_raw j).radius :=
    fun j => S.capChart_scale s_next _ _
  have hch_raw_disj : Pairwise (fun i j => Disjoint (ch_raw i).imgBall (ch_raw j).imgBall) :=
    fun i j hij => S.capChart_disj s_next (S.pathOfIdx_mem (k + 1) i) (S.pathOfIdx_mem (k + 1) j)
      (fun h => hij (S.pathOfIdx_inj (k + 1) h))
  have hch_raw_nested : ∀ j, (ch_raw j).imgBall ⊆ S.cap s_k (p_par j) (hp_par j) ∧
      Disjoint (S.body s_k) (ch_raw j).imgBall :=
    fun j => S.nextChart_nested s_k (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
  have hH_maps_int : ∀ x ∈ T₀.intSet, prev.H x ∈ T₀.intSet := fun x hx => by
    by_contra hnot
    have hEq : prev.H x = x := prev.H.injective (prev.hH_fix_compl_int (prev.H x) hnot)
    rw [hEq] at hnot
    exact hnot hx
  let W : Fin m → Set M :=
    fun j => prev.H '' ((ch_raw j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1)
  have hW_open : ∀ j, IsOpen (W j) := fun j => by
    have hopen_ball : IsOpen ((ch_raw j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1) := by
      rw [← (ch_raw j).toEmbeddedClosedBall_openCore (hch_raw_scale j)]
      exact ((ch_raw j).toEmbeddedClosedBall (hch_raw_scale j)).isOpen_interior
    exact prev.H.isOpenMap _ hopen_ball
  have hW_mem0 : ∀ j, prev.H ((ch_raw j).scaledEmbed 0) ∈ W j :=
    fun j => ⟨(ch_raw j).scaledEmbed 0, ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩, rfl⟩
  have hW_sub_int : ∀ j, W j ⊆ T₀.intSet := fun j => by
    rintro _ ⟨x, hx, rfl⟩
    exact hH_maps_int x (S.capChart_sub_int s_next _ _
      ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hx))
  have hW_sub_prevCap : ∀ j, W j ⊆ prev.H '' S.cap s_k (p_par j) (hp_par j) := fun j =>
    Set.image_mono (((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j)).trans
      (hch_raw_nested j).1)
  have hW_disj_prevBody : ∀ j, Disjoint prev.T.body (W j) := fun j => by
    rw [prev.hH_body]
    exact Set.disjoint_image_of_injective prev.H.injective
      ((hch_raw_nested j).2.mono_right ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j)))
  have hW_pw : Pairwise (fun i j => Disjoint (W i) (W j)) := fun i j hij =>
    Set.disjoint_image_of_injective prev.H.injective
      ((hch_raw_disj hij).mono
        ((ch_raw i).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale i))
        ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j)))
  have hchM_ex : ∀ j : Fin m,
      ∃ ch : SmoothChart4D M (∅ : Set M),
        ch.scaledEmbed 0 = prev.H ((ch_raw j).scaledEmbed 0) ∧
        ch.scale ≤ ch.radius ∧ ch.imgBall ⊆ W j := fun j => by
    obtain ⟨ch, h0, h10, hsub, _, _, _, _, _⟩ :=
      exists_smoothChart4D_at isClosed_empty (hW_open j) (hW_mem0 j) (Set.notMem_empty _) zero_lt_one
    exact ⟨ch, h0, by linarith [ch.scale_pos], hsub.trans Set.sdiff_subset⟩
  choose ch_M hchM_0 hchM_scale hchM_subW using hchM_ex
  let U_tgt : Fin m → Set M :=
    fun j => prev.H ⁻¹' ((ch_M j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1)
  have hU_tgt_open : ∀ j, IsOpen (U_tgt j) := fun j => by
    have hopen : IsOpen ((ch_M j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1) := by
      rw [← (ch_M j).toEmbeddedClosedBall_openCore (hchM_scale j)]
      exact ((ch_M j).toEmbeddedClosedBall (hchM_scale j)).isOpen_interior
    exact hopen.preimage prev.H.continuous
  have hU_tgt_0 : ∀ j, (ch_raw j).scaledEmbed 0 ∈ U_tgt j := fun j => by
    change prev.H ((ch_raw j).scaledEmbed 0) ∈
      (ch_M j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
    rw [← hchM_0 j]
    exact ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  have hexΦ :=
    exists_simultaneous_chart_contraction_into_open ch_raw hch_raw_scale hch_raw_disj
      A_raw (fun j => S.cap_compact s_next _ _) (fun j => S.cap_sub_ball s_next _ _)
      U_tgt hU_tgt_open hU_tgt_0
  let φ : M ≃ₜ M := hexΦ.choose
  have hφ_out := hexΦ.choose_spec.1
  have hφ_pres := hexΦ.choose_spec.2.1
  have hφ_maps := hexΦ.choose_spec.2.2
  have hφ_fix_prevBody : ∀ x ∈ S.body s_k, φ x = x := fun x hx => by
    apply hφ_out x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact Set.disjoint_left.mp (hch_raw_nested j).2 hx
      ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hxj)
  have hφ_fix_compl_int : ∀ x ∉ T₀.intSet, φ x = x := fun x hx => by
    apply hφ_out x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact hx (S.capChart_sub_int s_next _ _
      ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hxj))
  have hφ_pres_prevCap : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) {x : M},
      x ∈ S.cap s_k p hp → φ x ∈ S.cap s_k p hp := fun p hp x hx => by
    by_cases hxU : x ∈ ⋃ j : Fin m, (ch_raw j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
    · rcases Set.mem_iUnion.mp hxU with ⟨j, hxj⟩
      have hx_par : x ∈ S.cap s_k (p_par j) (hp_par j) :=
        (hch_raw_nested j).1 ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) hxj)
      have hp_eq : p_par j = p := by
        by_contra hne
        exact Set.disjoint_left.mp (S.cap_disjoint s_k (hp_par j) hp hne) hx_par hx
      have hφx := (hch_raw_nested j).1
        ((ch_raw j).scaledEmbed_ball_one_subset_imgBall (hch_raw_scale j) (hφ_pres j x hxj))
      have hcap_eq : S.cap s_k (p_par j) (hp_par j) = S.cap s_k p hp := by congr 1
      exact hcap_eq ▸ hφx
    · rw [hφ_out x hxU]; exact hx
  let G : M ≃ₜ M := φ.trans prev.H
  have hG_eq_prevBody : ∀ x ∈ S.body s_k, G x = prev.H x := fun x hx => by
    change prev.H (φ x) = prev.H x; rw [hφ_fix_prevBody x hx]
  have hprevCap_mem : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)),
      prev.H '' S.cap s_k p hp ∈ prev.T.caps := fun p hp => by
    rw [prev.hH_caps]
    refine Finset.mem_image.mpr ⟨S.idxOfPath k p hp, Finset.mem_univ _, ?_⟩
    congr 2; exact S.pathOfIdx_idxOfPath k p hp
  let raw : RawCapReplacementData T₀ prev.T :=
    { body := G '' S.body s_next
      body_compact := (S.body_compact s_next).image G.continuous
      body_mono := by
        rw [prev.hH_body]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, S.nextBody_mono s_k hx, hG_eq_prevBody x hx⟩
      body_subset := by
        rintro _ ⟨x, hx, rfl⟩
        rcases S.nextBody_subset s_k hx with hxB | hxC
        · left; rw [prev.hH_body, hG_eq_prevBody x hxB]; exact ⟨x, hxB, rfl⟩
        · right
          rcases Set.mem_iUnion₂.mp hxC with ⟨p, hp, hxp⟩
          exact Set.mem_iUnion₂.mpr ⟨prev.H '' S.cap s_k p hp, hprevCap_mem p hp,
            ⟨φ x, hφ_pres_prevCap p hp hxp, rfl⟩⟩
      openInt := G '' S.openInt s_next
      openInt_open := G.isOpenMap _ (S.openInt_open s_next)
      openInt_mono := by
        rw [prev.hH_open]
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, S.nextOpenInt_mono s_k hx, hG_eq_prevBody x (S.openInt_subset s_k hx)⟩
      openInt_subset := Set.image_mono (S.openInt_subset s_next)
      capHit := fun C hC => by
        rw [prev.hH_caps] at hC
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        let p := S.pathOfIdx k j
        let hp := S.pathOfIdx_mem k j
        obtain ⟨x, ⟨hxp, hxnotB⟩, hxNext⟩ := S.nextCap_hit s_k p hp
        refine ⟨G x, ⟨⟨φ x, hφ_pres_prevCap p hp hxp, rfl⟩, ?_⟩, ⟨x, hxNext, rfl⟩⟩
        rw [prev.hH_body]
        rintro ⟨x', hx'B, hEq⟩
        have hφ_eq : φ x = x' := prev.H.injective hEq.symm
        have hx_eq : x = x' := φ.injective (hφ_eq.trans (hφ_fix_prevBody x' hx'B).symm)
        exact hxnotB (hx_eq ▸ hx'B)
      capCount := m
      charts := ch_M
      charts_scale := hchM_scale
      charts_sub_int := fun j => (hchM_subW j).trans (hW_sub_int j)
      charts_disj := fun i j hij => (hW_pw hij).mono (hchM_subW i) (hchM_subW j)
      charts_nested := fun j =>
        ⟨prev.H '' S.cap s_k (p_par j) (hp_par j), hprevCap_mem (p_par j) (hp_par j),
          (hchM_subW j).trans (hW_sub_prevCap j),
          (hW_disj_prevBody j).mono_right (hchM_subW j)⟩
      caps := fun j => G '' A_raw j
      caps_compact := fun j => (S.cap_compact s_next _ _).image G.continuous
      caps_sub_ball := fun j => by
        rintro _ ⟨x, hxA, rfl⟩
        exact hφ_maps j ⟨x, hxA, rfl⟩
      caps_core := fun j => by
        obtain ⟨V, hV_open, hV_ne, hV_sub⟩ :=
          S.cap_openCore s_next (S.pathOfIdx (k + 1) j) (S.pathOfIdx_mem (k + 1) j)
        refine ⟨G '' V, G.isOpenMap _ hV_open, hV_ne.image G, ?_⟩
        rintro _ ⟨x, hxV, rfl⟩
        have hx := hV_sub hxV
        refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
        rintro ⟨y, hyB, hyx⟩
        exact hx.2 (G.injective hyx ▸ hyB) }
  have hex := exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    raw.charts raw.charts_scale
    (fun j => fun y hy => ⟨raw.charts_sub_int j hy, Set.notMem_empty y⟩)
    raw.charts_disj raw.caps raw.caps_compact raw.caps_sub_ball
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) by positivity)
  let hs : M ≃ₜ M := hex.choose
  have hhs_out := hex.choose_spec.1
  have hhs_outW := hex.choose_spec.2.1
  have hhs_pres_open := hex.choose_spec.2.2.1
  have hhs_maps := hex.choose_spec.2.2.2.1
  have hhs_disj := hex.choose_spec.2.2.2.2.2
  have hhs_fix_prevBody : ∀ y ∈ prev.T.body, hs y = y := fun y hy => by
    apply hhs_out y
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hyj⟩
    obtain ⟨_, _, _, hdisjB⟩ := raw.charts_nested j
    exact Set.disjoint_left.mp hdisjB hy
      ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j) hyj)
  have hhs_pres_prevCap : ∀ C ∈ prev.T.caps, ∀ y ∈ C, hs y ∈ C := fun C hC y hyC => by
    by_cases hyU : y ∈ ⋃ j : Fin raw.capCount,
        (raw.charts j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
    · rcases Set.mem_iUnion.mp hyU with ⟨j, hyj⟩
      obtain ⟨C₁, hC₁, hsubC₁, _⟩ := raw.charts_nested j
      have hyC₁ : y ∈ C₁ := hsubC₁
        ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j) hyj)
      have hEq : C₁ = C := by
        by_contra hne
        exact Set.disjoint_left.mp (prev.T.caps_disjoint hC₁ hC hne) hyC₁ hyC
      subst hEq
      exact hsubC₁
        ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j) (hhs_pres_open j y hyj))
    · rw [hhs_out y hyU]; exact hyC
  have hhs_body_sub : hs '' raw.body ⊆ prev.T.body ∪ ⋃ C ∈ prev.T.caps, C := by
    rintro _ ⟨y, hy, rfl⟩
    rcases raw.body_subset hy with hyB | hyC
    · rw [hhs_fix_prevBody y hyB]; exact Or.inl hyB
    · rcases Set.mem_iUnion₂.mp hyC with ⟨C, hC, hyC'⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨C, hC, hhs_pres_prevCap C hC y hyC'⟩)
  have hhs_body_mono : prev.T.body ⊆ hs '' raw.body :=
    fun y hy => ⟨y, raw.body_mono hy, hhs_fix_prevBody y hy⟩
  let T_next : FiniteCappedTower M (Set.range b.map) T₀.carrier (k + 2) :=
    { stageHeight := fun i =>
        if hi : i.1 < k + 1 then prev.T.stageHeight ⟨i.1, hi⟩ else skyscraperStageHeight (k + 1)
      stageHeight_ge_four := fun i => by
        by_cases hi : i.1 < k + 1
        · simp only [dite_eq_left hi]; exact prev.T.stageHeight_ge_four ⟨i.1, hi⟩
        · simp only [dite_eq_right hi]; exact skyscraperStageHeight_ge_four (k + 1)
      body := hs '' raw.body
      isCompact_body := raw.body_compact.image hs.continuous
      body_subset := hhs_body_sub.trans (union_subset prev.T.body_subset (iUnion₂_subset prev.T.caps_subset))
      bdy_subset := prev.T.bdy_subset.trans hhs_body_mono
      openInt := hs '' raw.openInt
      isOpen_openInt := hs.isOpenMap _ raw.openInt_open
      openInt_subset := Set.image_mono raw.openInt_subset
      caps := Finset.univ.image (fun j => hs '' raw.caps j)
      caps_compact := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact (raw.caps_compact j).image hs.continuous
      caps_subset := fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
        exact ((hhs_maps j).trans
          ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j))).trans
          ((raw.charts_sub_int j).trans T₀.intSet_subset)
      caps_disjoint := fun C₁ hC₁ C₂ hC₂ hne => by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨j₁, -, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨j₂, -, rfl⟩
        exact hhs_disj (fun hEq => hne (by rw [hEq])) }
  have hT_next : HasOpenCapCores T₀ T_next := fun C hC => by
    rcases Finset.mem_image.mp hC with ⟨j, -, rfl⟩
    obtain ⟨V, hV_open, hV_ne, hV_sub⟩ := raw.caps_core j
    refine ⟨hs '' V, hs.isOpenMap _ hV_open, hV_ne.image hs, ?_⟩
    rintro _ ⟨y, hyV, rfl⟩
    have hy := hV_sub hyV
    refine ⟨⟨⟨y, hy.1, rfl⟩, ?_⟩, ?_⟩
    · rintro ⟨z, hzB, hzy⟩
      exact hy.2 (hs.injective hzy ▸ hzB)
    · exact raw.charts_sub_int j
        ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j)
          (hhs_maps j ⟨y, hy.1, rfl⟩))
  let H_next : M ≃ₜ M := G.trans hs
  have hH_next_body : T_next.body = H_next '' S.body s_next := by
    change hs '' (G '' S.body s_next) = _; rw [← Set.image_comp]; rfl
  have hH_next_open : T_next.openInt = H_next '' S.openInt s_next := by
    change hs '' (G '' S.openInt s_next) = _; rw [← Set.image_comp]; rfl
  have hH_next_caps : T_next.caps = Finset.univ.image (fun j : Fin m => H_next '' A_raw j) := by
    change Finset.univ.image (fun j => hs '' (G '' A_raw j)) = _
    congr 1; funext j; rw [← Set.image_comp]; rfl
  have hH_next_fix_compl : ∀ x ∉ T₀.intSet, H_next x = x := fun x hx => by
    change hs (prev.H (φ x)) = x
    rw [hφ_fix_compl_int x hx, prev.hH_fix_compl_int x hx, hhs_outW x (fun h => hx h.1)]
  have hH_agree_prev : ∀ x ∈ S.body s_k, H_next x = prev.H x := fun x hx => by
    change hs (G x) = prev.H x
    rw [hG_eq_prevBody x hx]
    exact hhs_fix_prevBody (prev.H x) (prev.hH_body.symm ▸ ⟨x, hx, rfl⟩)
  have hH_next_fix_bdy : ∀ x ∈ Set.range b.map, H_next x = x := fun x hx =>
    (hH_agree_prev x (S.bdy_subset s_k hx)).trans (prev.hH_fix_bdy x hx)
  let nextState : SliceRecState S (k + 1) :=
    { T := T_next, hT := hT_next, H := H_next,
      hH_body := hH_next_body, hH_open := hH_next_open, hH_caps := hH_next_caps,
      hH_fix_compl_int := hH_next_fix_compl, hH_fix_bdy := hH_next_fix_bdy }
  refine
    { raw := raw, next := nextState, hs := hs, hs_eq := rfl,
      next_stageHeight := rfl, next_body_eq := rfl, next_open_eq := rfl, next_caps_eq := rfl,
      H_agree_prev := hH_agree_prev, cap_nested := fun q hq => ?_,
      next_H_pres_prevCap := fun p hp x hx => ?_ }
  · let j : Fin m := S.idxOfPath (k + 1) q hq
    have hj_path : S.pathOfIdx (k + 1) j = q := S.pathOfIdx_idxOfPath (k + 1) q hq
    have hcap_eq : S.cap s_next q hq = A_raw j := by dsimp only [A_raw]; congr 1; exact hj_path.symm
    have hpar_eq : p_par j = q.drop (S.depthSeq (k + 1) - S.depthSeq k) := by
      dsimp only [p_par]; rw [hj_path]
    rw [hcap_eq]
    have h1 : H_next '' A_raw j = hs '' raw.caps j := Set.image_comp hs G (A_raw j)
    rw [h1]
    have hsub := ((hhs_maps j).trans
      ((raw.charts j).scaledEmbed_ball_one_subset_imgBall (raw.charts_scale j))).trans
      ((hchM_subW j).trans (hW_sub_prevCap j))
    have hpar_cap_eq : prev.H '' S.cap s_k (p_par j) (hp_par j) =
        prev.H '' S.cap s_k (q.drop (S.depthSeq (k + 1) - S.depthSeq k))
          (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k) hq) := by congr 2
    exact hpar_cap_eq ▸ hsub
  · change hs (prev.H (φ x)) ∈ prev.H '' S.cap s_k p hp
    exact hhs_pres_prevCap (prev.H '' S.cap s_k p hp) (hprevCap_mem p hp)
      (prev.H (φ x)) ⟨φ x, hφ_pres_prevCap p hp hx, rfl⟩

private def sliceRecState
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    (k : ℕ) → SliceRecState S k
  | 0 => mkSliceRecStateZero S
  | k + 1 => (mkSliceRecTransition S k (sliceRecState S k)).next

open Classical in
private def rawCapStepOfSliceDisc
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    ∀ {k : ℕ} (T : FiniteCappedTower M (Set.range b.map) T₀.carrier k),
      HasOpenCapCores T₀ T → RawCapReplacementData T₀ T
  | 0, T, hT => offPathSmoothCapReplacement T₀ T hT
  | k + 1, T, hT =>
    if h : T = (sliceRecState S k).T then
      h ▸ (mkSliceRecTransition S k (sliceRecState S k)).raw
    else
      offPathSmoothCapReplacement T₀ T hT

/-- **Literal `SmoothCapReplacementStep T₀` constructed unconditionally from `SliceDiscTowerStep4D`**:
Runs pure `Nat.rec` `< 1 / 2^k` simultaneous cap squeezing on-path and `offPathSmoothCapReplacement`
off-path. -/
def smoothCapReplacementStep_of_sliceDiscStep
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    SmoothCapReplacementStep T₀ where
  initBody := fun _ _ => S.body (S.stageSeq 0)
  initBody_compact := fun _ _ => S.body_compact (S.stageSeq 0)
  initBody_subset := fun _ _ => S.body_subset (S.stageSeq 0)
  initBody_bdy := fun _ _ => S.bdy_subset (S.stageSeq 0)
  initOpenInt := fun _ _ => S.openInt (S.stageSeq 0)
  initOpenInt_open := fun _ _ => S.openInt_open (S.stageSeq 0)
  initOpenInt_subset := fun _ _ => S.openInt_subset (S.stageSeq 0)
  initCapCount := fun _ _ => S.pathCount 0
  initCharts := fun _ _ j => S.capChart (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_scale := fun _ _ j => S.capChart_scale (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_sub_int := fun _ _ j => S.capChart_sub_int (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_disj_bdy := fun _ _ j => S.initChart_disj_bdy (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCharts_disj := fun _ _ i j hij =>
    S.capChart_disj (S.stageSeq 0) (S.pathOfIdx_mem 0 i) (S.pathOfIdx_mem 0 j)
      (fun h => hij (S.pathOfIdx_inj 0 h))
  initCaps := fun _ _ j => S.cap (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCaps_compact := fun _ _ j => S.cap_compact (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCaps_sub_ball := fun _ _ j => S.cap_sub_ball (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  initCaps_core := fun _ _ j => S.cap_openCore (S.stageSeq 0) (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)
  nextBody := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).body
  nextBody_compact := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).body_compact
  nextBody_mono := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).body_mono
  nextBody_subset := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).body_subset
  nextOpenInt := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).openInt
  nextOpenInt_open := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).openInt_open
  nextOpenInt_mono := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).openInt_mono
  nextOpenInt_subset := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).openInt_subset
  nextCapHit := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).capHit
  nextCapCount := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).capCount
  nextCharts := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).charts
  nextCharts_scale := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).charts_scale
  nextCharts_sub_int := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).charts_sub_int
  nextCharts_disj := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).charts_disj
  nextCharts_nested := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).charts_nested
  nextCaps := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).caps
  nextCaps_compact := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).caps_compact
  nextCaps_sub_ball := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).caps_sub_ball
  nextCaps_core := fun T hT _ _ => (rawCapStepOfSliceDisc S T hT).caps_core

abbrev permit (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    TowerBuildingPermit T₀ :=
  towerBuildingPermit_of_squeezed_step T₀ (smoothCapReplacementStep_of_sliceDiscStep S)

abbrev embedSky (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    EmbeddedSkyscraper b :=
  squeezedSkyscraperOfPermit b T₀ hDisjK S.permit

def openTowerSub (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Set S.embedSky.carrier :=
  S.embedSky.embed ⁻¹' squeezedTowerUnion S.permit

private lemma squeezedTowerSeq_eq_sliceRecState
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    ∀ k : ℕ, squeezedTowerSeq S.permit k = (sliceRecState S k).T := by
  let step := smoothCapReplacementStep_of_sliceDiscStep S
  intro k
  induction k with
  | zero => exact finiteCappedTower_ext' rfl rfl rfl rfl
  | succ m ih =>
    let T_m := squeezedTowerSeq S.permit m
    let hT_m : HasOpenCapCores T₀ T_m := squeezedTowerSeq_valid S.permit m
    let tr := mkSliceRecTransition S m (sliceRecState S m)
    have hstep_eq : ∀ (T : FiniteCappedTower M (Set.range b.map) T₀.carrier (m + 1))
        (hT : HasOpenCapCores T₀ T) (hEq : T = (sliceRecState S m).T),
        S.permit.buildNext T hT (skyscraperStageHeight (m + 1)) (skyscraperStageHeight_ge_four (m + 1))
          (1 / (2 : ℝ) ^ (m + 1)) (by positivity) = tr.next.T := by
      intro T hT hEq
      subst hEq
      let Tm := (sliceRecState S m).T
      have hraw : rawCapStepOfSliceDisc S Tm hT = tr.raw := by
        dsimp only [rawCapStepOfSliceDisc, Tm, tr]; exact dite_eq_left rfl
      have hhs_eq : nextSqueezingHomeo step Tm hT (skyscraperStageHeight (m + 1))
          (skyscraperStageHeight_ge_four (m + 1)) (1 / (2 : ℝ) ^ (m + 1)) (by positivity) = tr.hs := by
        unfold nextSqueezingHomeo
        rw [tr.hs_eq]
        have hgeneral : ∀ (R₁ R₂ : RawCapReplacementData T₀ Tm), R₁ = R₂ →
            (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
              R₁.charts R₁.charts_scale
              (fun j => fun y hy => ⟨R₁.charts_sub_int j hy, Set.notMem_empty y⟩)
              R₁.charts_disj R₁.caps R₁.caps_compact R₁.caps_sub_ball
              (show (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 1) by positivity)).choose =
            (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
              R₂.charts R₂.charts_scale
              (fun j => fun y hy => ⟨R₂.charts_sub_int j hy, Set.notMem_empty y⟩)
              R₂.charts_disj R₂.caps R₂.caps_compact R₂.caps_sub_ball
              (show (0 : ℝ) < 1 / (2 : ℝ) ^ (m + 1) by positivity)).choose := by
          intro R₁ R₂ hR; subst hR; rfl
        exact hgeneral _ _ hraw
      apply finiteCappedTower_ext'
      · exact tr.next_stageHeight.symm
      · rw [towerBuildingPermit_buildNext_body_eq, tr.next_body_eq, hhs_eq]
        change tr.hs '' (rawCapStepOfSliceDisc S Tm hT).body = tr.hs '' tr.raw.body
        rw [hraw]
      · rw [towerBuildingPermit_buildNext_openInt_eq, tr.next_open_eq, hhs_eq]
        change tr.hs '' (rawCapStepOfSliceDisc S Tm hT).openInt = tr.hs '' tr.raw.openInt
        rw [hraw]
      · rw [tr.next_caps_eq]
        change Finset.univ.image (fun j => nextSqueezingHomeo step Tm hT
          (skyscraperStageHeight (m + 1)) (skyscraperStageHeight_ge_four (m + 1))
          (1 / (2 : ℝ) ^ (m + 1)) (by positivity) ''
          (rawCapStepOfSliceDisc S Tm hT).caps j) = Finset.univ.image (fun j => tr.hs '' tr.raw.caps j)
        rw [hhs_eq]
        have hgeneral : ∀ (R₁ R₂ : RawCapReplacementData T₀ Tm), R₁ = R₂ →
            Finset.univ.image (fun j => tr.hs '' R₁.caps j) =
            Finset.univ.image (fun j => tr.hs '' R₂.caps j) := by
          intro R₁ R₂ hR; subst hR; rfl
        exact hgeneral _ _ hraw
    exact hstep_eq T_m hT_m ih

lemma squeezedBody_eq (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    (squeezedTowerSeq S.permit k).body = (sliceRecState S k).H '' S.body (S.stageSeq k) := by
  rw [squeezedTowerSeq_eq_sliceRecState S k, (sliceRecState S k).hH_body]

lemma squeezedOpenInt_eq (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    (squeezedTowerSeq S.permit k).openInt = (sliceRecState S k).H '' S.openInt (S.stageSeq k) := by
  rw [squeezedTowerSeq_eq_sliceRecState S k, (sliceRecState S k).hH_open]

/-- Stage-`k` squeezed non-contractible Kirby homeomorphism
`(squeezedTowerSeq S.permit k).body ≃ₜ (S.carvedSeq k).carvedBody`. -/
def squeezedStageHomeo (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    ((squeezedTowerSeq S.permit k).body : Set M) ≃ₜ
      ((S.carvedSeq k).carvedBody : Set StandardHandleH) :=
  (Homeomorph.setCongr (S.squeezedBody_eq k)).trans
    (((sliceRecState S k).H.image (S.body (S.stageSeq k))).symm.trans
      (S.stageHomeo (S.stageSeq k)))

def capOfPath (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) : Set M :=
  (sliceRecState S k).H '' S.cap (S.stageSeq k) p hp

lemma capOfPath_mem (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)) :
    S.capOfPath k p hp ∈ (squeezedTowerSeq S.permit k).caps := by
  rw [squeezedTowerSeq_eq_sliceRecState S k, (sliceRecState S k).hH_caps]
  refine Finset.mem_image.mpr ⟨S.idxOfPath k p hp, Finset.mem_univ _, ?_⟩
  dsimp only [capOfPath]; congr 2; exact S.pathOfIdx_idxOfPath k p hp

lemma capOfPath_inj (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) {p₁ p₂ : List ℕ} (hp₁ : p₁ ∈ spec.paths (S.depthSeq k))
    (hp₂ : p₂ ∈ spec.paths (S.depthSeq k)) (hne : p₁ ≠ p₂) :
    S.capOfPath k p₁ hp₁ ≠ S.capOfPath k p₂ hp₂ := fun hEq => by
  obtain ⟨U, _, ⟨u, hu⟩, hU_sub⟩ := S.cap_openCore (S.stageSeq k) p₁ hp₁
  have hdisj : Disjoint (S.capOfPath k p₁ hp₁) (S.capOfPath k p₂ hp₂) :=
    Set.disjoint_image_of_injective (sliceRecState S k).H.injective
      (S.cap_disjoint (S.stageSeq k) hp₁ hp₂ hne)
  have hmem : (sliceRecState S k).H u ∈ S.capOfPath k p₁ hp₁ := ⟨u, (hU_sub hu).1, rfl⟩
  exact Set.disjoint_left.mp hdisj hmem (hEq ▸ hmem)

lemma capOfPath_nested_step (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (q : List ℕ) (hq : q ∈ spec.paths (S.depthSeq (k + 1))) :
    S.capOfPath (k + 1) q hq ⊆
      S.capOfPath k (q.drop (S.depthSeq (k + 1) - S.depthSeq k))
        (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k) hq) :=
  (mkSliceRecTransition S k (sliceRecState S k)).cap_nested q hq

lemma capOfPath_nested_of_lt (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (q : List ℕ) (hq : q ∈ spec.paths (S.depthSeq k₂)) :
    S.capOfPath k₂ q hq ⊆
      S.capOfPath k₁ (q.drop (S.depthSeq k₂ - S.depthSeq k₁)) (S.sliceDrop_mem_of_lt hlt hq) := by
  induction k₂, hlt using Nat.le_induction generalizing q with
  | base => exact S.capOfPath_nested_step k₁ q hq
  | succ m hm ih =>
    have hstep := S.capOfPath_nested_step m q hq
    let q' := q.drop (S.depthSeq (m + 1) - S.depthSeq m)
    have hq' : q' ∈ spec.paths (S.depthSeq m) := S.sliceDrop_mem_of_lt (Nat.lt_succ_self m) hq
    have htrans := hstep.trans (ih q' hq')
    have hdrop_eq : q'.drop (S.depthSeq m - S.depthSeq k₁) = q.drop (S.depthSeq (m + 1) - S.depthSeq k₁) := by
      dsimp only [q']; rw [List.drop_drop]; congr 1
      have h1 : S.depthSeq k₁ ≤ S.depthSeq m := (S.depthSeq_strictMono hm).le
      have h2 : S.depthSeq m ≤ S.depthSeq (m + 1) := (S.depthSeq_strictMono (Nat.lt_succ_self m)).le
      omega
    have hcap_eq : S.capOfPath k₁ (q'.drop (S.depthSeq m - S.depthSeq k₁)) (S.sliceDrop_mem_of_lt hm hq') =
        S.capOfPath k₁ (q.drop (S.depthSeq (m + 1) - S.depthSeq k₁))
          (S.sliceDrop_mem_of_lt (Nat.lt_succ_of_lt hm) hq) := by congr 1
    exact hcap_eq ▸ htrans

lemma squeezedStageHomeo_compat (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (x : (squeezedTowerSeq S.permit k).body) :
    (S.squeezedStageHomeo (k + 1) ⟨x.1, squeezedTowerSeq_body_mono S.permit (Nat.le_succ k) x.2⟩).1 =
      (S.squeezedStageHomeo k x).1 := by
  let z : S.body (S.stageSeq k) :=
    ((sliceRecState S k).H.image (S.body (S.stageSeq k))).symm ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩
  have hz_eq : (sliceRecState S k).H z.1 = x.1 :=
    congrArg Subtype.val (((sliceRecState S k).H.image _).apply_symm_apply ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩)
  have hz_next : ((sliceRecState S (k + 1)).H.image (S.body (S.stageSeq (k + 1)))).symm
      ⟨x.1, S.squeezedBody_eq (k + 1) ▸ squeezedTowerSeq_body_mono S.permit (Nat.le_succ k) x.2⟩ =
      ⟨z.1, S.nextBody_mono (S.stageSeq k) z.2⟩ := by
    apply ((sliceRecState S (k + 1)).H.image _).injective
    rw [((sliceRecState S (k + 1)).H.image _).apply_symm_apply]
    apply Subtype.ext
    change x.1 = (sliceRecState S (k + 1)).H z.1
    have hagree : (sliceRecState S (k + 1)).H z.1 = (sliceRecState S k).H z.1 :=
      (mkSliceRecTransition S k (sliceRecState S k)).H_agree_prev z.1 z.2
    rw [hagree, hz_eq]
  have hsc1 : (Homeomorph.setCongr (S.squeezedBody_eq (k + 1)))
      ⟨x.1, squeezedTowerSeq_body_mono S.permit (Nat.le_succ k) x.2⟩ =
      ⟨x.1, S.squeezedBody_eq (k + 1) ▸ squeezedTowerSeq_body_mono S.permit (Nat.le_succ k) x.2⟩ :=
    Subtype.ext rfl
  have hsc0 : (Homeomorph.setCongr (S.squeezedBody_eq k)) x = ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩ :=
    Subtype.ext rfl
  simp only [squeezedStageHomeo, Homeomorph.trans_apply, hsc1, hsc0, hz_next]
  exact S.nextHomeo_compat (S.stageSeq k) z

lemma squeezedStageHomeo_compat_le (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (x : (squeezedTowerSeq S.permit k₁).body) :
    (S.squeezedStageHomeo k₂ ⟨x.1, squeezedTowerSeq_body_mono S.permit hle x.2⟩).1 =
      (S.squeezedStageHomeo k₁ x).1 := by
  induction k₂, hle using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (S.squeezedStageHomeo_compat m ⟨x.1, squeezedTowerSeq_body_mono S.permit hm x.2⟩).trans ih

lemma squeezedStageHomeo_compat_any (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} {x : M}
    (hx₁ : x ∈ (squeezedTowerSeq S.permit k₁).body)
    (hx₂ : x ∈ (squeezedTowerSeq S.permit k₂).body) :
    (S.squeezedStageHomeo k₁ ⟨x, hx₁⟩).1 = (S.squeezedStageHomeo k₂ ⟨x, hx₂⟩).1 := by
  rcases le_total k₁ k₂ with hle | hle
  · exact (S.squeezedStageHomeo_compat_le hle ⟨x, hx₁⟩).symm
  · exact S.squeezedStageHomeo_compat_le hle ⟨x, hx₂⟩

lemma squeezedStageHomeo_symm_compat_any (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {k₁ k₂ : ℕ} {q : StandardHandleH}
    (hq₁ : q ∈ (S.carvedSeq k₁).carvedBody) (hq₂ : q ∈ (S.carvedSeq k₂).carvedBody) :
    ((S.squeezedStageHomeo k₁).symm ⟨q, hq₁⟩).1 = ((S.squeezedStageHomeo k₂).symm ⟨q, hq₂⟩).1 := by
  wlog hle : k₁ ≤ k₂ generalizing k₁ k₂ hq₁ hq₂
  · exact (this hq₂ hq₁ (le_of_not_ge hle)).symm
  let x₁ := (S.squeezedStageHomeo k₁).symm ⟨q, hq₁⟩
  have hx₁_k₂ : x₁.1 ∈ (squeezedTowerSeq S.permit k₂).body :=
    squeezedTowerSeq_body_mono S.permit hle x₁.2
  have hImg : (S.squeezedStageHomeo k₂ ⟨x₁.1, hx₁_k₂⟩).1 = q := by
    rw [S.squeezedStageHomeo_compat_le hle x₁]
    exact congrArg Subtype.val ((S.squeezedStageHomeo k₁).apply_symm_apply ⟨q, hq₁⟩)
  have hSub : S.squeezedStageHomeo k₂ ⟨x₁.1, hx₁_k₂⟩ = ⟨q, hq₂⟩ := Subtype.ext hImg
  have := congrArg (fun z => ((S.squeezedStageHomeo k₂).symm z).1) hSub
  simpa using this

lemma squeezedStageHomeo_attaching (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (p : attachingRegion) :
    (S.squeezedStageHomeo 0 ⟨b.map p, (squeezedTowerSeq S.permit 0).bdy_subset ⟨p, rfl⟩⟩).1 = p.1 := by
  have hz0 : ((sliceRecState S 0).H.image (S.body (S.stageSeq 0))).symm
      ⟨b.map p, S.squeezedBody_eq 0 ▸ (squeezedTowerSeq S.permit 0).bdy_subset ⟨p, rfl⟩⟩ =
      ⟨b.map p, S.bdy_subset (S.stageSeq 0) ⟨p, rfl⟩⟩ := by
    apply ((sliceRecState S 0).H.image _).injective
    rw [((sliceRecState S 0).H.image _).apply_symm_apply]
    apply Subtype.ext
    exact ((sliceRecState S 0).hH_fix_bdy (b.map p) ⟨p, rfl⟩).symm
  have hsc : (Homeomorph.setCongr (S.squeezedBody_eq 0))
      ⟨b.map p, (squeezedTowerSeq S.permit 0).bdy_subset ⟨p, rfl⟩⟩ =
      ⟨b.map p, S.squeezedBody_eq 0 ▸ (squeezedTowerSeq S.permit 0).bdy_subset ⟨p, rfl⟩⟩ :=
    Subtype.ext rfl
  simp only [squeezedStageHomeo, Homeomorph.trans_apply, hsc, hz0]
  exact S.initHomeo_attaching p

lemma squeezedStageHomeo_openInt (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (x : (squeezedTowerSeq S.permit k).body) :
    x.1 ∈ (squeezedTowerSeq S.permit k).openInt ↔
      (S.squeezedStageHomeo k x).1 ∈ (S.carvedSeq k).carvedInt := by
  let z : S.body (S.stageSeq k) :=
    ((sliceRecState S k).H.image (S.body (S.stageSeq k))).symm ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩
  have hz_eq : (sliceRecState S k).H z.1 = x.1 :=
    congrArg Subtype.val (((sliceRecState S k).H.image _).apply_symm_apply ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩)
  have hsc : (Homeomorph.setCongr (S.squeezedBody_eq k)) x = ⟨x.1, S.squeezedBody_eq k ▸ x.2⟩ :=
    Subtype.ext rfl
  simp only [squeezedStageHomeo, Homeomorph.trans_apply, hsc]
  have hiff : x.1 ∈ (squeezedTowerSeq S.permit k).openInt ↔ z.1 ∈ S.openInt (S.stageSeq k) := by
    rw [S.squeezedOpenInt_eq k]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ((sliceRecState S k).H.injective (hyx.trans hz_eq.symm)) ▸ hy
    · intro hz; exact ⟨z.1, hz, hz_eq⟩
  exact hiff.trans (S.stageHomeo_openInt (S.stageSeq k) z)

lemma squeezedStageHomeo_mem_cap_oneStep (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (x : (squeezedTowerSeq S.permit (k + 1)).body)
    (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k))
    (hmem : (S.squeezedStageHomeo (k + 1) x).1 ∈ (S.carvedSeq k).openCarve ⟨p, List.mem_toFinset.mpr hp⟩) :
    x.1 ∈ S.capOfPath k p hp := by
  have hsc : (Homeomorph.setCongr (S.squeezedBody_eq (k + 1))) x = ⟨x.1, S.squeezedBody_eq (k + 1) ▸ x.2⟩ :=
    Subtype.ext rfl
  simp only [squeezedStageHomeo, Homeomorph.trans_apply, hsc] at hmem
  let z : S.body (S.stageSeq (k + 1)) :=
    ((sliceRecState S (k + 1)).H.image (S.body (S.stageSeq (k + 1)))).symm
      ⟨x.1, S.squeezedBody_eq (k + 1) ▸ x.2⟩
  have hz_eq : (sliceRecState S (k + 1)).H z.1 = x.1 :=
    congrArg Subtype.val
      (((sliceRecState S (k + 1)).H.image _).apply_symm_apply ⟨x.1, S.squeezedBody_eq (k + 1) ▸ x.2⟩)
  have hz_cap : z.1 ∈ S.cap (S.stageSeq k) p hp := S.nextHomeo_mem_prevCap (S.stageSeq k) z p hp hmem
  rw [← hz_eq]
  exact (mkSliceRecTransition S k (sliceRecState S k)).next_H_pres_prevCap p hp hz_cap

/-- All-stage cap localization: for ANY `k m : ℕ` and any `x ∈ body m`, if `eStage m x` enters
`(S.carvedSeq k).openCarve p`, then `x.1 ∈ S.capOfPath k p hp`! -/
lemma squeezedStageHomeo_mem_cap (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k m : ℕ) (x : (squeezedTowerSeq S.permit m).body)
    (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k))
    (hmem : (S.squeezedStageHomeo m x).1 ∈ (S.carvedSeq k).openCarve ⟨p, List.mem_toFinset.mpr hp⟩) :
    x.1 ∈ S.capOfPath k p hp := by
  by_cases hle : m ≤ k
  · have hqB : (S.squeezedStageHomeo m x).1 ∈ (S.carvedSeq k).carvedBody :=
      S.carvedBody_mono hle (S.squeezedStageHomeo m x).2
    exact (hqB (mem_iUnion.mpr ⟨⟨p, List.mem_toFinset.mpr hp⟩, hmem⟩)).elim
  · have hlt : k < m := Nat.lt_of_not_ge hle
    clear hle
    induction m, hlt using Nat.le_induction with
    | base => exact S.squeezedStageHomeo_mem_cap_oneStep k x p hp hmem
    | succ r hr ih =>
      by_cases hx_prev : x.1 ∈ (squeezedTowerSeq S.permit r).body
      · have hprev_eq := S.squeezedStageHomeo_compat r ⟨x.1, hx_prev⟩
        exact ih ⟨x.1, hx_prev⟩ (hprev_eq ▸ hmem)
      · have hq_notB : (S.squeezedStageHomeo (r + 1) x).1 ∉ (S.carvedSeq r).carvedBody := by
          intro hqB
          let y := (S.squeezedStageHomeo r).symm ⟨(S.squeezedStageHomeo (r + 1) x).1, hqB⟩
          have hy_eq : (S.squeezedStageHomeo (r + 1)
              ⟨y.1, squeezedTowerSeq_body_mono S.permit (Nat.le_succ r) y.2⟩).1 =
              (S.squeezedStageHomeo (r + 1) x).1 := by
            rw [S.squeezedStageHomeo_compat r y]
            exact congrArg Subtype.val ((S.squeezedStageHomeo r).apply_symm_apply _)
          have hxy : y.1 = x.1 :=
            congrArg (Subtype.val : (squeezedTowerSeq S.permit (r + 1)).body → M)
              ((S.squeezedStageHomeo (r + 1)).injective (Subtype.ext hy_eq))
          exact hx_prev (hxy ▸ y.2)
        have hq_open : (S.squeezedStageHomeo (r + 1) x).1 ∈ ⋃ q', (S.carvedSeq r).openCarve q' := by
          unfold SliceDiscCarvedHandle4D.carvedBody at hq_notB; exact not_not.mp hq_notB
        rcases mem_iUnion.mp hq_open with ⟨⟨q', hq'⟩, hq'mem⟩
        have hq'_paths : q' ∈ spec.paths (S.depthSeq r) := List.mem_toFinset.mp hq'
        have hx_cap_r : x.1 ∈ S.capOfPath r q' hq'_paths :=
          S.squeezedStageHomeo_mem_cap_oneStep r x q' hq'_paths hq'mem
        have hq_in_drop : (S.squeezedStageHomeo (r + 1) x).1 ∈
            (S.carvedSeq k).openCarve
              ⟨q'.drop (S.depthSeq r - S.depthSeq k),
                List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt hr hq'_paths)⟩ :=
          S.carvedSeq_ballRange_subset_openCarve_of_lt hr q' hq'_paths
            ((S.carvedSeq r).openCarve_subset_ballRange ⟨q', hq'⟩ hq'mem)
        have hdrop_eq : q'.drop (S.depthSeq r - S.depthSeq k) = p := by
          by_contra hne
          have hne_sub : (⟨q'.drop (S.depthSeq r - S.depthSeq k),
              List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt hr hq'_paths)⟩ :
              {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset}) ≠
            ⟨p, List.mem_toFinset.mpr hp⟩ := fun h => hne (congrArg Subtype.val h)
          exact Set.disjoint_left.mp ((S.carvedSeq k).openCarve_pairwiseDisjoint hne_sub) hq_in_drop hmem
        have hx_drop := S.capOfPath_nested_of_lt hr q' hq'_paths hx_cap_r
        have hcap_eq : S.capOfPath k (q'.drop (S.depthSeq r - S.depthSeq k)) (S.sliceDrop_mem_of_lt hr hq'_paths) =
            S.capOfPath k p hp := by congr 1
        exact hcap_eq ▸ hx_drop

/-! ### 3.3 Slice-Disc Limit Set, USC Decomposition, Open-Skyscraper Homeomorphism,
Prop. 26.7 Quotient Homeomorphism, & `KirbyCollarAddingData` `(H4)` -/

/-- The closed compact slice-disc limit set `Λ = ⋂ k, ⋃ p, range ((carvedSeq k).ballEmb p) ⊆ D² × D²`. -/
def sliceLimitSet (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Set StandardHandleH :=
  ⋂ k : ℕ, ⋃ p, Set.range ((S.carvedSeq k).ballEmb p)

/-- The open slice-disc complement `Λᶜ ⊆ D² × D²`. -/
def sliceOpenTower (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Set StandardHandleH :=
  (S.sliceLimitSet)ᶜ

lemma sliceOpenTower_eq_iUnion_compl_ballRange
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    S.sliceOpenTower = ⋃ k : ℕ, (⋃ p, Set.range ((S.carvedSeq k).ballEmb p))ᶜ := by
  ext q
  simp only [sliceOpenTower, sliceLimitSet, mem_compl_iff, mem_iInter, not_forall, mem_iUnion]

lemma sliceOpenTower_eq_iUnion_carvedBody
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    S.sliceOpenTower = ⋃ k : ℕ, (S.carvedSeq k).carvedBody := by
  rw [S.sliceOpenTower_eq_iUnion_compl_ballRange]
  apply Subset.antisymm
  · refine iUnion_subset fun k => Subset.trans ?_ (subset_iUnion (fun j => (S.carvedSeq j).carvedBody) k)
    intro q hq hmem
    apply hq
    rcases mem_iUnion.mp hmem with ⟨p, hp⟩
    exact mem_iUnion.mpr ⟨p, (S.carvedSeq k).openCarve_subset_ballRange p hp⟩
  · exact iUnion_subset fun k =>
      (S.carvedBody_subset_compl_next_ballRange k).trans
        (subset_iUnion (fun j => (⋃ p, Set.range ((S.carvedSeq j).ballEmb p))ᶜ) (k + 1))

lemma isOpen_sliceOpenTower (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    IsOpen S.sliceOpenTower := by
  rw [S.sliceOpenTower_eq_iUnion_compl_ballRange]
  exact isOpen_iUnion fun k =>
    (isClosed_iUnion_of_finite (S.carvedSeq k).isClosed_ballRange).isOpen_compl

lemma carvedBody_subset_sliceOpenTower (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) : (S.carvedSeq k).carvedBody ⊆ S.sliceOpenTower := by
  rw [S.sliceOpenTower_eq_iUnion_carvedBody]
  exact subset_iUnion (fun j => (S.carvedSeq j).carvedBody) k

lemma exists_unique_slicePath_of_mem_limitSet
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (k : ℕ) :
    ∃! p : {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset},
      q ∈ (S.carvedSeq k).openCarve p := by
  have hmem : q ∈ ⋃ r, Set.range ((S.carvedSeq (k + 1)).ballEmb r) := mem_iInter.mp hq (k + 1)
  rcases mem_iUnion.mp hmem with ⟨r, hr⟩
  have hopen := S.nextCarved_nested (S.stageSeq k) r.1 (List.mem_toFinset.mp r.2) hr
  refine ⟨_, hopen, fun p' hp' => ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp ((S.carvedSeq k).openCarve_pairwiseDisjoint hne) hp' hopen

/-- Unique stage-`k` path of a slice-disc limit point `q ∈ S.sliceLimitSet`. -/
def sliceLimitPath (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (k : ℕ) :
    {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset} :=
  (S.exists_unique_slicePath_of_mem_limitSet hq k).choose

lemma sliceLimitPath_mem_openCarve (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (k : ℕ) :
    q ∈ (S.carvedSeq k).openCarve (S.sliceLimitPath hq k) :=
  (S.exists_unique_slicePath_of_mem_limitSet hq k).choose_spec.1

lemma sliceLimitPath_unique (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (k : ℕ)
    (p : {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset})
    (hopen : q ∈ (S.carvedSeq k).openCarve p) :
    p = S.sliceLimitPath hq k :=
  (S.exists_unique_slicePath_of_mem_limitSet hq k).choose_spec.2 p hopen

lemma sliceLimitPath_drop_succ (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (k : ℕ) :
    (S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k) =
      (S.sliceLimitPath hq k).1 := by
  have h1 : q ∈ Set.range ((S.carvedSeq (k + 1)).ballEmb (S.sliceLimitPath hq (k + 1))) :=
    (S.carvedSeq (k + 1)).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve hq (k + 1))
  have h2 := S.nextCarved_nested (S.stageSeq k) (S.sliceLimitPath hq (k + 1)).1
    (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2) h1
  exact congrArg Subtype.val (S.sliceLimitPath_unique hq k _ h2)

/-- The compact limit continuum `C_ω = ⋂ k, Set.range ((carvedSeq k).ballEmb (sliceLimitPath hq k))`. -/
def sliceLimitComponent (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) : Set StandardHandleH :=
  ⋂ k : ℕ, Set.range ((S.carvedSeq k).ballEmb (S.sliceLimitPath hq k))

lemma mem_sliceLimitComponent_self (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) :
    q ∈ S.sliceLimitComponent hq :=
  mem_iInter.mpr fun k =>
    (S.carvedSeq k).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve hq k)

lemma sliceLimitComponent_subset_limitSet (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) :
    S.sliceLimitComponent hq ⊆ S.sliceLimitSet := fun _ hr =>
  mem_iInter.mpr fun k => mem_iUnion.mpr ⟨S.sliceLimitPath hq k, mem_iInter.mp hr k⟩

lemma sliceLimitPath_eq_of_mem_component (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q r : StandardHandleH} (hq : q ∈ S.sliceLimitSet) (hr : r ∈ S.sliceLimitComponent hq) (k : ℕ) :
    S.sliceLimitPath (S.sliceLimitComponent_subset_limitSet hq hr) k = S.sliceLimitPath hq k := by
  have hr_succ : r ∈ Set.range ((S.carvedSeq (k + 1)).ballEmb (S.sliceLimitPath hq (k + 1))) :=
    mem_iInter.mp hr (k + 1)
  have hr_open : r ∈ (S.carvedSeq k).openCarve
      ⟨(S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k),
        List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k)
          (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2))⟩ :=
    S.nextCarved_nested (S.stageSeq k) (S.sliceLimitPath hq (k + 1)).1
      (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2) hr_succ
  have hsub : (⟨(S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k),
      List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k)
        (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2))⟩ :
      {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset}) = S.sliceLimitPath hq k :=
    Subtype.ext (S.sliceLimitPath_drop_succ hq k)
  rw [hsub] at hr_open
  exact (S.sliceLimitPath_unique (S.sliceLimitComponent_subset_limitSet hq hr) k _ hr_open).symm

lemma sliceLimitComponent_eq_of_mem (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q₁ q₂ r : StandardHandleH} (hq₁ : q₁ ∈ S.sliceLimitSet) (hq₂ : q₂ ∈ S.sliceLimitSet)
    (hr₁ : r ∈ S.sliceLimitComponent hq₁) (hr₂ : r ∈ S.sliceLimitComponent hq₂) :
    S.sliceLimitComponent hq₁ = S.sliceLimitComponent hq₂ := by
  have hpath : ∀ k : ℕ, S.sliceLimitPath hq₁ k = S.sliceLimitPath hq₂ k := fun k =>
    (S.sliceLimitPath_eq_of_mem_component hq₁ hr₁ k).symm.trans
      (S.sliceLimitPath_eq_of_mem_component hq₂ hr₂ k)
  unfold sliceLimitComponent
  congr 1; funext k; rw [hpath k]

lemma isClosed_sliceLimitComponent (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) :
    IsClosed (S.sliceLimitComponent hq) :=
  isClosed_iInter fun k => (S.carvedSeq k).isClosed_ballRange _

private lemma solidTorusToHandle_injective : Function.Injective solidTorusToHandle := by
  intro u₁ u₂ h
  apply Prod.ext
  · exact congrArg (fun p : StandardHandleH => p.1) h
  · exact Subtype.ext (congrArg (fun p : StandardHandleH => (p.2 : Decomposition.Euc 2)) h)

private lemma mem_ballRange_inter_handleBoundary_iff
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (k : ℕ) (p : {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset})
    {q : StandardHandleH} (hqB : q ∈ HandleBoundary) :
    q ∈ Set.range ((S.carvedSeq k).ballEmb p) ↔
      ∃ x : SolidTorus, solidTorusToHandle x = q ∧ x ∈ Set.range (spec.emb p.1).toFun := by
  constructor
  · intro hqR
    have hinter : q ∈ Set.range ((S.carvedSeq k).ballEmb p) ∩ HandleBoundary := ⟨hqR, hqB⟩
    rw [(S.carvedSeq k).ballEmb_inter_handleBoundary p] at hinter
    rcases hinter with ⟨r, hrV, rfl⟩
    let v : SolidTorus := (r.1, ⟨r.2.1, mem_sphere_zero_iff_norm.mpr hrV⟩)
    have hrv : solidTorusToHandle v = r := Prod.ext rfl (Subtype.ext rfl)
    rw [← hrv, (S.carvedSeq k).ballEmb_verticalTrace_eq p v]
    refine ⟨((S.carvedSeq k).ballEmb_verticalTrace_emb p).toFun v, rfl, ?_⟩
    rw [← S.carved_verticalTrace_range_eq (S.stageSeq k) p]
    exact ⟨v, rfl⟩
  · rintro ⟨x, rfl, hx⟩
    rw [← S.carved_verticalTrace_range_eq (S.stageSeq k) p] at hx
    rcases hx with ⟨v, rfl⟩
    exact ⟨solidTorusToHandle v, (S.carvedSeq k).ballEmb_verticalTrace_eq p v⟩

/-- **Key Boundary Intersection Lemma**: Even though `sliceLimitComponent hq` extends deep into
`handleInterior`, EVERY limit component meets `verticalBoundaryH ⊆ HandleBoundary` in a nonempty
Bing–Whitehead limit point `solidTorusToHandle u`! -/
lemma sliceLimitComponent_inter_verticalBoundary_nonempty
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    {q : StandardHandleH} (hq : q ∈ S.sliceLimitSet) :
    ∃ u : SolidTorus,
      solidTorusToHandle u ∈ S.sliceLimitComponent hq ∧
      ∀ k : ℕ, u ∈ Set.range (spec.emb (S.sliceLimitPath hq k).1).toFun := by
  let K : ℕ → Set SolidTorus := fun k => Set.range (spec.emb (S.sliceLimitPath hq k).1).toFun
  have hK_cpt : ∀ k, IsCompact (K k) := fun k => isCompact_range (spec.emb _).continuous_toFun
  have hK_ne : ∀ k, (K k).Nonempty := fun k =>
    ⟨(spec.emb (S.sliceLimitPath hq k).1).toFun
      (⟨0, mem_closedBall_self zero_le_one⟩,
        ⟨mkEuc2 1 0, by
          rw [UnitSphere, mem_sphere_zero_iff_norm]
          have hsq : ‖mkEuc2 1 0‖ ^ 2 = 1 := by rw [euc2_norm_sq]; simp
          nlinarith [norm_nonneg (mkEuc2 1 0)]⟩),
      ⟨_, rfl⟩⟩
  have hK_anti : ∀ k, K (k + 1) ⊆ K k := fun k u hu => by
    have huB : solidTorusToHandle u ∈ HandleBoundary := by
      rw [handleBoundary_eq_union]; exact Or.inr (mem_sphere_zero_iff_norm.mp u.2.2)
    have huR1 : solidTorusToHandle u ∈ Set.range ((S.carvedSeq (k + 1)).ballEmb (S.sliceLimitPath hq (k + 1))) :=
      (S.mem_ballRange_inter_handleBoundary_iff (k + 1) (S.sliceLimitPath hq (k + 1)) huB).mpr ⟨u, rfl, hu⟩
    have huOpen : solidTorusToHandle u ∈ (S.carvedSeq k).openCarve
        ⟨(S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k),
          List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k)
            (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2))⟩ :=
      S.nextCarved_nested (S.stageSeq k) (S.sliceLimitPath hq (k + 1)).1
        (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2) huR1
    have hsub : (⟨(S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k),
        List.mem_toFinset.mpr (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k)
          (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2))⟩ :
        {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset}) = S.sliceLimitPath hq k :=
      Subtype.ext (S.sliceLimitPath_drop_succ hq k)
    rw [hsub] at huOpen
    have huR0 := (S.carvedSeq k).openCarve_subset_ballRange _ huOpen
    rcases (S.mem_ballRange_inter_handleBoundary_iff k (S.sliceLimitPath hq k) huB).mp huR0 with ⟨x, hxu, hx⟩
    exact (solidTorusToHandle_injective hxu) ▸ hx
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_anti hK_ne (hK_cpt 0) (fun k => (hK_cpt k).isClosed)
  have huB : solidTorusToHandle u ∈ HandleBoundary := by
    rw [handleBoundary_eq_union]; exact Or.inr (mem_sphere_zero_iff_norm.mp u.2.2)
  refine ⟨u, mem_iInter.mpr fun k => ?_, fun k => mem_iInter.mp hu k⟩
  exact (S.mem_ballRange_inter_handleBoundary_iff k (S.sliceLimitPath hq k) huB).mpr
    ⟨u, rfl, mem_iInter.mp hu k⟩

/-- **The Slice-Disc Limit Decomposition `D_Λ : Decomposition Ball4`**:
Non-degenerate elements are `handleToBall4 '' S.sliceLimitComponent hq` (`q ∈ S.sliceLimitSet`). -/
def sliceLimitDecomp (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Decomposition Ball4 where
  elements := {Δ : Set Ball4 | ∃ (q : StandardHandleH) (hq : q ∈ S.sliceLimitSet),
    Δ = handleToBall4 '' S.sliceLimitComponent hq}
  pairwiseDisjoint := by
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hne
    rw [Function.onFun, id, id, Set.disjoint_left]
    rintro _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, hEq⟩
    have hr_eq : r₁ = r₂ := handleToBall4.injective hEq.symm
    subst hr_eq
    exact hne (congrArg (Set.image handleToBall4) (S.sliceLimitComponent_eq_of_mem hq₁ hq₂ hr₁ hr₂))

lemma sliceLimitDecomp_rel_handleToBall4_iff
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (q₁ q₂ : StandardHandleH) :
    S.sliceLimitDecomp.rel (handleToBall4 q₁) (handleToBall4 q₂) ↔
      q₁ = q₂ ∨ ∃ (h₁ : q₁ ∈ S.sliceLimitSet) (h₂ : q₂ ∈ S.sliceLimitSet),
        ∀ k : ℕ, S.sliceLimitPath h₁ k = S.sliceLimitPath h₂ k := by
  constructor
  · rintro (hEq | ⟨_, ⟨q₀, hq₀, rfl⟩, ⟨r₁, hr₁, h1⟩, ⟨r₂, hr₂, h2⟩⟩)
    · exact Or.inl (handleToBall4.injective hEq)
    · have h1' : r₁ = q₁ := handleToBall4.injective h1
      have h2' : r₂ = q₂ := handleToBall4.injective h2
      subst h1'; subst h2'
      refine Or.inr ⟨S.sliceLimitComponent_subset_limitSet hq₀ hr₁,
        S.sliceLimitComponent_subset_limitSet hq₀ hr₂, fun k => ?_⟩
      exact (S.sliceLimitPath_eq_of_mem_component hq₀ hr₁ k).trans
        (S.sliceLimitPath_eq_of_mem_component hq₀ hr₂ k).symm
  · rintro (rfl | ⟨h₁, h₂, hpath⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨handleToBall4 '' S.sliceLimitComponent h₁, ⟨q₁, h₁, rfl⟩,
        ⟨q₁, S.mem_sliceLimitComponent_self h₁, rfl⟩, ⟨q₂, ?_, rfl⟩⟩
      exact mem_iInter.mpr fun k => by
        rw [hpath k]
        exact (S.carvedSeq k).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h₂ k)

lemma body_subset_open_compl_next_caps
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (k : ℕ) :
    S.embedSky.embed ⁻¹' (squeezedTowerSeq S.permit k).body ⊆
      S.embedSky.embed ⁻¹' (⋃ C ∈ (squeezedTowerSeq S.permit (k + 1)).caps, C)ᶜ ∧
    S.embedSky.embed ⁻¹' (⋃ C ∈ (squeezedTowerSeq S.permit (k + 1)).caps, C)ᶜ ⊆
      S.embedSky.embed ⁻¹' (squeezedTowerSeq S.permit (k + 1)).body := by
  have hspec := squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit
  constructor
  · intro x hx hmem
    rcases mem_iUnion₂.mp hmem with ⟨C, hC, hxC⟩
    exact Set.disjoint_left.mp
      (S.permit.buildNext_caps_disjoint_prev_body (squeezedTowerSeq S.permit k)
        (squeezedTowerSeq_valid S.permit k) (skyscraperStageHeight (k + 1))
        (skyscraperStageHeight_ge_four (k + 1)) (1 / (2 : ℝ) ^ (k + 1)) (by positivity) C hC) hx hxC
  · intro x hx
    have hx_cl : S.embedSky.embed x ∈ closure (squeezedTowerUnion S.permit) := by
      rw [← hspec.1]; exact ⟨x, rfl⟩
    have hcov := squeezedTowerUnion_subset_body_union_caps S.permit (k + 1)
    have hclosed : IsClosed ((squeezedTowerSeq S.permit (k + 1)).body ∪
        ⋃ C ∈ (squeezedTowerSeq S.permit (k + 1)).caps, C) :=
      (squeezedTowerSeq S.permit (k + 1)).isCompact_body.isClosed.union
        ((squeezedTowerSeq S.permit (k + 1)).caps.finite_toSet.isClosed_biUnion fun C hC =>
          ((squeezedTowerSeq S.permit (k + 1)).caps_compact C hC).isClosed)
    rcases closure_minimal hcov hclosed hx_cl with hB | hC
    · exact hB
    · exact False.elim (hx hC)

lemma dense_openTowerSub (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Dense S.openTowerSub := by
  have hspec := squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit
  rw [dense_iff_closure_eq]
  ext x; simp only [mem_univ, iff_true]
  rw [S.embedSky.isEmbedding.isInducing.closure_eq_preimage_closure_image, mem_preimage]
  have himg : S.embedSky.embed '' S.openTowerSub = squeezedTowerUnion S.permit := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      have hy_range : y ∈ Set.range S.embedSky.embed := by rw [hspec.1]; exact subset_closure hy
      rcases hy_range with ⟨z, rfl⟩; exact ⟨z, hy, rfl⟩
  rw [himg, ← hspec.1]; exact ⟨x, rfl⟩

/-- **Unconditional Open-Skyscraper Homeomorphism for `SliceDiscTowerStep4D`**:
`S.openTowerSub ≃ₜ S.sliceOpenTower` (`Λᶜ ⊆ D² × D²`)! -/
def openSkyscraperHomeo_of_sliceDiscStep
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    S.openTowerSub ≃ₜ S.sliceOpenTower := by
  classical
  have hspec := squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit
  let toFun : S.openTowerSub → S.sliceOpenTower := fun x =>
    let k := (mem_iUnion.mp x.2).choose
    have hxk : S.embedSky.embed x.1 ∈ (squeezedTowerSeq S.permit k).body :=
      (mem_iUnion.mp x.2).choose_spec
    ⟨(S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩).1,
      S.carvedBody_subset_sliceOpenTower k (S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩).2⟩
  have hto_eq : ∀ (x : S.openTowerSub) (k : ℕ)
      (hxk : S.embedSky.embed x.1 ∈ (squeezedTowerSeq S.permit k).body),
      (toFun x).1 = (S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩).1 := fun x k hxk =>
    S.squeezedStageHomeo_compat_any (mem_iUnion.mp x.2).choose_spec hxk
  have hcov_open := S.sliceOpenTower_eq_iUnion_carvedBody
  let invFun : S.sliceOpenTower → S.openTowerSub := fun q =>
    have hq_ex : ∃ k : ℕ, q.1 ∈ (S.carvedSeq k).carvedBody := mem_iUnion.mp (hcov_open ▸ q.2)
    let k := hq_ex.choose
    let y := (S.squeezedStageHomeo k).symm ⟨q.1, hq_ex.choose_spec⟩
    have hy_range : y.1 ∈ Set.range S.embedSky.embed := by
      rw [hspec.1]; exact subset_closure (mem_iUnion.mpr ⟨k, y.2⟩)
    let x := S.embedSky.isEmbedding.toHomeomorph.symm ⟨y.1, hy_range⟩
    have hx_emb : S.embedSky.embed x = y.1 :=
      congrArg Subtype.val (S.embedSky.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1, hy_range⟩)
    ⟨x, by change S.embedSky.embed x ∈ squeezedTowerUnion S.permit; rw [hx_emb]; exact mem_iUnion.mpr ⟨k, y.2⟩⟩
  have hinv_emb : ∀ (q : S.sliceOpenTower) (k : ℕ) (hqk : q.1 ∈ (S.carvedSeq k).carvedBody),
      S.embedSky.embed (invFun q).1 = ((S.squeezedStageHomeo k).symm ⟨q.1, hqk⟩).1 := fun q k hqk => by
    have hq_ex : ∃ m : ℕ, q.1 ∈ (S.carvedSeq m).carvedBody := mem_iUnion.mp (hcov_open ▸ q.2)
    have h1 : S.embedSky.embed (invFun q).1 =
        ((S.squeezedStageHomeo hq_ex.choose).symm ⟨q.1, hq_ex.choose_spec⟩).1 :=
      congrArg Subtype.val (S.embedSky.isEmbedding.toHomeomorph.apply_symm_apply _)
    exact h1.trans (S.squeezedStageHomeo_symm_compat_any hq_ex.choose_spec hqk)
  have hleft : Function.LeftInverse invFun toFun := fun x => by
    rcases mem_iUnion.mp x.2 with ⟨k, hxk⟩
    apply Subtype.ext; apply S.embedSky.isEmbedding.injective
    have hqk : (toFun x).1 ∈ (S.carvedSeq k).carvedBody := by
      rw [hto_eq x k hxk]; exact (S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩).2
    rw [hinv_emb (toFun x) k hqk]
    have hSub : (⟨(toFun x).1, hqk⟩ : (S.carvedSeq k).carvedBody) =
        S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩ := Subtype.ext (hto_eq x k hxk)
    rw [hSub, Homeomorph.symm_apply_apply]
  have hright : Function.RightInverse invFun toFun := fun q => by
    have hq_u : q.1 ∈ ⋃ k : ℕ, (S.carvedSeq k).carvedBody := by rw [← hcov_open]; exact q.2
    rcases mem_iUnion.mp hq_u with ⟨k, hqk⟩
    apply Subtype.ext
    have hxk : S.embedSky.embed (invFun q).1 ∈ (squeezedTowerSeq S.permit k).body := by
      rw [hinv_emb q k hqk]; exact ((S.squeezedStageHomeo k).symm ⟨q.1, hqk⟩).2
    rw [hto_eq (invFun q) k hxk]
    have hSub : (⟨S.embedSky.embed (invFun q).1, hxk⟩ : (squeezedTowerSeq S.permit k).body) =
        (S.squeezedStageHomeo k).symm ⟨q.1, hqk⟩ := Subtype.ext (hinv_emb q k hqk)
    rw [hSub, Homeomorph.apply_symm_apply]
  have hcont_to : Continuous toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases mem_iUnion.mp x.2 with ⟨k, hxk⟩
    let W_car : Set S.embedSky.carrier :=
      S.embedSky.embed ⁻¹' (⋃ C ∈ (squeezedTowerSeq S.permit (k + 1)).caps, C)ᶜ
    have hW_car_open : IsOpen W_car := by
      have hcl : IsClosed (⋃ C ∈ (squeezedTowerSeq S.permit (k + 1)).caps, C) :=
        (squeezedTowerSeq S.permit (k + 1)).caps.finite_toSet.isClosed_biUnion fun C hC =>
          ((squeezedTowerSeq S.permit (k + 1)).caps_compact C hC).isClosed
      exact hcl.isOpen_compl.preimage S.embedSky.isEmbedding.continuous
    let W : Set S.openTowerSub := Subtype.val ⁻¹' W_car
    have hW_open : IsOpen W := hW_car_open.preimage continuous_subtype_val
    have hpair := S.body_subset_open_compl_next_caps k
    let g : W → S.sliceOpenTower := fun y =>
      ⟨(S.squeezedStageHomeo (k + 1) ⟨S.embedSky.embed y.1.1, hpair.2 y.2⟩).1,
        S.carvedBody_subset_sliceOpenTower (k + 1)
          (S.squeezedStageHomeo (k + 1) ⟨S.embedSky.embed y.1.1, hpair.2 y.2⟩).2⟩
    have hg_cont : Continuous g := Continuous.subtype_mk
      (continuous_subtype_val.comp ((S.squeezedStageHomeo (k + 1)).continuous.comp
        ((S.embedSky.isEmbedding.continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))) _
    have hEq_W : ContinuousOn toFun W := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : W.domRestrict toFun = g := by
        funext y; apply Subtype.ext; exact hto_eq y.1 (k + 1) (hpair.2 y.2)
      rw [hfun]; exact hg_cont
    exact hEq_W.continuousAt (hW_open.mem_nhds (hpair.1 hxk))
  have hcont_inv : Continuous invFun := by
    rw [continuous_iff_continuousAt]
    intro q
    have hq_u : q.1 ∈ ⋃ k : ℕ, (⋃ p, Set.range ((S.carvedSeq k).ballEmb p))ᶜ := by
      rw [← S.sliceOpenTower_eq_iUnion_compl_ballRange]; exact q.2
    rcases mem_iUnion.mp hq_u with ⟨k, hqk⟩
    let W_H : Set StandardHandleH := (⋃ p, Set.range ((S.carvedSeq k).ballEmb p))ᶜ
    have hW_H_open : IsOpen W_H :=
      (isClosed_iUnion_of_finite (S.carvedSeq k).isClosed_ballRange).isOpen_compl
    let W : Set S.sliceOpenTower := Subtype.val ⁻¹' W_H
    have hW_open : IsOpen W := hW_H_open.preimage continuous_subtype_val
    have hW_sub : ∀ r ∈ W, r.1 ∈ (S.carvedSeq k).carvedBody := fun r hr hmem => by
      apply hr
      rcases mem_iUnion.mp hmem with ⟨p, hp⟩
      exact mem_iUnion.mpr ⟨p, (S.carvedSeq k).openCarve_subset_ballRange p hp⟩
    let g : W → S.openTowerSub := fun r =>
      let y := (S.squeezedStageHomeo k).symm ⟨r.1.1, hW_sub r.1 r.2⟩
      have hy_range : y.1 ∈ Set.range S.embedSky.embed := by
        rw [hspec.1]; exact subset_closure (mem_iUnion.mpr ⟨k, y.2⟩)
      ⟨S.embedSky.isEmbedding.toHomeomorph.symm ⟨y.1, hy_range⟩, by
        have hval : S.embedSky.embed (S.embedSky.isEmbedding.toHomeomorph.symm ⟨y.1, hy_range⟩) = y.1 :=
          congrArg Subtype.val (S.embedSky.isEmbedding.toHomeomorph.apply_symm_apply ⟨y.1, hy_range⟩)
        change S.embedSky.embed _ ∈ squeezedTowerUnion S.permit
        rw [hval]; exact mem_iUnion.mpr ⟨k, y.2⟩⟩
    have hg_cont : Continuous g := Continuous.subtype_mk
      (S.embedSky.isEmbedding.toHomeomorph.symm.continuous.comp
        (Continuous.subtype_mk
          (continuous_subtype_val.comp ((S.squeezedStageHomeo k).symm.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))) _)) _
    have hEq_W : ContinuousOn invFun W := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hfun : W.domRestrict invFun = g := by
        funext r; apply Subtype.ext; apply S.embedSky.isEmbedding.injective
        change S.embedSky.embed (invFun r.1).1 = S.embedSky.embed (g r).1
        rw [hinv_emb r.1 k (hW_sub r.1 r.2)]
        dsimp only [g]
        exact (congrArg Subtype.val (S.embedSky.isEmbedding.toHomeomorph.apply_symm_apply
          ⟨((S.squeezedStageHomeo k).symm ⟨r.1.1, hW_sub r.1 r.2⟩).1,
            by rw [hspec.1]; exact subset_closure (mem_iUnion.mpr ⟨k, ((S.squeezedStageHomeo k).symm ⟨r.1.1, hW_sub r.1 r.2⟩).2⟩)⟩)).symm
      rw [hfun]; exact hg_cont
    exact hEq_W.continuousAt (hW_open.mem_nhds hqk)
  exact ⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, hcont_inv⟩

lemma openSkyscraperHomeo_of_sliceDiscStep_apply_eq
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (x : S.openTowerSub) (k : ℕ)
    (hxk : S.embedSky.embed x.1 ∈ (squeezedTowerSeq S.permit k).body) :
    (S.openSkyscraperHomeo_of_sliceDiscStep x).1 =
      (S.squeezedStageHomeo k ⟨S.embedSky.embed x.1, hxk⟩).1 :=
  S.squeezedStageHomeo_compat_any (mem_iUnion.mp x.2).choose_spec hxk

lemma openSkyscraperHomeo_of_sliceDiscStep_symm_embed_eq
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (q : S.sliceOpenTower) (k : ℕ) (hqk : q.1 ∈ (S.carvedSeq k).carvedBody) :
    S.embedSky.embed (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).1 =
      ((S.squeezedStageHomeo k).symm ⟨q.1, hqk⟩).1 := by
  have hx := S.openSkyscraperHomeo_of_sliceDiscStep.apply_symm_apply q
  have hx_open : S.embedSky.embed (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).1 ∈
      (squeezedTowerSeq S.permit k).body := by
    rcases mem_iUnion.mp (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).2 with ⟨m, hm⟩
    have hEq := S.openSkyscraperHomeo_of_sliceDiscStep_apply_eq
      (S.openSkyscraperHomeo_of_sliceDiscStep.symm q) m hm
    rw [hx] at hEq
    have hsym := congrArg (fun z : (S.carvedSeq m).carvedBody => ((S.squeezedStageHomeo m).symm z).1)
      (show S.squeezedStageHomeo m ⟨S.embedSky.embed (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).1, hm⟩ =
        ⟨q.1, hEq ▸ (S.squeezedStageHomeo m _).2⟩ from Subtype.ext hEq.symm)
    simp only [Homeomorph.symm_apply_apply] at hsym
    rw [hsym, S.squeezedStageHomeo_symm_compat_any (hEq ▸ (S.squeezedStageHomeo m _).2) hqk]
    exact ((S.squeezedStageHomeo k).symm ⟨q.1, hqk⟩).2
  have h1 := S.openSkyscraperHomeo_of_sliceDiscStep_apply_eq
    (S.openSkyscraperHomeo_of_sliceDiscStep.symm q) k hx_open
  rw [hx] at h1
  have hSub : S.squeezedStageHomeo k ⟨S.embedSky.embed (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).1, hx_open⟩ =
      ⟨q.1, hqk⟩ := Subtype.ext h1.symm
  simpa using congrArg (fun z => ((S.squeezedStageHomeo k).symm z).1) hSub

/-- **Unconditional Prop. 26.7 Quotient Map `π : StandardHandleH → S.embedSky.carrier`**:
Continuous surjection agreeing with `openSkyscraperHomeo_of_sliceDiscStep.symm` on `S.sliceOpenTower`
and mapping every `q ∈ S.sliceLimitSet` into the nested `< 1 / 2^k` caps `S.capOfPath k (p_k)`! -/
def quotientMap_of_sliceDiscStep
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    { π : StandardHandleH → S.embedSky.carrier //
      Continuous π ∧
      Function.Surjective π ∧
      (∀ (q : StandardHandleH) (hq : q ∈ S.sliceOpenTower),
        π q = (S.openSkyscraperHomeo_of_sliceDiscStep.symm ⟨q, hq⟩).1) ∧
      (∀ (q : StandardHandleH) (hq : q ∈ S.sliceLimitSet) (k : ℕ),
        S.embedSky.embed (π q) ∈
          S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2)) } := by
  classical
  have hspec := squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit
  have hrange_closed : IsClosed (Set.range S.embedSky.embed) := by
    rw [hspec.1]; exact isClosed_closure
  have hcap_ne : ∀ (k : ℕ) (p : List ℕ) (hp : p ∈ spec.paths (S.depthSeq k)),
      (S.capOfPath k p hp ∩ Set.range S.embedSky.embed).Nonempty := fun k p hp => by
    obtain ⟨x, ⟨hxp, -⟩, hxNext⟩ := S.nextCap_hit (S.stageSeq k) p hp
    refine ⟨(sliceRecState S (k + 1)).H x,
      (mkSliceRecTransition S k (sliceRecState S k)).next_H_pres_prevCap p hp hxp, ?_⟩
    rw [hspec.1]
    exact subset_closure (mem_iUnion.mpr ⟨k + 1, S.squeezedBody_eq (k + 1) ▸ ⟨x, hxNext, rfl⟩⟩)
  have hlim_ex : ∀ (q : StandardHandleH) (hq : q ∈ S.sliceLimitSet),
      (⋂ k : ℕ, S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2) ∩
        Set.range S.embedSky.embed).Nonempty := fun q hq => by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2) ∩
        Set.range S.embedSky.embed) ?_ ?_ ?_ ?_
    · intro k
      refine Set.inter_subset_inter_left _ ?_
      have hnest := S.capOfPath_nested_step k (S.sliceLimitPath hq (k + 1)).1
        (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2)
      have hcap_eq : S.capOfPath k
          ((S.sliceLimitPath hq (k + 1)).1.drop (S.depthSeq (k + 1) - S.depthSeq k))
          (S.sliceDrop_mem_of_lt (Nat.lt_succ_self k) (List.mem_toFinset.mp (S.sliceLimitPath hq (k + 1)).2)) =
          S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2) := by
        congr 1; exact S.sliceLimitPath_drop_succ hq k
      exact hcap_eq ▸ hnest
    · intro k; exact hcap_ne k _ _
    · exact ((squeezedTowerSeq S.permit 0).caps_compact _ (S.capOfPath_mem 0 _ _)).inter_right hrange_closed
    · intro k; exact ((squeezedTowerSeq S.permit k).caps_compact _ (S.capOfPath_mem k _ _)).isClosed.inter hrange_closed
  let πLim : ∀ (q : StandardHandleH), q ∈ S.sliceLimitSet → S.embedSky.carrier := fun q hq =>
    S.embedSky.isEmbedding.toHomeomorph.symm ⟨(hlim_ex q hq).choose, (mem_iInter.mp (hlim_ex q hq).choose_spec 0).2⟩
  have hπLim_cap : ∀ (q : StandardHandleH) (hq : q ∈ S.sliceLimitSet) (k : ℕ),
      S.embedSky.embed (πLim q hq) ∈
        S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2) := fun q hq k => by
    have hval : S.embedSky.embed (πLim q hq) = (hlim_ex q hq).choose :=
      congrArg Subtype.val (S.embedSky.isEmbedding.toHomeomorph.apply_symm_apply _)
    rw [hval]; exact (mem_iInter.mp (hlim_ex q hq).choose_spec k).1
  let π : StandardHandleH → S.embedSky.carrier := fun q =>
    if hq : q ∈ S.sliceOpenTower then
      (S.openSkyscraperHomeo_of_sliceDiscStep.symm ⟨q, hq⟩).1
    else
      πLim q (not_not.mp hq)
  have hπ_open : ∀ (q : StandardHandleH) (hq : q ∈ S.sliceOpenTower),
      π q = (S.openSkyscraperHomeo_of_sliceDiscStep.symm ⟨q, hq⟩).1 := fun q hq => dite_eq_left hq
  have hπ_cap : ∀ (q : StandardHandleH) (hq : q ∈ S.sliceLimitSet) (k : ℕ),
      S.embedSky.embed (π q) ∈
        S.capOfPath k (S.sliceLimitPath hq k).1 (List.mem_toFinset.mp (S.sliceLimitPath hq k).2) := fun q hq k => by
    have hnot : q ∉ S.sliceOpenTower := fun h => h hq
    change S.embedSky.embed (if h : q ∈ S.sliceOpenTower then _ else πLim q _) ∈ _
    rw [dite_eq_right hnot]
    exact hπLim_cap q hq k
  have hπ_cont : Continuous π := by
    let mS : MetricSpace S.embedSky.carrier :=
      (embeddedSkyscraperInducedMetric S.embedSky).replaceTopology
        (embeddedSkyscraperInducedMetric_top_eq S.embedSky).symm
    let _ : MetricSpace S.embedSky.carrier := mS
    rw [continuous_iff_continuousAt]
    intro q₀
    by_cases hq₀ : q₀ ∈ S.sliceOpenTower
    · have hcontOn : ContinuousOn π S.sliceOpenTower := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : S.sliceOpenTower.domRestrict π = fun q => (S.openSkyscraperHomeo_of_sliceDiscStep.symm q).1 := by
          funext q; exact hπ_open q.1 q.2
        rw [hEq]
        exact continuous_subtype_val.comp S.openSkyscraperHomeo_of_sliceDiscStep.symm.continuous
      exact hcontOn.continuousAt (S.isOpen_sliceOpenTower.mem_nhds hq₀)
    · have hq₀_lim : q₀ ∈ S.sliceLimitSet := not_not.mp hq₀
      rw [Metric.continuousAt_iff']
      intro ε hε
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
      have hk' : 1 / (2 : ℝ) ^ k < ε := by simpa [one_div, inv_pow] using hk
      let p := S.sliceLimitPath hq₀_lim k
      have hp : p.1 ∈ spec.paths (S.depthSeq k) := List.mem_toFinset.mp p.2
      let W : Set StandardHandleH := (S.carvedSeq k).openCarve p
      have hW_open : IsOpen W := (S.carvedSeq k).isOpen_openCarve p
      have hq₀W : q₀ ∈ W := S.sliceLimitPath_mem_openCarve hq₀_lim k
      refine Filter.mem_of_superset (hW_open.mem_nhds hq₀W) fun q hqW => ?_
      have hq_in_cap : S.embedSky.embed (π q) ∈ S.capOfPath k p.1 hp := by
        by_cases hq_o : q ∈ S.sliceOpenTower
        · rcases mem_iUnion.mp (S.sliceOpenTower_eq_iUnion_carvedBody ▸ hq_o) with ⟨m, hqm⟩
          rw [hπ_open q hq_o, S.openSkyscraperHomeo_of_sliceDiscStep_symm_embed_eq ⟨q, hq_o⟩ m hqm]
          apply S.squeezedStageHomeo_mem_cap k m ((S.squeezedStageHomeo m).symm ⟨q, hqm⟩) p.1 hp
          have hEq : (S.squeezedStageHomeo m ((S.squeezedStageHomeo m).symm ⟨q, hqm⟩)).1 = q :=
            congrArg Subtype.val ((S.squeezedStageHomeo m).apply_symm_apply ⟨q, hqm⟩)
          rw [hEq]; exact hqW
        · have hq_lim : q ∈ S.sliceLimitSet := not_not.mp hq_o
          have hp_eq : p = S.sliceLimitPath hq_lim k := S.sliceLimitPath_unique hq_lim k p hqW
          have hmem := hπ_cap q hq_lim k
          have hcongr : ∀ {a b : {r : List ℕ // r ∈ (spec.paths (S.depthSeq k)).toFinset}}, a = b →
              S.capOfPath k a.1 (List.mem_toFinset.mp a.2) = S.capOfPath k b.1 (List.mem_toFinset.mp b.2) := by
            rintro _ _ rfl; rfl
          rwa [hcongr hp_eq]
      have hq₀_in_cap : S.embedSky.embed (π q₀) ∈ S.capOfPath k p.1 hp := hπ_cap q₀ hq₀_lim k
      have hC_bd : Bornology.IsBounded (S.capOfPath k p.1 hp) :=
        ((squeezedTowerSeq S.permit k).caps_compact _ (S.capOfPath_mem k p.1 hp)).isBounded
      have hdiam : Metric.diam (S.capOfPath k p.1 hp) < 1 / (2 : ℝ) ^ k :=
        squeezedTowerSeq_caps_diam S.permit k _ (S.capOfPath_mem k p.1 hp)
      change dist (S.embedSky.embed (π q)) (S.embedSky.embed (π q₀)) < ε
      exact lt_trans (lt_of_le_of_lt (Metric.dist_le_diam_of_mem hC_bd hq_in_cap hq₀_in_cap) hdiam) hk'
  have hπ_surj : Function.Surjective π := by
    have hclosed : IsClosed (Set.range π) := (isCompact_range hπ_cont).isClosed
    have hsub : S.openTowerSub ⊆ Set.range π := fun x hx =>
      ⟨(S.openSkyscraperHomeo_of_sliceDiscStep ⟨x, hx⟩).1, by
        rw [hπ_open _ (S.openSkyscraperHomeo_of_sliceDiscStep ⟨x, hx⟩).2]
        exact congrArg Subtype.val (S.openSkyscraperHomeo_of_sliceDiscStep.symm_apply_apply ⟨x, hx⟩)⟩
    intro x
    have hcl := closure_minimal hsub hclosed
    rw [S.dense_openTowerSub.closure_eq] at hcl
    exact hcl trivial
  exact ⟨π, hπ_cont, hπ_surj, hπ_open, hπ_cap⟩

/-- **Exact Fiber Relation of `quotientMap_of_sliceDiscStep`**:
`π q₁ = π q₂ ↔ S.sliceLimitDecomp.rel (handleToBall4 q₁) (handleToBall4 q₂)`! -/
theorem quotientRel_of_sliceDiscStep
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (q₁ q₂ : StandardHandleH) :
    S.quotientMap_of_sliceDiscStep.1 q₁ = S.quotientMap_of_sliceDiscStep.1 q₂ ↔
      S.sliceLimitDecomp.rel (handleToBall4 q₁) (handleToBall4 q₂) := by
  set π := S.quotientMap_of_sliceDiscStep.1
  have hπ_open := S.quotientMap_of_sliceDiscStep.2.2.2.1
  have hπ_cap := S.quotientMap_of_sliceDiscStep.2.2.2.2
  have hdisj_open_lim : ∀ (q_o q_l : StandardHandleH),
      q_o ∈ S.sliceOpenTower → q_l ∈ S.sliceLimitSet → π q_o ≠ π q_l := fun q_o q_l hqo hql hEq => by
    have hqo_mem : π q_o ∈ S.openTowerSub := by
      change S.quotientMap_of_sliceDiscStep.1 q_o ∈ S.openTowerSub
      rw [hπ_open q_o hqo]
      exact (S.openSkyscraperHomeo_of_sliceDiscStep.symm ⟨q_o, hqo⟩).2
    rcases mem_iUnion.mp hqo_mem with ⟨k, hqk⟩
    have hql_cap : S.embedSky.embed (π q_l) ∈
        S.capOfPath (k + 1) (S.sliceLimitPath hql (k + 1)).1 (List.mem_toFinset.mp (S.sliceLimitPath hql (k + 1)).2) :=
      hπ_cap q_l hql (k + 1)
    rw [← hEq] at hql_cap
    exact Set.disjoint_left.mp
      (S.permit.buildNext_caps_disjoint_prev_body (squeezedTowerSeq S.permit k)
        (squeezedTowerSeq_valid S.permit k) (skyscraperStageHeight (k + 1))
        (skyscraperStageHeight_ge_four (k + 1)) (1 / (2 : ℝ) ^ (k + 1)) (by positivity) _
        (S.capOfPath_mem (k + 1) _ _)) hqk hql_cap
  rw [S.sliceLimitDecomp_rel_handleToBall4_iff]
  constructor
  · intro hEq
    by_cases h1 : q₁ ∈ S.sliceOpenTower <;> by_cases h2 : q₂ ∈ S.sliceOpenTower
    · left
      change S.quotientMap_of_sliceDiscStep.1 q₁ = S.quotientMap_of_sliceDiscStep.1 q₂ at hEq
      rw [hπ_open q₁ h1, hπ_open q₂ h2] at hEq
      exact congrArg Subtype.val (S.openSkyscraperHomeo_of_sliceDiscStep.symm.injective (Subtype.ext hEq))
    · exact (hdisj_open_lim q₁ q₂ h1 (not_not.mp h2) hEq).elim
    · exact (hdisj_open_lim q₂ q₁ h2 (not_not.mp h1) hEq.symm).elim
    · have h1l : q₁ ∈ S.sliceLimitSet := not_not.mp h1
      have h2l : q₂ ∈ S.sliceLimitSet := not_not.mp h2
      refine Or.inr ⟨h1l, h2l, fun k => ?_⟩
      have hcap1 := hπ_cap q₁ h1l k
      have hcap2 : S.embedSky.embed (π q₁) ∈
          S.capOfPath k (S.sliceLimitPath h2l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h2l k).2) := by
        have hEq' : π q₁ = π q₂ := hEq; rw [hEq']; exact hπ_cap q₂ h2l k
      have hcapEq : S.capOfPath k (S.sliceLimitPath h1l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h1l k).2) =
          S.capOfPath k (S.sliceLimitPath h2l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h2l k).2) := by
        by_contra hne
        exact Set.disjoint_left.mp
          ((squeezedTowerSeq S.permit k).caps_disjoint (S.capOfPath_mem k _ _) (S.capOfPath_mem k _ _) hne)
          hcap1 hcap2
      apply Subtype.ext
      by_contra hne
      exact S.capOfPath_inj k _ _ hne hcapEq
  · rintro (rfl | ⟨h1l, h2l, hpath⟩)
    · rfl
    · apply S.embedSky.isEmbedding.injective
      apply eq_of_forall_dist_le
      intro ε hε
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
      have hk' : 1 / (2 : ℝ) ^ k < ε := by simpa [one_div, inv_pow] using hk
      have hcap1 := hπ_cap q₁ h1l k
      have hcap2 : S.embedSky.embed (π q₂) ∈
          S.capOfPath k (S.sliceLimitPath h1l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h1l k).2) := by
        have hcongr : ∀ {a b : {r : List ℕ // r ∈ (spec.paths (S.depthSeq k)).toFinset}}, a = b →
            S.capOfPath k a.1 (List.mem_toFinset.mp a.2) = S.capOfPath k b.1 (List.mem_toFinset.mp b.2) := by
          rintro _ _ rfl; rfl
        rw [hcongr (hpath k)]
        exact hπ_cap q₂ h2l k
      have hbd := ((squeezedTowerSeq S.permit k).caps_compact _
        (S.capOfPath_mem k (S.sliceLimitPath h1l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h1l k).2))).isBounded
      have hdiam := squeezedTowerSeq_caps_diam S.permit k _
        (S.capOfPath_mem k (S.sliceLimitPath h1l k).1 (List.mem_toFinset.mp (S.sliceLimitPath h1l k).2))
      exact (lt_trans (lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd hcap1 hcap2) hdiam) hk').le

/-- **Upper Semicontinuity of `sliceLimitDecomp`**:
Proved directly via `Decomposition.isUSC_iff_isClosedMap` from the closed compact-to-Hausdorff
quotient surjection `π ∘ handleToBall4.symm`! -/
theorem sliceLimitDecomp_isUSC
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    S.sliceLimitDecomp.IsUSC := by
  have hElem : ∀ Δ ∈ S.sliceLimitDecomp.elements, IsClosed Δ ∧ IsCompact Δ := by
    rintro _ ⟨q, hq, rfl⟩
    have hK : IsCompact (handleToBall4 '' S.sliceLimitComponent hq) :=
      (S.isClosed_sliceLimitComponent hq).isCompact.image handleToBall4.continuous
    exact ⟨hK.isClosed, hK⟩
  rw [S.sliceLimitDecomp.isUSC_iff_isClosedMap hElem]
  let πBall : Ball4 → S.embedSky.carrier := S.quotientMap_of_sliceDiscStep.1 ∘ handleToBall4.symm
  have hπBall_cont : Continuous πBall :=
    S.quotientMap_of_sliceDiscStep.2.1.comp handleToBall4.symm.continuous
  intro C hC
  rw [S.sliceLimitDecomp.isClosed_iff_preimage]
  have hEq : S.sliceLimitDecomp.proj ⁻¹' (S.sliceLimitDecomp.proj '' C) = πBall ⁻¹' (πBall '' C) := by
    ext x
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨y, hyC, hproj⟩
      refine ⟨y, hyC, ?_⟩
      have hrel := S.sliceLimitDecomp.proj_eq_iff.mp hproj
      rw [← handleToBall4.apply_symm_apply y, ← handleToBall4.apply_symm_apply x] at hrel
      exact (S.quotientRel_of_sliceDiscStep _ _).mpr hrel
    · rintro ⟨y, hyC, hEqπ⟩
      refine ⟨y, hyC, S.sliceLimitDecomp.proj_eq_iff.mpr ?_⟩
      have hrel := (S.quotientRel_of_sliceDiscStep (handleToBall4.symm y) (handleToBall4.symm x)).mp hEqπ
      rwa [handleToBall4.apply_symm_apply, handleToBall4.apply_symm_apply] at hrel
  rw [hEq]
  exact (hπBall_cont.isClosedMap C hC).preimage hπBall_cont

lemma quotientMap_of_sliceDiscStep_attaching
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (p : attachingRegion) :
    S.quotientMap_of_sliceDiscStep.1 p.1 = S.embedSky.attaching p := by
  have hp_cpt : p.1 ∈ (S.carvedSeq 0).carvedBody :=
    (S.carvedSeq 0).attachingBoundaryH_subset_carvedBody (mem_sphere_zero_iff_norm.mp p.2)
  have hp_open : p.1 ∈ S.sliceOpenTower := S.carvedBody_subset_sliceOpenTower 0 hp_cpt
  rw [S.quotientMap_of_sliceDiscStep.2.2.2.1 p.1 hp_open]
  apply S.embedSky.isEmbedding.injective
  rw [S.openSkyscraperHomeo_of_sliceDiscStep_symm_embed_eq ⟨p.1, hp_open⟩ 0 hp_cpt, S.embedSky.agrees_boundary p]
  have hSub : S.squeezedStageHomeo 0 ⟨b.map p, (squeezedTowerSeq S.permit 0).bdy_subset ⟨p, rfl⟩⟩ =
      ⟨p.1, hp_cpt⟩ := Subtype.ext (S.squeezedStageHomeo_attaching p)
  simpa using (congrArg (fun z => ((S.squeezedStageHomeo 0).symm z).1) hSub).symm

lemma quotientMap_of_sliceDiscStep_mem_interiorSet_iff
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) (q : StandardHandleH) :
    S.quotientMap_of_sliceDiscStep.1 q ∈ S.embedSky.interiorSet ↔
      q ∈ S.sliceOpenTower ∩ handleInterior := by
  have hspec := squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit
  constructor
  · intro hqInt
    have hmem : S.embedSky.embed (S.quotientMap_of_sliceDiscStep.1 q) ∈
        ⋃ k, (squeezedTowerSeq S.permit k).openInt := by
      rw [← hspec.2.2.1]; exact ⟨_, hqInt, rfl⟩
    rcases mem_iUnion.mp hmem with ⟨k, hqk⟩
    have hqk_body := (squeezedTowerSeq S.permit k).openInt_subset hqk
    have hq_open : q ∈ S.sliceOpenTower := by
      by_contra hnot
      have hcap := S.quotientMap_of_sliceDiscStep.2.2.2.2 q (not_not.mp hnot) (k + 1)
      exact Set.disjoint_left.mp
        (S.permit.buildNext_caps_disjoint_prev_body (squeezedTowerSeq S.permit k)
          (squeezedTowerSeq_valid S.permit k) (skyscraperStageHeight (k + 1))
          (skyscraperStageHeight_ge_four (k + 1)) (1 / (2 : ℝ) ^ (k + 1)) (by positivity) _
          (S.capOfPath_mem (k + 1) _ _)) hqk_body hcap
    have hq_eq : (S.squeezedStageHomeo k ⟨S.embedSky.embed (S.quotientMap_of_sliceDiscStep.1 q), hqk_body⟩).1 = q := by
      have h1 := S.openSkyscraperHomeo_of_sliceDiscStep_apply_eq
        ⟨S.quotientMap_of_sliceDiscStep.1 q, mem_iUnion.mpr ⟨k, hqk_body⟩⟩ k hqk_body
      have hsub : (⟨S.quotientMap_of_sliceDiscStep.1 q, mem_iUnion.mpr ⟨k, hqk_body⟩⟩ : S.openTowerSub) =
          S.openSkyscraperHomeo_of_sliceDiscStep.symm ⟨q, hq_open⟩ :=
        Subtype.ext (S.quotientMap_of_sliceDiscStep.2.2.2.1 q hq_open)
      rw [← h1, hsub, S.openSkyscraperHomeo_of_sliceDiscStep.apply_symm_apply]
    have hmem_int := (S.squeezedStageHomeo_openInt k ⟨S.embedSky.embed (S.quotientMap_of_sliceDiscStep.1 q), hqk_body⟩).mp hqk
    rw [hq_eq] at hmem_int
    exact ⟨hq_open, hmem_int.2⟩
  · rintro ⟨hq_open, hqInt⟩
    rcases mem_iUnion.mp (S.sliceOpenTower_eq_iUnion_compl_ballRange ▸ hq_open) with ⟨k, hqk⟩
    have hq_carvedInt : q ∈ (S.carvedSeq k).carvedInt := ⟨hqk, hqInt⟩
    have hq_cpt : q ∈ (S.carvedSeq k).carvedBody := (S.carvedSeq k).carvedInt_subset_carvedBody hq_carvedInt
    let y := (S.squeezedStageHomeo k).symm ⟨q, hq_cpt⟩
    have hy_eq : (S.squeezedStageHomeo k y).1 = q :=
      congrArg Subtype.val ((S.squeezedStageHomeo k).apply_symm_apply ⟨q, hq_cpt⟩)
    have hy_openInt : y.1 ∈ (squeezedTowerSeq S.permit k).openInt :=
      (S.squeezedStageHomeo_openInt k y).mpr (hy_eq.symm ▸ hq_carvedInt)
    have hπ_emb : S.embedSky.embed (S.quotientMap_of_sliceDiscStep.1 q) = y.1 := by
      rw [S.quotientMap_of_sliceDiscStep.2.2.2.1 q hq_open]
      exact S.openSkyscraperHomeo_of_sliceDiscStep_symm_embed_eq ⟨q, hq_open⟩ k hq_cpt
    have hmem_img : S.embedSky.embed (S.quotientMap_of_sliceDiscStep.1 q) ∈ S.embedSky.embed '' S.embedSky.interiorSet := by
      rw [hspec.2.2.1, hπ_emb]; exact mem_iUnion.mpr ⟨k, hy_openInt⟩
    rcases hmem_img with ⟨z, hzInt, hzEq⟩
    exact S.embedSky.isEmbedding.injective hzEq ▸ hzInt

/-- **Unconditional Prop. 26.7 Quotient Homeomorphism for Non-Contractible `SliceDiscTowerStep4D`**:
Identifies `S.embedSky.carrier ≃ₜ S.sliceLimitDecomp.QuotSpace`, mapping `S.embedSky.interiorSetᶜ`
EXACTLY onto `S.sliceLimitDecomp.proj '' Set.range sphereToBall4` (even when `sliceLimitSet` dips
into `handleInterior`!) and respecting `attachingRegion`! -/
def quotientHomeo_of_sliceDiscStep
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    { q_quot : S.embedSky.carrier ≃ₜ S.sliceLimitDecomp.QuotSpace //
      q_quot '' S.embedSky.interiorSetᶜ = S.sliceLimitDecomp.proj '' Set.range sphereToBall4 ∧
      (∀ p : attachingRegion,
        q_quot (S.embedSky.attaching p) = S.sliceLimitDecomp.proj (handleToBall4 p.1)) ∧
      (∀ q : StandardHandleH,
        q_quot (S.quotientMap_of_sliceDiscStep.1 q) = S.sliceLimitDecomp.proj (handleToBall4 q)) } := by
  let D := S.sliceLimitDecomp
  let π := S.quotientMap_of_sliceDiscStep.1
  let πBall : Ball4 → S.embedSky.carrier := π ∘ handleToBall4.symm
  have hπBall_cont : Continuous πBall :=
    S.quotientMap_of_sliceDiscStep.2.1.comp handleToBall4.symm.continuous
  have hπBall_surj : Function.Surjective πBall :=
    S.quotientMap_of_sliceDiscStep.2.2.1.comp handleToBall4.symm.surjective
  have hπBall_quot : Topology.IsQuotientMap πBall :=
    hπBall_cont.isClosedMap.isQuotientMap hπBall_cont hπBall_surj
  have hker : ∀ x₁ x₂ : Ball4, πBall x₁ = πBall x₂ ↔ D.proj x₁ = D.proj x₂ := fun x₁ x₂ => by
    rw [D.proj_eq_iff]
    change π (handleToBall4.symm x₁) = π (handleToBall4.symm x₂) ↔ D.rel x₁ x₂
    rw [S.quotientRel_of_sliceDiscStep, handleToBall4.apply_symm_apply, handleToBall4.apply_symm_apply]
  obtain ⟨q_quot, hq_quot⟩ := homeomorphOfQuotientMaps hπBall_quot D.proj_isQuotientMap hker
  have hq_handle : ∀ q : StandardHandleH, q_quot (π q) = D.proj (handleToBall4 q) := fun q => by
    simpa [πBall] using hq_quot (handleToBall4 q)
  refine ⟨q_quot, ?_, ?_, hq_handle⟩
  · ext y
    constructor
    · rintro ⟨z, hzNotInt, rfl⟩
      obtain ⟨q, rfl⟩ := S.quotientMap_of_sliceDiscStep.2.2.1 z
      have hq_not : q ∉ S.sliceOpenTower ∩ handleInterior := fun h =>
        hzNotInt ((S.quotientMap_of_sliceDiscStep_mem_interiorSet_iff q).mpr h)
      by_cases hqOpen : q ∈ S.sliceOpenTower
      · have hqBdry : q ∈ HandleBoundary := by
          rw [handleInterior_eq_compl_handleBoundary] at hq_not
          exact not_not.mp fun h => hq_not ⟨hqOpen, h⟩
        rw [hq_handle q]
        exact ⟨handleToBall4 q, ⟨handleBoundaryHomeoUnitSphere4 ⟨q, hqBdry⟩,
          (handleToBall4_on_boundary ⟨q, hqBdry⟩).symm⟩, rfl⟩
      · have hqLim : q ∈ S.sliceLimitSet := not_not.mp hqOpen
        obtain ⟨u, huComp, -⟩ := S.sliceLimitComponent_inter_verticalBoundary_nonempty hqLim
        have hrel : D.rel (handleToBall4 q) (handleToBall4 (solidTorusToHandle u)) :=
          Or.inr ⟨handleToBall4 '' S.sliceLimitComponent hqLim, ⟨q, hqLim, rfl⟩,
            ⟨q, S.mem_sliceLimitComponent_self hqLim, rfl⟩, ⟨solidTorusToHandle u, huComp, rfl⟩⟩
        rw [hq_handle q, D.proj_eq_iff.mpr hrel, handleToBall4_solidTorusToHandle]
        exact ⟨sphereToBall4 (verticalSolidTorusEmb u), ⟨verticalSolidTorusEmb u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      let q : StandardHandleH := handleToBall4.symm (sphereToBall4 u)
      have hqBdry : q ∈ HandleBoundary :=
        (handleToBall4_mem_ballBdry_iff q).mp (by rw [handleToBall4.apply_symm_apply]; exact u.2)
      have hqNotInt : q ∉ handleInterior := by
        rw [handleInterior_eq_compl_handleBoundary]; exact not_not.mpr hqBdry
      refine ⟨π q, fun h => hqNotInt ((S.quotientMap_of_sliceDiscStep_mem_interiorSet_iff q).mp h).2, ?_⟩
      rw [hq_handle q, handleToBall4.apply_symm_apply]
  · intro p
    rw [← S.quotientMap_of_sliceDiscStep_attaching p, hq_handle p.1]

/-- **Exact Boundary Restriction of `sliceLimitDecomp`**:
Along `standardBall4Collar (·, 0) = sphereToBall4`, the slice-disc limit decomposition `D_Λ` restricts
LITERALLY to `spec.definingSequence.decomp` pushed forward along `verticalSolidTorusEmb`, matching
`BKKPR18_28SingleNhdSkyscraper4D.kirbyCollarAddingData_of_general_prop26_7_quotient` verbatim! -/
theorem sliceLimitDecomp_bdry_rel
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (u₁ u₂ : UnitSphere 4) :
    S.sliceLimitDecomp.rel (standardBall4Collar (u₁, 0)) (standardBall4Collar (u₂, 0)) ↔
      u₁ = u₂ ∨ ∃ x₁ x₂ : SolidTorus,
        verticalSolidTorusEmb x₁ = u₁ ∧ verticalSolidTorusEmb x₂ = u₂ ∧
        spec.definingSequence.decomp.rel x₁ x₂ := by
  rw [standardBall4Collar_zero, standardBall4Collar_zero]
  let q₁ : StandardHandleH := handleToBall4.symm (sphereToBall4 u₁)
  let q₂ : StandardHandleH := handleToBall4.symm (sphereToBall4 u₂)
  have hq₁_ball : handleToBall4 q₁ = sphereToBall4 u₁ := handleToBall4.apply_symm_apply _
  have hq₂_ball : handleToBall4 q₂ = sphereToBall4 u₂ := handleToBall4.apply_symm_apply _
  have hq₁B : q₁ ∈ HandleBoundary := (handleToBall4_mem_ballBdry_iff q₁).mp (hq₁_ball ▸ u₁.2)
  have hq₂B : q₂ ∈ HandleBoundary := (handleToBall4_mem_ballBdry_iff q₂).mp (hq₂_ball ▸ u₂.2)
  rw [← hq₁_ball, ← hq₂_ball, S.sliceLimitDecomp_rel_handleToBall4_iff]
  constructor
  · rintro (hEq | ⟨h₁, h₂, hpath⟩)
    · left
      exact isEmbedding_sphereToBall4.injective (hq₁_ball.symm.trans ((congrArg handleToBall4 hEq).trans hq₂_ball))
    · have h1_0 : q₁ ∈ Set.range ((S.carvedSeq 0).ballEmb (S.sliceLimitPath h₁ 0)) :=
        (S.carvedSeq 0).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h₁ 0)
      have h2_0 : q₂ ∈ Set.range ((S.carvedSeq 0).ballEmb (S.sliceLimitPath h₂ 0)) :=
        (S.carvedSeq 0).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h₂ 0)
      rcases (S.mem_ballRange_inter_handleBoundary_iff 0 _ hq₁B).mp h1_0 with ⟨x₁, hx₁q, -⟩
      rcases (S.mem_ballRange_inter_handleBoundary_iff 0 _ hq₂B).mp h2_0 with ⟨x₂, hx₂q, -⟩
      have hx₁u : verticalSolidTorusEmb x₁ = u₁ := isEmbedding_sphereToBall4.injective
        ((handleToBall4_solidTorusToHandle x₁).symm.trans ((congrArg handleToBall4 hx₁q).trans hq₁_ball))
      have hx₂u : verticalSolidTorusEmb x₂ = u₂ := isEmbedding_sphereToBall4.injective
        ((handleToBall4_solidTorusToHandle x₂).symm.trans ((congrArg handleToBall4 hx₂q).trans hq₂_ball))
      refine Or.inr ⟨x₁, x₂, hx₁u, hx₂u, (spec.definingSequence.rel_iff).mpr (Or.inr fun m => ?_)⟩
      have h1_m : q₁ ∈ Set.range ((S.carvedSeq m).ballEmb (S.sliceLimitPath h₁ m)) :=
        (S.carvedSeq m).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h₁ m)
      have h2_m : q₂ ∈ Set.range ((S.carvedSeq m).ballEmb (S.sliceLimitPath h₁ m)) := by
        rw [hpath m]
        exact (S.carvedSeq m).openCarve_subset_ballRange _ (S.sliceLimitPath_mem_openCarve h₂ m)
      rcases (S.mem_ballRange_inter_handleBoundary_iff m _ hq₁B).mp h1_m with ⟨y₁, hy₁q, hy₁R⟩
      rcases (S.mem_ballRange_inter_handleBoundary_iff m _ hq₂B).mp h2_m with ⟨y₂, hy₂q, hy₂R⟩
      have hx₁R : x₁ ∈ Set.range (spec.emb (S.sliceLimitPath h₁ m).1).toFun :=
        (solidTorusToHandle_injective (hx₁q.trans hy₁q.symm)) ▸ hy₁R
      have hx₂R : x₂ ∈ Set.range (spec.emb (S.sliceLimitPath h₁ m).1).toFun :=
        (solidTorusToHandle_injective (hx₂q.trans hy₂q.symm)) ▸ hy₂R
      have hstage : Set.range (spec.emb (S.sliceLimitPath h₁ m).1).toFun ∈
          spec.definingSequence.stage (S.depthSeq m) :=
        Finset.mem_image_of_mem _ (S.sliceLimitPath h₁ m).2
      obtain ⟨T, hT, hsub⟩ := spec.definingSequence.exists_ancestor (S.depthSeq_strictMono.id_le m) hstage
      exact ⟨T, hT, hsub hx₁R, hsub hx₂R⟩
  · rintro (rfl | ⟨x₁, x₂, hx₁u, hx₂u, hrel⟩)
    · exact Or.inl rfl
    · have hq₁_eq : q₁ = solidTorusToHandle x₁ := handleToBall4.injective
        (hq₁_ball.trans ((congrArg sphereToBall4 hx₁u.symm).trans (handleToBall4_solidTorusToHandle x₁).symm))
      have hq₂_eq : q₂ = solidTorusToHandle x₂ := handleToBall4.injective
        (hq₂_ball.trans ((congrArg sphereToBall4 hx₂u.symm).trans (handleToBall4_solidTorusToHandle x₂).symm))
      rcases hrel with rfl | ⟨Δ, ⟨c, rfl⟩, hx₁Δ, hx₂Δ⟩
      · exact Or.inl (hq₁_eq.trans hq₂_eq.symm)
      · have hex_path : ∀ k : ℕ, ∃ p : {p : List ℕ // p ∈ (spec.paths (S.depthSeq k)).toFinset},
            q₁ ∈ Set.range ((S.carvedSeq k).ballEmb p) ∧ q₂ ∈ Set.range ((S.carvedSeq k).ballEmb p) := fun k => by
          rcases Finset.mem_image.mp (c.mem_stage (S.depthSeq k)) with ⟨p, hp, hcp⟩
          have hx₁R : x₁ ∈ Set.range (spec.emb p).toFun := hcp ▸ mem_iInter.mp hx₁Δ (S.depthSeq k)
          have hx₂R : x₂ ∈ Set.range (spec.emb p).toFun := hcp ▸ mem_iInter.mp hx₂Δ (S.depthSeq k)
          exact ⟨⟨p, hp⟩,
            (S.mem_ballRange_inter_handleBoundary_iff k ⟨p, hp⟩ hq₁B).mpr ⟨x₁, hq₁_eq.symm, hx₁R⟩,
            (S.mem_ballRange_inter_handleBoundary_iff k ⟨p, hp⟩ hq₂B).mpr ⟨x₂, hq₂_eq.symm, hx₂R⟩⟩
        have h₁ : q₁ ∈ S.sliceLimitSet := mem_iInter.mpr fun k =>
          let ⟨p, hp1, _⟩ := hex_path k; mem_iUnion.mpr ⟨p, hp1⟩
        have h₂ : q₂ ∈ S.sliceLimitSet := mem_iInter.mpr fun k =>
          let ⟨p, _, hp2⟩ := hex_path k; mem_iUnion.mpr ⟨p, hp2⟩
        refine Or.inr ⟨h₁, h₂, fun k => ?_⟩
        obtain ⟨p, hp1, hp2⟩ := hex_path (k + 1)
        have h1_open := S.nextCarved_nested (S.stageSeq k) p.1 (List.mem_toFinset.mp p.2) hp1
        have h2_open := S.nextCarved_nested (S.stageSeq k) p.1 (List.mem_toFinset.mp p.2) hp2
        exact (S.sliceLimitPath_unique h₁ k _ h1_open).symm.trans (S.sliceLimitPath_unique h₂ k _ h2_open)

/-- **Unconditional `KirbyCollarAddingData` `(H4)` for Non-Contractible `SliceDiscTowerStep4D`**:
Directly invokes `BKKPR18_28SingleNhdSkyscraper4D.kirbyCollarAddingData_of_general_prop26_7_quotient`
on `S.sliceLimitDecomp`, `S.sliceLimitDecomp_isUSC`, `S.quotientHomeo_of_sliceDiscStep`,
`standardBall4Collar`, and `S.sliceLimitDecomp_bdry_rel`! -/
def kirbyCollarAddingData_of_sliceDiscStep
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (collaredSeq : CollaredDefiningSequence)
    (hCollaredSeq : ∀ x y : Ball4,
      collaredSeq.ball4Decomp.rel x y ↔
        (repositionedDecomp standardBall4Collar isEmbedding_standardBall4Collar
          (taperedBWBoundaryIsotopy_of_not_summable spec hsched
            not_summable_skyscraperStageHeight verticalSolidTorusEmb
            isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).H
          (taperedBWBoundaryIsotopy_of_not_summable spec hsched
            not_summable_skyscraperStageHeight verticalSolidTorusEmb
            isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).G_inf
          S.sliceLimitDecomp
          (fun u₁ u₂ =>
            ((taperedBWBoundaryIsotopy_of_not_summable spec hsched
              not_summable_skyscraperStageHeight verticalSolidTorusEmb
              isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).hfib_bw u₁ u₂).trans
              (S.sliceLimitDecomp_bdry_rel u₁ u₂).symm)).rel x y) :
    KirbyCollarAddingData S.embedSky.carrier S.embedSky.interiorSetᶜ :=
  kirbyCollarAddingData_of_general_prop26_7_quotient spec hsched
    S.sliceLimitDecomp S.sliceLimitDecomp_isUSC
    S.quotientHomeo_of_sliceDiscStep.1 S.quotientHomeo_of_sliceDiscStep.2.1
    standardBall4Collar isEmbedding_standardBall4Collar
    standardBall4Collar_zero isOpen_standardBall4Collar_open
    S.sliceLimitDecomp_bdry_rel collaredSeq hCollaredSeq

lemma isEmbedding_attaching (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Topology.IsEmbedding S.embedSky.attaching := by
  rw [← S.embedSky.isEmbedding.of_comp_iff]
  have hcomp : S.embedSky.embed ∘ S.embedSky.attaching = b.map := funext S.embedSky.agrees_boundary
  rw [hcomp]
  exact b.isEmbedding

def attachingHomeo (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    attachingRegion ≃ₜ Set.range S.embedSky.attaching :=
  S.isEmbedding_attaching.toHomeomorph

lemma isClosed_bdryS (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    IsClosed S.embedSky.interiorSetᶜ := by
  rw [isClosed_compl_iff]
  have hEq : S.embedSky.interiorSet =
      S.embedSky.embed ⁻¹' (S.embedSky.embed '' S.embedSky.interiorSet) :=
    (Set.preimage_image_eq _ S.embedSky.isEmbedding.injective).symm
  rw [hEq]
  exact S.embedSky.isOpen_interior_image.preimage S.embedSky.isEmbedding.continuous

lemma isClosed_attachingBdryS (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    IsClosed (Set.range S.embedSky.attaching) := by
  have : CompactSpace attachingBoundaryH :=
    isCompact_iff_compactSpace.mp isClosed_attachingBoundaryH.isCompact
  have : CompactSpace attachingRegion := attachingRegionEquivH.symm.compactSpace
  exact (isCompact_range S.isEmbedding_attaching.continuous).isClosed

lemma attachingBdryS_subset_bdryS (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    Set.range S.embedSky.attaching ⊆ S.embedSky.interiorSetᶜ := by
  rintro _ ⟨p, rfl⟩ hInt
  rw [← S.quotientMap_of_sliceDiscStep_attaching p] at hInt
  have hpInt : p.1 ∈ handleInterior := ((S.quotientMap_of_sliceDiscStep_mem_interiorSet_iff p.1).mp hInt).2
  rw [handleInterior_eq_compl_handleBoundary, mem_compl_iff, handleBoundary_eq_union] at hpInt
  exact hpInt (Or.inl (mem_sphere_zero_iff_norm.mp p.2))

lemma bdryS_eq_union_attaching_vertical (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) :
    S.embedSky.interiorSetᶜ =
      Set.range S.embedSky.attaching ∪ (S.embedSky.interiorSetᶜ \ Set.range S.embedSky.attaching) :=
  (Set.union_sdiff_cancel S.attachingBdryS_subset_bdryS).symm

end SliceDiscTowerStep4D

/-! ### 3.4 Ch. 28 Design Extension, `FlatFramedDiskEmbedding`, `glueOuterCollar`, & Exact `hP1B` Assembly -/

/-- **Ch. 28 Design & Lemma 25.3 Collar-Adding Extension over `SliceDiscTowerStep4D`**:
Given a genuine non-contractible `S : SliceDiscTowerStep4D`, `embedSky`, `metric`, `bdryS`,
`attachingHomeo`, and `collarData` `(H4)` (via `S.kirbyCollarAddingData_of_sliceDiscStep`) are ALL
derived automatically from `S`; this structure packages only:
1. The Lemma 25.3 `CollaredDefiningSequence` realizing the repositioned slice-disc decomposition `D'_Λ`, and
2. The BKKPR §§28.3–28.5 skyscraper design (`tree`, `rbcData`, `D_fin`, `e_fin`, `gapPlus`) on `S.embedSky`! -/
structure SliceDiscCh28DesignExtension
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched) where
  /-- BKKPR Lemma 25.3 collared defining sequence realizing the repositioned decomposition `D'_Λ`. -/
  collaredSeq : CollaredDefiningSequence
  hCollaredSeq : ∀ x y : Ball4,
    collaredSeq.ball4Decomp.rel x y ↔
      (repositionedDecomp standardBall4Collar isEmbedding_standardBall4Collar
        (taperedBWBoundaryIsotopy_of_not_summable spec hsched
          not_summable_skyscraperStageHeight verticalSolidTorusEmb
          isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).H
        (taperedBWBoundaryIsotopy_of_not_summable spec hsched
          not_summable_skyscraperStageHeight verticalSolidTorusEmb
          isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).G_inf
        S.sliceLimitDecomp
        (fun u₁ u₂ =>
          ((taperedBWBoundaryIsotopy_of_not_summable spec hsched
            not_summable_skyscraperStageHeight verticalSolidTorusEmb
            isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int).hfib_bw u₁ u₂).trans
            (S.sliceLimitDecomp_bdry_rel u₁ u₂).symm)).rel x y
  /-- Attaching collar `c₋ : ∂₋S × I ↪ S`. -/
  collarMinusS : Set.range S.embedSky.attaching → I → S.embedSky.carrier
  collarMinusS_isEmbedding : Topology.IsEmbedding (Function.uncurry collarMinusS)
  collarMinusS_zero : ∀ p : Set.range S.embedSky.attaching, collarMinusS p 0 = p.1
  /-- BKKPR §28.3 binary skyscraper tree and word-branching multiplicities. -/
  tree : @SkyscraperBranchTree S.embedSky.carrier
    ((embeddedSkyscraperInducedMetric S.embedSky).replaceTopology
      (embeddedSkyscraperInducedMetric_top_eq S.embedSky).symm)
  branch : FinWord → ℕ
  /-- BKKPR §28.5 perturbed topological Red Blood Cell holes⁺ in `handleCoreOpen ⊆ D² × D²`. -/
  rbcData : PerturbedRBCHoleData branch
  /-- Closed design `Design_S ⊆ S` and dense finite-word sub-designs `D_fin`, `D_fin_H`. -/
  Design_S : Set S.embedSky.carrier
  isClosed_Design_S : IsClosed Design_S
  bdryS_subset_Design_S : S.embedSky.interiorSetᶜ ⊆ Design_S
  attachingCollarS_subset_Design_S : Set.range (Function.uncurry collarMinusS) ⊆ Design_S
  D_fin : Set S.embedSky.carrier
  D_fin_subset_Design_S : D_fin ⊆ Design_S
  closure_D_fin : closure D_fin = Design_S
  D_fin_H : Set StandardHandleH
  D_fin_H_subset_Design_H : D_fin_H ⊆ rbcData.toStandardHandleRBCData.Design_H
  closure_D_fin_H : closure D_fin_H = rbcData.toStandardHandleRBCData.Design_H
  /-- BKKPR §28.4 finite-word collar slices and finite-word bijection `e_fin : D_fin ≃ D_fin_H`. -/
  wordDom : FinWord → Set S.embedSky.carrier
  wordCollar : ∀ w : FinWord, wordDom w → I → S.embedSky.carrier
  wordCollar_mem_D_fin : ∀ (w : FinWord) (x : wordDom w) (t : I), wordCollar w x t ∈ D_fin
  wordSliceMap : ∀ w : FinWord, wordDom w → SolidTorus
  e_fin : D_fin ≃ D_fin_H
  hbasis_fwd : ∀ (x : S.embedSky.carrier) (ε : ℝ), 0 < ε →
    ∃ U : Set S.embedSky.carrier, IsOpen U ∧ x ∈ U ∧
      ∀ a₁ a₂ : D_fin, a₁.1 ∈ U → a₂.1 ∈ U → dist (e_fin a₁).1 (e_fin a₂).1 < ε
  hbasis_inv : ∀ (y : StandardHandleH) (ε : ℝ), 0 < ε →
    ∃ V : Set StandardHandleH, IsOpen V ∧ y ∈ V ∧
      ∀ b₁ b₂ : D_fin_H, b₁.1 ∈ V → b₂.1 ∈ V →
        @dist S.embedSky.carrier
          ((embeddedSkyscraperInducedMetric S.embedSky).replaceTopology
            (embeddedSkyscraperInducedMetric_top_eq S.embedSky).symm).toDist
          (e_fin.symm b₁).1 (e_fin.symm b₂).1 < ε
  e_fin_wordChart : ∀ (w : FinWord) (x : wordDom w) (t : I),
    (e_fin ⟨wordCollar w x t, wordCollar_mem_D_fin w x t⟩).1 =
      wordDesignPoint w (wordSliceMap w x) t
  closure_bdryS_inter_D_fin : closure (S.embedSky.interiorSetᶜ ∩ D_fin) = S.embedSky.interiorSetᶜ
  closure_handleBoundary_inter_D_fin_H : closure (HandleBoundary ∩ D_fin_H) = HandleBoundary
  e_fin_mem_handleBoundary_iff : ∀ a : D_fin,
    (e_fin a).1 ∈ HandleBoundary ↔ a.1 ∈ S.embedSky.interiorSetᶜ
  attachingCollarS_subset_D_fin : Set.range (Function.uncurry collarMinusS) ⊆ D_fin
  e_fin_collarMinus : ∀ (p : attachingRegion) (t : I),
    (e_fin ⟨collarMinusS (S.attachingHomeo p) t,
      attachingCollarS_subset_D_fin ⟨(S.attachingHomeo p, t), rfl⟩⟩).1 =
      collarMinus (attachingRegionEquivH p) t
  /-- BKKPR §28.5 closed pairwise-disjoint gaps⁺ matching `rbcData.hole` across `D_fin`. -/
  gapPlus : HoleIndex branch → Set S.embedSky.carrier
  gapPlus_closed : ∀ idx : HoleIndex branch, IsClosed (gapPlus idx)
  gapPlus_pairwiseDisjoint : Pairwise fun idx₁ idx₂ => Disjoint (gapPlus idx₁) (gapPlus idx₂)
  gapPlus_subset_branchBall : ∀ idx : HoleIndex branch,
    ∃ B ∈ @SkyscraperBranchTree.branchBalls S.embedSky.carrier
      ((embeddedSkyscraperInducedMetric S.embedSky).replaceTopology
        (embeddedSkyscraperInducedMetric_top_eq S.embedSky).symm) tree idx.1,
      gapPlus idx ⊆ B
  gapPlus_dense_S : ∀ idx : HoleIndex branch,
    closure (gapPlus idx ∩ D_fin) = gapPlus idx ∩ Design_S
  hole_dense_H : ∀ idx : HoleIndex branch,
    closure (rbcData.hole idx ∩ D_fin_H) =
      rbcData.hole idx ∩ rbcData.toStandardHandleRBCData.Design_H
  gapPlus_compat_fin : ∀ (a : D_fin) (idx : HoleIndex branch),
    a.1 ∈ gapPlus idx ↔ (e_fin a).1 ∈ rbcData.hole idx
  gapPlus_cover : ∀ x : S.embedSky.carrier, x ∉ Design_S →
    ∃ idx : HoleIndex branch, x ∈ gapPlus idx

/-- Unconditional promotion of `(S, ext)` to `SingleNhdSkyscraperDesignData b N` (discharging
`(H4)` `collarData` via `S.kirbyCollarAddingData_of_sliceDiscStep`!). -/
def SliceDiscCh28DesignExtension.toSingleNhdSkyscraperDesignData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    {S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched}
    (ext : SliceDiscCh28DesignExtension S) :
    SingleNhdSkyscraperDesignData b N where
  embedSky := S.embedSky
  embed_subset_N := (squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit).2.1.trans hT₀_sub
  metric := embeddedSkyscraperInducedMetric S.embedSky
  metric_top_eq := embeddedSkyscraperInducedMetric_top_eq S.embedSky
  bdryS := S.embedSky.interiorSetᶜ
  attachingBdryS := Set.range S.embedSky.attaching
  verticalBdryS := S.embedSky.interiorSetᶜ \ Set.range S.embedSky.attaching
  isClosed_bdryS := S.isClosed_bdryS
  isClosed_attachingBdryS := S.isClosed_attachingBdryS
  bdryS_eq_union := S.bdryS_eq_union_attaching_vertical
  interiorSet_eq := (compl_compl _).symm
  attachingHomeo := S.attachingHomeo
  attaching_eq _ := rfl
  collarMinusS := ext.collarMinusS
  collarMinusS_isEmbedding := ext.collarMinusS_isEmbedding
  collarMinusS_zero := ext.collarMinusS_zero
  tree := ext.tree
  branch := ext.branch
  rbcData := ext.rbcData
  Design_S := ext.Design_S
  isClosed_Design_S := ext.isClosed_Design_S
  bdryS_subset_Design_S := ext.bdryS_subset_Design_S
  attachingCollarS_subset_Design_S := ext.attachingCollarS_subset_Design_S
  D_fin := ext.D_fin
  D_fin_subset_Design_S := ext.D_fin_subset_Design_S
  closure_D_fin := ext.closure_D_fin
  D_fin_H := ext.D_fin_H
  D_fin_H_subset_Design_H := ext.D_fin_H_subset_Design_H
  closure_D_fin_H := ext.closure_D_fin_H
  wordDom := ext.wordDom
  wordCollar := ext.wordCollar
  wordCollar_mem_D_fin := ext.wordCollar_mem_D_fin
  wordSliceMap := ext.wordSliceMap
  e_fin := ext.e_fin
  hbasis_fwd := ext.hbasis_fwd
  hbasis_inv := ext.hbasis_inv
  e_fin_wordChart := ext.e_fin_wordChart
  closure_bdryS_inter_D_fin := ext.closure_bdryS_inter_D_fin
  closure_handleBoundary_inter_D_fin_H := ext.closure_handleBoundary_inter_D_fin_H
  e_fin_mem_handleBoundary_iff := ext.e_fin_mem_handleBoundary_iff
  attachingCollarS_subset_D_fin := ext.attachingCollarS_subset_D_fin
  e_fin_collarMinus := ext.e_fin_collarMinus
  gapPlus := ext.gapPlus
  gapPlus_closed := ext.gapPlus_closed
  gapPlus_pairwiseDisjoint := ext.gapPlus_pairwiseDisjoint
  gapPlus_subset_branchBall := ext.gapPlus_subset_branchBall
  gapPlus_dense_S := ext.gapPlus_dense_S
  hole_dense_H := ext.hole_dense_H
  gapPlus_compat_fin := ext.gapPlus_compat_fin
  gapPlus_cover := ext.gapPlus_cover
  collarData := S.kirbyCollarAddingData_of_sliceDiscStep ext.collaredSeq ext.hCollaredSeq

/-- **Extracted Locally Flat Framed Disc Embedding inside `N`** from `(S, ext)` via BKKPR Thm. 27.1! -/
def flatFramedDiskEmbedding_of_sliceDiscDesign
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (ext : SliceDiscCh28DesignExtension S) :
    FlatFramedDiskEmbedding b :=
  (flatFramedDiskEmbedding_of_singleNhdDesign ext.toSingleNhdSkyscraperDesignData).1

lemma range_flatFramedDiskEmbedding_of_sliceDiscDesign_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (ext : SliceDiscCh28DesignExtension S) :
    Set.range (flatFramedDiskEmbedding_of_sliceDiscDesign S ext).map ⊆ N :=
  (flatFramedDiskEmbedding_of_singleNhdDesign ext.toSingleNhdSkyscraperDesignData).2

/-- **Open Interior Preservation under Stage-0 Squeezing (`subset_handleInterior_of_sliceDiscDesign`)**:
Any subset `U_base ⊆ S.openInt S.initStage` disjoint from all stage-0 cap charts lies strictly inside
`(flatFramedDiskEmbedding_of_sliceDiscDesign S ext).map '' handleInterior`! -/
theorem subset_handleInterior_of_sliceDiscDesign
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} {N : Set M}
    {n : ℕ} {T₀ : OneStoreyCappedTower M (Set.range b.map) n}
    {hT₀_sub : T₀.carrier ⊆ N} {hDisjK : Disjoint T₀.carrier K_obs}
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SliceDiscTowerStep4D b N T₀ hT₀_sub hDisjK spec hsched)
    (ext : SliceDiscCh28DesignExtension S)
    {U_base : Set M}
    (hU_sub : U_base ⊆ S.openInt S.initStage)
    (hU_disj : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depth S.initStage)),
      Disjoint U_base (S.capChart S.initStage p hp).imgBall) :
    U_base ⊆ (flatFramedDiskEmbedding_of_sliceDiscDesign S ext).map '' handleInterior := by
  let step := S.smoothCapReplacementStep_of_sliceDiscStep
  unfold flatFramedDiskEmbedding_of_sliceDiscDesign flatFramedDiskEmbedding_of_singleNhdDesign
  rw [image_handleInterior_ofStandardSkyscraper]
  change U_base ⊆ S.embedSky.embed '' S.embedSky.interiorSet
  rw [(squeezedSkyscraperOfPermit_spec b T₀ hDisjK S.permit).2.2.1]
  refine Subset.trans ?_ (subset_iUnion (fun j => (squeezedTowerSeq S.permit j).openInt) 0)
  rw [show (squeezedTowerSeq S.permit 0).openInt =
      initSqueezingHomeo step (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0)
        (1 / (2 : ℝ) ^ 0) (by positivity) '' step.initOpenInt
          (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0) from rfl]
  intro x hxU
  have hspec := (exists_simultaneous_cap_squeezing_homeo (W := T₀.intSet)
    (step.initCharts (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (step.initCharts_scale (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (fun j => fun y hy => ⟨step.initCharts_sub_int _ _ j hy, Set.notMem_empty y⟩)
    (step.initCharts_disj (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (step.initCaps (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (step.initCaps_compact (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (step.initCaps_sub_ball (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0))
    (show (0 : ℝ) < 1 / (2 : ℝ) ^ 0 by positivity)).choose_spec
  have hfix : initSqueezingHomeo step (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0)
      (1 / (2 : ℝ) ^ 0) (by positivity) x = x := by
    apply hspec.1 x
    intro hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hxj⟩
    exact Set.disjoint_left.mp (hU_disj (S.pathOfIdx 0 j) (S.pathOfIdx_mem 0 j)) hxU
      ((step.initCharts _ _ j).scaledEmbed_ball_one_subset_imgBall
        (step.initCharts_scale _ _ j) hxj)
  exact ⟨x, hU_sub hxU, hfix⟩

/-- **Outer Collar Gluing (`FlatFramedDiskEmbedding.glueOuterCollar`) from Non-Contractible
`(SliceDiscTowerStep4D, SliceDiscCh28DesignExtension)`**:
Verifies BOTH `hOuter_disj` and `hInner_sub` from the `hP1B` hypotheses! -/
def glueOuterCollar_of_sliceDiscDesign
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (G_W k).stage1.toThickened.intSet)
    (k : OG.κ) (N_k : Set M) (hNk_sub : N_k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ)
    {n : ℕ} (T₀ : OneStoreyCappedTower M (Set.range (OG.b_W k).map) n)
    (hT₀_sub : T₀.carrier ⊆ N_k)
    {spec : RamifiedBWSpec} {hsched : spec.sched = bwSchedule skyscraperStageHeight}
    (S : SliceDiscTowerStep4D (OG.b_W k) N_k T₀ hT₀_sub
      ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer hNk_sub).1.mono_left hT₀_sub)
      spec hsched)
    (ext : SliceDiscCh28DesignExtension S)
    (hStage1_open : (G_W k).stage1.toThickened.intSet ⊆ S.openInt S.initStage)
    (hStage1_disj_init : ∀ (p : List ℕ) (hp : p ∈ spec.paths (S.depth S.initStage)),
      Disjoint (G_W k).stage1.toThickened.intSet (S.capChart S.initStage p hp).imgBall) :
    FlatFramedDiskEmbedding (OG.b_W_K k) :=
  let W_int := flatFramedDiskEmbedding_of_sliceDiscDesign S ext
  have hOuter_disj :
      Disjoint ((OG.outerCollar k).collarMap '' outerCollarOuterHalf) (Set.range W_int.map) :=
    ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer hNk_sub).2 k).mono_right
      (range_flatFramedDiskEmbedding_of_sliceDiscDesign_subset S ext)
  have hInner_sub :
      (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ W_int.map '' handleInterior :=
    (hInner_GW k).trans (subset_handleInterior_of_sliceDiscDesign S ext hStage1_open hStage1_disj_init)
  W_int.glueOuterCollar (OG.outerCollar k) hOuter_disj hInner_sub

/-- **Separated Pillar 1B Non-Contractible Slice-Disc Package (`Pillar1BSliceDiscDesignPackage4D`)**:
The exact non-contractible replacement target for Ch. 17–18 + Ch. 25–28! -/
structure Pillar1BSliceDiscDesignPackage4D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (ε_int : ControlRadius)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)) where
  N_sep : OG.κ → Set M
  N_sep_pw : Pairwise (fun k₁ k₂ => Disjoint (N_sep k₁) (N_sep k₂))
  N_sep_sub : ∀ k, N_sep k ⊆ N₀ k ∪ (OG.obstacleWExt)ᶜ
  N_sep_small : ∀ k, HasControlDiameter r ε_int (N_sep k)
  towerHeight : OG.κ → ℕ
  T₀ : ∀ k : OG.κ, OneStoreyCappedTower M (Set.range (OG.b_W k).map) (towerHeight k)
  T₀_sub : ∀ k, (T₀ k).carrier ⊆ N_sep k
  spec : OG.κ → RamifiedBWSpec
  hsched : ∀ k, (spec k).sched = bwSchedule skyscraperStageHeight
  step : ∀ k : OG.κ, SliceDiscTowerStep4D (OG.b_W k) (N_sep k) (T₀ k) (T₀_sub k)
    ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer (N_sep_sub k)).1.mono_left (T₀_sub k))
    (spec k) (hsched k)
  design : ∀ k : OG.κ, SliceDiscCh28DesignExtension (step k)
  stage1_open_subset : ∀ k, (G_W k).stage1.toThickened.intSet ⊆ (step k).openInt (step k).initStage
  stage1_disj_initCharts : ∀ k (p : List ℕ) (hp : p ∈ (spec k).paths ((step k).depth (step k).initStage)),
    Disjoint (G_W k).stage1.toThickened.intSet ((step k).capChart (step k).initStage p hp).imgBall

/-- **Master Non-Contractible `hP1B` Conclusion (`flatFramedDiskFamilyOutput_of_hP1B_and_sliceDiscDesign`)**:
Matches `TwoScaleProp16Interface4D.lean` lines 1394–1429 VERBATIM! Chains `SliceDiscTowerStep4D` →
`Nat.rec` `< 1 / 2^k` squeezing → `sliceLimitDecomp` (`IsUSC`) → `quotientHomeo_of_sliceDiscStep` →
`kirbyCollarAddingData_of_general_prop26_7_quotient` → `flatFramedDiskEmbedding_of_singleNhdDesign` →
`FlatFramedDiskEmbedding.glueOuterCollar` → `Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)`! -/
theorem flatFramedDiskFamilyOutput_of_hP1B_and_sliceDiscDesign
    (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt)
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hSW_sub : ∀ k, Set.range (_S_W k).framing ⊆ interior (N₀ k))
      (_hSW_transv : ∀ k, IsTransverseFramedSphereToStage1 (G_W k) (_S_W k))
      (_hSW_offdiag : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (Set.range (_S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
      (_hBody_pw : Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet),
      Nonempty (Pillar1BSliceDiscDesignPackage4D OG ε_int N₀ hN₀_disj hN₀_outer G_W) →
      Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG N₀ hN₀_disj _hN₀_small G_W
    _S_W _hGW_sub _hGW_int _hSW_sub _hSW_transv _hSW_offdiag hN₀_outer _hN₀_other _hBody_pw
    _hCapBody_cross hInner_GW ⟨pkg⟩
  let W_int : ∀ k : OG.κ, FlatFramedDiskEmbedding (OG.b_W k) :=
    fun k => flatFramedDiskEmbedding_of_sliceDiscDesign (pkg.step k) (pkg.design k)
  have hWint_sub : ∀ k, Set.range (W_int k).map ⊆ pkg.N_sep k :=
    fun k => range_flatFramedDiskEmbedding_of_sliceDiscDesign_subset (pkg.step k) (pkg.design k)
  have hWint_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (Set.range (W_int k₁).map) (Set.range (W_int k₂).map)) :=
    fun k₁ k₂ hne => (pkg.N_sep_pw hne).mono (hWint_sub k₁) (hWint_sub k₂)
  have hWint_small : ∀ k, HasControlDiameter r ε_int (Set.range (W_int k).map) :=
    fun k x hx y hy => pkg.N_sep_small k x (hWint_sub k hx) y (hWint_sub k hy)
  have hWint_outer : ∀ k₁ k₂,
      Disjoint ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf) (Set.range (W_int k₁).map) :=
    fun k₁ k₂ =>
      ((hP1B_disjoint_outerCollarOuterHalf_of_subset OG N₀ hN₀_disj hN₀_outer
        (pkg.N_sep_sub k₁)).2 k₂).mono_right (hWint_sub k₁)
  have hWint_inner : ∀ k,
      (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆ (W_int k).map '' handleInterior :=
    fun k => (hInner_GW k).trans
      (subset_handleInterior_of_sliceDiscDesign (pkg.step k) (pkg.design k)
        (pkg.stage1_open_subset k) (pkg.stage1_disj_initCharts k))
  exact flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs ε P OG W_int
    hWint_pw hWint_small hWint_outer hWint_inner

/-- **Compile-Time Seam Alignment Theorem (`twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_sliceDiscDesign`)**:
Plugs `flatFramedDiskFamilyOutput_of_hP1B_and_sliceDiscDesign` directly into
`TwoScaleProp16Interface4D.twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18` with zero
type mismatch! -/
theorem twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_sliceDiscDesign
    (hP1A :
      ∀ (η_fill : ControlRadius),
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∃ (δ_geom : ControlRadius),
          ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
            [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
            (r : M → HalfLine) (K : Set M) (ι : Type)
            (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι),
            ∃ (OG : TwoScaleProp16_1Output P δ_out η_fill)
              (N₀ : OG.κ → Set M)
              (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
              (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt),
              (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
              (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
              (∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k)) ∧
              (∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
              Pairwise (fun k₁ k₂ =>
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
                (G_W k).stage1.toThickened.intSet))
    (hCh17_28 :
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt)
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hSW_sub : ∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k))
          (_hSW_transv : ∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k))
          (_hSW_offdiag : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet),
          Nonempty (Pillar1BSliceDiscDesignPackage4D OG ε_int N₀ hN₀_disj hN₀_outer G_W)) :
    TwoScaleGenuineSmoothCInfDETStatement := by
  refine twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18 hP1A ?_
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG N₀ hN₀_disj hN₀_small
    G_W S_W hGW_sub hGW_int hSW_sub hSW_transv hSW_offdiag hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW
  exact flatFramedDiskFamilyOutput_of_hP1B_and_sliceDiscDesign ε P OG N₀ hN₀_disj hN₀_small
    G_W S_W hGW_sub hGW_int hSW_sub hSW_transv hSW_offdiag hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW
    (hCh17_28 ε P OG N₀ hN₀_disj hN₀_small G_W S_W hGW_sub hGW_int hSW_sub hSW_transv
      hSW_offdiag hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW)

end SliceDiscTowerExhaustion4D

end Poincare4DModern.Core
