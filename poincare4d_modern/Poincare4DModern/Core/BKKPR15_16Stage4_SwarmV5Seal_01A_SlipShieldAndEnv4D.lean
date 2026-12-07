import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV5Canon4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1D_ManifoldRibbonPushoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney14_FastAccept_00B2_FineStage3Bundle4D

/-!
# Swarm V5 Seal (Part 1A) — `slipChart` Shield Clearances, `CF` Loop Identity & Fine Scale Envelope

Built on the pre-compiled fine-scale Stage 3 bundle `B : SwarmW14FineStage3Bundle η_fill P A`
(`SwarmWhitney14_FastAccept_00B2_FineStage3Bundle4D`), this module proves:
1. **Symmetric Shield Membership & Clearances**:
   - `swarmV5_symModel_mem_shield`, `swarmV5_symFlatMeridianB_mem_shield`,
     `swarmV5_symFlatMeridianA_mem_shield`, `swarmV5_symNeg_mem_shield`.
   - `swarmV5_symShield_disj_bodyObs`: `(B.slipChart k).chart.scaledEmbed '' swarmW14SymShieldSet`
     avoids ALL `body_l ∪ puncture_l ∪ rawMeridianA l ∪ rawMeridianB l` and ALL `outerCollar l`.
   - `swarmV5_symShield_neg_disj_whitney`: negative half-spaces `{z 0 < 0 ∨ z 2 < 0}` inside
     `B.slipChart k` avoid ALL `B.S3.S.whitney l.core` (including `l = k`).
2. **Pair-Index Transport & `CF` Stereographic Loop Identity**:
   - `swarmV5_pair_firstDisc_eq` / `swarmV5_pair_secondDisc_eq`.
   - `swarmV5_puncSpherePath_eq_stereoSeg`, `swarmV5_CF_fill_ne_bdy_eq_sphereSegLoop`,
     `swarmV5_CF_fill_self_bdy_eq_sphereSegLoop`.
3. **Fine-Scale Control Envelope (`swarmV5Env`) & 3-Layer Star-Union Budget**:
   - Open `p1aPreparedCassonRadius`-small neighborhoods `U_F i ⊇ Set.range (A.F i).core`.
   - `swarmV5Env B U_F k` has `HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))`,
     absorbing both `W_l'` (push-offs of `W_l` along `S_k`) and `body_k ∪ capA k ∪ capB k` strictly
     inside `stage4PieceRadius_A3 η_fill`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section SlipShieldClearances

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Normal-framing scale `1 / 16` for raw flat symmetric meridians `symFlatMeridian{A,B}`. -/
def swarmV5SymEtaM : ℝ := 1 / 16

/-- Cast transport lemmas for `Stage3DiscWhitneyArcs_A4` equality. -/
lemma swarmV5_cast_D_fwd_inj
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂) {x y : D₁.κ}
    (h : (hD ▸ x : D₂.κ) = (hD ▸ y : D₂.κ)) : x = y := by
  cases hD; exact h

lemma swarmV5_cast_D_bwd_fwd
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂) (x : D₁.κ) :
    (hD ▸ (hD ▸ x : D₂.κ) : D₁.κ) = x := by
  cases hD; rfl

/-- Index transport from `B.S3.S.κ` to `B.B0.B11.F.D.κ`. -/
def swarmV5ToF
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) : B.B0.B11.F.D.κ :=
  B.B0.hcol_D ▸ (B.hκ_eq ▸ k)

lemma swarmV5ToF_injective
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) :
    Function.Injective (swarmV5ToF B) := by
  intro k₁ k₂ h
  have h1 : (B.hκ_eq ▸ k₁ : B.B0.col.D.κ) = (B.hκ_eq ▸ k₂ : B.B0.col.D.κ) :=
    swarmV5_cast_D_fwd_inj B.B0.hcol_D h
  have h2 : ∀ {α β : Type} (heq : α = β) {x y : α}, (heq ▸ x : β) = (heq ▸ y : β) → x = y := by
    rintro α _ rfl x y hxy; exact hxy
  exact h2 B.hκ_eq h1

/-- Shared coordinate perturbation bound `|symModel ε η (q, w) i - symCore ε q i| ≤ 3 / 64`. -/
lemma swarmV5_symModel_coord_diff {ε η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 64)
    (q : SphereS2) {w : Euc 2} (hw : ‖w‖ ≤ 1) (i : Fin 4) :
    |symModel ε η (q.1, w) i - symCore ε q.1 i| ≤ 3 / 64 := by
  have hsq := sphereS2_coord_sq_sum q
  have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw
  have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw
  have hN1_bound : |symN1 q.1 i| ≤ 2 := by
    have htz := symBn_bounds (q.1 2)
    have hty := symBn_bounds (q.1 1)
    have hle : symBn (q.1 2) + symBn (q.1 1) ≤ 1 := by
      by_cases hzm : 23 / 32 ≤ |q.1 2|
      · rw [symBn_eq_zero (sphereS2_y_small_of_z_ge hzm).le]; linarith
      · push Not at hzm; rw [symBn_eq_zero hzm.le]; linarith
    have hcoef : |1 - symBn (q.1 2) - symBn (q.1 1)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hx_le : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
    have hy_le : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
    have hz_le : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
    fin_cases i
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 0| ≤ 2
      rw [abs_mul]; nlinarith [abs_nonneg (q.1 0)]
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 2 + symBn (q.1 2) * symSign (q.1 2)| ≤ 2
      calc _ ≤ |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 2| + |symBn (q.1 2) * symSign (q.1 2)| := abs_add_le _ _
        _ = |1 - symBn (q.1 2) - symBn (q.1 1)| * |q.1 2| + symBn (q.1 2) := by
            rw [abs_mul, abs_mul (symBn _), abs_of_nonneg htz.1, abs_symSign, mul_one]
        _ ≤ 2 := by nlinarith [abs_nonneg (q.1 2)]
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 0| ≤ 2
      rw [abs_mul]; nlinarith [abs_nonneg (q.1 0)]
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 1 + symBn (q.1 1) * symSign (q.1 1)| ≤ 2
      calc _ ≤ |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 1| + |symBn (q.1 1) * symSign (q.1 1)| := abs_add_le _ _
        _ = |1 - symBn (q.1 2) - symBn (q.1 1)| * |q.1 1| + symBn (q.1 1) := by
            rw [abs_mul, abs_mul (symBn _), abs_of_nonneg hty.1, abs_symSign, mul_one]
        _ ≤ 2 := by nlinarith [abs_nonneg (q.1 1)]
  have hN2_bound : |symN2 q.1 i| ≤ 1 := by
    have htz := symBn_bounds (q.1 2); have hty := symBn_bounds (q.1 1)
    fin_cases i
    · change |1 - symBn (q.1 1)| ≤ 1; rw [abs_le]; constructor <;> linarith
    · change |(0 : ℝ)| ≤ 1; norm_num
    · change |-(1 - symBn (q.1 2))| ≤ 1; rw [abs_neg, abs_le]; constructor <;> linarith
    · change |(0 : ℝ)| ≤ 1; norm_num
  have heq : symModel ε η (q.1, w) i - symCore ε q.1 i =
      (η * w 0) * symN2 q.1 i + (η * w 1) * symN1 q.1 i := by simp [symModel]; ring
  have hηw0 : η * |w 0| ≤ 1 / 64 := by nlinarith [abs_nonneg (w 0)]
  have hηw1 : η * |w 1| ≤ 1 / 64 := by nlinarith [abs_nonneg (w 1)]
  have ht0 : η * |w 0| * |symN2 q.1 i| ≤ 1 / 64 := by
    nlinarith [mul_nonneg hη0 (abs_nonneg (w 0)), abs_nonneg (symN2 q.1 i)]
  have ht1 : η * |w 1| * |symN1 q.1 i| ≤ 2 / 64 := by
    nlinarith [mul_nonneg hη0 (abs_nonneg (w 1)), abs_nonneg (symN1 q.1 i)]
  rw [heq]
  calc |(η * w 0) * symN2 q.1 i + (η * w 1) * symN1 q.1 i|
      ≤ |(η * w 0) * symN2 q.1 i| + |(η * w 1) * symN1 q.1 i| := abs_add_le _ _
    _ = η * |w 0| * |symN2 q.1 i| + η * |w 1| * |symN1 q.1 i| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hη0]
    _ ≤ 3 / 64 := by linarith

/-- Every point of `symModel ε η (q, w)` (`0 < ε ≤ 1/4, 0 ≤ η ≤ 1/64, ‖w‖ ≤ 1`) lies in
`swarmW14SymShieldSet`! -/
lemma swarmV5_symModel_mem_shield {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 64) (q : SphereS2) {w : Euc 2} (hw : ‖w‖ ≤ 1) :
    symModel ε η (q.1, w) ∈ swarmW14SymShieldSet := by
  refine ⟨Metric.ball_subset_closedBall (symModel_norm_lt_two_of_le hε0 hε1 hη0 hη q (by linarith)), ?_⟩
  have hsq := sphereS2_coord_sq_sum q
  have hdiff := swarmV5_symModel_coord_diff (ε := ε) hη0 hη q hw
  have hsq_pert : ∀ a b a' b' : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a' - a| ≤ 3 / 64 → |b' - b| ≤ 3 / 64 →
      (1 / 4 : ℝ) ≤ a ^ 2 + b ^ 2 → (1 / 16 : ℝ) ≤ a' ^ 2 + b' ^ 2 := by
    intro a b a' b' ha hb hda hdb hge
    have h3 : -(3 / 32 : ℝ) ≤ 2 * a * (a' - a) := by
      have hab : |2 * a * (a' - a)| ≤ 2 * 1 * (3 / 64) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [abs_nonneg a, abs_nonneg (a' - a)]
      linarith [(abs_le.mp hab).1]
    have h4 : -(3 / 32 : ℝ) ≤ 2 * b * (b' - b) := by
      have hab : |2 * b * (b' - b)| ≤ 2 * 1 * (3 / 64) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        nlinarith [abs_nonneg b, abs_nonneg (b' - b)]
      linarith [(abs_le.mp hab).1]
    nlinarith [sq_nonneg (a' - a), sq_nonneg (b' - b)]
  have hx_le : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
  have hy_le : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
  have hz_le : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
  by_cases hz13 : 13 / 16 < |q.1 2|
  · left
    have hc0 : symCore ε q.1 0 = -1 := by simp [symCore, symB1_eq_one hz13.le]
    linarith [(abs_le.mp (hdiff 0)).2]
  · push Not at hz13
    by_cases hy13 : 13 / 16 < |q.1 1|
    · right; left
      have hc2 : symCore ε q.1 2 = -1 := by simp [symCore, symB1_eq_one hy13.le]
      linarith [(abs_le.mp (hdiff 2)).2]
    · push Not at hy13
      have hc1 : symCore ε q.1 1 = q.1 2 := by simp [symCore, symB2_eq_zero hz13]
      have hc3 : symCore ε q.1 3 = q.1 1 := by simp [symCore, symB2_eq_zero hy13]
      by_cases hx_neg : q.1 0 ≤ -(1 / 2 : ℝ)
      · left
        have hB1 := symB1_bounds (q.1 2)
        have hc0_le : symCore ε q.1 0 ≤ -(1 / 2 : ℝ) := by
          change (1 - symB1 (q.1 2)) * q.1 0 - symB1 (q.1 2) ≤ -(1 / 2 : ℝ)
          nlinarith [hB1.1, hB1.2]
        linarith [(abs_le.mp (hdiff 0)).2]
      · push Not at hx_neg
        right; right
        by_cases hz34 : 3 / 4 ≤ |q.1 2|
        · have hy_sm : |q.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
          have hc2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 1| ≤ 3 / 4)]
          have hm1 : (1 / 16 : ℝ) ≤ symModel ε η (q.1, w) 1 ^ 2 := by
            have hd1 := abs_le.mp (hdiff 1); rw [hc1] at hd1
            have h1 : (1 / 2 : ℝ) ≤ |symModel ε η (q.1, w) 1| := by
              rcases le_or_gt 0 (q.1 2) with hnn | hneg
              · rw [abs_of_nonneg hnn] at hz34; rw [abs_of_nonneg (by linarith)]; linarith
              · rw [abs_of_neg hneg] at hz34; rw [abs_of_neg (by linarith)]; linarith
            have h2 : (1 / 4 : ℝ) ≤ |symModel ε η (q.1, w) 1| ^ 2 := by nlinarith
            rw [sq_abs] at h2; linarith
          have hz_sq : q.1 2 ^ 2 ≤ (13 / 16 : ℝ) ^ 2 := by
            rw [← sq_abs (q.1 2)]; nlinarith [abs_nonneg (q.1 2)]
          refine ⟨by nlinarith [sq_nonneg (symModel ε η (q.1, w) 0)],
            hsq_pert (q.1 0) (q.1 1) _ _ hx_le hy_le (by simpa [hc2] using hdiff 2) (by simpa [hc3] using hdiff 3) (by linarith)⟩
        · push Not at hz34
          by_cases hy34 : 3 / 4 ≤ |q.1 1|
          · have hz_sm : |q.1 2| < 23 / 32 := sphereS2_z_small_of_y_ge (by linarith)
            have hc0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero (by linarith : |q.1 2| ≤ 3 / 4)]
            have hm3 : (1 / 16 : ℝ) ≤ symModel ε η (q.1, w) 3 ^ 2 := by
              have hd3 := abs_le.mp (hdiff 3); rw [hc3] at hd3
              have h1 : (1 / 2 : ℝ) ≤ |symModel ε η (q.1, w) 3| := by
                rcases le_or_gt 0 (q.1 1) with hnn | hneg
                · rw [abs_of_nonneg hnn] at hy34; rw [abs_of_nonneg (by linarith)]; linarith
                · rw [abs_of_neg hneg] at hy34; rw [abs_of_neg (by linarith)]; linarith
              have h2 : (1 / 4 : ℝ) ≤ |symModel ε η (q.1, w) 3| ^ 2 := by nlinarith
              rw [sq_abs] at h2; linarith
            have hy_sq : q.1 1 ^ 2 ≤ (13 / 16 : ℝ) ^ 2 := by
              rw [← sq_abs (q.1 1)]; nlinarith [abs_nonneg (q.1 1)]
            refine ⟨hsq_pert (q.1 0) (q.1 2) _ _ hx_le hz_le (by simpa [hc0] using hdiff 0) (by simpa [hc1] using hdiff 1) (by linarith),
              by nlinarith [sq_nonneg (symModel ε η (q.1, w) 2)]⟩
          · push Not at hy34
            have hc0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero hz34.le]
            have hc2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero hy34.le]
            have hy_sq : q.1 1 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs (q.1 1)]; nlinarith only [hy34, abs_nonneg (q.1 1)]
            have hz_sq : q.1 2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs (q.1 2)]; nlinarith only [hz34, abs_nonneg (q.1 2)]
            exact ⟨hsq_pert (q.1 0) (q.1 2) _ _ hx_le hz_le (by simpa [hc0] using hdiff 0) (by simpa [hc1] using hdiff 1) (by linarith only [hsq, hy_sq]),
              hsq_pert (q.1 0) (q.1 1) _ _ hx_le hy_le (by simpa [hc2] using hdiff 2) (by simpa [hc3] using hdiff 3) (by linarith only [hsq, hz_sq])⟩

lemma swarmV5_symFlatMeridianB_mem_shield (p : StandardHandle) :
    symFlatMeridianB swarmV5SymEtaM p ∈ swarmW14SymShieldSet := by
  have hu := mem_closedBall_zero_iff.mp p.1.2
  have hv := mem_closedBall_zero_iff.mp p.2.2
  have hu0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 (0 : Fin 2)).trans hu)
  have hu1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 (1 : Fin 2)).trans hu)
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (1 : Fin 2)).trans hv)
  refine ⟨mem_closedBall_zero_iff.mpr ?_, Or.inl ?_⟩
  · have hsq : ‖symFlatMeridianB swarmV5SymEtaM p‖ ^ 2 ≤ 4 := by
      rw [symFlatMeridianB, norm_sq_toLp4]; unfold swarmV5SymEtaM
      nlinarith [hu0.1, hu0.2, hu1.1, hu1.2, hv0.1, hv0.2, hv1.1, hv1.2]
    nlinarith [norm_nonneg (symFlatMeridianB swarmV5SymEtaM p)]
  · simp only [symFlatMeridianB, swarmV5SymEtaM, WithLp.ofLp_toLp, Matrix.cons_val_zero]
    linarith [hv0.2]

lemma swarmV5_symFlatMeridianA_mem_shield (p : StandardHandle) :
    symFlatMeridianA swarmV5SymEtaM p ∈ swarmW14SymShieldSet := by
  have hu := mem_closedBall_zero_iff.mp p.1.2
  have hv := mem_closedBall_zero_iff.mp p.2.2
  have hu0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 (0 : Fin 2)).trans hu)
  have hu1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1 (1 : Fin 2)).trans hu)
  have hv0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans hv)
  have hv1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 (1 : Fin 2)).trans hv)
  refine ⟨mem_closedBall_zero_iff.mpr ?_, Or.inr (Or.inl ?_)⟩
  · have hsq : ‖symFlatMeridianA swarmV5SymEtaM p‖ ^ 2 ≤ 4 := by
      rw [symFlatMeridianA, norm_sq_toLp4]; unfold swarmV5SymEtaM
      nlinarith [hu0.1, hu0.2, hu1.1, hu1.2, hv0.1, hv0.2, hv1.1, hv1.2]
    nlinarith [norm_nonneg (symFlatMeridianA swarmV5SymEtaM p)]
  · simp only [symFlatMeridianA, swarmV5SymEtaM, WithLp.ofLp_toLp, Matrix.cons_val]
    linarith [hv0.2]

lemma swarmV5_symShield_norm_ge_quarter {z : Euc4} (hz : z ∈ swarmW14SymShieldSet) :
    (1 / 4 : ℝ) ≤ ‖z‖ := by
  have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs]
  have hge : (1 / 16 : ℝ) ≤ ‖z‖ ^ 2 := by
    rw [hsq]
    rcases hz.2 with h0 | h2 | ⟨h01, _⟩
    · nlinarith [sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    · nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 3)]
    · nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  nlinarith [norm_nonneg z]

/-- `(B.S3.pkg.CC.chart k).chart.scaledEmbed '' ball 0 2` is disjoint from
`(B.slipChart k).chart.scaledEmbed '' swarmW14SymShieldSet` (because `2/14 = 1/7 < 1/4`). -/
lemma swarmV5_corBall2_disj_symShield
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) :
    Disjoint ((B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2)
      ((B.slipChart k).chart.scaledEmbed '' swarmW14SymShieldSet) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ ⟨z, hz, hEq⟩
  rw [B.hcor_in_slip_small k w] at hEq
  have hw4 : (1 / 14 : ℝ) • w ∈ Metric.closedBall (0 : Euc4) 4 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := mem_ball_zero_iff.mp hw; linarith
  have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.closedBall_subset_closedBall (by norm_num) hz.1
  have hzw : z = (1 / 14 : ℝ) • w :=
    (B.slipChart k).chart.scaledEmbed_injOn (B.slipChart k).scale_four.le hz4 hw4 hEq
  have h1 := swarmV5_symShield_norm_ge_quarter hz
  rw [hzw, norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
  have := mem_ball_zero_iff.mp hw; linarith

/-- **Global Clearance of `swarmW14SymShieldSet` in `B.slipChart k`**:
Disjoint from ALL `body l`, ALL `puncture l`, ALL canonical raw meridians `meridianA/B l`,
and ALL `B.S3.S.outerCollar l`! -/
theorem swarmV5_symShield_global_clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k l : B.S3.S.κ) :
    Disjoint ((B.slipChart k).chart.scaledEmbed '' swarmW14SymShieldSet)
      ((B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (B.S3.pkg.lift l).punctureCap.disc.framing ∪
        Set.range (B.S3.pkg.lift l).meridianA.framing ∪
        Set.range (B.S3.pkg.lift l).meridianB.framing ∪
        Set.range (B.S3.S.outerCollar l).collarMap) := by
  have hsub_slip : (B.slipChart k).chart.scaledEmbed '' swarmW14SymShieldSet ⊆ (B.slipChart k).chart.imgBall := by
    rintro _ ⟨z, hz, rfl⟩
    exact (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
      ⟨z, Metric.closedBall_subset_closedBall (by norm_num) hz.1, rfl⟩
  have hcor_sub_slip : (B.S3.pkg.CC.chart l).chart.imgBall ⊆ (B.slipChart l).chart.imgBall := by
    rw [B.hcorner_chart_eq l, B.hslip_chart_eq l]
    exact B.B0.corner_imgBall_sub_slip (swarmV5ToF B l)
  have hmods_in_ball2 :
      (B.S3.pkg.lift l).model.toThickened.thickening ∪
        Set.range (B.S3.pkg.lift l).punctureCap.disc.framing ∪
        Set.range (B.S3.pkg.lift l).meridianA.framing ∪
        Set.range (B.S3.pkg.lift l).meridianB.framing ⊆
      (B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2 := by
    rintro y (((hb | hp) | hmA) | hmB)
    · rw [B.S3.pkg.lift_eq_canonical l] at hb
      rcases hb with ⟨z, hz, rfl⟩
      exact ⟨z, swarmModelStage_thickening_subset_ball2 hz, rfl⟩
    · rw [B.S3.pkg.lift_eq_canonical l] at hp
      rcases hp with ⟨p, rfl⟩
      exact ⟨_, swarmModelPunctureExt_mem_ball2 _, rfl⟩
    · exact (B.S3.pkg.lift l).meridianA_in_ball2 hmA
    · exact (B.S3.pkg.lift l).meridianB_in_ball2 hmB
  refine Disjoint.union_right ?_ (B.hslip_symShield_disj_col k l)
  by_cases hkl : k = l
  · subst hkl
    exact (swarmV5_corBall2_disj_symShield B k).symm.mono_right hmods_in_ball2
  · refine (B.hslip_pw hkl).mono hsub_slip ?_
    refine hmods_in_ball2.trans ?_
    exact ((Set.image_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
      ((B.S3.pkg.CC.chart l).chart.scaledEmbed_subset_imgBall (B.S3.pkg.CC.chart l).scale_four.le)).trans
      hcor_sub_slip

/-- Any `z ∈ closedBall 0 4` with `z ∉ PlaneA ∪ PlaneB` avoids `stage3WhitneyObstacle P B.S3.S.F'`
under `(B.slipChart k).chart.scaledEmbed`. -/
lemma swarmV5_slipChart_disj_obstacle_of_not_planes
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ)
    {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 4)
    (hA : z ∉ PlaneA) (hB : z ∉ PlaneB) :
    (B.slipChart k).chart.scaledEmbed z ∉ stage3WhitneyObstacle P B.S3.S.F' := fun hobs =>
  (B.hslip_clean k z hz hobs).elim hA hB

/-- Any `z ∈ closedBall 0 4` with `z 0 < 0 ∨ z 2 < 0` avoids ALL `B.S3.S.whitney l.core` under
`(B.slipChart k).chart.scaledEmbed` (both `l = k` and `l ≠ k`!). -/
lemma swarmV5_slipChart_neg_disj_whitney
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k l : B.S3.S.κ)
    {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 4)
    (hneg : z 0 < 0 ∨ z 2 < 0) :
    (B.slipChart k).chart.scaledEmbed z ∉ Set.range (B.S3.S.whitney l).core := by
  intro hw
  by_cases hkl : k = l
  · subst hkl
    have hmem := B.hslip_own_W_ball4 k ⟨hw, ⟨z, hz, rfl⟩⟩
    obtain ⟨w, ⟨hwQ, hw4⟩, hEq⟩ := hmem
    have hzw : w = z := (B.slipChart k).chart.scaledEmbed_injOn (B.slipChart k).scale_four.le hw4 hz hEq
    rw [hzw] at hwQ
    rcases hneg with h0 | h2
    · linarith [hwQ.1]
    · linarith [hwQ.2.2.1]
  · exact Set.disjoint_left.mp (B.hslip_for_W_disj k l hkl)
      ((B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le ⟨z, hz, rfl⟩) hw

/-- Pair-disc index transport: `(B.S3.S.whitneyPair k).firstDisc = (B.B0.B11.F.D.pair (swarmV5ToF B k)).firstDisc`. -/
lemma swarmV5_pair_firstDisc_eq
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) :
    (B.S3.S.whitneyPair k).firstDisc = (B.B0.B11.F.D.pair (swarmV5ToF B k)).firstDisc :=
  B.hpair_fst k

/-- Pair-disc index transport: `(B.S3.S.whitneyPair k).secondDisc = (B.B0.B11.F.D.pair (swarmV5ToF B k)).secondDisc`. -/
lemma swarmV5_pair_secondDisc_eq
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) :
    (B.S3.S.whitneyPair k).secondDisc = (B.B0.B11.F.D.pair (swarmV5ToF B k)).secondDisc :=
  B.hpair_snd k

end SlipShieldClearances

/-! ## Section 2: Exact Stereographic Loop Identity for `B.B0.B11.CF` -/

section CFLoopIdentity

private lemma swarmV5_sphereReflectTo_add (x₀ : SphereS2) (u v : Euc 3) :
    sphereReflectTo x₀ (u + v) = sphereReflectTo x₀ u + sphereReflectTo x₀ v := by
  unfold sphereReflectTo
  split_ifs with h
  · rfl
  · dsimp only; rw [inner_add_left, mul_add, add_div, add_smul]; abel

/-- Stereographic projection from `u₀` onto `u₀^⊥` in `ℝ³`. -/
private def swarmV5StereoProj3 (u₀ : SphereS2) (x : Euc 3) : Euc 3 :=
  (1 - inner ℝ x u₀.1)⁻¹ • (x - inner ℝ x u₀.1 • u₀.1)

private lemma swarmV5_stereoProj3_inj (u₀ : SphereS2) {x y : SphereS2}
    (hx : x ≠ u₀) (hy : y ≠ u₀)
    (hEq : swarmV5StereoProj3 u₀ x.1 = swarmV5StereoProj3 u₀ y.1) : x = y := by
  have h1m : ∀ z : SphereS2, z ≠ u₀ → 0 < 1 - inner ℝ z.1 u₀.1 := fun z hz => by
    have hnorm : ‖z.1 - u₀.1‖ ^ 2 = 2 * (1 - inner ℝ z.1 u₀.1) := by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp z.2, mem_sphere_zero_iff_norm.mp u₀.2]; ring
    have hpos : 0 < ‖z.1 - u₀.1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hz (Subtype.ext h))))
    linarith
  have hx_pos := h1m x hx; have hy_pos := h1m y hy
  have hnorm_sq : ∀ z : SphereS2, z ≠ u₀ →
      ‖swarmV5StereoProj3 u₀ z.1‖ ^ 2 = (1 + inner ℝ z.1 u₀.1) / (1 - inner ℝ z.1 u₀.1) := fun z hz => by
    have hpos := h1m z hz
    have hperp : ‖z.1 - inner ℝ z.1 u₀.1 • u₀.1‖ ^ 2 = 1 - (inner ℝ z.1 u₀.1) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2,
        mem_sphere_zero_iff_norm.mp u₀.2, inner_smul_right, mul_one, sq_abs]; ring
    dsimp only [swarmV5StereoProj3]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), mul_pow, hperp, inv_pow]
    field_simp [hpos.ne']; ring
  have hsq_eq : (1 + inner ℝ x.1 u₀.1) / (1 - inner ℝ x.1 u₀.1) =
      (1 + inner ℝ y.1 u₀.1) / (1 - inner ℝ y.1 u₀.1) := by
    rw [← hnorm_sq x hx, ← hnorm_sq y hy, hEq]
  have hinner : inner ℝ x.1 u₀.1 = inner ℝ y.1 u₀.1 := by
    rw [div_eq_div_iff hx_pos.ne' hy_pos.ne'] at hsq_eq; linarith
  have hmul := congrArg ((1 - inner ℝ x.1 u₀.1) • ·) hEq
  dsimp only [swarmV5StereoProj3] at hmul
  rw [hinner, smul_smul, smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul, one_smul] at hmul
  exact Subtype.ext (by have := congrArg (· + inner ℝ y.1 u₀.1 • u₀.1) hmul; simpa [hinner] using this)

private lemma swarmV5_stereoProj3_w10 (u₀ : SphereS2) (w : Euc 2) :
    swarmV5StereoProj3 u₀ (swarmW10StereoAtInv u₀ w).1 =
      sphereReflectTo u₀ (WithLp.toLp 2 ![w 0, w 1, 0]) := by
  have hden := stereoDenom_pos w
  set c : ℝ := inner ℝ (swarmW10StereoAtInv u₀ w).1 u₀.1
  have hin : c = (w 0 ^ 2 + w 1 ^ 2 - 1) / stereoDenom w := by
    change inner ℝ (sphereReflectTo u₀ (sphereS2HemisphereMinus w)) u₀.1 = _
    rw [← sphereReflectTo_northPole u₀, sphereReflectTo_inner]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      northPoleS2, sphereS2HemisphereMinus]
  have h1m : 1 - c = 2 / stereoDenom w := by
    rw [hin]; unfold stereoDenom; field_simp [hden.ne']; ring
  have hsub : (swarmW10StereoAtInv u₀ w).1 - c • u₀.1 =
      (2 / stereoDenom w) • sphereReflectTo u₀ (WithLp.toLp 2 ![w 0, w 1, 0]) := by
    change sphereReflectTo u₀ (sphereS2HemisphereMinus w) - c • u₀.1 = _
    rw [← sphereReflectTo_northPole u₀, ← sphereReflectTo_smul, ← sphereReflectTo_smul]
    have hdiff : sphereReflectTo u₀ (sphereS2HemisphereMinus w) -
        sphereReflectTo u₀ (c • northPoleS2.1) =
        sphereReflectTo u₀ (sphereS2HemisphereMinus w - c • northPoleS2.1) := by
      have := swarmV5_sphereReflectTo_add u₀
        (sphereS2HemisphereMinus w - c • northPoleS2.1) (c • northPoleS2.1)
      rw [sub_add_cancel] at this; rw [this, add_sub_cancel_right]
    rw [hdiff]; congr 1
    ext i; fin_cases i
    · change (2 * w 0) / stereoDenom w - c * 0 = (2 / stereoDenom w) * w 0; ring
    · change (2 * w 1) / stereoDenom w - c * 0 = (2 / stereoDenom w) * w 1; ring
    · change (w 0 ^ 2 + w 1 ^ 2 - 1) / stereoDenom w - c * 1 = (2 / stereoDenom w) * 0
      rw [hin]; ring
  dsimp only [swarmV5StereoProj3]
  change (1 - c)⁻¹ • ((swarmW10StereoAtInv u₀ w).1 - c • u₀.1) = _
  rw [h1m, hsub, smul_smul, inv_mul_cancel₀ (div_ne_zero (by norm_num) hden.ne'), one_smul]

private lemma swarmV5_stereoProj3_w09 (u₀ : SphereS2) (w : Euc 2) :
    swarmV5StereoProj3 u₀ (swarmW09B_sphereChart u₀ w).1 =
      sphereReflectTo (swarmW09B_sphereAntipode u₀) (WithLp.toLp 2 ![w 0, w 1, 0]) := by
  have hden := stereoDenom_pos w
  have ha_eq : u₀.1 = -(swarmW09B_sphereAntipode u₀).1 := by simp [swarmW09B_sphereAntipode]
  set c : ℝ := inner ℝ (swarmW09B_sphereChart u₀ w).1 u₀.1
  have hin : c = (w 0 ^ 2 + w 1 ^ 2 - 1) / stereoDenom w := by
    change inner ℝ (sphereReflectTo (swarmW09B_sphereAntipode u₀) (sphereS2HemispherePlus w)) u₀.1 = _
    rw [ha_eq, inner_neg_right, ← sphereReflectTo_northPole (swarmW09B_sphereAntipode u₀), sphereReflectTo_inner]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      northPoleS2, sphereS2HemispherePlus, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h1m : 1 - c = 2 / stereoDenom w := by
    rw [hin]; unfold stereoDenom; field_simp [hden.ne']; ring
  have hsub : (swarmW09B_sphereChart u₀ w).1 - c • u₀.1 =
      (2 / stereoDenom w) • sphereReflectTo (swarmW09B_sphereAntipode u₀) (WithLp.toLp 2 ![w 0, w 1, 0]) := by
    change sphereReflectTo (swarmW09B_sphereAntipode u₀) (sphereS2HemispherePlus w) - c • u₀.1 = _
    rw [ha_eq, smul_neg, sub_neg_eq_add, ← sphereReflectTo_northPole (swarmW09B_sphereAntipode u₀),
      ← sphereReflectTo_smul, ← sphereReflectTo_smul, ← swarmV5_sphereReflectTo_add]
    congr 1; ext i; fin_cases i
    · change (2 * w 0) / stereoDenom w + c * 0 = (2 / stereoDenom w) * w 0; ring
    · change (2 * w 1) / stereoDenom w + c * 0 = (2 / stereoDenom w) * w 1; ring
    · change (1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w + c * 1 = (2 / stereoDenom w) * 0
      rw [hin]; ring
  dsimp only [swarmV5StereoProj3]
  change (1 - c)⁻¹ • ((swarmW09B_sphereChart u₀ w).1 - c • u₀.1) = _
  rw [h1m, hsub, smul_smul, inv_mul_cancel₀ (div_ne_zero (by norm_num) hden.ne'), one_smul]

/-- **Exact Pointwise Identity**: `swarmW11PuncSpherePath` and `swarmW10StereoAtInv ∘ seg` are
IDENTICAL pointwise on `[0, 1]`! -/
lemma swarmV5_puncSpherePath_eq_stereoSeg (u₀ a b : SphereS2) (ha : a ≠ u₀) (hb : b ≠ u₀)
    (t : Set.Icc (0 : ℝ) 1) :
    swarmW11PuncSpherePath u₀ a b t =
      swarmW10StereoAtInv u₀ ((1 - t.1) • swarmW10StereoAt u₀ a + t.1 • swarmW10StereoAt u₀ b) := by
  apply swarmV5_stereoProj3_inj u₀ (swarmW11PuncSpherePath_ne_pole u₀ a b t) (swarmW10_stereoAtInv_ne u₀ _)
  have hlin : ∀ (R : Euc 3 → Euc 3), (∀ x y, R (x + y) = R x + R y) → (∀ (c : ℝ) (x : Euc 3), R (c • x) = c • R x) →
      ∀ (w₁ w₂ : Euc 2),
        R (WithLp.toLp 2 ![((1 - t.1) • w₁ + t.1 • w₂) 0, ((1 - t.1) • w₁ + t.1 • w₂) 1, 0]) =
        (1 - t.1) • R (WithLp.toLp 2 ![w₁ 0, w₁ 1, 0]) + t.1 • R (WithLp.toLp 2 ![w₂ 0, w₂ 1, 0]) := by
    intro R hadd hsmul w₁ w₂
    have heq : (WithLp.toLp 2 ![((1 - t.1) • w₁ + t.1 • w₂) 0, ((1 - t.1) • w₁ + t.1 • w₂) 1, 0] : Euc 3) =
        (1 - t.1) • WithLp.toLp 2 ![w₁ 0, w₁ 1, 0] + t.1 • WithLp.toLp 2 ![w₂ 0, w₂ 1, 0] := by
      ext i; fin_cases i <;> simp
    rw [heq, hadd, hsmul, hsmul]
  change swarmV5StereoProj3 u₀ (swarmW09B_sphereChart u₀
    ((1 - t.1) • swarmW09B_sphereChartInv u₀ a + t.1 • swarmW09B_sphereChartInv u₀ b)).1 = _
  rw [swarmV5_stereoProj3_w09, swarmV5_stereoProj3_w10,
    hlin _ (swarmV5_sphereReflectTo_add _) (sphereReflectTo_smul _),
    hlin _ (swarmV5_sphereReflectTo_add _) (sphereReflectTo_smul _),
    ← swarmV5_stereoProj3_w09, ← swarmV5_stereoProj3_w09,
    ← swarmV5_stereoProj3_w10, ← swarmV5_stereoProj3_w10,
    swarmW09B_sphereChart_inv_right u₀ ha, swarmW09B_sphereChart_inv_right u₀ hb,
    swarmW10_stereoAt_right_inv u₀ ha, swarmW10_stereoAt_right_inv u₀ hb]

/-- Boundary of `CF.fill_ne` equals `swarmW10SphereSegLoop` verbatim! -/
lemma swarmV5_CF_fill_ne_bdy_eq_sphereSegLoop
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (CF : SwarmW11CanonicalGFillings A) (i j : ι) (hij : i ≠ j)
    (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}) (z : BoundaryS1) :
    CF.fill_ne i j hij p (boundaryS1ToD2 z) =
      swarmW10SphereSegLoop (A.G i) (A.G j) (CF.u₀ i) (CF.u₀ j)
        p.1.1 (CF.inv_ne i j hij p).1.1 p.1.2 (CF.inv_ne i j hij p).1.2
        p.2 (CF.inv_ne i j hij p).2
        (CF.ne_u₀_of_G_inter i j _ _ (by simp [hij]) p.2).1
        (CF.ne_u₀_of_G_inter i j _ _ (by simp [hij]) (CF.inv_ne i j hij p).2).1
        (CF.ne_u₀_of_G_inter i j _ _ (by simp [hij]) p.2).2
        (CF.ne_u₀_of_G_inter i j _ _ (by simp [hij]) (CF.inv_ne i j hij p).2).2 z := by
  rw [CF.fill_ne_bdry i j hij p z]
  have hp := CF.ne_u₀_of_G_inter i j p.1.1 p.1.2 (by simp [hij]) p.2
  have hq := CF.ne_u₀_of_G_inter i j (CF.inv_ne i j hij p).1.1 (CF.inv_ne i j hij p).1.2 (by simp [hij]) (CF.inv_ne i j hij p).2
  change (if 0 ≤ (z : Euc 2) 1 then _ else _) = (if 0 ≤ (z : Euc 2) 1 then _ else _)
  split_ifs
  · exact congrArg (A.G i).core (swarmV5_puncSpherePath_eq_stereoSeg _ _ _ hp.1 hq.1 _)
  · exact congrArg (A.G j).core (swarmV5_puncSpherePath_eq_stereoSeg _ _ _ hp.2 hq.2 _)

/-- Boundary of `CF.fill_self` equals `swarmW10SphereSegLoop` verbatim! -/
lemma swarmV5_CF_fill_self_bdy_eq_sphereSegLoop
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (CF : SwarmW11CanonicalGFillings A) (i : ι)
    (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}) (z : BoundaryS1) :
    CF.fill_self i p (boundaryS1ToD2 z) =
      swarmW10SphereSegLoop (A.G i) (A.G i) (CF.u₀ i) (CF.u₀ i)
        p.1.1 (CF.inv_self i p).1.1 p.1.2 (CF.inv_self i p).1.2
        p.2.2 (CF.inv_self i p).2.2
        (CF.ne_u₀_of_G_inter i i _ _ (by simp [p.2.1]) p.2.2).1
        (CF.ne_u₀_of_G_inter i i _ _ (by simp [(CF.inv_self i p).2.1]) (CF.inv_self i p).2.2).1
        (CF.ne_u₀_of_G_inter i i _ _ (by simp [p.2.1]) p.2.2).2
        (CF.ne_u₀_of_G_inter i i _ _ (by simp [(CF.inv_self i p).2.1]) (CF.inv_self i p).2.2).2 z := by
  rw [CF.fill_self_bdry i p z]
  have hp := CF.ne_u₀_of_G_inter i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2
  have hq := CF.ne_u₀_of_G_inter i i (CF.inv_self i p).1.1 (CF.inv_self i p).1.2
    (by simp [(CF.inv_self i p).2.1]) (CF.inv_self i p).2.2
  change (if 0 ≤ (z : Euc 2) 1 then _ else _) = (if 0 ≤ (z : Euc 2) 1 then _ else _)
  split_ifs
  · exact congrArg (A.G i).core (swarmV5_puncSpherePath_eq_stereoSeg _ _ _ hp.1 hq.1 _)
  · exact congrArg (A.G i).core (swarmV5_puncSpherePath_eq_stereoSeg _ _ _ hp.2 hq.2 _)

end CFLoopIdentity

/-! ## Section 3: Fine-Scale Envelope (`swarmV5Env`) & 3-Layer Star-Union Control Budget -/

section FineScaleEnvelope

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Open `p1aPreparedCassonRadius`-small neighborhoods `U_F i ⊇ Set.range (A.F i).core`
(locally finite via anchored carrier propagation). -/
lemma swarmV5_exists_fine_F_nbhd
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ U_F : ι → Set M,
      (∀ i, IsOpen (U_F i)) ∧
      (∀ i, Set.range (A.F i).core ⊆ U_F i) ∧
      (∀ i, HasControlDiameter r (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)) (U_F i)) ∧
      LocallyFinite U_F := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hex : ∀ i : ι, ∃ ρ : ℝ, 0 < ρ ∧
      HasControlDiameter r (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))
        (Metric.thickening ρ (Set.range (A.F i).core)) := fun i =>
    swarmW10_hasControlDiameter_thickening_of_compact P.continuous_r
      (isCompact_range (A.F i).core.continuous)
      ((A.F_small i).mono (A.F i).range_core_subset)
  choose ρ hρ_pos hρ_sm using hex
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine ⟨fun i => Metric.thickening (ρ i) (Set.range (A.F i).core),
    fun _ => Metric.isOpen_thickening,
    fun i => Metric.self_subset_thickening (hρ_pos i) _,
    hρ_sm, ?_⟩
  refine stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
    (B := fun i => Set.range (A.F i).framing) (A.FG_lf.subset fun _ => Set.subset_union_left)
    (fun i => ⟨(A.F i).core ⟨0, mem_closedBall_self zero_le_one⟩,
      (A.F i).range_core_subset ⟨_, rfl⟩,
      Metric.self_subset_thickening (hρ_pos i) _ ⟨_, rfl⟩⟩) _ hρ_sm

/-- Canonical `p1aFineStage3Radius`-small envelope at corner `k` covering `B.B0.B11.F.N`,
`B.slipChart k.imgBall`, both `U_F`, and both `A.G` framings. -/
def swarmV5Env
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (U_F : ι → Set M) (k : B.S3.S.κ) : Set M :=
  B.B0.B11.F.N (swarmV5ToF B k) ∪
    (U_F (B.S3.S.whitneyPair k).firstDisc ∪ Set.range (A.G (B.S3.S.whitneyPair k).firstDisc).framing) ∪
    (U_F (B.S3.S.whitneyPair k).secondDisc ∪ Set.range (A.G (B.S3.S.whitneyPair k).secondDisc).framing)

lemma swarmV5_slipImgBall_subset_env
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) (U_F : ι → Set M) (k : B.S3.S.κ) :
    (B.slipChart k).chart.imgBall ⊆ swarmV5Env B U_F k := by
  intro m hm
  rw [B.hslip_chart_eq k] at hm
  exact Or.inl (Or.inl (interior_subset
    (B.B0.B11.corner_imgBall_sub_N (swarmV5ToF B k) (B.B0.slip_imgBall_sub_B11_img (swarmV5ToF B k) hm))))

lemma swarmV5Env_fine_small
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) {U_F : ι → Set M}
    (hUF_sub : ∀ i, Set.range (A.F i).core ⊆ U_F i)
    (hUF_sm : ∀ i, HasControlDiameter r (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)) (U_F i))
    (k : B.S3.S.κ) :
    HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill)) (swarmV5Env B U_F k) := by
  let δ := stage4PieceRadius_A3 η_fill
  have hFG_sm : ∀ i : ι, HasControlDiameter r (p1aPreparedDiscWhitneyRadius δ)
      (U_F i ∪ Set.range (A.G i).framing) := fun i => by
    have hle_c : ∀ t, p1aPreparedCassonRadius δ t ≤
        chainControlRadius (stage3WhitneyLoopRadius (p1aPreparedDiscWhitneyRadius δ)) 3 (by omega) t :=
      fun t => chainControlRadius_le_self _ (by omega) t
    have hst := hasControlDiameter_star_union (ι := Unit)
      (hasControlDiameter_mono_radius hle_c (hUF_sm i))
      (fun _ => hasControlDiameter_mono_radius hle_c (A.G_small i))
      (fun _ => by
        obtain ⟨x, u, h⟩ := A.diag i
        exact ⟨(A.G i).core u, hUF_sub i ⟨x, h⟩, (A.G i).range_core_subset ⟨u, rfl⟩⟩)
    exact hasControlDiameter_mono_radius (stage3WhitneyLoopRadius_le_self _)
      (hst.mono (by rintro m (h | h); exact Or.inl h; exact Or.inr (mem_iUnion.mpr ⟨(), h⟩)))
  have hN_sm : HasControlDiameter r (p1aPreparedDiscWhitneyRadius δ) (B.B0.B11.F.N (swarmV5ToF B k)) :=
    hasControlDiameter_mono_radius (stage3WhitneyLoopRadius_le_self _) (B.B0.B11.F.N_small (swarmV5ToF B k))
  let pet : Bool → Set M := fun b =>
    if b then U_F (B.S3.S.whitneyPair k).firstDisc ∪ Set.range (A.G (B.S3.S.whitneyPair k).firstDisc).framing
    else U_F (B.S3.S.whitneyPair k).secondDisc ∪ Set.range (A.G (B.S3.S.whitneyPair k).secondDisc).framing
  have hmeet : ∀ b : Bool, (B.B0.B11.F.N (swarmV5ToF B k) ∩ pet b).Nonempty := fun b => by
    have hpt_N : (B.B0.B11.cornerChart (swarmV5ToF B k)).chart.scaledEmbed 0 ∈
        B.B0.B11.F.N (swarmV5ToF B k) :=
      interior_subset (B.B0.B11.corner_imgBall_sub_N (swarmV5ToF B k)
        ((B.B0.B11.cornerChart (swarmV5ToF B k)).chart.scaledEmbed_subset_imgBall
          (B.B0.B11.cornerChart (swarmV5ToF B k)).scale_four.le ⟨0, mem_closedBall_self (by norm_num), rfl⟩))
    cases b
    · obtain ⟨y, hy⟩ := B.B0.B11.corner_planeB_ball4 (swarmV5ToF B k) 0 (mem_closedBall_self (by norm_num)) ⟨rfl, rfl⟩
      refine ⟨_, hpt_N, Or.inl (hUF_sub _ ⟨y, ?_⟩)⟩
      rw [swarmV5_pair_secondDisc_eq B k]; exact hy
    · obtain ⟨y, hy⟩ := B.B0.B11.corner_planeA_ball4 (swarmV5ToF B k) 0 (mem_closedBall_self (by norm_num)) ⟨rfl, rfl⟩
      refine ⟨_, hpt_N, Or.inl (hUF_sub _ ⟨y, ?_⟩)⟩
      rw [swarmV5_pair_firstDisc_eq B k]; exact hy
  have hstar : HasControlDiameter r (p1aFineStage3Radius δ)
      (B.B0.B11.F.N (swarmV5ToF B k) ∪ ⋃ b : Bool, pet b) :=
    hasControlDiameter_star_union hN_sm (fun b => by cases b <;> exact hFG_sm _) hmeet
  refine hstar.mono ?_
  rintro m ((h | h) | h)
  · exact Or.inl h
  · exact Or.inr (mem_iUnion.mpr ⟨true, h⟩)
  · exact Or.inr (mem_iUnion.mpr ⟨false, h⟩)

lemma swarmV5Env_locallyFinite
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B : SwarmW14FineStage3Bundle η_fill P A) {U_F : ι → Set M}
    (hUF_sub : ∀ i, Set.range (A.F i).core ⊆ U_F i)
    (hUF_sm : ∀ i, HasControlDiameter r (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)) (U_F i)) :
    LocallyFinite (swarmV5Env B U_F) := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
    (B := fun k => (B.slipChart k).chart.imgBall) B.hslip_lf
    (fun k => ⟨(B.slipChart k).chart.scaledEmbed 0,
      (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
        ⟨0, mem_closedBall_self (by norm_num), rfl⟩,
      swarmV5_slipImgBall_subset_env B U_F k
        ((B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
          ⟨0, mem_closedBall_self (by norm_num), rfl⟩)⟩)
    (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))
    (swarmV5Env_fine_small B hUF_sub hUF_sm)

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **3-Layer Star-Union Budget**:
Given `p1aFineStage3Radius δ`-small base pieces (`W_l` and `env k`),
1. `W_l' ⊆ W_l ∪ ⋃_{k ∈ I_l} env k` has radius `chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius δ)) 3 ≤ δ`,
2. `W_l' ∪ env l` (meeting at `q_sym l`) has radius `p1aRebasedOuterRadius δ ≤ chainControlRadius δ 3`,
3. `env k ∪ ⋃_{l ∈ J_k} (W_l' ∪ env l)` has radius `δ = stage4PieceRadius_A3 η_fill`! -/
lemma swarmV5_three_layer_star_budget
    {δ : ControlRadius} {X Y : Set M} {ι₁ : Type*} {E₁ : ι₁ → Set M}
    (hX : HasControlDiameter r (p1aFineStage3Radius δ) X)
    (hE₁ : ∀ a, HasControlDiameter r (p1aFineStage3Radius δ) (E₁ a))
    (hM₁ : ∀ a, (X ∩ E₁ a).Nonempty)
    (hY_sub : Y ⊆ X ∪ ⋃ a, E₁ a) :
    HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius δ)) 3 (by omega)) Y ∧
    HasControlDiameter r δ Y := by
  have h1 : HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius δ)) 3 (by omega)) Y :=
    (hasControlDiameter_star_union hX hE₁ hM₁).mono hY_sub
  have hle : ∀ t, chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius δ)) 3 (by omega) t ≤ δ t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans
      ((gropeHeightRaisingRadius_le_self _ t).trans
        ((chainControlRadius_le_self _ (by omega) t).trans
          ((chainControlRadius_le_self _ (by omega) t).trans
            (chainControlRadius_le_self _ (by omega) t))))
  exact ⟨h1, hasControlDiameter_mono_radius hle h1⟩

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma swarmV5_cap_star_budget
    {δ : ControlRadius} {Env_k : Set M} {ι₂ : Type*} {W' Env' : ι₂ → Set M}
    (hEnvk : HasControlDiameter r (p1aFineStage3Radius δ) Env_k)
    (hW' : ∀ a, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius δ)) 3 (by omega)) (W' a))
    (hEnv' : ∀ a, HasControlDiameter r (p1aFineStage3Radius δ) (Env' a))
    (hMeet_l : ∀ a, (W' a ∩ Env' a).Nonempty)
    (hMeet_k : ∀ a, (Env_k ∩ (W' a ∪ Env' a)).Nonempty) :
    HasControlDiameter r δ (Env_k ∪ ⋃ a, (W' a ∪ Env' a)) := by
  have hfine_le_mid : ∀ t, p1aFineStage3Radius δ t ≤
      chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius δ)) 3 (by omega) t :=
    fun t => chainControlRadius_le_self _ (by omega) t
  have hgrope_le_c3 : ∀ t, gropeHeightRaisingRadius (p1aRebasedOuterRadius δ) t ≤
      chainControlRadius δ 3 (by omega) t := fun t =>
    (gropeHeightRaisingRadius_le_self _ t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  have hEnvk_c3 : HasControlDiameter r (chainControlRadius δ 3 (by omega)) Env_k :=
    hasControlDiameter_mono_radius (fun t => (hfine_le_mid t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans (hgrope_le_c3 t))) hEnvk
  have hPet : ∀ a, HasControlDiameter r (chainControlRadius δ 3 (by omega)) (W' a ∪ Env' a) := fun a => by
    have hst := hasControlDiameter_star_union (ι := Unit) (hW' a)
      (fun _ => hasControlDiameter_mono_radius hfine_le_mid (hEnv' a)) (fun _ => hMeet_l a)
    exact hasControlDiameter_mono_radius hgrope_le_c3
      (hst.mono (by rintro m (h | h); exact Or.inl h; exact Or.inr (mem_iUnion.mpr ⟨(), h⟩)))
  exact hasControlDiameter_star_union hEnvk_c3 hPet hMeet_k

end FineScaleEnvelope

end Poincare4DModern.Core
