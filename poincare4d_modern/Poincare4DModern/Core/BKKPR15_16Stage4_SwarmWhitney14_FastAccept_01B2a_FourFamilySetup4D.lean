import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney14_FastAccept_01A_SymShieldAndGenericTools4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney14_FastAccept_01B1_CleanWOffGdp4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney10B1_SubdiscPipeAndPush4D

/-!
# SwarmWhitney14 FastAccept 01B2a: Four-Family Raw Meridians, Symmetric Model Outer Shield,
# & Public Clause-6 Inner-Cap Pairing Engines

Modular setup layer for `01B2b_FourFamilyStage1Meridians4D`:
1. **Section 1 — Parameter-Independent Symmetric Model Outer Shield (`swarmW14SymModelOuterSet`)**:
   - Compact set inside `swarmW14SymShieldSet` strictly avoiding `PlaneA ∪ PlaneB`, containing
     `symModel ε η (q, w)` for ALL `0 < ε ≤ 1/4`, `0 ≤ η ≤ 1/64`, and ALL `q : SphereS2`
     outside the two cap tubes `{symRadSqB ≤ 1/128}` and `{symRadSqA ≤ 1/128}`.
2. **Section 2 — Unified Four-Family Raw Meridian Index (`S.κ × Bool × Bool`)**:
   - Indexes `(k, isSym, isB)` covering corner A/B (`isSym = false`) and symmetric flat A/B
     (`isSym = true`), proving pairwise disjointness, `slipChart.imgBall` containment,
     Whitney/collar clearances, and unique transverse sheet hits avoiding all strip ellipses.
3. **Section 3 — Public Clause-6 Inner-Cap Transversality & Filling Engines**:
   - `swarmW14_clause6_distinct` & `swarmW14_clause6_self`: transfers `G'–G'` core stability
     and upgraded `whitneySegLoop` fillings to ANY pair of inner-capped meridian discs.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Parameter-Independent Symmetric Model Outer Shield -/

section SymModelOuterShield

/-- Compact, `(ε, η)`-independent region inside `swarmW14SymShieldSet` strictly avoiding
`PlaneA ∪ PlaneB`, containing every non-cap-tube point of `symModel ε η`. -/
def swarmW14SymModelOuterSet : Set Euc4 :=
  swarmW14SymShieldSet ∩
    {z : Euc4 | (1 / 256 : ℝ) ≤ z 0 ^ 2 + z 1 ^ 2 ∧ (1 / 256 : ℝ) ≤ z 2 ^ 2 + z 3 ^ 2}

lemma swarmW14_symModelOuterSet_sub_shield :
    swarmW14SymModelOuterSet ⊆ swarmW14SymShieldSet :=
  Set.inter_subset_left

lemma swarmW14_symModelOuterSet_disj_planes :
    Disjoint swarmW14SymModelOuterSet (PlaneA ∪ PlaneB) := by
  rw [Set.disjoint_left]
  rintro z ⟨_, h1, h2⟩ (hA | hB)
  · rw [hA.1, hA.2] at h2; norm_num at h2
  · rw [hB.1, hB.2] at h1; norm_num at h1

lemma swarmW14_isCompact_symModelOuterSet : IsCompact swarmW14SymModelOuterSet := by
  have hcl_sh : IsClosed swarmW14SymShieldSet := by
    unfold swarmW14SymShieldSet
    have hc0 : Continuous (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    have hc1 : Continuous (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    have hc2 : Continuous (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    have hc3 : Continuous (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
    refine isClosed_closedBall.inter ((isClosed_le hc0 continuous_const).union
      ((isClosed_le hc2 continuous_const).union
        ((isClosed_le continuous_const ((hc0.pow 2).add (hc1.pow 2))).inter
          (isClosed_le continuous_const ((hc2.pow 2).add (hc3.pow 2))))))
  have hcl_out : IsClosed {z : Euc4 | (1 / 256 : ℝ) ≤ z 0 ^ 2 + z 1 ^ 2 ∧ (1 / 256 : ℝ) ≤ z 2 ^ 2 + z 3 ^ 2} := by
    have hc0 : Continuous (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    have hc1 : Continuous (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
    have hc2 : Continuous (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous
    have hc3 : Continuous (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous
    exact (isClosed_le continuous_const ((hc0.pow 2).add (hc1.pow 2))).inter
      (isClosed_le continuous_const ((hc2.pow 2).add (hc3.pow 2)))
  exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset (hcl_sh.inter hcl_out)
    (Set.inter_subset_left.trans Set.inter_subset_left)

private lemma swarmW14_symModel_diff_le {ε η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 64)
    (q : SphereS2) (w : ClosedD2) (j : Fin 4) :
    |symModel ε η (q.1, w.1) j - symCore ε q.1 j| ≤ 3 / 64 := by
  have hsq := sphereS2_coord_sq_sum q
  have hw := mem_closedBall_zero_iff.mp w.2
  have hw0 : |w.1 0| ≤ 1 := (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw
  have hw1 : |w.1 1| ≤ 1 := (PiLp.norm_apply_le w.1 (1 : Fin 2)).trans hw
  have hq0_abs : |q.1 0| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith only [hsq, sq_nonneg (q.1 1), sq_nonneg (q.1 2)])
  have hq1_abs : |q.1 1| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith only [hsq, sq_nonneg (q.1 0), sq_nonneg (q.1 2)])
  have hq2_abs : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith only [hsq, sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
  have hbn1 := symBn_bounds (q.1 1)
  have hbn2 := symBn_bounds (q.1 2)
  have hsum_le : symBn (q.1 2) + symBn (q.1 1) ≤ 1 := by
    by_cases hzm : 23 / 32 ≤ |q.1 2|
    · rw [symBn_eq_zero (sphereS2_y_small_of_z_ge hzm).le]; linarith only [hbn2.2]
    · push Not at hzm; rw [symBn_eq_zero hzm.le]; linarith only [hbn1.2]
  have hsum_abs : |1 - symBn (q.1 2) - symBn (q.1 1)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith only [hbn1.1, hbn2.1, hsum_le]
  have hN1_le : |symN1 q.1 j| ≤ 2 := by
    fin_cases j
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 0| ≤ 2
      rw [abs_mul]; nlinarith only [hsum_abs, hq0_abs, abs_nonneg (1 - symBn (q.1 2) - symBn (q.1 1)), abs_nonneg (q.1 0)]
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 2 + symBn (q.1 2) * symSign (q.1 2)| ≤ 2
      calc _ ≤ |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 2| + |symBn (q.1 2) * symSign (q.1 2)| := abs_add_le _ _
        _ = |1 - symBn (q.1 2) - symBn (q.1 1)| * |q.1 2| + symBn (q.1 2) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hbn2.1, abs_symSign, mul_one]
        _ ≤ 1 * 1 + 1 := by
            nlinarith only [hsum_abs, hq2_abs, hbn2.2, abs_nonneg (1 - symBn (q.1 2) - symBn (q.1 1)), abs_nonneg (q.1 2)]
        _ = 2 := by ring
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 0| ≤ 2
      rw [abs_mul]; nlinarith only [hsum_abs, hq0_abs, abs_nonneg (1 - symBn (q.1 2) - symBn (q.1 1)), abs_nonneg (q.1 0)]
    · change |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 1 + symBn (q.1 1) * symSign (q.1 1)| ≤ 2
      calc _ ≤ |(1 - symBn (q.1 2) - symBn (q.1 1)) * q.1 1| + |symBn (q.1 1) * symSign (q.1 1)| := abs_add_le _ _
        _ = |1 - symBn (q.1 2) - symBn (q.1 1)| * |q.1 1| + symBn (q.1 1) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hbn1.1, abs_symSign, mul_one]
        _ ≤ 1 * 1 + 1 := by
            nlinarith only [hsum_abs, hq1_abs, hbn1.2, abs_nonneg (1 - symBn (q.1 2) - symBn (q.1 1)), abs_nonneg (q.1 1)]
        _ = 2 := by ring
  have hN2_le : |symN2 q.1 j| ≤ 1 := by
    fin_cases j
    · change |1 - symBn (q.1 1)| ≤ 1; rw [abs_le]; constructor <;> linarith only [hbn1.1, hbn1.2]
    · change |(0 : ℝ)| ≤ 1; norm_num
    · change |-(1 - symBn (q.1 2))| ≤ 1; rw [abs_neg, abs_le]; constructor <;> linarith only [hbn2.1, hbn2.2]
    · change |(0 : ℝ)| ≤ 1; norm_num
  have heq : symModel ε η (q.1, w.1) j - symCore ε q.1 j =
      (η * w.1 0) * symN2 q.1 j + (η * w.1 1) * symN1 q.1 j := by simp [symModel]; ring
  rw [heq]
  calc _ ≤ |(η * w.1 0) * symN2 q.1 j| + |(η * w.1 1) * symN1 q.1 j| := abs_add_le _ _
    _ = η * |w.1 0| * |symN2 q.1 j| + η * |w.1 1| * |symN1 q.1 j| := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hη0]
    _ ≤ (1 / 64) * 1 * 1 + (1 / 64) * 1 * 2 := by
        have ha : η * |w.1 0| ≤ 1 / 64 := by nlinarith only [hη0, hη1, hw0, abs_nonneg (w.1 0)]
        have hb : η * |w.1 1| ≤ 1 / 64 := by nlinarith only [hη0, hη1, hw1, abs_nonneg (w.1 1)]
        have ha0 : 0 ≤ η * |w.1 0| := mul_nonneg hη0 (abs_nonneg _)
        have hb0 : 0 ≤ η * |w.1 1| := mul_nonneg hη0 (abs_nonneg _)
        nlinarith only [ha, hb, ha0, hb0, abs_nonneg (symN2 q.1 j), abs_nonneg (symN1 q.1 j), hN2_le, hN1_le]
    _ = 3 / 64 := by ring

lemma swarmW14_symModel_mem_outerSet {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 64) (q : SphereS2) (w : ClosedD2)
    (hB : 1 / 128 < symRadSqB q.1) (hA : 1 / 128 < symRadSqA q.1) :
    symModel ε η (q.1, w.1) ∈ swarmW14SymModelOuterSet := by
  have hsh := swarmW14_symModel_mem_shield hε0 hε1 hη0 hη1 q w
  refine ⟨hsh, ?_⟩
  have hsq := sphereS2_coord_sq_sum q
  have hw := mem_closedBall_zero_iff.mp w.2
  have hw0 : |w.1 0| ≤ 1 := (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans hw
  by_cases h2 : 13 / 16 ≤ |q.1 2|
  · have hy : |q.1 1| < 23 / 32 := sphereS2_y_small_of_z_ge (by linarith)
    have hbn2 : symBn (q.1 2) = 1 := symBn_eq_one (by linarith)
    have hbn1 : symBn (q.1 1) = 0 := symBn_eq_zero hy.le
    have hb12 : symB1 (q.1 2) = 1 := symB1_eq_one h2
    have hb11 : symB1 (q.1 1) = 0 := symB1_eq_zero (by linarith)
    have hb21 : symB2 (q.1 1) = 0 := symB2_eq_zero (by linarith)
    have hm0 : symModel ε η (q.1, w.1) 0 = -1 + η * w.1 0 := by
      simp [symModel, symCore, symN1, symN2, hbn2, hbn1, hb12]
    have hm2 : symModel ε η (q.1, w.1) 2 = q.1 0 := by
      simp [symModel, symCore, symN1, symN2, hbn2, hbn1, hb11]
    have hm3 : symModel ε η (q.1, w.1) 3 = q.1 1 := by
      simp [symModel, symCore, symN1, symN2, hbn2, hbn1, hb21]
    have h0_le : symModel ε η (q.1, w.1) 0 ≤ -63 / 64 := by
      rw [hm0]; nlinarith [(abs_le.mp hw0).2]
    have hr1 : (1 / 256 : ℝ) ≤ symModel ε η (q.1, w.1) 0 ^ 2 + symModel ε η (q.1, w.1) 1 ^ 2 := by
      nlinarith [sq_nonneg (symModel ε η (q.1, w.1) 1)]
    have hr2 : (1 / 256 : ℝ) ≤ symModel ε η (q.1, w.1) 2 ^ 2 + symModel ε η (q.1, w.1) 3 ^ 2 := by
      rw [hm2, hm3]
      by_cases h78 : 7 / 8 ≤ |q.1 2|
      · have hax : symAxisB (q.1 2) = 0 := by simp [symAxisB, symB2_eq_one h78]
        unfold symRadSqB at hB; rw [hax, sub_zero] at hB; linarith
      · push Not at h78
        have h2sq : q.1 2 ^ 2 < (7 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs (q.1 2)]; nlinarith [abs_nonneg (q.1 2)]
        linarith
    exact ⟨hr1, hr2⟩
  · push Not at h2
    by_cases h1 : 13 / 16 ≤ |q.1 1|
    · have hz : |q.1 2| < 23 / 32 := sphereS2_z_small_of_y_ge (by linarith)
      have hbn1 : symBn (q.1 1) = 1 := symBn_eq_one (by linarith)
      have hbn2 : symBn (q.1 2) = 0 := symBn_eq_zero hz.le
      have hb11 : symB1 (q.1 1) = 1 := symB1_eq_one h1
      have hb12 : symB1 (q.1 2) = 0 := symB1_eq_zero (by linarith)
      have hb22 : symB2 (q.1 2) = 0 := symB2_eq_zero (by linarith)
      have hm2 : symModel ε η (q.1, w.1) 2 = -1 - η * w.1 0 := by
        simp [symModel, symCore, symN1, symN2, hbn1, hbn2, hb11]; ring
      have hm0 : symModel ε η (q.1, w.1) 0 = q.1 0 := by
        simp [symModel, symCore, symN1, symN2, hbn1, hbn2, hb12]
      have hm1 : symModel ε η (q.1, w.1) 1 = q.1 2 := by
        simp [symModel, symCore, symN1, symN2, hbn1, hbn2, hb22]
      have h2_le : symModel ε η (q.1, w.1) 2 ≤ -63 / 64 := by
        rw [hm2]; nlinarith [(abs_le.mp hw0).1]
      have hr2 : (1 / 256 : ℝ) ≤ symModel ε η (q.1, w.1) 2 ^ 2 + symModel ε η (q.1, w.1) 3 ^ 2 := by
        nlinarith [sq_nonneg (symModel ε η (q.1, w.1) 3)]
      have hr1 : (1 / 256 : ℝ) ≤ symModel ε η (q.1, w.1) 0 ^ 2 + symModel ε η (q.1, w.1) 1 ^ 2 := by
        rw [hm0, hm1]
        by_cases h78 : 7 / 8 ≤ |q.1 1|
        · have hax : symAxisA (q.1 1) = 0 := by simp [symAxisA, symB2_eq_one h78]
          unfold symRadSqA at hA; rw [hax, sub_zero] at hA; linarith
        · push Not at h78
          have h1sq : q.1 1 ^ 2 < (7 / 8 : ℝ) ^ 2 := by
            rw [← sq_abs (q.1 1)]; nlinarith [abs_nonneg (q.1 1)]
          linarith
      exact ⟨hr1, hr2⟩
    · push Not at h1
      -- On `{|q 2| < 13/16, |q 1| < 13/16}`, `symModel` already has `r₁² ≥ 1/16` and `r₂² ≥ 1/16`!
      have hbn2_0 : symB2 (q.1 2) = 0 := symB2_eq_zero h2.le
      have hbn1_0 : symB2 (q.1 1) = 0 := symB2_eq_zero h1.le
      have hdiff := swarmW14_symModel_diff_le (ε := ε) hη0 hη1 q w
      have hc1 : symCore ε q.1 1 = q.1 2 := by simp [symCore, hbn2_0]
      have hc3 : symCore ε q.1 3 = q.1 1 := by simp [symCore, hbn1_0]
      have hr1_c : 87 / 256 ≤ symCore ε q.1 0 ^ 2 + symCore ε q.1 1 ^ 2 := by
        rw [hc1]
        by_cases h2s : |q.1 2| ≤ 3 / 4
        · have hc0 : symCore ε q.1 0 = q.1 0 := by simp [symCore, symB1_eq_zero h2s]
          rw [hc0]
          have h1sq : q.1 1 ^ 2 < (13 / 16 : ℝ) ^ 2 := by rw [← sq_abs (q.1 1)]; nlinarith only [h1, abs_nonneg (q.1 1)]
          linarith only [hsq, h1sq]
        · push Not at h2s
          have h2sq : (3 / 4 : ℝ) ^ 2 < q.1 2 ^ 2 := by rw [← sq_abs (q.1 2)]; nlinarith only [h2s]
          nlinarith only [h2sq, sq_nonneg (symCore ε q.1 0)]
      have hr2_c : 87 / 256 ≤ symCore ε q.1 2 ^ 2 + symCore ε q.1 3 ^ 2 := by
        rw [hc3]
        by_cases h1s : |q.1 1| ≤ 3 / 4
        · have hc2 : symCore ε q.1 2 = q.1 0 := by simp [symCore, symB1_eq_zero h1s]
          rw [hc2]
          have h2sq : q.1 2 ^ 2 < (13 / 16 : ℝ) ^ 2 := by rw [← sq_abs (q.1 2)]; nlinarith only [h2, abs_nonneg (q.1 2)]
          linarith only [hsq, h2sq]
        · push Not at h1s
          have h1sq : (3 / 4 : ℝ) ^ 2 < q.1 1 ^ 2 := by rw [← sq_abs (q.1 1)]; nlinarith only [h1s]
          nlinarith only [h1sq, sq_nonneg (symCore ε q.1 2)]
      have htri : ∀ a b a' b' : ℝ, 87 / 256 ≤ a ^ 2 + b ^ 2 →
          |a' - a| ≤ 3 / 64 → |b' - b| ≤ 3 / 64 → (1 / 256 : ℝ) ≤ a' ^ 2 + b' ^ 2 := fun a b a' b' hge ha hb => by
        have hda : (a' - a) ^ 2 ≤ (3 / 64 : ℝ) ^ 2 := sq_le_sq_of_abs_le ha
        have hdb : (b' - b) ^ 2 ≤ (3 / 64 : ℝ) ^ 2 := sq_le_sq_of_abs_le hb
        have h1 : a ^ 2 ≤ 2 * a' ^ 2 + 2 * (a' - a) ^ 2 := by
          have hid : 2 * a' ^ 2 + 2 * (a' - a) ^ 2 - a ^ 2 = (2 * a' - a) ^ 2 := by ring
          linarith only [hid, sq_nonneg (2 * a' - a)]
        have h2 : b ^ 2 ≤ 2 * b' ^ 2 + 2 * (b' - b) ^ 2 := by
          have hid : 2 * b' ^ 2 + 2 * (b' - b) ^ 2 - b ^ 2 = (2 * b' - b) ^ 2 := by ring
          linarith only [hid, sq_nonneg (2 * b' - b)]
        linarith only [hge, hda, hdb, h1, h2]
      exact ⟨htri _ _ _ _ hr1_c (hdiff 0) (hdiff 1), htri _ _ _ _ hr2_c (hdiff 2) (hdiff 3)⟩

end SymModelOuterShield

/-! ## Section 2: Unified Four-Family Raw Meridians (`S.κ × Bool × Bool`) -/

section FourFamilyRawMeridians

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Target Casson disc `i : ι` pierced by meridian `(k, isSym, isB)`:
`isB = true` pierces `firstDisc k`, `isB = false` pierces `secondDisc k`. -/
def swarmW14TargetDisc (B : SwarmW14FineStage3Bundle η_fill P A)
    (idx : B.S3.S.κ × Bool × Bool) : ι :=
  if idx.2.2 then (B.S3.S.whitneyPair idx.1).firstDisc else (B.S3.S.whitneyPair idx.1).secondDisc

/-- Unified boundary for the four Stage-1 raw meridian families `(k, isSym, isB)`. -/
def swarmW14RawMerBdy (B : SwarmW14FineStage3Bundle η_fill P A) :
    B.S3.S.κ × Bool × Bool → FramedDiskBoundary M K
  | (k, false, false) =>
      preparedWeakenBoundary
        ((B.S3.pkg.lift k).model.toThickened.basisA
          ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
        (swarmW05_K_subset_obstacle B.S3.S)
  | (k, false, true) =>
      preparedWeakenBoundary
        ((B.S3.pkg.lift k).model.toThickened.basisB
          ((0 : Fin 1).cast (B.S3.pkg.lift k).genus_one.symm))
        (swarmW05_K_subset_obstacle B.S3.S)
  | (k, true, false) =>
      swarmW14SymMerABoundary (B.slipChart k).chart (B.slipChart k).scale_four
  | (k, true, true) =>
      swarmW14SymMerBBoundary (B.slipChart k).chart (B.slipChart k).scale_four

/-- Unified raw meridian disc for `(k, isSym, isB)`. -/
def swarmW14RawMerDisc (B : SwarmW14FineStage3Bundle η_fill P A) :
    (idx : B.S3.S.κ × Bool × Bool) → CInfFramedDisc (swarmW14RawMerBdy B idx)
  | (k, false, false) => (B.S3.pkg.lift k).meridianA
  | (k, false, true) => (B.S3.pkg.lift k).meridianB
  | (k, true, false) => swarmW14SymMerADisc (B.slipChart k).chart (B.slipChart k).scale_four
  | (k, true, true) => swarmW14SymMerBDisc (B.slipChart k).chart (B.slipChart k).scale_four

lemma swarmW14_corBall2_subset_slipImg (B : SwarmW14FineStage3Bundle η_fill P A) (k : B.S3.S.κ) :
    (B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
      (B.slipChart k).chart.imgBall := by
  rintro _ ⟨z, hz2, rfl⟩
  rw [B.hcor_in_slip_small k z]
  exact (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
    ⟨(1 / 14 : ℝ) • z, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mem_closedBall_zero_iff.mp hz2, norm_nonneg z], rfl⟩

lemma swarmW14RawMerDisc_range_subset_slipImg (B : SwarmW14FineStage3Bundle η_fill P A)
    (idx : B.S3.S.κ × Bool × Bool) :
    Set.range (swarmW14RawMerDisc B idx).framing ⊆ (B.slipChart idx.1).chart.imgBall := by
  rcases idx with ⟨k, _ | _, _ | _⟩
  · exact ((B.S3.pkg.lift k).meridianA_in_ball2.trans (Set.image_mono Metric.ball_subset_closedBall)).trans
      (swarmW14_corBall2_subset_slipImg B k)
  · exact ((B.S3.pkg.lift k).meridianB_in_ball2.trans (Set.image_mono Metric.ball_subset_closedBall)).trans
      (swarmW14_corBall2_subset_slipImg B k)
  · rintro _ ⟨p, rfl⟩
    rw [swarmW14RawMerDisc, swarmW14SymMerADisc_framing_eq]
    exact (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
      ⟨_, Metric.closedBall_subset_closedBall (by norm_num)
        (swarmW14_symFlatMeridianA_mem_shield (by norm_num) (by norm_num) p).1, rfl⟩
  · rintro _ ⟨p, rfl⟩
    rw [swarmW14RawMerDisc, swarmW14SymMerBDisc_framing_eq]
    exact (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
      ⟨_, Metric.closedBall_subset_closedBall (by norm_num)
        (swarmW14_symFlatMeridianB_mem_shield (by norm_num) (by norm_num) p).1, rfl⟩

lemma swarmW14RawMerDisc_disj_all (B : SwarmW14FineStage3Bundle η_fill P A)
    (idx₁ idx₂ : B.S3.S.κ × Bool × Bool) (p q : StandardHandle)
    (hne : (idx₁, p) ≠ (idx₂, q)) :
    (swarmW14RawMerDisc B idx₁).framing p ≠ (swarmW14RawMerDisc B idx₂).framing q := by
  intro hEq
  by_cases hk : idx₁.1 = idx₂.1
  · rcases idx₁ with ⟨k₁, s₁, b₁⟩; rcases idx₂ with ⟨k₂, s₂, b₂⟩; dsimp only at hk; subst hk
    cases s₁ <;> cases s₂
    · -- Both corner
      cases b₁ <;> cases b₂
      · exact hne (congrArg (Prod.mk (k₁, false, false)) (B.S3.pkg.meridianA_framing_injective k₁ hEq))
      · exact Set.disjoint_left.mp (B.S3.pkg.lift k₁).meridians_disjoint ⟨p, rfl⟩ ⟨q, hEq.symm⟩
      · exact Set.disjoint_left.mp (B.S3.pkg.lift k₁).meridians_disjoint.symm ⟨p, rfl⟩ ⟨q, hEq.symm⟩
      · exact hne (congrArg (Prod.mk (k₁, false, true)) (B.S3.pkg.meridianB_framing_injective k₁ hEq))
    · -- Corner vs sym: separated by `swarmW14_corBall2_disj_symShield`!
      have h1 : (swarmW14RawMerDisc B (k₁, false, b₁)).framing p ∈
          (B.S3.pkg.CC.chart k₁).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 := by
        cases b₁
        · exact Set.image_mono Metric.ball_subset_closedBall ((B.S3.pkg.lift k₁).meridianA_in_ball2 ⟨p, rfl⟩)
        · exact Set.image_mono Metric.ball_subset_closedBall ((B.S3.pkg.lift k₁).meridianB_in_ball2 ⟨p, rfl⟩)
      have h2 : (swarmW14RawMerDisc B (k₁, true, b₂)).framing q ∈
          (B.slipChart k₁).chart.scaledEmbed '' swarmW14SymShieldSet := by
        cases b₂
        · rw [swarmW14RawMerDisc, swarmW14SymMerADisc_framing_eq]
          exact ⟨_, swarmW14_symFlatMeridianA_mem_shield (by norm_num) (by norm_num) q, rfl⟩
        · rw [swarmW14RawMerDisc, swarmW14SymMerBDisc_framing_eq]
          exact ⟨_, swarmW14_symFlatMeridianB_mem_shield (by norm_num) (by norm_num) q, rfl⟩
      exact Set.disjoint_left.mp (swarmW14_corBall2_disj_symShield B k₁ k₁) h1 (hEq ▸ h2)
    · -- Sym vs corner
      have h1 : (swarmW14RawMerDisc B (k₁, true, b₁)).framing p ∈
          (B.slipChart k₁).chart.scaledEmbed '' swarmW14SymShieldSet := by
        cases b₁
        · rw [swarmW14RawMerDisc, swarmW14SymMerADisc_framing_eq]
          exact ⟨_, swarmW14_symFlatMeridianA_mem_shield (by norm_num) (by norm_num) p, rfl⟩
        · rw [swarmW14RawMerDisc, swarmW14SymMerBDisc_framing_eq]
          exact ⟨_, swarmW14_symFlatMeridianB_mem_shield (by norm_num) (by norm_num) p, rfl⟩
      have h2 : (swarmW14RawMerDisc B (k₁, false, b₂)).framing q ∈
          (B.S3.pkg.CC.chart k₁).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 := by
        cases b₂
        · exact Set.image_mono Metric.ball_subset_closedBall ((B.S3.pkg.lift k₁).meridianA_in_ball2 ⟨q, rfl⟩)
        · exact Set.image_mono Metric.ball_subset_closedBall ((B.S3.pkg.lift k₁).meridianB_in_ball2 ⟨q, rfl⟩)
      exact Set.disjoint_left.mp (swarmW14_corBall2_disj_symShield B k₁ k₁) h2 (hEq.symm ▸ h1)
    · -- Both sym
      cases b₁ <;> cases b₂
      · exact hne (congrArg (Prod.mk (k₁, true, false))
          (swarmW14SymMerADisc_inj (B.slipChart k₁).chart (B.slipChart k₁).scale_four hEq))
      · rw [swarmW14RawMerDisc, swarmW14RawMerDisc, swarmW14SymMerADisc_framing_eq,
          swarmW14SymMerBDisc_framing_eq] at hEq
        have h4a : symFlatMeridianA (1 / 16) p ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.closedBall_subset_closedBall (by norm_num)
            (swarmW14_symFlatMeridianA_mem_shield (by norm_num) (by norm_num) p).1
        have h4b : symFlatMeridianB (1 / 16) q ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.closedBall_subset_closedBall (by norm_num)
            (swarmW14_symFlatMeridianB_mem_shield (by norm_num) (by norm_num) q).1
        have hz := (B.slipChart k₁).chart.scaledEmbed_injOn (B.slipChart k₁).scale_four.le h4a h4b hEq
        have h0 := congrArg (fun v : Euc4 => v 0) hz
        simp only [symFlatMeridianA, symFlatMeridianB, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
        have hp0 : |p.1.1 0| ≤ 1 := (PiLp.norm_apply_le p.1.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2)
        have hq0 : |q.2.1 0| ≤ 1 := (PiLp.norm_apply_le q.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.2.2)
        linarith [(abs_le.mp hp0).1, (abs_le.mp hq0).2]
      · rw [swarmW14RawMerDisc, swarmW14RawMerDisc, swarmW14SymMerBDisc_framing_eq,
          swarmW14SymMerADisc_framing_eq] at hEq
        have h4b : symFlatMeridianB (1 / 16) p ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.closedBall_subset_closedBall (by norm_num)
            (swarmW14_symFlatMeridianB_mem_shield (by norm_num) (by norm_num) p).1
        have h4a : symFlatMeridianA (1 / 16) q ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.closedBall_subset_closedBall (by norm_num)
            (swarmW14_symFlatMeridianA_mem_shield (by norm_num) (by norm_num) q).1
        have hz := (B.slipChart k₁).chart.scaledEmbed_injOn (B.slipChart k₁).scale_four.le h4b h4a hEq
        have h0 := congrArg (fun v : Euc4 => v 0) hz
        simp only [symFlatMeridianA, symFlatMeridianB, WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0
        have hq0 : |q.1.1 0| ≤ 1 := (PiLp.norm_apply_le q.1.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2)
        have hp0 : |p.2.1 0| ≤ 1 := (PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
        linarith [(abs_le.mp hq0).1, (abs_le.mp hp0).2]
      · exact hne (congrArg (Prod.mk (k₁, true, true))
          (swarmW14SymMerBDisc_inj (B.slipChart k₁).chart (B.slipChart k₁).scale_four hEq))
  · exact Set.disjoint_left.mp (B.hslip_pw hk)
      (swarmW14RawMerDisc_range_subset_slipImg B idx₁ ⟨p, rfl⟩)
      (hEq ▸ swarmW14RawMerDisc_range_subset_slipImg B idx₂ ⟨q, rfl⟩)

lemma swarmW14RawMerDisc_disj_W (B : SwarmW14FineStage3Bundle η_fill P A)
    (idx : B.S3.S.κ × Bool × Bool) (l : B.S3.S.κ) :
    Disjoint (Set.range (swarmW14RawMerDisc B idx).framing) (Set.range (B.S3.S.whitney l).core) := by
  rcases idx with ⟨k, _ | _, _ | _⟩
  · exact B.hmerA_disj_W k l
  · exact B.hmerB_disj_W k l
  · refine (swarmW14_symNeg_disj_whitney B k
      (S := Set.range (symFlatMeridianA (1 / 16)))
      (by rintro _ ⟨p, rfl⟩; exact Metric.closedBall_subset_closedBall (by norm_num)
            (swarmW14_symFlatMeridianA_mem_shield (by norm_num) (by norm_num) p).1)
      (by rintro _ ⟨p, rfl⟩; right
          have hv0 : |p.2.1 0| ≤ 1 := (PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
          change -1 + (1 / 16 : ℝ) * p.2.1 0 < 0; linarith [(abs_le.mp hv0).2])).mono ?_
      (Set.subset_iUnion (fun m => Set.range (B.S3.S.whitney m).core) l)
    rintro _ ⟨p, rfl⟩
    rw [swarmW14RawMerDisc, swarmW14SymMerADisc_framing_eq]
    exact ⟨_, ⟨p, rfl⟩, rfl⟩
  · refine (swarmW14_symNeg_disj_whitney B k
      (S := Set.range (symFlatMeridianB (1 / 16)))
      (by rintro _ ⟨p, rfl⟩; exact Metric.closedBall_subset_closedBall (by norm_num)
            (swarmW14_symFlatMeridianB_mem_shield (by norm_num) (by norm_num) p).1)
      (by rintro _ ⟨p, rfl⟩; left
          have hv0 : |p.2.1 0| ≤ 1 := (PiLp.norm_apply_le p.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.2.2)
          change -1 + (1 / 16 : ℝ) * p.2.1 0 < 0; linarith [(abs_le.mp hv0).2])).mono ?_
      (Set.subset_iUnion (fun m => Set.range (B.S3.S.whitney m).core) l)
    rintro _ ⟨p, rfl⟩
    rw [swarmW14RawMerDisc, swarmW14SymMerBDisc_framing_eq]
    exact ⟨_, ⟨p, rfl⟩, rfl⟩

lemma swarmW14RawMerDisc_disj_col (B : SwarmW14FineStage3Bundle η_fill P A)
    (idx : B.S3.S.κ × Bool × Bool) (l : B.S3.S.κ) :
    Disjoint (Set.range (swarmW14RawMerDisc B idx).framing)
      (Set.range (B.S3.S.outerCollar l).collarMap) := by
  rcases idx with ⟨k, _ | _, _ | _⟩
  · exact B.hmerA_disj_col k l
  · exact B.hmerB_disj_col k l
  · refine (B.hslip_symShield_disj_col k l).mono_left ?_
    rintro _ ⟨p, rfl⟩
    rw [swarmW14RawMerDisc, swarmW14SymMerADisc_framing_eq]
    exact ⟨_, swarmW14_symFlatMeridianA_mem_shield (by norm_num) (by norm_num) p, rfl⟩
  · refine (B.hslip_symShield_disj_col k l).mono_left ?_
    rintro _ ⟨p, rfl⟩
    rw [swarmW14RawMerDisc, swarmW14SymMerBDisc_framing_eq]
    exact ⟨_, swarmW14_symFlatMeridianB_mem_shield (by norm_num) (by norm_num) p, rfl⟩

private lemma swarmW14_merNormA1_bounds : 0 < swarmMeridianNormalA 1 ∧ swarmMeridianNormalA 1 < 1 / 10 := by
  have h1 : swarmMeridianNormalA 1 = (1 + 1 / 64 : ℝ) * Real.sin (1 / 16) := by
    simp [swarmMeridianNormalA, rotAngle2D, torusBaseE0]
  have hpos : 0 < Real.sin (1 / 16) := by
    linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 16)]
  have hle : Real.sin (1 / 16) ≤ 1 / 16 := Real.sin_le (by norm_num)
  rw [h1]; exact ⟨by positivity, by nlinarith⟩

private lemma swarmW14_merNormB1_bounds : 0 < swarmMeridianNormalB 1 ∧ swarmMeridianNormalB 1 < 1 / 10 := by
  have h1 : swarmMeridianNormalB 1 = (1 - 1 / 64 : ℝ) * Real.sin (1 / 16) := by
    simp [swarmMeridianNormalB, rotAngle2D, torusBaseE0]
  have hpos : 0 < Real.sin (1 / 16) := by
    linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 16)]
  have hle : Real.sin (1 / 16) ≤ 1 / 16 := Real.sin_le (by norm_num)
  rw [h1]; exact ⟨by positivity, by nlinarith⟩

/-- Unified unique sheet hit, transversality, injectivity, regularity, and strip-ellipse avoidance
for all four Stage-1 raw meridian families `(k, isSym, isB)`. -/
theorem swarmW14_rawMer_hit_spec (B : SwarmW14FineStage3Bundle η_fill P A)
    (idx : B.S3.S.κ × Bool × Bool) :
    let D := swarmW14RawMerDisc B idx
    let i := swarmW14TargetDisc B idx
    ∃ y_hit : ClosedD2,
      D.core ⟨0, mem_closedBall_self zero_le_one⟩ = (B.S3.S.F' i).core y_hit ∧
      IsManifoldTransverseAt 4 (discCoreMap4D D) (discCoreMap4D (B.S3.S.F' i)) 0 y_hit.1 ∧
      y_hit.1 ∈ OpenD2 ∧
      y_hit.1 ∉ swarmW07SheetDP B.S3.S i ∧
      (∀ (k' : B.B0.col.D.κ) (side : Bool),
        pairArcIndex A B.B0.col.D.pair (k', side) = i →
        y_hit.1 ∉ swarmW04HStripDiffeo B.B0.col k' side ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s k' side ∧ |w 1| ≤ B.B0.δ_s k' side}) ∧
      (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
        D.framing p ∉ stage3WhitneyObstacle P B.S3.S.F') ∧
      (∀ (j : ι) (x y : ClosedD2), D.core x = (B.S3.S.F' j).core y →
        j = i ∧ x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = y_hit) ∧
      Function.Injective D.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) := by
  let S := B.S3.S
  let pkg := B.S3.pkg
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  rcases idx with ⟨k, isSym, isB⟩
  let kF : B.B0.B11.F.D.κ := B.B0.hcol_D ▸ (B.hκ_eq ▸ k)
  have hε_pos : 0 < B.B0.ε_c kF := by
    rw [B.B0.hε_c_eq kF]; exact mul_pos (B.B0.hs_c_pos kF) (B.B0.B11.hε_c_pos kF)
  have hε_le : B.B0.ε_c kF ≤ 1 / 16 := by
    rw [B.B0.hε_c_eq kF]; nlinarith [B.B0.hs_c_pos kF, B.B0.hs_c_le kF, B.B0.B11.hε_c_pos kF, B.B0.B11.hε_c_le kF]
  cases isSym
  · cases isB
    · -- Corner A (`false, false`, hitting `secondDisc k`)
      obtain ⟨x_hit, y_hit, hhit, htr, huniq⟩ := swarmW07_meridianA_unique_sheet_hit pkg.CC k
      have hoff : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
          (pkg.CC.cliffordModel k).meridianA.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hp hobs => by
        have hcl4 : swarmModelMeridianA.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
          h24 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩)
        exact hp ((swarmModelMeridianA_framing_mem_planes_iff p).mp (pkg.CC.clean k _ hcl4 hobs))
      have hx0 : x_hit = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
        by_contra hne
        exact hoff (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hne
          (hhit ▸ Or.inr (mem_iUnion.mpr ⟨_, y_hit, rfl⟩)))
      subst hx0
      have hy_open : y_hit.1 ∈ OpenD2 := by
        by_contra hnot
        exact Set.disjoint_left.mp (pkg.CC.avoids_K_bdy k)
          (hhit ▸ (pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
            (Set.image_mono h24 ((pkg.CC.cliffordModel k).meridianA_in_ball2 ⟨_, rfl⟩)))
          (Or.inr (mem_iUnion.mpr ⟨_, swarmW03_core_mem_boundary_of_not_open (S.F' _) y_hit hnot⟩))
      have hy_notDP : y_hit.1 ∉ swarmW07SheetDP S (S.whitneyPair k).secondDisc := by
        rintro ⟨_, l, v, hne, hEq⟩
        obtain ⟨hl, _, hv⟩ := huniq l ⟨0, mem_closedBall_self zero_le_one⟩ v (hhit.trans (by convert hEq))
        exact hne (Prod.ext hl hv)
      have hy_notStrip : ∀ k' side, pairArcIndex A B.B0.col.D.pair (k', side) = (S.whitneyPair k).secondDisc →
          y_hit.1 ∉ swarmW04HStripDiffeo B.B0.col k' side ''
            {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s k' side ∧ |w 1| ≤ B.B0.δ_s k' side} := fun k' side hidx => by
        let z₀ : Euc4 := euc2ProdToEuc4 (0, swarmMeridianNormalA)
        have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := by
          have h1 : ‖swarmMeridianNormalA‖ ≤ 2 := by
            have := swarmMeridianNormalA_near
            have h2 := norm_sub_norm_le swarmMeridianNormalA (WithLp.toLp 2 ![(1 : ℝ), 0])
            have h3 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
              have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by simp [norm_sq_toLp2]
              nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]
            linarith
          rw [mem_closedBall_zero_iff]; dsimp only [z₀]
          have hsq : ‖euc2ProdToEuc4 (0, swarmMeridianNormalA)‖ ^ 2 = ‖swarmMeridianNormalA‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, mkEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (0, swarmMeridianNormalA)), norm_nonneg swarmMeridianNormalA]
        have hx_eq : (A.F (pairArcIndex A B.B0.B11.F.D.pair (kF, false))).core y_hit =
            (B.B0.B11.cornerChart kF).chart.scaledEmbed (((1 / 8 : ℝ) * B.B0.s_c kF) • z₀) := by
          have hF_rw : (A.F (pairArcIndex A B.B0.B11.F.D.pair (kF, false))).core y_hit =
              (A.F (S.whitneyPair k).secondDisc).core y_hit := by
            change (A.F (B.B0.B11.F.D.pair kF).secondDisc).core y_hit = _
            rw [← B.hpair_snd k]
          rw [hF_rw, ← B.hF'_core_eq, ← hhit]
          change (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.core ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [B.hcorner_chart_eq k, B.B0.corner_scaledEmbed_eq kF]
          congr 2; rw [swarmModelMeridianA_core_apply]; simp [swarmDiskShift2D, z₀]
        refine swarmW14_stripBox_disj_chart_hit B kF false ((1 / 8 : ℝ) * B.B0.s_c kF)
          (mul_pos (by norm_num) (B.B0.hs_c_pos kF)) (by linarith [B.B0.hs_c_pos kF]) z₀ hz₀4 ?_ hx_eq k' side
          (hidx.trans (B.hpair_snd k))
        refine ⟨fun _ => ⟨⟨rfl, rfl⟩, Or.inl ?_⟩, fun h => Bool.noConfusion h⟩
        have hpos := swarmW14_merNormA1_bounds.1
        have hz3 : |z₀ 3| = swarmMeridianNormalA 1 := by
          change |swarmMeridianNormalA 1| = _; exact abs_of_pos hpos
        rw [hz3]; have hlt := B.B0.hδ_s_lt_merA_cor kF
        rw [B.B0.hε_c_eq kF] at hlt; linarith
      have hbij_A := swarmLift_meridianA_bij_fderiv (pkg.CC.chart k).chart (pkg.CC.chart k).scale_four
        (swarmW05_K_subset_obstacle S) (pkg.CC.body_clear k) (pkg.CC.puncture_clear k)
      have htrL : ∀ (L : SwarmLiftedCliffordModel (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)),
          L = pkg.CC.cliffordModel k →
          L.meridianA.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' (S.whitneyPair k).secondDisc).core y_hit ∧
          IsManifoldTransverseAt 4 (discCoreMap4D L.meridianA) (discCoreMap4D (S.F' (S.whitneyPair k).secondDisc)) 0 y_hit.1 ∧
          (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → L.meridianA.framing p ∉ stage3WhitneyObstacle P S.F') ∧
          (∀ l u v, L.meridianA.core u = (S.F' l).core v →
            l = (S.whitneyPair k).secondDisc ∧ u = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ v = y_hit) ∧
          (∀ p : StandardHandle, Function.Bijective
            (fderiv ℝ (chartAt Euc4 (L.meridianA.extMap (handleToEuc4 p)) ∘ L.meridianA.extMap) (handleToEuc4 p))) := by
        rintro L rfl; exact ⟨hhit, htr, hoff, huniq, hbij_A⟩
      obtain ⟨h1, h2, h6, h7, h9⟩ := htrL (pkg.lift k) (pkg.lift_eq_canonical k)
      exact ⟨y_hit, h1, h2, hy_open, hy_notDP, hy_notStrip, h6, h7, pkg.meridianA_framing_injective k, h9⟩
    · -- Corner B (`false, true`, hitting `firstDisc k`)
      obtain ⟨x_hit, y_hit, hhit, htr, huniq⟩ := swarmW07_meridianB_unique_sheet_hit pkg.CC k
      have hoff : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
          (pkg.CC.cliffordModel k).meridianB.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hp hobs => by
        have hcl4 : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
          h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)
        exact hp ((swarmModelMeridianB_framing_mem_planes_iff p).mp (pkg.CC.clean k _ hcl4 hobs))
      have hx0 : x_hit = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext (by
        by_contra hne
        exact hoff (x_hit, ⟨0, mem_closedBall_self zero_le_one⟩) hne
          (hhit ▸ Or.inr (mem_iUnion.mpr ⟨_, y_hit, rfl⟩)))
      subst hx0
      have hy_open : y_hit.1 ∈ OpenD2 := by
        by_contra hnot
        exact Set.disjoint_left.mp (pkg.CC.avoids_K_bdy k)
          (hhit ▸ (pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le
            (Set.image_mono h24 ((pkg.CC.cliffordModel k).meridianB_in_ball2 ⟨_, rfl⟩)))
          (Or.inr (mem_iUnion.mpr ⟨_, swarmW03_core_mem_boundary_of_not_open (S.F' _) y_hit hnot⟩))
      have hy_notDP : y_hit.1 ∉ swarmW07SheetDP S (S.whitneyPair k).firstDisc := by
        rintro ⟨_, l, v, hne, hEq⟩
        obtain ⟨hl, _, hv⟩ := huniq l ⟨0, mem_closedBall_self zero_le_one⟩ v (hhit.trans (by convert hEq))
        exact hne (Prod.ext hl hv)
      have hy_notStrip : ∀ k' side, pairArcIndex A B.B0.col.D.pair (k', side) = (S.whitneyPair k).firstDisc →
          y_hit.1 ∉ swarmW04HStripDiffeo B.B0.col k' side ''
            {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s k' side ∧ |w 1| ≤ B.B0.δ_s k' side} := fun k' side hidx => by
        let z₀ : Euc4 := euc2ProdToEuc4 (swarmMeridianNormalB, 0)
        have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := by
          have h1 : ‖swarmMeridianNormalB‖ ≤ 2 := by
            have := swarmMeridianNormalB_near
            have h2 := norm_sub_norm_le swarmMeridianNormalB (WithLp.toLp 2 ![(1 : ℝ), 0])
            have h3 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
              have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by simp [norm_sq_toLp2]
              nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]
            linarith
          rw [mem_closedBall_zero_iff]; dsimp only [z₀]
          have hsq : ‖euc2ProdToEuc4 (swarmMeridianNormalB, 0)‖ ^ 2 = ‖swarmMeridianNormalB‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
            simp [euc2ProdToEuc4, mkEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg (euc2ProdToEuc4 (swarmMeridianNormalB, 0)), norm_nonneg swarmMeridianNormalB]
        have hx_eq : (A.F (pairArcIndex A B.B0.B11.F.D.pair (kF, true))).core y_hit =
            (B.B0.B11.cornerChart kF).chart.scaledEmbed (((1 / 8 : ℝ) * B.B0.s_c kF) • z₀) := by
          have hF_rw : (A.F (pairArcIndex A B.B0.B11.F.D.pair (kF, true))).core y_hit =
              (A.F (S.whitneyPair k).firstDisc).core y_hit := by
            change (A.F (B.B0.B11.F.D.pair kF).firstDisc).core y_hit = _
            rw [← B.hpair_fst k]
          rw [hF_rw, ← B.hF'_core_eq, ← hhit]
          change (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.core ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [B.hcorner_chart_eq k, B.B0.corner_scaledEmbed_eq kF]
          congr 2; rw [swarmModelMeridianB_core_apply]; simp [swarmDiskShift2D, z₀]
        refine swarmW14_stripBox_disj_chart_hit B kF true ((1 / 8 : ℝ) * B.B0.s_c kF)
          (mul_pos (by norm_num) (B.B0.hs_c_pos kF)) (by linarith [B.B0.hs_c_pos kF]) z₀ hz₀4 ?_ hx_eq k' side
          (hidx.trans (B.hpair_fst k))
        refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨⟨rfl, rfl⟩, Or.inl ?_⟩⟩
        have hpos := swarmW14_merNormB1_bounds.1
        have hz1 : |z₀ 1| = swarmMeridianNormalB 1 := by
          change |swarmMeridianNormalB 1| = _; exact abs_of_pos hpos
        rw [hz1]; have hlt := B.B0.hδ_s_lt_merB_cor kF
        rw [B.B0.hε_c_eq kF] at hlt; linarith
      have hbij_B := swarmLift_meridianB_bij_fderiv (pkg.CC.chart k).chart (pkg.CC.chart k).scale_four
        (swarmW05_K_subset_obstacle S) (pkg.CC.body_clear k) (pkg.CC.puncture_clear k)
      have htrL : ∀ (L : SwarmLiftedCliffordModel (pkg.CC.chart k).chart (swarmW05_K_subset_obstacle S)),
          L = pkg.CC.cliffordModel k →
          L.meridianB.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' (S.whitneyPair k).firstDisc).core y_hit ∧
          IsManifoldTransverseAt 4 (discCoreMap4D L.meridianB) (discCoreMap4D (S.F' (S.whitneyPair k).firstDisc)) 0 y_hit.1 ∧
          (∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 → L.meridianB.framing p ∉ stage3WhitneyObstacle P S.F') ∧
          (∀ l u v, L.meridianB.core u = (S.F' l).core v →
            l = (S.whitneyPair k).firstDisc ∧ u = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ v = y_hit) ∧
          (∀ p : StandardHandle, Function.Bijective
            (fderiv ℝ (chartAt Euc4 (L.meridianB.extMap (handleToEuc4 p)) ∘ L.meridianB.extMap) (handleToEuc4 p))) := by
        rintro L rfl; exact ⟨hhit, htr, hoff, huniq, hbij_B⟩
      obtain ⟨h1, h2, h6, h7, h9⟩ := htrL (pkg.lift k) (pkg.lift_eq_canonical k)
      exact ⟨y_hit, h1, h2, hy_open, hy_notDP, hy_notStrip, h6, h7, pkg.meridianB_framing_injective k, h9⟩
  · cases isB
    · -- Sym A (`true, false`, hitting `secondDisc k`)
      obtain ⟨y_hit, hhit, htr, hy_open, hy_notDP, hoff, huniq⟩ := swarmW14SymMerA_unique_hit B k
      have hy_notStrip : ∀ k' side, pairArcIndex A B.B0.col.D.pair (k', side) = (S.whitneyPair k).secondDisc →
          y_hit.1 ∉ swarmW04HStripDiffeo B.B0.col k' side ''
            {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s k' side ∧ |w 1| ≤ B.B0.δ_s k' side} := fun k' side hidx => by
        let z₀ : Euc4 := WithLp.toLp 2 ![0, 0, -1, 0]
        have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := by
          rw [mem_closedBall_zero_iff]; have hsq : ‖z₀‖ ^ 2 = 1 := by simp [z₀, norm_sq_toLp4]
          nlinarith [norm_nonneg z₀]
        have hx_eq : (A.F (pairArcIndex A B.B0.B11.F.D.pair (kF, false))).core y_hit =
            (B.B0.B11.cornerChart kF).chart.scaledEmbed (((7 / 4 : ℝ) * B.B0.s_c kF) • z₀) := by
          have hF_rw : (A.F (pairArcIndex A B.B0.B11.F.D.pair (kF, false))).core y_hit =
              (A.F (S.whitneyPair k).secondDisc).core y_hit := by
            change (A.F (B.B0.B11.F.D.pair kF).secondDisc).core y_hit = _
            rw [← B.hpair_snd k]
          rw [hF_rw, ← B.hF'_core_eq, ← hhit]
          change (swarmW14SymMerADisc (B.slipChart k).chart (B.slipChart k).scale_four).framing _ = _
          rw [swarmW14SymMerADisc_framing_eq, B.hslip_chart_eq k, B.B0.slip_scaledEmbed_eq kF]
          congr 2; ext j; fin_cases j <;> simp [symFlatMeridianA, z₀]
        refine swarmW14_stripBox_disj_chart_hit B kF false ((7 / 4 : ℝ) * B.B0.s_c kF)
          (mul_pos (by norm_num) (B.B0.hs_c_pos kF)) (by linarith [B.B0.hs_c_pos kF]) z₀ hz₀4 ?_ hx_eq k' side
          (hidx.trans (B.hpair_snd k))
        refine ⟨fun _ => ⟨⟨rfl, rfl⟩, Or.inr ⟨by norm_num [z₀], ?_⟩⟩, fun h => Bool.noConfusion h⟩
        have hsq : (1 + (7 / 12 : ℝ) * B.B0.ε_c kF) ^ 2 ≤ 1 - ((7 / 4 : ℝ) * B.B0.s_c kF) * B.B0.B11.ε_c kF * z₀ 2 := by
          have hz2 : z₀ 2 = -1 := rfl
          rw [hz2, show ((7 / 4 : ℝ) * B.B0.s_c kF) * B.B0.B11.ε_c kF = (7 / 4 : ℝ) * B.B0.ε_c kF by
            rw [B.B0.hε_c_eq kF]; ring]
          nlinarith
        have hsqrt := Real.le_sqrt_of_sq_le hsq
        have hlt := B.B0.hδ_s_lt_merA_cor kF
        have hA1 := swarmW14_merNormA1_bounds
        nlinarith
      exact ⟨y_hit, hhit, htr, hy_open, hy_notDP, hy_notStrip, hoff, huniq,
        swarmW14SymMerADisc_inj (B.slipChart k).chart (B.slipChart k).scale_four,
        swarmW14SymMerADisc_bij (B.slipChart k).chart (B.slipChart k).scale_four⟩
    · -- Sym B (`true, true`, hitting `firstDisc k`)
      obtain ⟨y_hit, hhit, htr, hy_open, hy_notDP, hoff, huniq⟩ := swarmW14SymMerB_unique_hit B k
      have hy_notStrip : ∀ k' side, pairArcIndex A B.B0.col.D.pair (k', side) = (S.whitneyPair k).firstDisc →
          y_hit.1 ∉ swarmW04HStripDiffeo B.B0.col k' side ''
            {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s k' side ∧ |w 1| ≤ B.B0.δ_s k' side} := fun k' side hidx => by
        let z₀ : Euc4 := WithLp.toLp 2 ![-1, 0, 0, 0]
        have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 := by
          rw [mem_closedBall_zero_iff]; have hsq : ‖z₀‖ ^ 2 = 1 := by simp [z₀, norm_sq_toLp4]
          nlinarith [norm_nonneg z₀]
        have hx_eq : (A.F (pairArcIndex A B.B0.B11.F.D.pair (kF, true))).core y_hit =
            (B.B0.B11.cornerChart kF).chart.scaledEmbed (((7 / 4 : ℝ) * B.B0.s_c kF) • z₀) := by
          have hF_rw : (A.F (pairArcIndex A B.B0.B11.F.D.pair (kF, true))).core y_hit =
              (A.F (S.whitneyPair k).firstDisc).core y_hit := by
            change (A.F (B.B0.B11.F.D.pair kF).firstDisc).core y_hit = _
            rw [← B.hpair_fst k]
          rw [hF_rw, ← B.hF'_core_eq, ← hhit]
          change (swarmW14SymMerBDisc (B.slipChart k).chart (B.slipChart k).scale_four).framing _ = _
          rw [swarmW14SymMerBDisc_framing_eq, B.hslip_chart_eq k, B.B0.slip_scaledEmbed_eq kF]
          congr 2; ext j; fin_cases j <;> simp [symFlatMeridianB, z₀]
        refine swarmW14_stripBox_disj_chart_hit B kF true ((7 / 4 : ℝ) * B.B0.s_c kF)
          (mul_pos (by norm_num) (B.B0.hs_c_pos kF)) (by linarith [B.B0.hs_c_pos kF]) z₀ hz₀4 ?_ hx_eq k' side
          (hidx.trans (B.hpair_fst k))
        refine ⟨fun h => Bool.noConfusion h, fun _ => ⟨⟨rfl, rfl⟩, Or.inr ⟨by norm_num [z₀], ?_⟩⟩⟩
        have hsq : (1 + (7 / 12 : ℝ) * B.B0.ε_c kF) ^ 2 ≤ 1 - ((7 / 4 : ℝ) * B.B0.s_c kF) * B.B0.B11.ε_c kF * z₀ 0 := by
          have hz0 : z₀ 0 = -1 := rfl
          rw [hz0, show ((7 / 4 : ℝ) * B.B0.s_c kF) * B.B0.B11.ε_c kF = (7 / 4 : ℝ) * B.B0.ε_c kF by
            rw [B.B0.hε_c_eq kF]; ring]
          nlinarith
        have hsqrt := Real.le_sqrt_of_sq_le hsq
        have hlt := B.B0.hδ_s_lt_merB_cor kF
        have hB1 := swarmW14_merNormB1_bounds
        nlinarith
      exact ⟨y_hit, hhit, htr, hy_open, hy_notDP, hy_notStrip, hoff, huniq,
        swarmW14SymMerBDisc_inj (B.slipChart k).chart (B.slipChart k).scale_four,
        swarmW14SymMerBDisc_bij (B.slipChart k).chart (B.slipChart k).scale_four⟩

end FourFamilyRawMeridians

/-! ## Section 3: Public Clause-6 Inner-Cap Transversality & Filling Engines -/

section Clause6Engines

omit [SecondCountableTopology M] in
/-- Transfers core `G₁–G₂` stability and upgraded `whitneySegLoop` fillings to ANY two distinct
inner-capped meridian discs whose intersections lie inside their `‖x‖ ≤ (3/16) * ρ` dual caps. -/
theorem swarmW14_clause6_distinct
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (Obs : Set M)
    (G₁ G₂ : CInfFramedSphere M K) (v₁ v₂ : ClosedD2)
    (u_g1 u_g2 : SphereS2) (flip₁ flip₂ : Bool)
    {ρ₁ ρ₂ δ₁ δ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁_half : ρ₁ < 1 / 2)
    (hρ₂ : 0 < ρ₂) (hρ₂_half : ρ₂ < 1 / 2)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hρ₁_sm : ρ₁ < δ₁ / 2) (hρ₂_sm : ρ₂ < δ₂ / 2)
    (f g : C(ClosedD2, M)) (fMap gMap : Euc 2 → M)
    (hf_in : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₁) →
      f x = G₁.parallelPushoff v₁ (swarmW12SphereFlipHomeo u_g1 flip₁
        (swarmW10StereoAtInv u_g1 ((16 / (3 * ρ₁ ^ 2)) • (x : Euc 2)))))
    (hg_in : ∀ y : ClosedD2, ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₂) →
      g y = G₂.parallelPushoff v₂ (swarmW12SphereFlipHomeo u_g2 flip₂
        (swarmW10StereoAtInv u_g2 ((16 / (3 * ρ₂ ^ 2)) • (y : Euc 2)))))
    (hfMap_eq : ∀ x : ClosedD2, fMap x.1 = f x)
    (hgMap_eq : ∀ y : ClosedD2, gMap y.1 = g y)
    (honly_in : ∀ x y : ClosedD2, f x = g y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₁) ∧ ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ₂))
    (S_core : Set (SphereS2 × SphereS2))
    (inv_core : S_core → S_core)
    (hinv_invol : Function.Involutive inv_core)
    (hinv_nofix : ∀ p, inv_core p ≠ p)
    (hinv_opp : ∀ p,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ (inv_core p).1.1)
        (sphereLocalCoreMap4D G₂ (inv_core p).1.2)
        (sphereLocalCoord4D (inv_core p).1.1) (sphereLocalCoord4D (inv_core p).1.2) =
      -manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1.1)
        (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hsgn_ne : ∀ p : S_core,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1.1)
        (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ≠ 0)
    (e_stab : S_core ≃ {q : SphereS2 × SphereS2 | G₁.parallelPushoff v₁ q.1 = G₂.parallelPushoff v₂ q.2})
    (he_far : ∀ p : S_core, δ₁ ≤ dist (e_stab p).1.1 u_g1 ∧ δ₂ ≤ dist (e_stab p).1.2 u_g2)
    (he_sgn : ∀ p : S_core,
      manifoldTransverseSign4D orient
        (fun u => G₁.extMap (sphereLocalParam4D (e_stab p).1.1 u, v₁.1))
        (fun u => G₂.extMap (sphereLocalParam4D (e_stab p).1.2 u, v₂.1))
        (sphereLocalCoord4D (e_stab p).1.1) (sphereLocalCoord4D (e_stab p).1.2) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G₁ p.1.1)
        (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hfill : ∀ (p : S_core) (x₁ x₂ y₁ y₂ : ClosedD2) (hf₁ : f x₁ = g y₁) (hf₂ : f x₂ = g y₂),
      ‖(x₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₁) →
      ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₁) →
      ‖(y₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₂) →
      ‖(y₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ₂) →
      swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 ((16 / (3 * ρ₁ ^ 2)) • (x₁ : Euc 2))) =
        (e_stab p).1.1 →
      swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 ((16 / (3 * ρ₁ ^ 2)) • (x₂ : Euc 2))) =
        (e_stab (inv_core p)).1.1 →
      swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 ((16 / (3 * ρ₂ ^ 2)) • (y₁ : Euc 2))) =
        (e_stab p).1.2 →
      swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 ((16 / (3 * ρ₂ ^ 2)) • (y₂ : Euc 2))) =
        (e_stab (inv_core p)).1.2 →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f g x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) Obs ∧
        HasControlDiameter r η_fill (Set.range D₁)) :
    (∀ x y : ClosedD2, IsManifoldTransverseAt 4 fMap gMap x.1 y.1) ∧
    ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} → {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient fMap gMap p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) Obs ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  let c₁ : ℝ := 16 / (3 * ρ₁ ^ 2); let c₂ : ℝ := 16 / (3 * ρ₂ ^ 2)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let r₁ : ℝ := 1 / 2 * ((3 / 8 : ℝ) * ρ₁); let r₂ : ℝ := 1 / 2 * ((3 / 8 : ℝ) * ρ₂)
  have hr₁_lt1 : r₁ < 1 := by dsimp only [r₁]; linarith
  have hr₂_lt1 : r₂ < 1 := by dsimp only [r₂]; linarith
  let φ₁ : Euc 2 → SphereS2 := fun x => swarmW12SphereFlipHomeo u_g1 flip₁ (swarmW10StereoAtInv u_g1 (c₁ • x))
  let φ₂ : Euc 2 → SphereS2 := fun y => swarmW12SphereFlipHomeo u_g2 flip₂ (swarmW10StereoAtInv u_g2 (c₂ • y))
  have hφ₁_inv : ∀ y : SphereS2, y ≠ u_g1 → φ₁ ((3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ y) = y := by
    intro y hy; dsimp only [φ₁, c₁]
    rw [smul_smul, show (16 / (3 * ρ₁ ^ 2)) * (3 / 8 : ℝ) = 2 / ρ₁ ^ 2 by field_simp [hρ₁.ne']; ring]
    exact swarmW12_innerCap_right_inv u_g1 flip₁ hρ₁ hy
  have hφ₂_inv : ∀ y : SphereS2, y ≠ u_g2 → φ₂ ((3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ y) = y := by
    intro y hy; dsimp only [φ₂, c₂]
    rw [smul_smul, show (16 / (3 * ρ₂ ^ 2)) * (3 / 8 : ℝ) = 2 / ρ₂ ^ 2 by field_simp [hρ₂.ne']; ring]
    exact swarmW12_innerCap_right_inv u_g2 flip₂ hρ₂ hy
  have hφ₁_linv : ∀ x : Euc 2, (3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (φ₁ x) = x := by
    intro x; dsimp only [φ₁, c₁]
    rw [show (16 / (3 * ρ₁ ^ 2)) • x = (2 / ρ₁ ^ 2) • ((8 / 3 : ℝ) • x) by
          rw [smul_smul]; congr 1; field_simp [hρ₁.ne']; ring,
      swarmW12_innerCap_left_inv u_g1 flip₁ hρ₁, smul_smul]; norm_num
  have hφ₂_linv : ∀ y : Euc 2, (3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (φ₂ y) = y := by
    intro y; dsimp only [φ₂, c₂]
    rw [show (16 / (3 * ρ₂ ^ 2)) • y = (2 / ρ₂ ^ 2) • ((8 / 3 : ℝ) • y) by
          rw [smul_smul]; congr 1; field_simp [hρ₂.ne']; ring,
      swarmW12_innerCap_left_inv u_g2 flip₂ hρ₂, smul_smul]; norm_num
  have hback_norm : ∀ p : S_core,
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (e_stab p).1.1‖ < r₁ ∧
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (e_stab p).1.2‖ < r₂ := fun p => by
    constructor
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
      have h := swarmW12_innerCapInv_norm_lt (flip_b := flip₁) hρ₁ hδ₁ hρ₁_sm (he_far p).1
      dsimp only [r₁]; linarith
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
      have h := swarmW12_innerCapInv_norm_lt (flip_b := flip₂) hρ₂ hδ₂ hρ₂_sm (he_far p).2
      dsimp only [r₂]; linarith
  let toCap : S_core → {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} := fun p =>
    let x : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (e_stab p).1.1,
      mem_closedBall_zero_iff.mpr ((hback_norm p).1.trans hr₁_lt1).le⟩
    let y : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (e_stab p).1.2,
      mem_closedBall_zero_iff.mpr ((hback_norm p).2.trans hr₂_lt1).le⟩
    ⟨(x, y), by
      have hx_ne : (e_stab p).1.1 ≠ u_g1 := fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
      have hy_ne : (e_stab p).1.2 ≠ u_g2 := fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
      change f x = g y
      rw [hf_in x (hback_norm p).1.le, hg_in y (hback_norm p).2.le]
      change G₁.parallelPushoff v₁ (φ₁ x.1) = G₂.parallelPushoff v₂ (φ₂ y.1)
      rw [hφ₁_inv _ hx_ne, hφ₂_inv _ hy_ne]; exact (e_stab p).2⟩
  let ofCap : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} → S_core := fun q =>
    e_stab.symm ⟨(φ₁ q.1.1.1, φ₂ q.1.2.1), by
      have hin := honly_in q.1.1 q.1.2 q.2
      change G₁.parallelPushoff v₁ (φ₁ q.1.1.1) = G₂.parallelPushoff v₂ (φ₂ q.1.2.1)
      dsimp only [φ₁, φ₂, c₁, c₂]; rw [← hf_in q.1.1 hin.1, ← hg_in q.1.2 hin.2]; exact q.2⟩
  let e_cap : S_core ≃ {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} :=
    { toFun := toCap, invFun := ofCap
      left_inv := fun p => by
        have hx_ne : (e_stab p).1.1 ≠ u_g1 := fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
        have hy_ne : (e_stab p).1.2 ≠ u_g2 := fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
        dsimp only [ofCap, toCap]
        exact (congrArg e_stab.symm (Subtype.ext (Prod.ext (hφ₁_inv _ hx_ne) (hφ₂_inv _ hy_ne)))).trans
          (Equiv.symm_apply_apply e_stab p)
      right_inv := fun q => by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g1 flip₁ ρ₁ (e_stab (e_stab.symm _)).1.1 = q.1.1.1
          rw [Equiv.apply_symm_apply]; exact hφ₁_linv q.1.1.1
        · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g2 flip₂ ρ₂ (e_stab (e_stab.symm _)).1.2 = q.1.2.1
          rw [Equiv.apply_symm_apply]; exact hφ₂_linv q.1.2.1 }
  obtain ⟨σ₁, hσ₁pm, hσ₁⟩ := swarmW12_inner_cap_transverseSign_factor (K := K) orient u_g1 flip₁
  obtain ⟨σ₂, hσ₂pm, hσ₂⟩ := swarmW12_inner_cap_transverseSign_factor (K := K) orient u_g2 flip₂
  have hσ_ne : σ₁ * σ₂ ≠ 0 := by rcases hσ₁pm with rfl | rfl <;> rcases hσ₂pm with rfl | rfl <;> decide
  have hsgn_cap : ∀ p : S_core,
      manifoldTransverseSign4D orient fMap gMap (e_cap p).1.1.1 (e_cap p).1.2.1 =
        (σ₁ * σ₂) * manifoldTransverseSign4D orient
          (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := fun p => by
    have hfx_ev : ∀ᶠ z in 𝓝 (e_cap p).1.1.1, fMap z = G₁.extMap ((φ₁ z).1, v₁.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hback_norm p).1)] with z hz
      have hzn : ‖z‖ < r₁ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₁_lt1).le⟩
      rw [hfMap_eq zc, hf_in zc hzn.le, G₁.extMap_eq _ v₁]; rfl
    have hgy_ev : ∀ᶠ z in 𝓝 (e_cap p).1.2.1, gMap z = G₂.extMap ((φ₂ z).1, v₂.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hback_norm p).2)] with z hz
      have hzn : ‖z‖ < r₂ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₂_lt1).le⟩
      rw [hgMap_eq zc, hg_in zc hzn.le, G₂.extMap_eq _ v₂]; rfl
    have hEq_pt : fMap (e_cap p).1.1.1 = gMap (e_cap p).1.2.1 := by rw [hfMap_eq, hgMap_eq]; exact (e_cap p).2
    have htr := swarmW12_inner_cap_transverseSign_eq orient hσ₁ hσ₂ G₁ G₂ v₁.1 v₂.1
      hc₁ hc₂ fMap gMap (e_cap p).1.1.1 (e_cap p).1.2.1 hEq_pt hfx_ev hgy_ev
    have hp1 : φ₁ (e_cap p).1.1.1 = (e_stab p).1.1 :=
      hφ₁_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    have hp2 : φ₂ (e_cap p).1.2.1 = (e_stab p).1.2 :=
      hφ₂_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    change _ = _ at htr; rw [htr]
    change (σ₁ * σ₂) * manifoldTransverseSign4D orient
      (fun u => G₁.extMap (sphereLocalParam4D (φ₁ (e_cap p).1.1.1) u, v₁.1))
      (fun u => G₂.extMap (sphereLocalParam4D (φ₂ (e_cap p).1.2.1) u, v₂.1))
      (sphereLocalCoord4D (φ₁ (e_cap p).1.1.1)) (sphereLocalCoord4D (φ₂ (e_cap p).1.2.1)) = _
    rw [hp1, hp2, he_sgn p]
  refine ⟨?_, e_cap ∘ inv_core ∘ e_cap.symm, ?_, ?_, ?_, ?_⟩
  · intro x y hEq
    have hfg : f x = g y := by rwa [hfMap_eq x, hgMap_eq y] at hEq
    refine ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp ?_) hEq
    set q : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} := ⟨(x, y), hfg⟩
    have hq_eq : e_cap (e_cap.symm q) = q := e_cap.apply_symm_apply q
    rw [← congrArg (fun t => t.1.1.1) hq_eq, ← congrArg (fun t => t.1.2.1) hq_eq, hsgn_cap (e_cap.symm q)]
    exact mul_ne_zero hσ_ne (hsgn_ne _)
  · intro q; simp [Function.comp_apply, hinv_invol _]
  · intro q h; apply hinv_nofix (e_cap.symm q)
    exact e_cap.injective (by simpa [Function.comp_apply] using h.trans (e_cap.apply_symm_apply q).symm)
  · intro q
    set p := e_cap.symm q
    have hq : q = e_cap p := (e_cap.apply_symm_apply q).symm
    change decide (0 < manifoldTransverseSign4D orient fMap gMap
      (e_cap (inv_core p)).1.1.1 (e_cap (inv_core p)).1.2.1) = _
    rw [hsgn_cap (inv_core p), hinv_opp p, mul_neg]
    conv_rhs => rw [hq, hsgn_cap p]
    have hnz := mul_ne_zero hσ_ne (hsgn_ne p)
    by_cases hpos : 0 < (σ₁ * σ₂) * manifoldTransverseSign4D orient
        (sphereLocalCoreMap4D G₁ p.1.1) (sphereLocalCoreMap4D G₂ p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
    · simp only [hpos, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
    · simp only [hpos, decide_false, Bool.not_false, decide_eq_true_eq]; omega
  · intro q
    set p := e_cap.symm q
    have hq_eq : e_cap p = q := e_cap.apply_symm_apply q
    have hx₁ : q.1.1 = (e_cap p).1.1 := congrArg (fun t => t.1.1) hq_eq.symm
    have hy₁ : q.1.2 = (e_cap p).1.2 := congrArg (fun t => t.1.2) hq_eq.symm
    refine hfill p q.1.1 (e_cap (inv_core p)).1.1 q.1.2 (e_cap (inv_core p)).1.2 q.2 (e_cap (inv_core p)).2
      (hx₁ ▸ (hback_norm p).1) (hback_norm (inv_core p)).1
      (hy₁ ▸ (hback_norm p).2) (hback_norm (inv_core p)).2 ?_ ?_ ?_ ?_
    · rw [hx₁]; exact hφ₁_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    · exact hφ₁_inv _ fun h => by have := (he_far (inv_core p)).1; rw [h, dist_self] at this; linarith
    · rw [hy₁]; exact hφ₂_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    · exact hφ₂_inv _ fun h => by have := (he_far (inv_core p)).2; rw [h, dist_self] at this; linarith

omit [SecondCountableTopology M] in
/-- Same-cap off-diagonal twin of `swarmW14_clause6_distinct`. -/
theorem swarmW14_clause6_self
    (orient : SmoothOrientation4D M) (η_fill : ControlRadius) (Obs : Set M)
    (G : CInfFramedSphere M K) (v : ClosedD2)
    (u_g : SphereS2) (flip_b : Bool)
    {ρ δ_pole : ℝ} (hρ : 0 < ρ) (hρ_half : ρ < 1 / 2)
    (hδ : 0 < δ_pole) (hρ_sm : ρ < δ_pole / 2)
    (f : C(ClosedD2, M)) (fMap : Euc 2 → M)
    (hf_in : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      f x = G.parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
        (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (x : Euc 2)))))
    (hfMap_eq : ∀ x : ClosedD2, fMap x.1 = f x)
    (honly_in : ∀ x y : ClosedD2, x ≠ y → f x = f y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ) ∧ ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ))
    (S_core : Set (SphereS2 × SphereS2))
    (inv_core : S_core → S_core)
    (hinv_invol : Function.Involutive inv_core)
    (hinv_nofix : ∀ p, inv_core p ≠ p)
    (hinv_opp : ∀ p,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G (inv_core p).1.1)
        (sphereLocalCoreMap4D G (inv_core p).1.2)
        (sphereLocalCoord4D (inv_core p).1.1) (sphereLocalCoord4D (inv_core p).1.2) =
      -manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1)
        (sphereLocalCoreMap4D G p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hsgn_ne : ∀ p : S_core,
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1)
        (sphereLocalCoreMap4D G p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) ≠ 0)
    (e_stab : S_core ≃ {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ G.parallelPushoff v q.1 = G.parallelPushoff v q.2})
    (he_far : ∀ p : S_core, δ_pole ≤ dist (e_stab p).1.1 u_g ∧ δ_pole ≤ dist (e_stab p).1.2 u_g)
    (he_sgn : ∀ p : S_core,
      manifoldTransverseSign4D orient
        (fun u => G.extMap (sphereLocalParam4D (e_stab p).1.1 u, v.1))
        (fun u => G.extMap (sphereLocalParam4D (e_stab p).1.2 u, v.1))
        (sphereLocalCoord4D (e_stab p).1.1) (sphereLocalCoord4D (e_stab p).1.2) =
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D G p.1.1)
        (sphereLocalCoreMap4D G p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))
    (hfill : ∀ (p : S_core) (x₁ x₂ y₁ y₂ : ClosedD2) (hf₁ : f x₁ = f y₁) (hf₂ : f x₂ = f y₂),
      ‖(x₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      ‖(y₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      ‖(y₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ) →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (x₁ : Euc 2))) =
        (e_stab p).1.1 →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (x₂ : Euc 2))) =
        (e_stab (inv_core p)).1.1 →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (y₁ : Euc 2))) =
        (e_stab p).1.2 →
      swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g ((16 / (3 * ρ ^ 2)) • (y₂ : Euc 2))) =
        (e_stab (inv_core p)).1.2 →
      ∃ D₁ : C(ClosedD2, M),
        (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = whitneySegLoop f f x₁ x₂ y₁ y₂ hf₁ hf₂ z) ∧
        Disjoint (Set.range D₁) Obs ∧
        HasControlDiameter r η_fill (Set.range D₁)) :
    (∀ x y : ClosedD2, x ≠ y → IsManifoldTransverseAt 4 fMap fMap x.1 y.1) ∧
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D orient fMap fMap p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) Obs ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  let c : ℝ := 16 / (3 * ρ ^ 2)
  have hc : 0 < c := by positivity
  let r₀ : ℝ := 1 / 2 * ((3 / 8 : ℝ) * ρ)
  have hr₀_lt1 : r₀ < 1 := by dsimp only [r₀]; linarith
  let φ : Euc 2 → SphereS2 := fun x => swarmW12SphereFlipHomeo u_g flip_b (swarmW10StereoAtInv u_g (c • x))
  have hφ_inv : ∀ y : SphereS2, y ≠ u_g → φ ((3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ y) = y := by
    intro y hy; dsimp only [φ, c]
    rw [smul_smul, show (16 / (3 * ρ ^ 2)) * (3 / 8 : ℝ) = 2 / ρ ^ 2 by field_simp [hρ.ne']; ring]
    exact swarmW12_innerCap_right_inv u_g flip_b hρ hy
  have hφ_linv : ∀ x : Euc 2, (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (φ x) = x := by
    intro x; dsimp only [φ, c]
    rw [show (16 / (3 * ρ ^ 2)) • x = (2 / ρ ^ 2) • ((8 / 3 : ℝ) • x) by
          rw [smul_smul]; congr 1; field_simp [hρ.ne']; ring,
      swarmW12_innerCap_left_inv u_g flip_b hρ, smul_smul]; norm_num
  have hφ_inj : Function.Injective φ := fun a b h => by
    have := congrArg (fun y => (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ y) h
    rwa [hφ_linv, hφ_linv] at this
  have hback_norm : ∀ p : S_core,
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.1‖ < r₀ ∧
      ‖(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.2‖ < r₀ := fun p => by
    constructor
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
      have h := swarmW12_innerCapInv_norm_lt (flip_b := flip_b) hρ hδ hρ_sm (he_far p).1
      dsimp only [r₀]; linarith
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 8)]
      have h := swarmW12_innerCapInv_norm_lt (flip_b := flip_b) hρ hδ hρ_sm (he_far p).2
      dsimp only [r₀]; linarith
  let toCap : S_core → {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} := fun p =>
    let x : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.1,
      mem_closedBall_zero_iff.mpr ((hback_norm p).1.trans hr₀_lt1).le⟩
    let y : ClosedD2 := ⟨(3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab p).1.2,
      mem_closedBall_zero_iff.mpr ((hback_norm p).2.trans hr₀_lt1).le⟩
    ⟨(x, y), by
      have hx_ne : (e_stab p).1.1 ≠ u_g := fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
      have hy_ne : (e_stab p).1.2 ≠ u_g := fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
      refine ⟨fun hxy => (e_stab p).2.1 ?_, ?_⟩
      · have h1 := congrArg (fun q : ClosedD2 => φ q.1) hxy
        dsimp only [x, y] at h1; rwa [hφ_inv _ hx_ne, hφ_inv _ hy_ne] at h1
      · change f x = f y
        rw [hf_in x (hback_norm p).1.le, hf_in y (hback_norm p).2.le]
        change G.parallelPushoff v (φ x.1) = G.parallelPushoff v (φ y.1)
        rw [hφ_inv _ hx_ne, hφ_inv _ hy_ne]; exact (e_stab p).2.2⟩
  let ofCap : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} → S_core := fun q =>
    e_stab.symm ⟨(φ q.1.1.1, φ q.1.2.1), by
      have hin := honly_in q.1.1 q.1.2 q.2.1 q.2.2
      refine ⟨fun h => q.2.1 (Subtype.ext (hφ_inj h)), ?_⟩
      change G.parallelPushoff v (φ q.1.1.1) = G.parallelPushoff v (φ q.1.2.1)
      dsimp only [φ, c]; rw [← hf_in q.1.1 hin.1, ← hf_in q.1.2 hin.2]; exact q.2.2⟩
  let e_cap : S_core ≃ {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} :=
    { toFun := toCap, invFun := ofCap
      left_inv := fun p => by
        have hx_ne : (e_stab p).1.1 ≠ u_g := fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
        have hy_ne : (e_stab p).1.2 ≠ u_g := fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
        dsimp only [ofCap, toCap]
        exact (congrArg e_stab.symm (Subtype.ext (Prod.ext (hφ_inv _ hx_ne) (hφ_inv _ hy_ne)))).trans
          (Equiv.symm_apply_apply e_stab p)
      right_inv := fun q => by
        apply Subtype.ext; apply Prod.ext <;> apply Subtype.ext
        · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab (e_stab.symm _)).1.1 = q.1.1.1
          rw [Equiv.apply_symm_apply]; exact hφ_linv q.1.1.1
        · change (3 / 8 : ℝ) • swarmW12InnerCapInv u_g flip_b ρ (e_stab (e_stab.symm _)).1.2 = q.1.2.1
          rw [Equiv.apply_symm_apply]; exact hφ_linv q.1.2.1 }
  obtain ⟨σ, hσpm, hσ⟩ := swarmW12_inner_cap_transverseSign_factor (K := K) orient u_g flip_b
  have hσ_sq : σ * σ = 1 := by rcases hσpm with rfl | rfl <;> decide
  have hsgn_cap : ∀ p : S_core,
      manifoldTransverseSign4D orient fMap fMap (e_cap p).1.1.1 (e_cap p).1.2.1 =
        manifoldTransverseSign4D orient
          (sphereLocalCoreMap4D G p.1.1) (sphereLocalCoreMap4D G p.1.2)
          (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := fun p => by
    have hfx_ev : ∀ᶠ z in 𝓝 (e_cap p).1.1.1, fMap z = G.extMap ((φ z).1, v.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hback_norm p).1)] with z hz
      have hzn : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₀_lt1).le⟩
      rw [hfMap_eq zc, hf_in zc hzn.le, G.extMap_eq _ v]; rfl
    have hfy_ev : ∀ᶠ z in 𝓝 (e_cap p).1.2.1, fMap z = G.extMap ((φ z).1, v.1) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hback_norm p).2)] with z hz
      have hzn : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
      let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr (hzn.trans hr₀_lt1).le⟩
      rw [hfMap_eq zc, hf_in zc hzn.le, G.extMap_eq _ v]; rfl
    have hEq_pt : fMap (e_cap p).1.1.1 = fMap (e_cap p).1.2.1 := by rw [hfMap_eq, hfMap_eq]; exact (e_cap p).2.2
    have htr := swarmW12_inner_cap_transverseSign_eq orient hσ hσ G G v.1 v.1
      hc hc fMap fMap (e_cap p).1.1.1 (e_cap p).1.2.1 hEq_pt hfx_ev hfy_ev
    have hp1 : φ (e_cap p).1.1.1 = (e_stab p).1.1 :=
      hφ_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    have hp2 : φ (e_cap p).1.2.1 = (e_stab p).1.2 :=
      hφ_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    change _ = _ at htr; rw [htr, hσ_sq, one_mul]
    change manifoldTransverseSign4D orient
      (fun u => G.extMap (sphereLocalParam4D (φ (e_cap p).1.1.1) u, v.1))
      (fun u => G.extMap (sphereLocalParam4D (φ (e_cap p).1.2.1) u, v.1))
      (sphereLocalCoord4D (φ (e_cap p).1.1.1)) (sphereLocalCoord4D (φ (e_cap p).1.2.1)) = _
    rw [hp1, hp2, he_sgn p]
  refine ⟨?_, e_cap ∘ inv_core ∘ e_cap.symm, ?_, ?_, ?_, ?_⟩
  · intro x y hne hEq
    have hff : f x = f y := by rwa [hfMap_eq x, hfMap_eq y] at hEq
    refine ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp ?_) hEq
    set q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} := ⟨(x, y), hne, hff⟩
    have hq_eq : e_cap (e_cap.symm q) = q := e_cap.apply_symm_apply q
    rw [← congrArg (fun t => t.1.1.1) hq_eq, ← congrArg (fun t => t.1.2.1) hq_eq, hsgn_cap (e_cap.symm q)]
    exact hsgn_ne _
  · intro q; simp [Function.comp_apply, hinv_invol _]
  · intro q h; apply hinv_nofix (e_cap.symm q)
    exact e_cap.injective (by simpa [Function.comp_apply] using h.trans (e_cap.apply_symm_apply q).symm)
  · intro q
    set p := e_cap.symm q
    have hq : q = e_cap p := (e_cap.apply_symm_apply q).symm
    change decide (0 < manifoldTransverseSign4D orient fMap fMap
      (e_cap (inv_core p)).1.1.1 (e_cap (inv_core p)).1.2.1) = _
    rw [hsgn_cap (inv_core p), hinv_opp p]
    conv_rhs => rw [hq, hsgn_cap p]
    have hnz := hsgn_ne p
    by_cases hpos : 0 < manifoldTransverseSign4D orient
        (sphereLocalCoreMap4D G p.1.1) (sphereLocalCoreMap4D G p.1.2)
        (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)
    · simp only [hpos, decide_true, Bool.not_true, decide_eq_false_iff_not]; omega
    · simp only [hpos, decide_false, Bool.not_false, decide_eq_true_eq]; omega
  · intro q
    set p := e_cap.symm q
    have hq_eq : e_cap p = q := e_cap.apply_symm_apply q
    have hx₁ : q.1.1 = (e_cap p).1.1 := congrArg (fun t => t.1.1) hq_eq.symm
    have hy₁ : q.1.2 = (e_cap p).1.2 := congrArg (fun t => t.1.2) hq_eq.symm
    refine hfill p q.1.1 (e_cap (inv_core p)).1.1 q.1.2 (e_cap (inv_core p)).1.2 q.2.2 (e_cap (inv_core p)).2.2
      (hx₁ ▸ (hback_norm p).1) (hback_norm (inv_core p)).1
      (hy₁ ▸ (hback_norm p).2) (hback_norm (inv_core p)).2 ?_ ?_ ?_ ?_
    · rw [hx₁]; exact hφ_inv _ fun h => by have := (he_far p).1; rw [h, dist_self] at this; linarith
    · exact hφ_inv _ fun h => by have := (he_far (inv_core p)).1; rw [h, dist_self] at this; linarith
    · rw [hy₁]; exact hφ_inv _ fun h => by have := (he_far p).2; rw [h, dist_self] at this; linarith
    · exact hφ_inv _ fun h => by have := (he_far (inv_core p)).2; rw [h, dist_self] at this; linarith

end Clause6Engines

end Poincare4DModern.Core
