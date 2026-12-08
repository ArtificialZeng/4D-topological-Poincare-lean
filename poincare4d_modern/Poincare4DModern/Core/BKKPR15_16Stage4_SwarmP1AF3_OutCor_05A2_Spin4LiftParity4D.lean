import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A1_Spin4Cover4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_05A2`: `Spin(4) → SO(4)` Local Section, Path Lifting & Spin-Parity
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_05A2_Spin4LiftParity4D`)

Builds on `OutCor_05A1_Spin4Cover4D` to establish:
1. Explicit 4-term algebraic local inverse (`outCorSpin4AL`, `outCorSpin4AR`, `outCorSpin4LocalInv`)
   on `{A | ∀ j, ‖col A j - eⱼ‖ < 1/4}`.
2. Uniqueness (`outCorSpin4_lift_unique`) and existence (`outCorSpin4_pathLift_exists`) of
   continuous `Spin(4)` lifts for paths in `SO(4)`.
3. Spin-parity predicate `OutCorSpinLoopEven` on `SO(4)` loops, multiplicative product rule
   (`outCorSpinLoopEven_mul`), and free-homotopy invariance (`outCorSpinLoopEven_homotopy`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Classical BigOperators

/-- Open neighborhood of `I₄` where the explicit 4-term quaternion local inverse is valid. -/
def outCorSpin4NearId (A : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ j : Fin 4, ‖outCorMatCol A j - outCorE4 j‖ < 1 / 4

/-- Left quaternion extractor `A_L(A) = (1/4) ∑ A(eⱼ) * \bar{eⱼ}`. -/
def outCorSpin4AL (A : Matrix (Fin 4) (Fin 4) ℝ) : Euc4 :=
  (1 / 4 : ℝ) • ∑ j : Fin 4, outCorQuatMul (outCorMatCol A j) (outCorQuatConj (outCorE4 j))

/-- Right quaternion extractor `A_R(A) = (1/4) ∑ \bar{eⱼ} * A(eⱼ)`. -/
def outCorSpin4AR (A : Matrix (Fin 4) (Fin 4) ℝ) : Euc4 :=
  (1 / 4 : ℝ) • ∑ j : Fin 4, outCorQuatMul (outCorQuatConj (outCorE4 j)) (outCorMatCol A j)

lemma outCorSpin4AL_act (p : OutCorSpin4) :
    outCorSpin4AL (outCorSpin4Mat p) = (p.2.1 0) • p.1.1 := by
  ext i
  simp only [outCorSpin4AL, Fin.sum_univ_four, outCorMatCol, outCorSpin4Mat, outCorQuatMul,
    outCorQuatConj, outCorE4, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  fin_cases i <;> simp <;> ring

lemma outCorSpin4AR_act (p : OutCorSpin4) :
    outCorSpin4AR (outCorSpin4Mat p) = (p.1.1 0) • outCorQuatConj p.2.1 := by
  ext i
  simp only [outCorSpin4AR, Fin.sum_univ_four, outCorMatCol, outCorSpin4Mat, outCorQuatMul,
    outCorQuatConj, outCorE4, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
  fin_cases i <;> simp <;> ring

lemma outCorSpin4AL_one : outCorSpin4AL 1 = outCorE4 0 := by
  have h := outCorSpin4AL_act outCorSpin4One
  rw [outCorSpin4Mat_one] at h
  simpa [outCorSpin4One, outCorE4] using h

lemma outCorSpin4AR_one : outCorSpin4AR 1 = outCorE4 0 := by
  have h := outCorSpin4AR_act outCorSpin4One
  rw [outCorSpin4Mat_one] at h
  rw [h]; ext i; fin_cases i <;> simp [outCorSpin4One, outCorQuatConj, outCorE4]

lemma outCorSpin4_nearId_AL_AR {A : Matrix (Fin 4) (Fin 4) ℝ} (h : outCorSpin4NearId A) :
    3 / 4 < (outCorSpin4AL A) 0 ∧ 3 / 4 < ‖outCorSpin4AL A‖ ∧
    3 / 4 < (outCorSpin4AR A) 0 ∧ 3 / 4 < ‖outCorSpin4AR A‖ := by
  have hAL_sub : outCorSpin4AL A - outCorE4 0 =
      (1 / 4 : ℝ) • ∑ j : Fin 4, outCorQuatMul (outCorMatCol A j - outCorE4 j) (outCorQuatConj (outCorE4 j)) := by
    rw [← outCorSpin4AL_one]
    ext i
    fin_cases i <;> simp [outCorSpin4AL, Fin.sum_univ_four, outCorMatCol, outCorQuatMul, outCorQuatConj, outCorE4]
    ring
  have hAR_sub : outCorSpin4AR A - outCorE4 0 =
      (1 / 4 : ℝ) • ∑ j : Fin 4, outCorQuatMul (outCorQuatConj (outCorE4 j)) (outCorMatCol A j - outCorE4 j) := by
    rw [← outCorSpin4AR_one]
    ext i
    fin_cases i <;> simp [outCorSpin4AR, Fin.sum_univ_four, outCorMatCol, outCorQuatMul, outCorQuatConj, outCorE4]
    ring
  have hAL_lt : ‖outCorSpin4AL A - outCorE4 0‖ < 1 / 4 := by
    rw [hAL_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hsum : ‖∑ j : Fin 4, outCorQuatMul (outCorMatCol A j - outCorE4 j) (outCorQuatConj (outCorE4 j))‖ ≤
        ∑ j : Fin 4, ‖outCorQuatMul (outCorMatCol A j - outCorE4 j) (outCorQuatConj (outCorE4 j))‖ :=
      norm_sum_le _ _
    have hterm (j : Fin 4) :
        ‖outCorQuatMul (outCorMatCol A j - outCorE4 j) (outCorQuatConj (outCorE4 j))‖ < 1 / 4 := by
      rw [norm_outCorQuatMul, norm_outCorQuatConj, outCorE4_norm, mul_one]; exact h j
    have hlt : ∑ j : Fin 4, ‖outCorQuatMul (outCorMatCol A j - outCorE4 j) (outCorQuatConj (outCorE4 j))‖ < 1 := by
      rw [Fin.sum_univ_four]; linarith [hterm 0, hterm 1, hterm 2, hterm 3]
    linarith
  have hAR_lt : ‖outCorSpin4AR A - outCorE4 0‖ < 1 / 4 := by
    rw [hAR_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hsum : ‖∑ j : Fin 4, outCorQuatMul (outCorQuatConj (outCorE4 j)) (outCorMatCol A j - outCorE4 j)‖ ≤
        ∑ j : Fin 4, ‖outCorQuatMul (outCorQuatConj (outCorE4 j)) (outCorMatCol A j - outCorE4 j)‖ :=
      norm_sum_le _ _
    have hterm (j : Fin 4) :
        ‖outCorQuatMul (outCorQuatConj (outCorE4 j)) (outCorMatCol A j - outCorE4 j)‖ < 1 / 4 := by
      rw [norm_outCorQuatMul, norm_outCorQuatConj, outCorE4_norm, one_mul]; exact h j
    have hlt : ∑ j : Fin 4, ‖outCorQuatMul (outCorQuatConj (outCorE4 j)) (outCorMatCol A j - outCorE4 j)‖ < 1 := by
      rw [Fin.sum_univ_four]; linarith [hterm 0, hterm 1, hterm 2, hterm 3]
    linarith
  have hL0 : |(outCorSpin4AL A) 0 - 1| < 1 / 4 := by
    have h1 := PiLp.norm_apply_le (outCorSpin4AL A - outCorE4 0) 0
    simpa [Real.norm_eq_abs, outCorE4] using h1.trans_lt hAL_lt
  have hR0 : |(outCorSpin4AR A) 0 - 1| < 1 / 4 := by
    have h1 := PiLp.norm_apply_le (outCorSpin4AR A - outCorE4 0) 0
    simpa [Real.norm_eq_abs, outCorE4] using h1.trans_lt hAR_lt
  have hLn : (outCorSpin4AL A) 0 ≤ ‖outCorSpin4AL A‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (outCorSpin4AL A) 0)
  have hRn : (outCorSpin4AR A) 0 ≤ ‖outCorSpin4AR A‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (outCorSpin4AR A) 0)
  exact ⟨by linarith [(abs_lt.mp hL0).1], by linarith [(abs_lt.mp hL0).1],
    by linarith [(abs_lt.mp hR0).1], by linarith [(abs_lt.mp hR0).1]⟩

/-- Explicit local section `SO(4) ∩ U_id → Spin(4)` sending `I₄` to `(1, 1)`. -/
def outCorSpin4LocalInv (A : Matrix (Fin 4) (Fin 4) ℝ) (h : outCorSpin4NearId A) : OutCorSpin4 :=
  let hB := outCorSpin4_nearId_AL_AR h
  (⟨‖outCorSpin4AL A‖⁻¹ • outCorSpin4AL A, by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_mul_cancel₀ (by linarith)]⟩,
   ⟨‖outCorSpin4AR A‖⁻¹ • outCorQuatConj (outCorSpin4AR A), by
      rw [norm_smul, norm_outCorQuatConj, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
        inv_mul_cancel₀ (by linarith)]⟩)

lemma outCorSpin4LocalInv_act {A : Matrix (Fin 4) (Fin 4) ℝ} (hSO : OutCorIsSO4 A)
    (h : outCorSpin4NearId A) :
    outCorSpin4Mat (outCorSpin4LocalInv A h) = A := by
  obtain ⟨p, rfl⟩ := outCorSpin4Mat_surj_SO4 hSO
  have hB := outCorSpin4_nearId_AL_AR h
  have hAL := outCorSpin4AL_act p
  have hAR := outCorSpin4AR_act p
  have hprod : 3 / 4 < p.2.1 0 * p.1.1 0 := by
    have h0 := hB.1; rw [hAL] at h0; simpa using h0
  have hnL : ‖outCorSpin4AL (outCorSpin4Mat p)‖ = |p.2.1 0| := by
    rw [hAL, norm_smul, Real.norm_eq_abs, p.1.2, mul_one]
  have hnR : ‖outCorSpin4AR (outCorSpin4Mat p)‖ = |p.1.1 0| := by
    rw [hAR, norm_smul, Real.norm_eq_abs, norm_outCorQuatConj, p.2.2, mul_one]
  by_cases hp1 : 0 < p.1.1 0
  · have hp2 : 0 < p.2.1 0 := by nlinarith
    have heq : outCorSpin4LocalInv (outCorSpin4Mat p) h = p := by
      ext i
      · change (‖outCorSpin4AL (outCorSpin4Mat p)‖⁻¹ • outCorSpin4AL (outCorSpin4Mat p)) i = p.1.1 i
        rw [hnL, abs_of_pos hp2, hAL, smul_smul, inv_mul_cancel₀ hp2.ne', one_smul]
      · change (‖outCorSpin4AR (outCorSpin4Mat p)‖⁻¹ • outCorQuatConj (outCorSpin4AR (outCorSpin4Mat p))) i = p.2.1 i
        rw [hnR, abs_of_pos hp1, hAR, outCorQuatConj_smul, outCorQuatConj_conj, smul_smul,
          inv_mul_cancel₀ hp1.ne', one_smul]
    rw [heq]
  · have hp1' : p.1.1 0 < 0 := lt_of_le_of_ne (not_lt.mp hp1) (by intro hz; rw [hz, mul_zero] at hprod; linarith)
    have hp2' : p.2.1 0 < 0 := by nlinarith
    have heq : outCorSpin4LocalInv (outCorSpin4Mat p) h = outCorSpin4Neg p := by
      ext i
      · change (‖outCorSpin4AL (outCorSpin4Mat p)‖⁻¹ • outCorSpin4AL (outCorSpin4Mat p)) i = (-p.1.1) i
        rw [hnL, abs_of_neg hp2', hAL, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hp2'.ne, neg_one_smul]
      · change (‖outCorSpin4AR (outCorSpin4Mat p)‖⁻¹ • outCorQuatConj (outCorSpin4AR (outCorSpin4Mat p))) i = (-p.2.1) i
        rw [hnR, abs_of_neg hp1', hAR, outCorQuatConj_smul, outCorQuatConj_conj, smul_smul,
          inv_neg, neg_mul, inv_mul_cancel₀ hp1'.ne, neg_one_smul]
    rw [heq, outCorSpin4Mat_neg]

lemma outCorSpin4LocalInv_one (h : outCorSpin4NearId 1) :
    outCorSpin4LocalInv 1 h = outCorSpin4One := by
  ext i
  · change (‖outCorSpin4AL 1‖⁻¹ • outCorSpin4AL 1) i = (outCorE4 0) i
    rw [outCorSpin4AL_one, outCorE4_norm]; simp
  · change (‖outCorSpin4AR 1‖⁻¹ • outCorQuatConj (outCorSpin4AR 1)) i = (outCorE4 0) i
    rw [outCorSpin4AR_one, outCorE4_norm]; fin_cases i <;> simp [outCorQuatConj, outCorE4]

lemma continuous_outCorSpin4LocalInv_comp {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin 4) (Fin 4) ℝ} (hf : Continuous f) (hnear : ∀ x, outCorSpin4NearId (f x)) :
    Continuous (fun x => outCorSpin4LocalInv (f x) (hnear x)) := by
  have hcol (j : Fin 4) : Continuous (fun x => outCorMatCol (f x) j) := by
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    exact (continuous_apply j).comp ((continuous_apply i).comp hf)
  have hAL : Continuous (fun x => outCorSpin4AL (f x)) := by
    unfold outCorSpin4AL
    exact (continuous_finsetSum (Finset.univ : Finset (Fin 4)) fun j _ =>
      continuous_outCorQuatMul.comp ((hcol j).prodMk continuous_const)).const_smul (1 / 4 : ℝ)
  have hAR : Continuous (fun x => outCorSpin4AR (f x)) := by
    unfold outCorSpin4AR
    exact (continuous_finsetSum (Finset.univ : Finset (Fin 4)) fun j _ =>
      continuous_outCorQuatMul.comp (continuous_const.prodMk (hcol j))).const_smul (1 / 4 : ℝ)
  refine Continuous.prodMk ?_ ?_
  · refine Continuous.subtype_mk ((hAL.norm.inv₀ fun x => by linarith [(outCorSpin4_nearId_AL_AR (hnear x)).2.1]).smul hAL) _
  · refine Continuous.subtype_mk
      ((hAR.norm.inv₀ fun x => by linarith [(outCorSpin4_nearId_AL_AR (hnear x)).2.2.2]).smul
        (continuous_outCorQuatConj.comp hAR)) _

/-- Uniqueness of continuous `Spin(4)` lifts on any connected space `X`. -/
theorem outCorSpin4_lift_unique {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {α β : X → OutCorSpin4} (hα : Continuous α) (hβ : Continuous β)
    (hproj : ∀ x, outCorSpin4Mat (α x) = outCorSpin4Mat (β x))
    {x₀ : X} (h0 : α x₀ = β x₀) : α = β := by
  let S : Set X := {x | α x = β x}
  have hS_cl : IsClosed S := isClosed_eq hα hβ
  have hS_op : IsOpen S := by
    have heq : S = {x | 0 < ∑ i : Fin 4, (α x).1.1 i * (β x).1.1 i} := by
      ext x
      simp only [S, Set.mem_ofPred_eq]
      rcases (outCorSpin4Mat_eq_iff (α x) (β x)).mp (hproj x) with h1 | h2
      · have hsum : ∑ i : Fin 4, (α x).1.1 i * (β x).1.1 i = 1 := by
          rw [h1, Fin.sum_univ_four]
          have hn := outCorEuc4_norm_sq (β x).1.1; rw [(β x).1.2] at hn; linarith
        exact ⟨fun _ => by rw [hsum]; norm_num, fun _ => h1⟩
      · have hne : α x ≠ β x := by
          intro he; rw [he] at h2
          have h00 := congrArg (fun p : OutCorSpin4 => p.1.1) h2
          change (β x).1.1 = -(β x).1.1 at h00
          have hz : (β x).1.1 = 0 := by
            ext i; have := congrArg (fun v : Euc4 => v i) h00
            simp only [PiLp.neg_apply, PiLp.zero_apply] at this ⊢; linarith
          have hn := (β x).1.2; rw [hz, norm_zero] at hn; norm_num at hn
        have hsum : ∑ i : Fin 4, (α x).1.1 i * (β x).1.1 i = -1 := by
          rw [h2, Fin.sum_univ_four]
          have hn := outCorEuc4_norm_sq (β x).1.1; rw [(β x).1.2] at hn
          simp [outCorSpin4Neg]; linarith
        exact ⟨fun hx => absurd hx hne, fun hpos => by rw [hsum] at hpos; norm_num at hpos⟩
    rw [heq]
    refine isOpen_lt continuous_const (continuous_finsetSum (Finset.univ : Finset (Fin 4)) fun i _ => ?_)
    exact (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_subtype_val.comp (continuous_fst.comp hα))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_subtype_val.comp (continuous_fst.comp hβ))))
  have hSu : S = Set.univ := isClopen_iff.mp ⟨hS_cl, hS_op⟩ |>.resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x₀, h0⟩)
  funext x
  exact Set.eq_univ_iff_forall.mp hSu x

lemma outCorIsSO4_mul_transpose {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : OutCorIsSO4 A) :
    A * A.transpose = 1 := by
  obtain ⟨p, rfl⟩ := outCorSpin4Mat_surj_SO4 hA
  rw [← outCorSpin4Mat_inv, ← outCorSpin4Mat_mul]
  have h : outCorSpin4Mul p (outCorSpin4Inv p) = outCorSpin4One := by
    ext i <;> simp [outCorSpin4Mul, outCorSpin4Inv, outCorSpin4One, outCorQuatMul_conj_self, p.1.2, p.2.2]
  rw [h, outCorSpin4Mat_one]

/-- Existence of a continuous `Spin(4)` path lift for any continuous path in `SO(4)`. -/
theorem outCorSpin4_pathLift_exists {γ : unitInterval → Matrix (Fin 4) (Fin 4) ℝ}
    (hγ : Continuous γ) (hSO : ∀ t, OutCorIsSO4 (γ t)) (p₀ : OutCorSpin4)
    (hp₀ : outCorSpin4Mat p₀ = γ 0) :
    ∃ α : unitInterval → OutCorSpin4, Continuous α ∧ α 0 = p₀ ∧ ∀ t, outCorSpin4Mat (α t) = γ t := by
  let g : unitInterval × unitInterval → Matrix (Fin 4) (Fin 4) ℝ := fun q => (γ q.1).transpose * γ q.2
  have hg_cont : Continuous g := by
    have ht : Continuous (fun q : unitInterval × unitInterval => (γ q.1).transpose) :=
      continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply i).comp ((continuous_apply j).comp (hγ.comp continuous_fst))
    exact ht.matrix_mul (hγ.comp continuous_snd)
  have hU_open : IsOpen {A : Matrix (Fin 4) (Fin 4) ℝ | outCorSpin4NearId A} := by
    have heq : {A : Matrix (Fin 4) (Fin 4) ℝ | outCorSpin4NearId A} =
        ⋂ j : Fin 4, {A | ‖outCorMatCol A j - outCorE4 j‖ < 1 / 4} := by ext A; simp [outCorSpin4NearId]
    rw [heq]
    refine isOpen_iInter_of_finite fun j => isOpen_lt ?_ continuous_const
    have hcol : Continuous (fun A : Matrix (Fin 4) (Fin 4) ℝ => outCorMatCol A j) :=
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
        (continuous_pi fun i => (continuous_apply j).comp (continuous_apply i))
    exact (hcol.sub continuous_const).norm
  have hdiag : ∀ t : unitInterval, (t, t) ∈ g ⁻¹' {A | outCorSpin4NearId A} := by
    intro t
    change outCorSpin4NearId ((γ t).transpose * γ t)
    rw [(hSO t).1]
    intro j
    have hcol : outCorMatCol (1 : Matrix (Fin 4) (Fin 4) ℝ) j = outCorE4 j := by
      ext i; simp [outCorMatCol, outCorE4, Matrix.one_apply]
    rw [hcol, sub_self, norm_zero]; norm_num
  have hopen_pre : IsOpen (g ⁻¹' {A | outCorSpin4NearId A}) := hU_open.preimage hg_cont
  have hdelta : ∃ δ : ℝ, 0 < δ ∧ ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ δ → outCorSpin4NearId (g (s, t)) := by
    have hball : ∀ t : unitInterval, ∃ r : ℝ, 0 < r ∧ Metric.ball (t, t) r ⊆ g ⁻¹' {A | outCorSpin4NearId A} :=
      fun t => Metric.isOpen_iff.mp hopen_pre (t, t) (hdiag t)
    choose r hr hsub using hball
    let cover : unitInterval → Set unitInterval := fun t => Metric.ball t (r t / 2)
    obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover cover (fun t => Metric.isOpen_ball)
      (fun t _ => Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (by linarith [hr t])⟩)
    have hSne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty.mp h] at hS
      have : (0 : unitInterval) ∈ (∅ : Set unitInterval) := by simpa using hS (Set.mem_univ 0)
      exact this
    let δ := (S.inf' hSne (fun t => r t / 2)) / 2
    have hδ0 : 0 < δ := by
      dsimp only [δ]
      have hpos : 0 < S.inf' hSne (fun t => r t / 2) :=
        (Finset.lt_inf'_iff hSne).mpr fun t _ => by linarith [hr t]
      linarith
    refine ⟨δ, hδ0, fun s t hst => ?_⟩
    have hs := hS (Set.mem_univ s)
    simp only [Set.mem_iUnion, cover] at hs
    obtain ⟨c, hcS, hsc⟩ := hs
    have hle : 2 * δ ≤ r c / 2 := by
      dsimp only [δ]; linarith [Finset.inf'_le (fun u => r u / 2) hcS]
    have hdist_s : dist s c < r c := lt_trans (Metric.mem_ball.mp hsc) (by linarith [hr c])
    have hdist_t : dist t c < r c := by
      calc dist t c ≤ dist t s + dist s c := dist_triangle t s c
        _ = |(t : ℝ) - (s : ℝ)| + dist s c := by rfl
        _ = |(s : ℝ) - (t : ℝ)| + dist s c := by rw [abs_sub_comm]
        _ ≤ δ + r c / 2 := add_le_add hst (Metric.mem_ball.mp hsc).le
        _ < r c := by linarith
    exact hsub c (Metric.mem_ball.mpr (max_lt hdist_s hdist_t))
  obtain ⟨δ, hδ0, hδ⟩ := hdelta
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : 0 < N := by
    by_contra h; have h0 : N = 0 := Nat.eq_zero_of_not_pos h; rw [h0] at hN; simp at hN; linarith [div_pos one_pos hδ0]
  have hstep : (1 : ℝ) / N ≤ δ := by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
    rw [div_le_iff₀ hN0]; rw [div_lt_iff₀ hδ0] at hN; linarith
  let cap (k : ℕ) (t : unitInterval) : unitInterval :=
    ⟨min ((k : ℝ) / N) (t : ℝ), le_min (by positivity) t.2.1, (min_le_right _ _).trans t.2.2⟩
  have hcap_cont (k : ℕ) : Continuous (cap k) :=
    Continuous.subtype_mk (continuous_const.min continuous_subtype_val) _
  have hcap_step (k : ℕ) (t : unitInterval) : |(cap k t : ℝ) - (cap (k + 1) t : ℝ)| ≤ δ := by
    change |min ((k : ℝ) / N) (t : ℝ) - min (((k + 1 : ℕ) : ℝ) / N) (t : ℝ)| ≤ δ
    have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N := by
      have : (k : ℝ) ≤ (k + 1 : ℕ) := by push_cast; linarith
      exact div_le_div_of_nonneg_right this (Nat.cast_nonneg N)
    have hdiff : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; ring
    have h1 : min ((k : ℝ) / N) (t : ℝ) ≤ min (((k + 1 : ℕ) : ℝ) / N) (t : ℝ) :=
      min_le_min_right _ hle
    rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    have h2 : min (((k + 1 : ℕ) : ℝ) / N) (t : ℝ) - min ((k : ℝ) / N) (t : ℝ) ≤ 1 / N := by
      by_cases ht1 : (t : ℝ) ≤ (k : ℝ) / N
      · rw [min_eq_right ht1, min_eq_right (ht1.trans hle)]; linarith [div_nonneg (zero_le_one : (0:ℝ) ≤ 1) (Nat.cast_nonneg N)]
      · rw [min_eq_left (le_of_not_ge ht1)]
        linarith [min_le_left (((k + 1 : ℕ) : ℝ) / N) (t : ℝ), hdiff]
    exact h2.trans hstep
  have hrec : ∀ k : ℕ, ∃ α : unitInterval → OutCorSpin4,
      Continuous α ∧ α 0 = p₀ ∧ ∀ t, outCorSpin4Mat (α t) = γ (cap k t) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => p₀, continuous_const, rfl, fun t => ?_⟩
      have hc0 : cap 0 t = 0 := by ext; simp [cap, min_eq_left t.2.1]
      rw [hc0, hp₀]
    | succ k ih =>
      obtain ⟨α, hαc, hα0, hαm⟩ := ih
      let step (t : unitInterval) : OutCorSpin4 :=
        outCorSpin4LocalInv (g (cap k t, cap (k + 1) t)) (hδ _ _ (hcap_step k t))
      have hstep_c : Continuous step :=
        continuous_outCorSpin4LocalInv_comp (hg_cont.comp ((hcap_cont k).prodMk (hcap_cont (k + 1)))) _
      refine ⟨fun t => outCorSpin4Mul (α t) (step t),
        continuous_outCorSpin4Mul.comp (hαc.prodMk hstep_c), ?_, fun t => ?_⟩
      · have h0k : cap k 0 = 0 := by ext; simp [cap, show (0 : ℝ) ≤ (k : ℝ) / N by positivity]
        have h0k1 : cap (k + 1) 0 = 0 := by ext; simp [cap, show (0 : ℝ) ≤ ((k : ℝ) + 1) / N by positivity]
        have hg0 : g (cap k 0, cap (k + 1) 0) = 1 := by dsimp only [g]; rw [h0k, h0k1, (hSO 0).1]
        have hs0 : step 0 = outCorSpin4One := by
          dsimp only [step]
          have : outCorSpin4LocalInv (g (cap k 0, cap (k + 1) 0)) (hδ _ _ (hcap_step k 0)) =
              outCorSpin4LocalInv 1 (hg0 ▸ hδ _ _ (hcap_step k 0)) := by congr 1
          rw [this, outCorSpin4LocalInv_one]
        dsimp only; rw [hα0, hs0, outCorSpin4Mul_one_right]
      · rw [outCorSpin4Mat_mul, hαm t,
          outCorSpin4LocalInv_act (outCorIsSO4_mul ⟨by rw [Matrix.transpose_transpose]; exact outCorIsSO4_mul_transpose (hSO (cap k t)),
            by rw [Matrix.det_transpose]; exact (hSO _).2⟩ (hSO _))]
        dsimp only [g]
        rw [← Matrix.mul_assoc, outCorIsSO4_mul_transpose (hSO (cap k t)), Matrix.one_mul]
  obtain ⟨α, hαc, hα0, hαm⟩ := hrec N
  refine ⟨α, hαc, hα0, fun t => ?_⟩
  have hcN : cap N t = t := by
    ext; change min ((N : ℝ) / N) (t : ℝ) = (t : ℝ)
    rw [div_self (Nat.cast_ne_zero.mpr hNpos.ne'), min_eq_right t.2.2]
  rw [hαm t, hcN]

/-- A continuous loop `γ : [0, 1] → SO(4)` (`γ 1 = γ 0`) is **spin-even** if its continuous
`Spin(4)` lift closes up (`α 1 = α 0`); otherwise it is **spin-odd** (`α 1 = -α 0`). -/
def OutCorSpinLoopEven (γ : unitInterval → Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ α : unitInterval → OutCorSpin4, Continuous α ∧ (∀ t, outCorSpin4Mat (α t) = γ t) ∧ α 1 = α 0

lemma outCorSpinLoopEven_iff_any_lift {γ : unitInterval → Matrix (Fin 4) (Fin 4) ℝ}
    {α : unitInterval → OutCorSpin4} (hα : Continuous α) (hproj : ∀ t, outCorSpin4Mat (α t) = γ t) :
    OutCorSpinLoopEven γ ↔ α 1 = α 0 := by
  constructor
  · rintro ⟨β, hβc, hβp, hβ1⟩
    rcases (outCorSpin4Mat_eq_iff (α 0) (β 0)).mp ((hproj 0).trans (hβp 0).symm) with h0 | h0
    · have hEq := outCorSpin4_lift_unique hα hβc (fun t => (hproj t).trans (hβp t).symm) h0
      rw [hEq]; exact hβ1
    · have hβneg : Continuous (fun t => outCorSpin4Neg (β t)) :=
        Continuous.prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_fst.comp hβc)).neg _)
          (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_snd.comp hβc)).neg _)
      have hEq := outCorSpin4_lift_unique hα hβneg
        (fun t => (hproj t).trans ((outCorSpin4Mat_neg (β t)).trans (hβp t)).symm) h0
      have := congrFun hEq 1; have h0' := congrFun hEq 0
      rw [this, h0', hβ1]
  · intro h1; exact ⟨α, hα, hproj, h1⟩

/-- **Product rule for spin-parity of `SO(4)` loops**. -/
theorem outCorSpinLoopEven_mul {γ₁ γ₂ : unitInterval → Matrix (Fin 4) (Fin 4) ℝ}
    (hγ₁ : Continuous γ₁) (hSO₁ : ∀ t, OutCorIsSO4 (γ₁ t)) (hl₁ : γ₁ 1 = γ₁ 0)
    (hγ₂ : Continuous γ₂) (hSO₂ : ∀ t, OutCorIsSO4 (γ₂ t)) (hl₂ : γ₂ 1 = γ₂ 0) :
    OutCorSpinLoopEven (fun t => γ₁ t * γ₂ t) ↔ (OutCorSpinLoopEven γ₁ ↔ OutCorSpinLoopEven γ₂) := by
  obtain ⟨p₁, hp₁⟩ := outCorSpin4Mat_surj_SO4 (hSO₁ 0)
  obtain ⟨p₂, hp₂⟩ := outCorSpin4Mat_surj_SO4 (hSO₂ 0)
  obtain ⟨α₁, hα₁c, _, hα₁p⟩ := outCorSpin4_pathLift_exists hγ₁ hSO₁ p₁ hp₁
  obtain ⟨α₂, hα₂c, _, hα₂p⟩ := outCorSpin4_pathLift_exists hγ₂ hSO₂ p₂ hp₂
  let α (t : unitInterval) := outCorSpin4Mul (α₁ t) (α₂ t)
  have hαc : Continuous α := continuous_outCorSpin4Mul.comp (hα₁c.prodMk hα₂c)
  have hαp (t) : outCorSpin4Mat (α t) = γ₁ t * γ₂ t := by rw [outCorSpin4Mat_mul, hα₁p t, hα₂p t]
  rw [outCorSpinLoopEven_iff_any_lift hαc hαp, outCorSpinLoopEven_iff_any_lift hα₁c hα₁p,
    outCorSpinLoopEven_iff_any_lift hα₂c hα₂p]
  have hne (q : OutCorSpin4) : outCorSpin4Neg q ≠ q := by
    intro h; have h0 := congrArg (fun p : OutCorSpin4 => p.1.1) h
    have hz : q.1.1 = 0 := by
      ext i; have := congrArg (fun v : Euc4 => v i) h0
      simp only [outCorSpin4Neg, PiLp.neg_apply, PiLp.zero_apply] at this ⊢; linarith
    have hn := q.1.2; rw [hz, norm_zero] at hn; norm_num at hn
  rcases (outCorSpin4Mat_eq_iff (α₁ 1) (α₁ 0)).mp ((hα₁p 1).trans (hl₁.trans (hα₁p 0).symm)) with h1 | h1 <;>
  rcases (outCorSpin4Mat_eq_iff (α₂ 1) (α₂ 0)).mp ((hα₂p 1).trans (hl₂.trans (hα₂p 0).symm)) with h2 | h2
  · simp [α, h1, h2]
  · have hmul : α 1 = outCorSpin4Neg (α 0) := by
      dsimp only [α]; rw [h1, h2]; ext i <;> simp [outCorSpin4Mul, outCorSpin4Neg, outCorQuatMul_neg_right]
    simp [hmul, h1, h2, hne]
  · have hmul : α 1 = outCorSpin4Neg (α 0) := by
      dsimp only [α]; rw [h1, h2, outCorSpin4Mul_neg_left]
    simp [hmul, h1, h2, hne]
  · have hmul : α 1 = α 0 := by
      dsimp only [α]; rw [h1, h2]; ext i <;> simp [outCorSpin4Mul, outCorSpin4Neg,
        outCorQuatMul_neg_left, outCorQuatMul_neg_right]
    simp [hmul, h1, h2, hne]

/-- **Free-homotopy invariance of spin-parity in `SO(4)`**. -/
theorem outCorSpinLoopEven_homotopy {H : unitInterval × unitInterval → Matrix (Fin 4) (Fin 4) ℝ}
    (hH : Continuous H) (hSO : ∀ q, OutCorIsSO4 (H q))
    (hloop : ∀ s : unitInterval, H (s, 1) = H (s, 0)) :
    OutCorSpinLoopEven (fun t => H (0, t)) ↔ OutCorSpinLoopEven (fun t => H (1, t)) := by
  let S : Set unitInterval := {s | OutCorSpinLoopEven (fun t => H (s, t))}
  have hclopen : ∀ s₀ : unitInterval, ∃ U : Set unitInterval, IsOpen U ∧ s₀ ∈ U ∧
      ∀ s ∈ U, (s ∈ S ↔ s₀ ∈ S) := by
    intro s₀
    obtain ⟨p₀, hp₀⟩ := outCorSpin4Mat_surj_SO4 (hSO (s₀, 0))
    obtain ⟨α₀, hα₀c, _, hα₀p⟩ := outCorSpin4_pathLift_exists
      (show Continuous (fun t => H (s₀, t)) from hH.comp (continuous_const.prodMk continuous_id))
      (fun t => hSO (s₀, t)) p₀ hp₀
    have hU_open : IsOpen {A : Matrix (Fin 4) (Fin 4) ℝ | outCorSpin4NearId A} := by
      have heq : {A : Matrix (Fin 4) (Fin 4) ℝ | outCorSpin4NearId A} =
          ⋂ j : Fin 4, {A | ‖outCorMatCol A j - outCorE4 j‖ < 1 / 4} := by ext A; simp [outCorSpin4NearId]
      rw [heq]
      refine isOpen_iInter_of_finite fun j => isOpen_lt ?_ continuous_const
      exact (((EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
        (continuous_pi fun i => (continuous_apply j).comp (continuous_apply i))).sub continuous_const).norm
    let D : unitInterval × unitInterval → Matrix (Fin 4) (Fin 4) ℝ :=
      fun q => (H (s₀, q.2)).transpose * H (q.1, q.2)
    have hDc : Continuous D := by
      have ht : Continuous (fun q : unitInterval × unitInterval => (H (s₀, q.2)).transpose) :=
        continuous_pi fun i => continuous_pi fun j =>
          (continuous_apply i).comp ((continuous_apply j).comp (hH.comp (continuous_const.prodMk continuous_snd)))
      exact ht.matrix_mul hH
    have hslice : ∀ t : unitInterval, (s₀, t) ∈ D ⁻¹' {A | outCorSpin4NearId A} := by
      intro t
      change outCorSpin4NearId ((H (s₀, t)).transpose * H (s₀, t))
      rw [(hSO (s₀, t)).1]; intro j
      have hc : outCorMatCol (1 : Matrix (Fin 4) (Fin 4) ℝ) j = outCorE4 j := by
        ext i; simp [outCorMatCol, outCorE4, Matrix.one_apply]
      rw [hc, sub_self, norm_zero]; norm_num
    obtain ⟨U, V, hUo, _, hs₀U, hunivV, hTube⟩ := generalized_tube_lemma
      (isCompact_singleton (x := s₀)) isCompact_univ (hU_open.preimage hDc)
      (fun q hq => by
        have h1 : q.1 = s₀ := Set.mem_singleton_iff.mp hq.1
        rw [show q = (s₀, q.2) from Prod.ext h1 rfl]; exact hslice q.2)
    refine ⟨U, hUo, hs₀U (Set.mem_singleton s₀), fun s hs => ?_⟩
    have hnear (t : unitInterval) : outCorSpin4NearId (D (s, t)) := hTube ⟨hs, hunivV (Set.mem_univ t)⟩
    let q_lift (t : unitInterval) : OutCorSpin4 := outCorSpin4LocalInv (D (s, t)) (hnear t)
    have hqc : Continuous q_lift :=
      continuous_outCorSpin4LocalInv_comp (hDc.comp (continuous_const.prodMk continuous_id)) hnear
    let α_s (t : unitInterval) : OutCorSpin4 := outCorSpin4Mul (α₀ t) (q_lift t)
    have hα_sc : Continuous α_s := continuous_outCorSpin4Mul.comp (hα₀c.prodMk hqc)
    have hα_sp (t : unitInterval) : outCorSpin4Mat (α_s t) = H (s, t) := by
      rw [outCorSpin4Mat_mul, hα₀p t, outCorSpin4LocalInv_act (outCorIsSO4_mul
        ⟨by rw [Matrix.transpose_transpose]; exact outCorIsSO4_mul_transpose (hSO (s₀, t)),
         by rw [Matrix.det_transpose]; exact (hSO (s₀, t)).2⟩ (hSO (s, t)))]
      dsimp only [D]
      rw [← Matrix.mul_assoc, outCorIsSO4_mul_transpose (hSO (s₀, t)), Matrix.one_mul]
    have hq10 : q_lift 1 = q_lift 0 := by
      dsimp only [q_lift]
      have hD10 : D (s, 1) = D (s, 0) := by dsimp only [D]; rw [hloop s₀, hloop s]
      congr 1
    change OutCorSpinLoopEven (fun t => H (s, t)) ↔ OutCorSpinLoopEven (fun t => H (s₀, t))
    rw [outCorSpinLoopEven_iff_any_lift hα_sc hα_sp, outCorSpinLoopEven_iff_any_lift hα₀c hα₀p]
    dsimp only [α_s]; rw [hq10]
    constructor
    · intro h
      have := congrArg (fun p => outCorSpin4Mul p (outCorSpin4Inv (q_lift 0))) h
      have hrinv (q : OutCorSpin4) : outCorSpin4Mul q (outCorSpin4Inv q) = outCorSpin4One := by
        ext i <;> simp [outCorSpin4Mul, outCorSpin4Inv, outCorSpin4One, outCorQuatMul_conj_self, q.1.2, q.2.2]
      rw [outCorSpin4Mul_assoc, outCorSpin4Mul_assoc, hrinv, outCorSpin4Mul_one_right,
        outCorSpin4Mul_one_right] at this
      exact this
    · intro h; rw [h]
  have hS_op : IsOpen S := isOpen_iff_forall_mem_open.mpr fun s hs => by
    obtain ⟨U, hUo, hsU, hU⟩ := hclopen s
    exact ⟨U, fun x hx => (hU x hx).mpr hs, hUo, hsU⟩
  have hSc_op : IsOpen Sᶜ := isOpen_iff_forall_mem_open.mpr fun s hs => by
    obtain ⟨U, hUo, hsU, hU⟩ := hclopen s
    exact ⟨U, fun x hx hxs => hs ((hU x hx).mp hxs), hUo, hsU⟩
  change (0 : unitInterval) ∈ S ↔ (1 : unitInterval) ∈ S
  rcases isClopen_iff.mp ⟨isOpen_compl_iff.mp hSc_op, hS_op⟩ with h0 | h0 <;> rw [h0] <;> simp

#print axioms outCorSpin4LocalInv_act
#print axioms outCorSpin4_lift_unique
#print axioms outCorSpin4_pathLift_exists
#print axioms outCorSpinLoopEven_mul
#print axioms outCorSpinLoopEven_homotopy

end Poincare4DModern.Core
