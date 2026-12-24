import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalMoves4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3TriplePoints4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FingerMoveDuals5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A7 Module 3c (Base): Fig. 15.9 Ambient Isotopy, Embedding Lift, & Locally Finite Disjoint Pasting

1. `fig15_9ShearAmbientIsotopy_A7 : AmbientIsotopy 4 (Metric.ball (0 : Euc4) 40)`:
   Smooth-in-time isotopy supported in `Metric.closedBall (0 : Euc4) 36` connecting `id` (`t = 0`)
   to `fig15_9Shear4D` (`t = 1`).
2. `lift_isotopy_along_embedding_4d_A7`:
   Lifts any `AmbientIsotopy 4 (Metric.ball (0 : Euc4) R_big)` supported in `closedBall 0 R`
   (`0 < R < R_big`) with smooth time-1 diffeomorphism along any `C^∞` 4D embedding `E : U_E → M`
   into a global `GlobalIsotopy M` smooth in both directions at `t = 1`.
3. `exists_paste_disjoint_isotopies_A7`:
   Pastes any locally finite, pairwise-disjoint family of compactly supported `GlobalIsotopy M`s
   into ONE global `GlobalIsotopy M` with `ContMDiff ∞ (F.homeo 1)`, `ContMDiff ∞ (F.homeo 1).symm`,
   and uniform `r`-displacement bound `≤ L` whenever every support `K a` has `r`-diameter `≤ L`.
-/

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff InnerProductSpace unitInterval
open Set Metric Filter Topology Function
open Poincare4DModern.Core Poincare4DModern.DiffTop

namespace Poincare4DModern.Outer

/-! ## Part 1 — Smooth Ambient Isotopy Realizing `fig15_9Shear4D` at `t = 1` -/

section Fig15_9AmbientIsotopy

/-- Time-dependent 4D Fig. 15.9 shear: equals `id` at `t ≤ 0`, equals `fig15_9Shear4D` at `t ≥ 1`,
and fixes `(Metric.closedBall (0 : Euc4) 36)ᶜ` pointwise for all `t : ℝ`. -/
def fig15_9Shear4D_t (t : ℝ) (z : Euc4) : Euc4 :=
  let s := Real.smoothTransition t
  let amp := Real.smoothTransition (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2))
  WithLp.toLp 2 ![z 0, z 1, z 2 - 2 * s * amp * fig15_9Cut2 (z 2), z 3]

private lemma fig15_9Cut2_bounds_A7 (x : ℝ) : 0 ≤ fig15_9Cut2 x ∧ fig15_9Cut2 x ≤ 1 := by
  unfold fig15_9Cut2
  constructor
  · linarith [Real.smoothTransition.le_one ((x ^ 2 - 4) / (34 ^ 2 - 4))]
  · linarith [Real.smoothTransition.nonneg ((x ^ 2 - 4) / (34 ^ 2 - 4))]

private lemma fig15_9Cut2_lip_A7 (x y : ℝ) : |fig15_9Cut2 x - fig15_9Cut2 y| ≤ (1 / 3 : ℝ) * |x - y| := by
  have hlip : LipschitzWith (⟨1 / 3, by norm_num⟩ : NNReal) fig15_9Cut2 :=
    lipschitzWith_of_nnnorm_deriv_le (fig15_9Cut2_contDiff.differentiable (by simp))
      (fun t => by change |deriv fig15_9Cut2 t| ≤ 1 / 3; exact abs_deriv_fig15_9Cut2_le t)
  have h := hlip.dist_le_mul x y
  rw [Real.dist_eq, Real.dist_eq] at h
  exact h

private lemma fig15_9Shear4D_t_zero_A7 (z : Euc4) : fig15_9Shear4D_t 0 z = z := by
  ext k; fin_cases k <;> simp [fig15_9Shear4D_t, Real.smoothTransition.zero_of_nonpos le_rfl]

lemma fig15_9Shear4D_t_one_A7 (z : Euc4) : fig15_9Shear4D_t 1 z = fig15_9Shear4D z := by
  ext k; fin_cases k <;> simp [fig15_9Shear4D_t, fig15_9Shear4D, Real.smoothTransition.one_of_one_le le_rfl]

lemma fig15_9Shear4D_t_eq_self_outside_A7 (t : ℝ) {z : Euc4} (hz : z ∉ Metric.closedBall (0 : Euc4) 36) :
    fig15_9Shear4D_t t z = z := by
  rw [mem_closedBall_zero_iff] at hz; push Not at hz
  have hsq : 36 ^ 2 < z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
    have h1 : 36 ^ 2 < ‖z‖ ^ 2 := by nlinarith
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hzero : Real.smoothTransition (1 - (z 0 ^ 2 + z 1 ^ 2 + z 3 ^ 2)) * fig15_9Cut2 (z 2) = 0 := by
    by_cases h2 : 34 ≤ |z 2|
    · rw [fig15_9Cut2_zero_of_ge h2, mul_zero]
    · push Not at h2
      have hz2 : z 2 ^ 2 < 34 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2)]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  ext k; fin_cases k <;> simp [fig15_9Shear4D_t, mul_assoc, hzero]

private lemma fig15_9_fiber_bij_A7 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Function.Bijective (fun x : ℝ => x - 2 * a * fig15_9Cut2 x) := by
  have hcontr : ∀ x y : ℝ, |2 * a * fig15_9Cut2 x - 2 * a * fig15_9Cut2 y| ≤ (2 / 3 : ℝ) * |x - y| := fun x y => by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
    calc 2 * a * |fig15_9Cut2 x - fig15_9Cut2 y|
        ≤ 2 * 1 * ((1 / 3 : ℝ) * |x - y|) :=
          mul_le_mul (by linarith) (fig15_9Cut2_lip_A7 x y) (abs_nonneg _) (by norm_num)
      _ = (2 / 3 : ℝ) * |x - y| := by ring
  refine ⟨fun x y hEq => ?_, fun y => ?_⟩
  · have hsub : |x - y| = |2 * a * fig15_9Cut2 x - 2 * a * fig15_9Cut2 y| := by congr 1; linarith
    have hle := hcontr x y
    rw [← hsub] at hle
    exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [abs_nonneg (x - y)]))
  · let T : ℝ → ℝ := fun x => y + 2 * a * fig15_9Cut2 x
    have hTc : ContractingWith (⟨2 / 3, by norm_num⟩ : NNReal) T := by
      refine ⟨NNReal.coe_lt_coe.mp (show (2 / 3 : ℝ) < 1 by norm_num), LipschitzWith.of_dist_le_mul fun s t => ?_⟩
      change |y + 2 * a * fig15_9Cut2 s - (y + 2 * a * fig15_9Cut2 t)| ≤ (2 / 3 : ℝ) * |s - t|
      rw [add_sub_add_left_eq_sub]; exact hcontr s t
    refine ⟨hTc.fixedPoint T, ?_⟩
    have hfp : y + 2 * a * fig15_9Cut2 (hTc.fixedPoint T) = hTc.fixedPoint T := hTc.fixedPoint_isFixedPt
    linarith

private lemma fig15_9Shear4D_t_bijective_A7 (t : ℝ) : Function.Bijective (fig15_9Shear4D_t t) := by
  refine ⟨fun z₁ z₂ hEq => ?_, fun y => ?_⟩
  · have h0 : z₁ 0 = z₂ 0 := by simpa [fig15_9Shear4D_t] using congrArg (fun v : Euc4 => v 0) hEq
    have h1 : z₁ 1 = z₂ 1 := by simpa [fig15_9Shear4D_t] using congrArg (fun v : Euc4 => v 1) hEq
    have h3 : z₁ 3 = z₂ 3 := by simpa [fig15_9Shear4D_t] using congrArg (fun v : Euc4 => v 3) hEq
    let a := Real.smoothTransition t * Real.smoothTransition (1 - (z₁ 0 ^ 2 + z₁ 1 ^ 2 + z₁ 3 ^ 2))
    have ha0 : 0 ≤ a := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have ha1 : a ≤ 1 := by
      calc a ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
              (Real.smoothTransition.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have h2 : z₁ 2 - 2 * a * fig15_9Cut2 (z₁ 2) = z₂ 2 - 2 * a * fig15_9Cut2 (z₂ 2) := by
      have h := congrArg (fun v : Euc4 => v 2) hEq
      simp only [fig15_9Shear4D_t, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
      rw [← h0, ← h1, ← h3] at h
      simpa only [a, mul_assoc] using h
    have h2' : z₁ 2 = z₂ 2 := (fig15_9_fiber_bij_A7 ha0 ha1).1 h2
    ext k; fin_cases k <;> assumption
  · let a := Real.smoothTransition t * Real.smoothTransition (1 - (y 0 ^ 2 + y 1 ^ 2 + y 3 ^ 2))
    have ha0 : 0 ≤ a := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have ha1 : a ≤ 1 := by
      calc a ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
              (Real.smoothTransition.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    obtain ⟨x, hx⟩ := (fig15_9_fiber_bij_A7 ha0 ha1).2 (y 2)
    refine ⟨WithLp.toLp 2 ![y 0, y 1, x, y 3], ?_⟩
    ext k; fin_cases k <;> simp [fig15_9Shear4D_t]
    simpa only [a, mul_assoc] using hx

private lemma continuous_fig15_9Shear4D_t_A7 :
    Continuous (fun p : ℝ × Euc4 => fig15_9Shear4D_t p.1 p.2) := by
  have hz : ∀ k : Fin 4, Continuous (fun p : ℝ × Euc4 => p.2 k) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
  have hs : Continuous (fun p : ℝ × Euc4 => Real.smoothTransition p.1) :=
    (Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.comp continuous_fst
  have hamp : Continuous (fun p : ℝ × Euc4 => Real.smoothTransition (1 - (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 3 ^ 2))) :=
    (Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.comp
      (continuous_const.sub ((((hz 0).pow 2).add ((hz 1).pow 2)).add ((hz 3).pow 2)))
  have hcut : Continuous (fun p : ℝ × Euc4 => fig15_9Cut2 (p.2 2)) := fig15_9Cut2_contDiff.continuous.comp (hz 2)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
    fin_cases k
    · exact hz 0
    · exact hz 1
    · exact (hz 2).sub (((continuous_const.mul hs).mul hamp).mul hcut)
    · exact hz 3)

private def fig15_9ShearEquiv_A7 (t : ℝ) : Euc4 ≃ Euc4 :=
  Equiv.ofBijective (fig15_9Shear4D_t t) (fig15_9Shear4D_t_bijective_A7 t)

private lemma continuous_fig15_9Shear4D_t_inv_A7 :
    Continuous (fun p : ℝ × Euc4 => (fig15_9ShearEquiv_A7 p.1).symm p.2) := by
  let inv : ℝ × Euc4 → Euc4 := fun p => (fig15_9ShearEquiv_A7 p.1).symm p.2
  have hinv_eq : ∀ p : ℝ × Euc4, fig15_9Shear4D_t p.1 (inv p) = p.2 := fun p =>
    (fig15_9ShearEquiv_A7 p.1).apply_symm_apply p.2
  have hcoord : ∀ p : ℝ × Euc4, inv p 0 = p.2 0 ∧ inv p 1 = p.2 1 ∧ inv p 3 = p.2 3 := fun p => by
    have h := hinv_eq p
    refine ⟨?_, ?_, ?_⟩
    · simpa [fig15_9Shear4D_t] using congrArg (fun v : Euc4 => v 0) h
    · simpa [fig15_9Shear4D_t] using congrArg (fun v : Euc4 => v 1) h
    · simpa [fig15_9Shear4D_t] using congrArg (fun v : Euc4 => v 3) h
  let c : ℝ × Euc4 → ℝ := fun p =>
    2 * Real.smoothTransition p.1 * Real.smoothTransition (1 - (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 3 ^ 2))
  have hc_cont : Continuous c := by
    have hz : ∀ k : Fin 4, Continuous (fun p : ℝ × Euc4 => p.2 k) := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
    exact (continuous_const.mul ((Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.comp continuous_fst)).mul
      ((Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.comp
        (continuous_const.sub ((((hz 0).pow 2).add ((hz 1).pow 2)).add ((hz 3).pow 2))))
  have hc_bd : ∀ p : ℝ × Euc4, 0 ≤ c p ∧ c p ≤ 2 := fun p => by
    have h1 := Real.smoothTransition.nonneg p.1
    have h2 := Real.smoothTransition.le_one p.1
    have h3 := Real.smoothTransition.nonneg (1 - (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 3 ^ 2))
    have h4 := Real.smoothTransition.le_one (1 - (p.2 0 ^ 2 + p.2 1 ^ 2 + p.2 3 ^ 2))
    exact ⟨by positivity, by nlinarith⟩
  have h2_eq : ∀ p : ℝ × Euc4, inv p 2 - c p * fig15_9Cut2 (inv p 2) = p.2 2 := fun p => by
    have h := congrArg (fun v : Euc4 => v 2) (hinv_eq p)
    have hc0 := hcoord p
    dsimp only [fig15_9Shear4D_t] at h
    rw [hc0.1, hc0.2.1, hc0.2.2] at h
    exact h
  have h2_cont : Continuous (fun p : ℝ × Euc4 => inv p 2) := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hc_at := Metric.continuousAt_iff.mp (hc_cont.continuousAt (x := p₀)) (ε / 7) (by positivity)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hc_at
    refine ⟨min δ₁ (ε / 7), lt_min hδ₁_pos (by positivity), fun p hp => ?_⟩
    have hp1 : dist p p₀ < δ₁ := lt_of_lt_of_le hp (min_le_left _ _)
    have hp2 : dist p p₀ < ε / 7 := lt_of_lt_of_le hp (min_le_right _ _)
    have hdc : |c p - c p₀| < ε / 7 := by
      have := hδ₁ hp1; rwa [Real.dist_eq] at this
    have hdy2 : |p.2 2 - p₀.2 2| < ε / 7 := by
      have h1 : |p.2 2 - p₀.2 2| ≤ dist p.2 p₀.2 := by
        rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p.2 - p₀.2) (2 : Fin 4)
      have h2 : dist p.2 p₀.2 ≤ dist p p₀ := le_max_right _ _
      linarith
    have hdiff : inv p 2 - inv p₀ 2 =
        (p.2 2 - p₀.2 2) + c p * (fig15_9Cut2 (inv p 2) - fig15_9Cut2 (inv p₀ 2)) +
          (c p - c p₀) * fig15_9Cut2 (inv p₀ 2) := by
      linarith [h2_eq p, h2_eq p₀]
    have hcut_bd : |fig15_9Cut2 (inv p₀ 2)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(fig15_9Cut2_bounds_A7 (inv p₀ 2)).1], (fig15_9Cut2_bounds_A7 (inv p₀ 2)).2⟩
    have htri : |inv p 2 - inv p₀ 2| ≤
        |p.2 2 - p₀.2 2| + c p * |fig15_9Cut2 (inv p 2) - fig15_9Cut2 (inv p₀ 2)| + |c p - c p₀| * |fig15_9Cut2 (inv p₀ 2)| := by
      rw [hdiff]
      have h1 := abs_add_le ((p.2 2 - p₀.2 2) + c p * (fig15_9Cut2 (inv p 2) - fig15_9Cut2 (inv p₀ 2)))
        ((c p - c p₀) * fig15_9Cut2 (inv p₀ 2))
      have h2 := abs_add_le (p.2 2 - p₀.2 2) (c p * (fig15_9Cut2 (inv p 2) - fig15_9Cut2 (inv p₀ 2)))
      rw [abs_mul] at h1
      rw [abs_mul, abs_of_nonneg (hc_bd p).1] at h2
      linarith
    have hterm1 : c p * |fig15_9Cut2 (inv p 2) - fig15_9Cut2 (inv p₀ 2)| ≤ (2 / 3 : ℝ) * |inv p 2 - inv p₀ 2| := by
      calc c p * |fig15_9Cut2 (inv p 2) - fig15_9Cut2 (inv p₀ 2)|
          ≤ 2 * ((1 / 3 : ℝ) * |inv p 2 - inv p₀ 2|) :=
            mul_le_mul (hc_bd p).2 (fig15_9Cut2_lip_A7 _ _) (abs_nonneg _) (by norm_num)
        _ = (2 / 3 : ℝ) * |inv p 2 - inv p₀ 2| := by ring
    have hterm2 : |c p - c p₀| * |fig15_9Cut2 (inv p₀ 2)| ≤ |c p - c p₀| := by
      nlinarith [abs_nonneg (c p - c p₀), hcut_bd]
    rw [Real.dist_eq]
    linarith
  have hinv_form : inv = fun p => WithLp.toLp 2 ![p.2 0, p.2 1, inv p 2, p.2 3] := by
    funext p; ext k; fin_cases k
    · exact (hcoord p).1
    · exact (hcoord p).2.1
    · rfl
    · exact (hcoord p).2.2
  change Continuous inv
  rw [hinv_form]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  fin_cases k
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_snd
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.comp continuous_snd
  · exact h2_cont
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp continuous_snd

/-- Homeomorphism `Euc4 ≃ₜ Euc4` at time `t` realizing `fig15_9Shear4D_t t`. -/
def fig15_9ShearHomeo_A7 (t : ℝ) : Euc4 ≃ₜ Euc4 where
  toEquiv := fig15_9ShearEquiv_A7 t
  continuous_toFun := continuous_fig15_9Shear4D_t_A7.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := by
    have h := continuous_fig15_9Shear4D_t_inv_A7.comp (continuous_const (y := t) |>.prodMk continuous_id)
    exact h

/-- Packaged `AmbientIsotopy 4 (Metric.ball 0 38)` supported in `closedBall 0 36`, matching
`fig15_9Shear4D` identically at `t = 1`! -/
def fig15_9ShearAmbientIsotopy_A7 : AmbientIsotopy 4 (Metric.ball (0 : Euc4) 38) where
  homeo := fig15_9ShearHomeo_A7
  homeo_zero := Homeomorph.ext fun z => fig15_9Shear4D_t_zero_A7 z
  continuous_apply := continuous_fig15_9Shear4D_t_A7
  continuous_symm_apply := continuous_fig15_9Shear4D_t_inv_A7
  exists_compact_support :=
    ⟨Metric.closedBall (0 : Euc4) 36,
      Metric.closedBall_subset_ball (by norm_num),
      isCompact_closedBall _ _,
      fun t _ hz => fig15_9Shear4D_t_eq_self_outside_A7 t hz⟩

end Fig15_9AmbientIsotopy

/-! ## Part 2 — Lifting Any Compactly Supported 4D Ambient Isotopy Along a Smooth Embedding -/

section LiftIsotopyAlongEmbedding

/-- Lifts ANY `AmbientIsotopy 4 (Metric.ball 0 R_big)` supported in `closedBall 0 R` (`0 < R < R_big`)
with smooth time-1 diffeomorphism across ANY `C^∞` 4D embedding `E : U_E → M` (`closedBall 0 R_big ⊆ U_E`)
into a global `GlobalIsotopy M` smooth in both directions at `t = 1`! -/
theorem lift_isotopy_along_embedding_4d_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U_E : Set Euc4} (hUE_open : IsOpen U_E)
    {R R_big : ℝ} (_hR : 0 < R) (hRR : R < R_big) (hBall_sub : Metric.closedBall (0 : Euc4) R_big ⊆ U_E)
    {E : Euc4 → M}
    (hE_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E U_E)
    (hE_inj : Set.InjOn E U_E)
    (hE_bij : ∀ z ∈ U_E, Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (A : AmbientIsotopy 4 (Metric.ball (0 : Euc4) R_big))
    (hA_supp : ∀ t : ℝ, ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) R → A.homeo t z = z)
    (hA1_cd : ContDiff ℝ ∞ (A.homeo 1))
    (hA1_symm_cd : ContDiff ℝ ∞ (A.homeo 1).symm) :
    ∃ F : GlobalIsotopy M,
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1).symm ∧
      (∀ t : unitInterval, ∀ z ∈ Metric.closedBall (0 : Euc4) R_big, F.homeo t (E z) = E (A.homeo t.1 z)) ∧
      (∀ t : unitInterval, ∀ y, y ∉ E '' Metric.closedBall (0 : Euc4) R →
        F.homeo t y = y ∧ (F.homeo t).symm y = y) := by
  classical
  have hA_symm_supp : ∀ t : ℝ, ∀ z : Euc4, z ∉ Metric.closedBall (0 : Euc4) R → (A.homeo t).symm z = z := fun t z hz => by
    calc (A.homeo t).symm z = (A.homeo t).symm (A.homeo t z) := by rw [hA_supp t z hz]
      _ = z := (A.homeo t).symm_apply_apply z
  have hA_maps : ∀ t : ℝ, ∀ z ∈ Metric.ball (0 : Euc4) R_big, A.homeo t z ∈ Metric.ball (0 : Euc4) R_big := fun t z hz => by
    by_cases hR_in : z ∈ Metric.closedBall (0 : Euc4) R
    · have hIn : A.homeo t z ∈ Metric.closedBall (0 : Euc4) R := by
        by_contra hnot
        have := hA_symm_supp t (A.homeo t z) hnot; rw [(A.homeo t).symm_apply_apply] at this; exact hnot (this ▸ hR_in)
      exact Metric.closedBall_subset_ball hRR hIn
    · rwa [hA_supp t z hR_in]
  have hA_symm_maps : ∀ t : ℝ, ∀ z ∈ Metric.ball (0 : Euc4) R_big, (A.homeo t).symm z ∈ Metric.ball (0 : Euc4) R_big := fun t z hz => by
    by_cases hR_in : z ∈ Metric.closedBall (0 : Euc4) R
    · have hIn : (A.homeo t).symm z ∈ Metric.closedBall (0 : Euc4) R := by
        by_contra hnot
        have := hA_supp t ((A.homeo t).symm z) hnot; rw [(A.homeo t).apply_symm_apply] at this; exact hnot (this ▸ hR_in)
      exact Metric.closedBall_subset_ball hRR hIn
    · rwa [hA_symm_supp t z hR_in]
  obtain ⟨E_inv, hV_open, hEinv_sm, hEinv_left, hEinv_right, _⟩ :=
    exists_smooth_inverse_of_injOn_immersion hUE_open hE_sm hE_bij hE_inj
  let B_big : Set Euc4 := Metric.ball (0 : Euc4) R_big
  have hBbig_sub : B_big ⊆ U_E := Metric.ball_subset_closedBall.trans hBall_sub
  let U_img : Set M := E '' B_big
  have hUimg_open : IsOpen U_img := by
    have hEq : U_img = (E '' U_E) ∩ E_inv ⁻¹' B_big := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hBbig_sub hz, rfl⟩, by rw [Set.mem_preimage, hEinv_left z (hBbig_sub hz)]; exact hz⟩
      · rintro ⟨hyV, hinv⟩; exact ⟨E_inv y, hinv, hEinv_right y hyV⟩
    rw [hEq]; exact hEinv_sm.continuousOn.isOpen_inter_preimage hV_open Metric.isOpen_ball
  let K_img : Set M := E '' Metric.closedBall (0 : Euc4) R
  have hKimg_sub_U : K_img ⊆ U_img := Set.image_mono (Metric.closedBall_subset_ball hRR)
  have hKimg_cl : IsClosed K_img :=
    ((isCompact_closedBall (0 : Euc4) R).image_of_continuousOn
      (hE_sm.continuousOn.mono ((Metric.closedBall_subset_ball hRR).trans hBbig_sub))).isClosed
  let fwd : unitInterval → M → M := fun t y => if y ∈ U_img then E (A.homeo t.1 (E_inv y)) else y
  let bwd : unitInterval → M → M := fun t y => if y ∈ U_img then E ((A.homeo t.1).symm (E_inv y)) else y
  have hfwd_U : ∀ t {y}, y ∈ U_img → fwd t y = E (A.homeo t.1 (E_inv y)) := fun t _ hy => by
    simp only [fwd, hy, ↓reduceIte]
  have hbwd_U : ∀ t {y}, y ∈ U_img → bwd t y = E ((A.homeo t.1).symm (E_inv y)) := fun t _ hy => by
    simp only [bwd, hy, ↓reduceIte]
  have hfwd_out : ∀ t {y}, y ∉ K_img → fwd t y = y := fun t y hy => by
    by_cases hyU : y ∈ U_img
    · rcases hyU with ⟨z, hz, rfl⟩
      rw [hfwd_U t ⟨z, hz, rfl⟩, hEinv_left z (hBbig_sub hz)]
      have hzR : z ∉ Metric.closedBall (0 : Euc4) R := fun h => hy ⟨z, h, rfl⟩
      rw [hA_supp t.1 z hzR]
    · simp only [fwd, hyU, ↓reduceIte]
  have hbwd_out : ∀ t {y}, y ∉ K_img → bwd t y = y := fun t y hy => by
    by_cases hyU : y ∈ U_img
    · rcases hyU with ⟨z, hz, rfl⟩
      rw [hbwd_U t ⟨z, hz, rfl⟩, hEinv_left z (hBbig_sub hz)]
      have hzR : z ∉ Metric.closedBall (0 : Euc4) R := fun h => hy ⟨z, h, rfl⟩
      rw [hA_symm_supp t.1 z hzR]
    · simp only [bwd, hyU, ↓reduceIte]
  have hleft : ∀ t y, bwd t (fwd t y) = y := fun t y => by
    by_cases hyU : y ∈ U_img
    · rcases hyU with ⟨z, hz, rfl⟩
      have hAz : A.homeo t.1 z ∈ B_big := hA_maps t.1 z hz
      rw [hfwd_U t ⟨z, hz, rfl⟩, hEinv_left z (hBbig_sub hz), hbwd_U t ⟨_, hAz, rfl⟩,
        hEinv_left _ (hBbig_sub hAz), (A.homeo t.1).symm_apply_apply]
    · have hyK : y ∉ K_img := fun h => hyU (hKimg_sub_U h)
      rw [hfwd_out t hyK, hbwd_out t hyK]
  have hright : ∀ t y, fwd t (bwd t y) = y := fun t y => by
    by_cases hyU : y ∈ U_img
    · rcases hyU with ⟨z, hz, rfl⟩
      have hAz : (A.homeo t.1).symm z ∈ B_big := hA_symm_maps t.1 z hz
      rw [hbwd_U t ⟨z, hz, rfl⟩, hEinv_left z (hBbig_sub hz), hfwd_U t ⟨_, hAz, rfl⟩,
        hEinv_left _ (hBbig_sub hAz), (A.homeo t.1).apply_symm_apply]
    · have hyK : y ∉ K_img := fun h => hyU (hKimg_sub_U h)
      rw [hbwd_out t hyK, hfwd_out t hyK]
  have hcont_fwd : Continuous (fun p : unitInterval × M => fwd p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hyU : y ∈ U_img
    · have hU_sub_V : U_img ⊆ E '' U_E := Set.image_mono hBbig_sub
      have hEinv_at : ContinuousAt E_inv y := hEinv_sm.continuousOn.continuousAt (hV_open.mem_nhds (hU_sub_V hyU))
      have hA_at : ContinuousAt (fun p : unitInterval × M => A.homeo p.1.1 (E_inv p.2)) (t, y) :=
        A.continuous_apply.continuousAt.comp ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
          (hEinv_at.comp continuous_snd.continuousAt))
      have hE_at : ContinuousAt E (A.homeo t.1 (E_inv y)) := by
        rcases hyU with ⟨z, hz, rfl⟩
        rw [hEinv_left z (hBbig_sub hz)]
        exact hE_sm.continuousOn.continuousAt (hUE_open.mem_nhds (hBbig_sub (hA_maps t.1 z hz)))
      refine (ContinuousAt.comp (f := fun p : unitInterval × M => A.homeo p.1.1 (E_inv p.2)) hE_at hA_at).congr ?_
      filter_upwards [(isOpen_univ.prod hUimg_open).mem_nhds ⟨trivial, hyU⟩] with p hp
      exact (hfwd_U p.1 hp.2).symm
    · have hyK : y ∉ K_img := fun h => hyU (hKimg_sub_U h)
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(isOpen_univ.prod hKimg_cl.isOpen_compl).mem_nhds ⟨trivial, hyK⟩] with p hp
      exact (hfwd_out p.1 hp.2).symm
  have hcont_bwd : Continuous (fun p : unitInterval × M => bwd p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hyU : y ∈ U_img
    · have hU_sub_V : U_img ⊆ E '' U_E := Set.image_mono hBbig_sub
      have hEinv_at : ContinuousAt E_inv y := hEinv_sm.continuousOn.continuousAt (hV_open.mem_nhds (hU_sub_V hyU))
      have hA_at : ContinuousAt (fun p : unitInterval × M => (A.homeo p.1.1).symm (E_inv p.2)) (t, y) :=
        A.continuous_symm_apply.continuousAt.comp ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
          (hEinv_at.comp continuous_snd.continuousAt))
      have hE_at : ContinuousAt E ((A.homeo t.1).symm (E_inv y)) := by
        rcases hyU with ⟨z, hz, rfl⟩
        rw [hEinv_left z (hBbig_sub hz)]
        exact hE_sm.continuousOn.continuousAt (hUE_open.mem_nhds (hBbig_sub (hA_symm_maps t.1 z hz)))
      refine (ContinuousAt.comp (f := fun p : unitInterval × M => (A.homeo p.1.1).symm (E_inv p.2)) hE_at hA_at).congr ?_
      filter_upwards [(isOpen_univ.prod hUimg_open).mem_nhds ⟨trivial, hyU⟩] with p hp
      exact (hbwd_U p.1 hp.2).symm
    · have hyK : y ∉ K_img := fun h => hyU (hKimg_sub_U h)
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(isOpen_univ.prod hKimg_cl.isOpen_compl).mem_nhds ⟨trivial, hyK⟩] with p hp
      exact (hbwd_out p.1 hp.2).symm
  let F : GlobalIsotopy M :=
    { homeo := fun t =>
        { toFun := fwd t
          invFun := bwd t
          left_inv := hleft t
          right_inv := hright t
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := by
        ext y
        change fwd 0 y = y
        by_cases hyU : y ∈ U_img
        · rcases hyU with ⟨z, hz, rfl⟩
          rw [hfwd_U 0 ⟨z, hz, rfl⟩, hEinv_left z (hBbig_sub hz)]
          change E (A.homeo 0 z) = E z; rw [A.homeo_zero]; rfl
        · simp only [fwd, hyU, ↓reduceIte]
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd }
  have hF1_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1) := by
    intro y
    by_cases hyU : y ∈ U_img
    · rcases hyU with ⟨z, hz, rfl⟩
      have hEinv_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_inv (E z) :=
        hEinv_sm.contMDiffAt (hV_open.mem_nhds ⟨z, hBbig_sub hz, rfl⟩)
      have hA_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (A.homeo 1) (E_inv (E z)) :=
        hA1_cd.contDiffAt.contMDiffAt
      have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E (A.homeo 1 (E_inv (E z))) := by
        rw [hEinv_left z (hBbig_sub hz)]
        exact hE_sm.contMDiffAt (hUE_open.mem_nhds (hBbig_sub (hA_maps 1 z hz)))
      refine (hE_at.comp (E z) (hA_at.comp (E z) hEinv_at)).congr_of_eventuallyEq ?_
      filter_upwards [hUimg_open.mem_nhds ⟨z, hz, rfl⟩] with w hw
      exact hfwd_U 1 hw
    · have hyK : y ∉ K_img := fun h => hyU (hKimg_sub_U h)
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hKimg_cl.isOpen_compl.mem_nhds hyK] with w hw
      exact hfwd_out 1 hw
  have hF1_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1).symm := by
    intro y
    by_cases hyU : y ∈ U_img
    · rcases hyU with ⟨z, hz, rfl⟩
      have hEinv_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_inv (E z) :=
        hEinv_sm.contMDiffAt (hV_open.mem_nhds ⟨z, hBbig_sub hz, rfl⟩)
      have hA_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (A.homeo 1).symm (E_inv (E z)) :=
        hA1_symm_cd.contDiffAt.contMDiffAt
      have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E ((A.homeo 1).symm (E_inv (E z))) := by
        rw [hEinv_left z (hBbig_sub hz)]
        exact hE_sm.contMDiffAt (hUE_open.mem_nhds (hBbig_sub (hA_symm_maps 1 z hz)))
      refine (hE_at.comp (E z) (hA_at.comp (E z) hEinv_at)).congr_of_eventuallyEq ?_
      filter_upwards [hUimg_open.mem_nhds ⟨z, hz, rfl⟩] with w hw
      exact hbwd_U 1 hw
    · have hyK : y ∉ K_img := fun h => hyU (hKimg_sub_U h)
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hKimg_cl.isOpen_compl.mem_nhds hyK] with w hw
      exact hbwd_out 1 hw
  refine ⟨F, hF1_sm, hF1_symm_sm, fun t z hz => ?_, fun t y hy => ⟨hfwd_out t hy, hbwd_out t hy⟩⟩
  by_cases hzB : z ∈ B_big
  · change fwd t (E z) = E (A.homeo t.1 z)
    rw [hfwd_U t ⟨z, hzB, rfl⟩, hEinv_left z (hBbig_sub hzB)]
  · have hzR : z ∉ Metric.closedBall (0 : Euc4) R := fun h => hzB (Metric.closedBall_subset_ball hRR h)
    have hEzK : E z ∉ K_img := by
      rintro ⟨w, hwR, hwEq⟩
      exact hzR (hE_inj (hBall_sub hz) (hBall_sub (Metric.closedBall_subset_closedBall hRR.le hwR)) hwEq.symm ▸ hwR)
    change fwd t (E z) = E (A.homeo t.1 z)
    rw [hfwd_out t hEzK, hA_supp t.1 z hzR]

end LiftIsotopyAlongEmbedding

/-! ## Part 3 — Locally Finite Disjoint Pasting of Smooth `GlobalIsotopy`s with Uniform Control -/

section PasteDisjointIsotopies

/-- Pastes ANY locally finite, pairwise-disjoint family of compactly supported smooth
`GlobalIsotopy M`s into ONE global `F : GlobalIsotopy M`, smooth in both directions at `t = 1`,
with uniform `r`-displacement bound `≤ L` whenever every support `K a` has `r`-diameter `≤ L`! -/
theorem exists_paste_disjoint_isotopies_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {α : Type*}
    (F_single : α → GlobalIsotopy M)
    (K U : α → Set M)
    (hK_sub_U : ∀ a, K a ⊆ U a)
    (hU_open : ∀ a, IsOpen (U a))
    (hK_closed : ∀ a, IsClosed (K a))
    (hU_pw : Pairwise (Disjoint on U))
    (hU_lf : LocallyFinite U)
    (hF_fix : ∀ a (t : unitInterval) y, y ∉ K a → (F_single a).homeo t y = y)
    (hF_sm : ∀ a, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((F_single a).homeo 1))
    (hF_symm_sm : ∀ a, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((F_single a).homeo 1).symm) :
    ∃ F : GlobalIsotopy M,
      (∀ (t : unitInterval) (a : α) {y : M}, y ∈ U a → F.homeo t y = (F_single a).homeo t y) ∧
      (∀ (t : unitInterval) (a : α) {y : M}, y ∈ U a → (F.homeo t).symm y = ((F_single a).homeo t).symm y) ∧
      (∀ (t : unitInterval) {y : M}, y ∉ (⋃ a, K a) → F.homeo t y = y ∧ (F.homeo t).symm y = y) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1) ∧
      ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1).symm ∧
      (∀ (r : M → HalfLine) {L : ℝ}, 0 ≤ L →
        (∀ a, ∀ x ∈ K a, ∀ y ∈ K a, dist (r x) (r y) ≤ L) →
        ∀ (t : unitInterval) (x : M), dist (r (F.homeo t x)) (r x) ≤ L) := by
  classical
  have hK_lf : LocallyFinite K := hU_lf.subset hK_sub_U
  have hK_union_closed : IsClosed (⋃ a, K a) := hK_lf.isClosed_iUnion hK_closed
  have hF_mem_U : ∀ a (t : unitInterval) y, (F_single a).homeo t y ∈ U a ↔ y ∈ U a :=
    fun a t y => (F_single a).mem_support_iff (fun s z hz => hF_fix a s z (fun hk => hz (hK_sub_U a hk))) t y
  have hF_mem_K : ∀ a (t : unitInterval) y, (F_single a).homeo t y ∈ K a ↔ y ∈ K a :=
    fun a t y => (F_single a).mem_support_iff (fun s z hz => hF_fix a s z hz) t y
  let fwd : unitInterval → M → M := fun t y =>
    if h : ∃ a : α, y ∈ U a then (F_single (Classical.choose h)).homeo t y else y
  let bwd : unitInterval → M → M := fun t y =>
    if h : ∃ a : α, y ∈ U a then ((F_single (Classical.choose h)).homeo t).symm y else y
  have hfwd_U : ∀ (t : unitInterval) (a : α) {y : M}, y ∈ U a → fwd t y = (F_single a).homeo t y := by
    intro t a y hy
    have hex : ∃ b : α, y ∈ U b := ⟨a, hy⟩
    dsimp only [fwd]; rw [dite_eq_left hex]
    have hch : Classical.choose hex = a := by
      by_contra hne
      exact Set.disjoint_left.mp (hU_pw hne) (Classical.choose_spec hex) hy
    rw [hch]
  have hbwd_U : ∀ (t : unitInterval) (a : α) {y : M}, y ∈ U a → bwd t y = ((F_single a).homeo t).symm y := by
    intro t a y hy
    have hex : ∃ b : α, y ∈ U b := ⟨a, hy⟩
    dsimp only [bwd]; rw [dite_eq_left hex]
    have hch : Classical.choose hex = a := by
      by_contra hne
      exact Set.disjoint_left.mp (hU_pw hne) (Classical.choose_spec hex) hy
    rw [hch]
  have hfwd_out : ∀ (t : unitInterval) {y : M}, y ∉ (⋃ a, K a) → fwd t y = y := by
    intro t y hy
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      rw [hfwd_U t a ha]
      exact hF_fix a t y (fun hk => hy (mem_iUnion.mpr ⟨a, hk⟩))
    · dsimp only [fwd]; rw [dite_eq_right hex]
  have hbwd_out : ∀ (t : unitInterval) {y : M}, y ∉ (⋃ a, K a) → bwd t y = y := by
    intro t y hy
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      rw [hbwd_U t a ha]
      exact (F_single a).eq_self_of_fixed_outside_symm (fun s z hz => hF_fix a s z hz) t
        (fun hk => hy (mem_iUnion.mpr ⟨a, hk⟩))
    · dsimp only [bwd]; rw [dite_eq_right hex]
  have hleft : ∀ t y, bwd t (fwd t y) = y := fun t y => by
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      rw [hfwd_U t a ha, hbwd_U t a ((hF_mem_U a t y).mpr ha), ((F_single a).homeo t).symm_apply_apply]
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      rw [hfwd_out t hyK, hbwd_out t hyK]
  have hright : ∀ t y, fwd t (bwd t y) = y := fun t y => by
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      have hsym_U : ((F_single a).homeo t).symm y ∈ U a := by
        rw [← hF_mem_U a t, ((F_single a).homeo t).apply_symm_apply]; exact ha
      rw [hbwd_U t a ha, hfwd_U t a hsym_U, ((F_single a).homeo t).apply_symm_apply]
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      rw [hbwd_out t hyK, hfwd_out t hyK]
  have hcont_fwd : Continuous (fun p : unitInterval × M => fwd p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      refine ((F_single a).continuous_fwd.continuousAt).congr ?_
      filter_upwards [(isOpen_univ.prod (hU_open a)).mem_nhds ⟨trivial, ha⟩] with p hp
      exact (hfwd_U p.1 a hp.2).symm
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(isOpen_univ.prod hK_union_closed.isOpen_compl).mem_nhds ⟨trivial, hyK⟩] with p hp
      exact (hfwd_out p.1 hp.2).symm
  have hcont_bwd : Continuous (fun p : unitInterval × M => bwd p.1 p.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      refine ((F_single a).continuous_bwd.continuousAt).congr ?_
      filter_upwards [(isOpen_univ.prod (hU_open a)).mem_nhds ⟨trivial, ha⟩] with p hp
      exact (hbwd_U p.1 a hp.2).symm
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(isOpen_univ.prod hK_union_closed.isOpen_compl).mem_nhds ⟨trivial, hyK⟩] with p hp
      exact (hbwd_out p.1 hp.2).symm
  let F : GlobalIsotopy M :=
    { homeo := fun t =>
        { toFun := fwd t
          invFun := bwd t
          left_inv := hleft t
          right_inv := hright t
          continuous_toFun := hcont_fwd.comp (continuous_const.prodMk continuous_id)
          continuous_invFun := hcont_bwd.comp (continuous_const.prodMk continuous_id) }
      homeo_zero := by
        ext y
        by_cases hex : ∃ a : α, y ∈ U a
        · rcases hex with ⟨a, ha⟩
          change fwd 0 y = y
          rw [hfwd_U 0 a ha, (F_single a).homeo_zero]; rfl
        · have hyK : y ∉ (⋃ a, K a) := fun hk => by rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
          exact hfwd_out 0 hyK
      continuous_fwd := hcont_fwd
      continuous_bwd := hcont_bwd }
  have hF1_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1) := by
    intro y
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      refine (hF_sm a y).congr_of_eventuallyEq ?_
      filter_upwards [(hU_open a).mem_nhds ha] with z hz
      exact hfwd_U 1 a hz
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK_union_closed.isOpen_compl.mem_nhds hyK] with z hz
      exact hfwd_out 1 hz
  have hF1_symm_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.homeo 1).symm := by
    intro y
    by_cases hex : ∃ a : α, y ∈ U a
    · rcases hex with ⟨a, ha⟩
      refine (hF_symm_sm a y).congr_of_eventuallyEq ?_
      filter_upwards [(hU_open a).mem_nhds ha] with z hz
      exact hbwd_U 1 a hz
    · have hyK : y ∉ (⋃ a, K a) := fun hk => by rcases mem_iUnion.mp hk with ⟨a, ha⟩; exact hex ⟨a, hK_sub_U a ha⟩
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hK_union_closed.isOpen_compl.mem_nhds hyK] with z hz
      exact hbwd_out 1 hz
  refine ⟨F, fun t a _ hy => hfwd_U t a hy, fun t a _ hy => hbwd_U t a hy,
    fun t _ hy => ⟨hfwd_out t hy, hbwd_out t hy⟩, hF1_sm, hF1_symm_sm, fun r {L} hL hdiam t x => ?_⟩
  by_cases hx : x ∈ ⋃ a, K a
  · rcases mem_iUnion.mp hx with ⟨a, ha⟩
    have hfx_eq : F.homeo t x = (F_single a).homeo t x := hfwd_U t a (hK_sub_U a ha)
    rw [hfx_eq]
    exact hdiam a _ ((hF_mem_K a t x).mpr ha) x ha
  · change dist (r (fwd t x)) (r x) ≤ L
    rw [hfwd_out t hx, dist_self]; exact hL

end PasteDisjointIsotopies

/-! ## Part 4 — Unified Whitney Disc Core Bundle (Accepting Both `FramedWhitneyDiscOnCollar4D` and `CleanWhitneyState`) -/

/-- Minimal framed immersed Whitney disc data consumed by both Fig. 15.9 finger-move isotopies
(`exists_fig15_9_isotopy_on_whitney_4d_A7`) and dual Whitney moves (`exists_dual_whitney_move_patch_A7`),
constructed seamlessly from either `FramedWhitneyDiscOnCollar4D` or triple-point-free `CleanWhitneyState`. -/
structure WhitneyDiscCore_A7
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (ρ_c : ℝ) (Φ_col : Euc4 → M) where
  m : ℤ
  r_W : ℝ
  r_top : ℝ
  hrW_pos : 0 < r_W
  hrW_lt : r_W < ρ_c / 8
  hrtop_pos : 0 < r_top
  hrtop_le : r_top ≤ r_W
  Ψ_W : Euc4 → M
  contMDiffOn_Ψ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_W (Metric.thickening r_W parabLens4D)
  bij_fderiv_Ψ : ∀ z ∈ Metric.thickening r_W parabLens4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z)
  eq_topTwist_near_bdry : ∀ z ∈ Metric.thickening r_top parabLensBdry4D,
    Ψ_W z = Φ_col (topTwistDiffeo m z)
  core_finite_dp : {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ pq.1 ≠ pq.2 ∧
    Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pq.1 0, pq.1 1, 0]) = Ψ_W (WithLp.toLp 2 ![(0 : ℝ), pq.2 0, pq.2 1, 0])}.Finite

def WhitneyDiscCore_A7.wCore
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ρ_c : ℝ} {Φ_col : Euc4 → M} (W : WhitneyDiscCore_A7 ρ_c Φ_col) (p : Euc 2) : M :=
  W.Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])

def WhitneyDiscCore_A7.ofFramed
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col) :
    WhitneyDiscCore_A7 ρ_c Φ_col where
  m := W.m
  r_W := W.r_W
  r_top := W.r_top
  hrW_pos := W.hrW_pos
  hrW_lt := W.hrW_lt
  hrtop_pos := W.hrtop_pos
  hrtop_le := W.hrtop_le
  Ψ_W := W.Ψ_W
  contMDiffOn_Ψ := W.contMDiffOn_Ψ
  bij_fderiv_Ψ := W.bij_fderiv_Ψ
  eq_topTwist_near_bdry := W.eq_topTwist_near_bdry
  core_finite_dp := W.core_finite_dp

def WhitneyDiscCore_A7.ofClean
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : ℤ} {r_W r_top ρ_c : ℝ} {Φ_col : Euc4 → M} {K_disj : Set M}
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} {extDom : Fin N_ext → Set (Euc 2)}
    (hρc0 : 0 < ρ_c) (S : CleanWhitneyState m r_W r_top Φ_col K_disj extSurf extDom) :
    WhitneyDiscCore_A7 ρ_c Φ_col where
  m := m
  r_W := min r_W (ρ_c / 16)
  r_top := min r_top (min r_W (ρ_c / 16))
  hrW_pos := lt_min S.rW_pos (by linarith)
  hrW_lt := (min_le_right _ _).trans_lt (by linarith)
  hrtop_pos := lt_min S.rtop_pos (lt_min S.rW_pos (by linarith))
  hrtop_le := min_le_right _ _
  Ψ_W := S.Ψ_W
  contMDiffOn_Ψ := S.sm.mono (Metric.thickening_mono (min_le_left _ _) _)
  bij_fderiv_Ψ := fun z hz => S.bij z (Metric.thickening_mono (min_le_left _ _) _ hz)
  eq_topTwist_near_bdry := fun z hz => S.eq_top z (Metric.thickening_mono (min_le_left _ _) _ hz)
  core_finite_dp := S.dp_fin

lemma WhitneyDiscCore_A7.ofClean_thickening_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : ℤ} {r_W r_top ρ_c : ℝ} {Φ_col : Euc4 → M} {K_disj : Set M}
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} {extDom : Fin N_ext → Set (Euc 2)}
    (hρc0 : 0 < ρ_c) (S : CleanWhitneyState m r_W r_top Φ_col K_disj extSurf extDom) :
    (WhitneyDiscCore_A7.ofClean hρc0 S).Ψ_W '' Metric.thickening (WhitneyDiscCore_A7.ofClean hρc0 S).r_W parabLens4D ⊆
      S.img_sub :=
  (Set.image_mono (Metric.thickening_mono (min_le_left _ _) _)).trans S.img_in

#print axioms fig15_9ShearAmbientIsotopy_A7
#print axioms lift_isotopy_along_embedding_4d_A7
#print axioms exists_paste_disjoint_isotopies_A7

end Poincare4DModern.Outer
