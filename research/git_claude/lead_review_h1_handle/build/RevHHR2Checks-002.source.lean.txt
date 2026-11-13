import H1HandleTargetR2
import H1HandleReduceR2
/-! # RevHH R2 checks (LEAD-CL-REVIEW-H1-HANDLE r2): slope of `beta`, vacuity against R2. No sorry. -/
open Real Set Filter Topology

noncomputable section
namespace RevHHSlope

theorem exp_two_lt : exp 2 < 7.4 := by
  have h := Real.exp_one_lt_d9
  have hp := Real.exp_pos 1
  rw [show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

theorem key (t : ℝ) (ht : 2 ≤ t) : exp (2 - t) * (t ^ 2 + 4) ≤ 45 := by
  have h3 : t ^ 3 / 6 ≤ exp t := by
    have := Real.pow_div_factorial_le_exp t (by linarith) 3
    simpa [Nat.factorial] using this
  have he := exp_two_lt
  have hq : t ^ 2 + 4 ≤ t ^ 3 := by nlinarith
  rw [Real.exp_sub, div_mul_eq_mul_div, div_le_iff₀ (exp_pos t)]
  have h4 : 0 ≤ t ^ 2 + 4 := by positivity
  nlinarith [exp_pos 2]

theorem frac_le (E : ℝ) (hE : 0 < E) : E / (1 + E) ^ 2 ≤ E ∧ E / (1 + E) ^ 2 ≤ E⁻¹ := by
  constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith [mul_pos hE (mul_pos hE hE)]
  · rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hE]; nlinarith

/-- `smoothTransition` on `(0,1)`. -/
noncomputable def g (y : ℝ) : ℝ := (1 + exp (y⁻¹ - (1 - y)⁻¹))⁻¹

theorem eq_g {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : smoothTransition y = g y := by
  have h1' : 0 < 1 - y := by linarith
  simp only [smoothTransition, expNegInvGlue, g, not_le.mpr h0, not_le.mpr h1', ite_false]
  rw [show y⁻¹ - (1 - y)⁻¹ = -(1 - y)⁻¹ - (-y⁻¹) by ring, Real.exp_sub]
  have := exp_pos (-y⁻¹)
  field_simp

theorem deriv_bound_open {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : |deriv smoothTransition x| ≤ 45 := by
  have h1' : 0 < 1 - x := by linarith
  have hev : smoothTransition =ᶠ[𝓝 x] g := by
    filter_upwards [Ioo_mem_nhds h0 h1] with y hy using eq_g hy.1 hy.2
  rw [hev.deriv_eq]
  set E := exp (x⁻¹ - (1 - x)⁻¹) with hEdef
  have hE : 0 < E := exp_pos _
  have hv : HasDerivAt (fun y : ℝ => y⁻¹ - (1 - y)⁻¹) (-(x ^ 2)⁻¹ - ((1 - x) ^ 2)⁻¹) x := by
    have a := hasDerivAt_inv h0.ne'
    have b : HasDerivAt (fun y : ℝ => (1 - y)⁻¹) (((1 - x) ^ 2)⁻¹) x := by
      have := ((hasDerivAt_id' x).const_sub 1).inv h1'.ne'
      convert this using 1
      field_simp
    exact (a.sub b).congr_deriv (by ring)
  have hd := ((hv.exp).const_add 1).inv (by positivity)
  have hd' : HasDerivAt g _ x := hd
  have hD : deriv g x = E / (1 + E) ^ 2 * ((x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹) := by
    rw [hd'.deriv, ← hEdef]; ring
  rw [hD]
  have hw : 0 ≤ (x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹ := by positivity
  rw [abs_of_nonneg (by positivity)]
  rcases le_total x (1/2) with hx | hx
  · -- E ≥ 1, use E⁻¹ = exp (-(x⁻¹ - (1-x)⁻¹)) ≤ exp (2 - x⁻¹)
    have ht : 2 ≤ x⁻¹ := by rw [le_inv_comm₀ (by norm_num) h0]; linarith
    have hb : (1 - x)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1' (by norm_num)]; linarith
    have hEi : E⁻¹ ≤ exp (2 - x⁻¹) := by
      rw [hEdef, ← Real.exp_neg]; exact exp_le_exp.mpr (by linarith)
    have hw' : (x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹ ≤ x⁻¹ ^ 2 + 4 := by
      have hb0 := inv_pos.mpr h1'
      rw [← inv_pow, ← inv_pow]; nlinarith
    calc E / (1 + E) ^ 2 * ((x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹)
        ≤ exp (2 - x⁻¹) * (x⁻¹ ^ 2 + 4) :=
          mul_le_mul ((frac_le E hE).2.trans hEi) hw' hw (exp_pos _).le
      _ ≤ 45 := key _ ht
  · have hs : 2 ≤ (1 - x)⁻¹ := by rw [le_inv_comm₀ (by norm_num) h1']; linarith
    have hb : x⁻¹ ≤ 2 := by rw [inv_le_comm₀ h0 (by norm_num)]; linarith
    have hE' : E ≤ exp (2 - (1 - x)⁻¹) := by
      rw [hEdef]; exact exp_le_exp.mpr (by linarith)
    have hw' : (x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹ ≤ (1 - x)⁻¹ ^ 2 + 4 := by
      have hb0 := inv_pos.mpr h0
      rw [← inv_pow, ← inv_pow]; nlinarith
    calc E / (1 + E) ^ 2 * ((x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹)
        ≤ exp (2 - (1 - x)⁻¹) * ((1 - x)⁻¹ ^ 2 + 4) :=
          mul_le_mul ((frac_le E hE).1.trans hE') hw' hw (exp_pos _).le
      _ ≤ 45 := key _ hs

theorem deriv_bound (x : ℝ) : |deriv smoothTransition x| ≤ 45 := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv (by norm_num)
  have hC : IsClosed {y | |deriv smoothTransition y| ≤ 45} :=
    isClosed_le (continuous_abs.comp hc) continuous_const
  have hD : Dense (({0, 1} : Set ℝ)ᶜ) := ((Set.toFinite ({0, 1} : Set ℝ)).countable).dense_compl ℝ
  have hsub : (({0, 1} : Set ℝ)ᶜ) ⊆ {y | |deriv smoothTransition y| ≤ 45} := by
    intro y hy
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hy
    simp only [mem_ofPred_eq]
    rcases lt_or_gt_of_ne hy.1 with h0 | h0
    · have : smoothTransition =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h0] with z hz using smoothTransition.zero_of_nonpos hz.le
      rw [this.deriv_eq, deriv_const]; norm_num
    · rcases lt_or_gt_of_ne hy.2 with h1 | h1
      · exact deriv_bound_open h0 h1
      · have : smoothTransition =ᶠ[𝓝 y] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h1] with z hz using smoothTransition.one_of_one_le hz.le
        rw [this.deriv_eq, deriv_const]; norm_num
  have := hC.closure_subset_iff.mpr hsub
  rw [hD.closure_eq] at this
  exact this (mem_univ x)

/-- The slope of the author's cut-off `beta` is below `1/4` everywhere (`45/999`). -/
theorem beta_slope (s : ℝ) : |deriv Poincare4D.H1.Handle.beta s| < 1 / 4 := by
  have hf : HasDerivAt smoothTransition (deriv smoothTransition ((1000 - s) / 999)) ((1000 - s) / 999) :=
    ((smoothTransition.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
  have hl : HasDerivAt (fun s : ℝ => (1000 - s) / 999) (-1 / 999) s := by
    have := ((hasDerivAt_id' s).const_sub 1000).div_const 999
    convert this using 1
  have h := hf.comp s hl
  have hb : deriv Poincare4D.H1.Handle.beta s = deriv smoothTransition ((1000 - s) / 999) * (-1 / 999) :=
    h.deriv
  rw [hb, abs_mul]
  have := deriv_bound ((1000 - s) / 999)
  rw [show |(-1 / 999 : ℝ)| = 1 / 999 by norm_num]
  linarith

/-- Hence the two partial-derivative signs claimed for `μ₁` in SPEC_R2 §R4. -/
theorem mu1_partials (s : ℝ) : 0 < 1 + 2 * deriv Poincare4D.H1.Handle.beta s ∧
    -1 + 4 * deriv Poincare4D.H1.Handle.beta s < 0 := by
  have := abs_lt.mp (beta_slope s)
  constructor <;> linarith [this.1, this.2]

end RevHHSlope

namespace Poincare4D.H1.Handle.RevHHR2
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
set_option linter.unusedSectionVars false
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- V1. The reviewer's r1 trick (C1) fails against the official step: if NO admissible batch has a
result, `AfterBatchR2` is false for every goal. -/
theorem afterBatchR2_needs_result {mode : Mode} {a : Placement → ℕ → Prop} {B X : Set (W U)}
    {N : NeatFrontier U X} {Q : (Y : Set (W U)) → NeatFrontier U Y → Prop}
    (hE : ∀ (j : ℕ) (S : Fin j → HandleSiteR2 X N mode) (O : Set (W U)),
      IsEmpty (HandleResultR2 X N mode S O)) : ¬ AfterBatchR2 mode a B X N Q := by
  rintro ⟨j, S, -, -, O, -, -, -, ⟨Res⟩, -⟩
  exact (hE j S O).false Res

/-- V2. ... but the WEAK step is still vacuous on an empty-result batch (the hole moves to the W forms). -/
theorem afterBatchW_vacuous {mode : Mode} {a : Placement → ℕ → Prop} {B X : Set (W U)}
    {N : NeatFrontier U X} {Q : (Y : Set (W U)) → NeatFrontier U Y → Prop} {j : ℕ}
    (S : Fin j → HandleSiteR2 X N mode) (ha : ∀ i, a (S i).placement (S i).k)
    (hd : Pairwise (fun i i' => Disjoint (S i).disk (S i').disk)) (O : Set (W U)) (hO : IsOpen O)
    (hc : ∀ i, (S i).disk ⊆ O) (hOB : O ⊆ B) (hE : IsEmpty (HandleResultR2 X N mode S O)) :
    AfterBatchW mode a B X N Q :=
  ⟨j, S, ha, hd, O, hO, hc, hOB, fun Res => (hE.false Res).elim⟩

/-- V3. Zero steps is not vacuous: it asks the goal of the input tail itself. -/
example (step : Program U) (B X : Set (W U)) (N : NeatFrontier U X)
    (Q : (Y : Set (W U)) → NeatFrontier U Y → Prop) : iterProg step 0 B X N Q ↔ Q X N := Iff.rfl

end Poincare4D.H1.Handle.RevHHR2
