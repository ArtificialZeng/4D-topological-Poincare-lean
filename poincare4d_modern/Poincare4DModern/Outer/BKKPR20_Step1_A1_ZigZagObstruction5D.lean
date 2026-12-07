import Poincare4DModern.Outer.BKKPR20_Step1_W2Reduction5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalBarrierConstraint5D

/-!
# W2-A1 — Flow-Box Barrier Obstruction for `W2SameLevelPlanHyp5D`

Proves that any `BoundedSpreadMorseStructure5D` possessing an infinite zig-zag tail of
index-2 critical points whose values accumulate at `2` (`HasIndex2ZigZagTail5D`) cannot
be brought to `W2Pure23 ∧ W2SameLevel` by any `W2SurgeryPlan5D`.

The obstruction is intrinsic to the finite-layer, pairwise-disjoint `FlowBoxBarrierData5D`
requirement inside `W2LocalEditCertificate5D` and `W2CancellationBatch5D`: any edit or
cancellation step leaves an infinite tail of the zig-zag completely untouched.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

section HeightArithmetic

/-- Even-vertex critical heights in the zig-zag sequence: `2 - 9 / (10 k + 100)`. -/
def zigZagHeightEven (k : ℕ) : ℝ :=
  2 - 9 / (10 * (k : ℝ) + 100)

/-- Odd-vertex critical heights in the zig-zag sequence: `2 - 10 / (10 k + 100)`. -/
def zigZagHeightOdd (k : ℕ) : ℝ :=
  2 - 10 / (10 * (k : ℝ) + 100)

lemma zigZagHeightOdd_lt_even (k : ℕ) : zigZagHeightOdd k < zigZagHeightEven k := by
  unfold zigZagHeightOdd zigZagHeightEven
  have hden : (0 : ℝ) < 10 * (k : ℝ) + 100 := by positivity
  have hdiv : 9 / (10 * (k : ℝ) + 100) < 10 / (10 * (k : ℝ) + 100) :=
    div_lt_div_of_pos_right (by norm_num) hden
  linarith

lemma zigZagHeightEven_lt_two (k : ℕ) : zigZagHeightEven k < 2 := by
  unfold zigZagHeightEven
  have hpos : (0 : ℝ) < 9 / (10 * (k : ℝ) + 100) := by positivity
  linarith

lemma zigZagHeightOdd_lt_two (k : ℕ) : zigZagHeightOdd k < 2 :=
  (zigZagHeightOdd_lt_even k).trans (zigZagHeightEven_lt_two k)

lemma zigZagHeightOdd_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    zigZagHeightOdd k₁ ≤ zigZagHeightOdd k₂ := by
  unfold zigZagHeightOdd
  have hk : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr h
  have hdiv : 10 / (10 * (k₂ : ℝ) + 100) ≤ 10 / (10 * (k₁ : ℝ) + 100) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  linarith

lemma zigZagHeightEven_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    zigZagHeightEven k₁ ≤ zigZagHeightEven k₂ := by
  unfold zigZagHeightEven
  have hk : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr h
  have hdiv : 9 / (10 * (k₂ : ℝ) + 100) ≤ 9 / (10 * (k₁ : ℝ) + 100) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  linarith

lemma zigZagHeightOdd_lt_even_succ (k : ℕ) :
    zigZagHeightOdd k < zigZagHeightEven (k + 1) :=
  lt_of_lt_of_le (zigZagHeightOdd_lt_even k) (zigZagHeightEven_mono (Nat.le_succ k))

/-- Positive squeeze-cutoff value whenever `|s| < (3/2) Δ`. -/
lemma layerSqueezeCutoff_pos_of_abs_lt {Δ s : ℝ} (hΔ : 0 < Δ) (hs : |s| < (3 / 2 : ℝ) * Δ) :
    0 < layerSqueezeCutoff Δ s := by
  unfold layerSqueezeCutoff
  have hsq : s ^ 2 < ((3 / 2 : ℝ) * Δ) ^ 2 := by
    have habs := abs_lt.mp hs
    nlinarith
  have harg : (s ^ 2 - Δ ^ 2) / ((5 / 4 : ℝ) * Δ ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have hlt : Real.smoothTransition ((s ^ 2 - Δ ^ 2) / ((5 / 4 : ℝ) * Δ ^ 2)) < 1 :=
    Real.smoothTransition.lt_one_of_lt_one harg
  linarith

/-- Uniform ratio bound for all three positions of a barrier center `v` relative to `2`. -/
lemma zigZagHeight_window_bound {ε₀ : ℝ} (hε₀ : 0 < ε₀) {k₀ k : ℕ} (hk : k₀ ≤ k)
    (hk₀ : 10 / (10 * (k₀ : ℝ) + 100) < ε₀ / 10)
    {v Δ y₀ : ℝ} (hΔ : 0 < Δ) (hv : v = 2 ∨ 2 * ε₀ ≤ |v - 2|)
    (hy₀_lo : zigZagHeightOdd k ≤ y₀) (hy₀_hi : y₀ ≤ zigZagHeightEven (k + 1))
    (hy₀_Δ : |y₀ - v| < Δ) :
    ∀ y : ℝ, zigZagHeightOdd k ≤ y → y < 2 → |y - v| < (3 / 2 : ℝ) * Δ := by
  intro y hy_lo hy_lt
  have htail_k : 10 / (10 * (k : ℝ) + 100) ≤ 10 / (10 * (k₀ : ℝ) + 100) := by
    have hkc : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have htail_eps : 10 / (10 * (k : ℝ) + 100) < ε₀ / 10 := lt_of_le_of_lt htail_k hk₀
  rcases hv with rfl | hsep
  · -- Case `v = 2`
    have h2_y₀ : 9 / (10 * (k : ℝ) + 110) ≤ 2 - y₀ := by
      unfold zigZagHeightEven at hy₀_hi
      push_cast at hy₀_hi
      rw [show 10 * ((k : ℝ) + 1) + 100 = 10 * (k : ℝ) + 110 by ring] at hy₀_hi
      linarith
    have h2_y : 2 - y ≤ 10 / (10 * (k : ℝ) + 100) := by
      unfold zigZagHeightOdd at hy_lo
      linarith
    have hratio : 10 / (10 * (k : ℝ) + 100) < (3 / 2 : ℝ) * (9 / (10 * (k : ℝ) + 110)) := by
      have hd1 : (0 : ℝ) < 10 * (k : ℝ) + 100 := by positivity
      have hd2 : (0 : ℝ) < 10 * (k : ℝ) + 110 := by positivity
      have hmul : (3 / 2 : ℝ) * (9 / (10 * (k : ℝ) + 110)) = 27 / (2 * (10 * (k : ℝ) + 110)) := by
        field_simp
        ring
      rw [hmul, div_lt_div_iff₀ hd1 (by positivity)]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    have hy₀_lt2 : y₀ < 2 := lt_of_le_of_lt hy₀_hi (zigZagHeightEven_lt_two (k + 1))
    have habs_y₀ : |y₀ - 2| = 2 - y₀ := by
      rw [abs_of_neg (by linarith)]; ring
    have habs_y : |y - 2| = 2 - y := by
      rw [abs_of_neg (by linarith)]; ring
    rw [habs_y₀] at hy₀_Δ
    rw [habs_y]
    nlinarith
  · -- Case `2 * ε₀ ≤ |v - 2|`
    have hy₀_lt2 : y₀ < 2 := lt_of_le_of_lt hy₀_hi (zigZagHeightEven_lt_two (k + 1))
    rcases le_total 2 v with hv2 | hv2
    · have hv_ge : 2 * ε₀ ≤ v - 2 := by rwa [abs_of_nonneg (sub_nonneg.mpr hv2)] at hsep
      have habs_y₀ : |y₀ - v| = v - y₀ := by rw [abs_of_neg (by linarith)]; ring
      have habs_y : |y - v| = v - y := by rw [abs_of_neg (by linarith)]; ring
      rw [habs_y₀] at hy₀_Δ
      rw [habs_y]
      have h2_y : 2 - y < ε₀ / 10 := by
        unfold zigZagHeightOdd at hy_lo; linarith
      nlinarith
    · have hv_ge : 2 * ε₀ ≤ 2 - v := by
        rw [abs_of_nonpos (sub_nonpos.mpr hv2)] at hsep; linarith
      have h2_y₀ : 2 - y₀ < ε₀ / 10 := by
        unfold zigZagHeightOdd at hy₀_lo; linarith
      have h2_y : 2 - y < ε₀ / 10 := by
        unfold zigZagHeightOdd at hy_lo; linarith
      have habs_y₀ : |y₀ - v| = y₀ - v := abs_of_pos (by linarith)
      have habs_y : |y - v| = y - v := abs_of_pos (by linarith)
      rw [habs_y₀] at hy₀_Δ
      rw [habs_y]
      nlinarith

/-- Finite separation radius from `2` for a finite family `v : Fin N → ℝ`. -/
lemma exists_sep_from_two_fin {N : ℕ} (v : Fin N → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ℓ : Fin N, v ℓ = 2 ∨ 2 * ε₀ ≤ |v ℓ - 2| := by
  let S : Finset (Fin N) := Finset.univ.filter fun ℓ => v ℓ ≠ 2
  by_cases hne : S.Nonempty
  · obtain ⟨ℓ₀, hℓ₀S, hmin⟩ := S.exists_min_image (fun ℓ => |v ℓ - 2|) hne
    have hne2 : v ℓ₀ ≠ 2 := (Finset.mem_filter.mp hℓ₀S).2
    have hpos : 0 < |v ℓ₀ - 2| := abs_pos.mpr (sub_ne_zero.mpr hne2)
    refine ⟨|v ℓ₀ - 2| / 2, half_pos hpos, fun ℓ => ?_⟩
    by_cases h2 : v ℓ = 2
    · exact Or.inl h2
    · right
      have hmem : ℓ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h2⟩
      have hle := hmin ℓ hmem
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, zero_lt_one, fun ℓ => Or.inl ?_⟩
    by_contra h2
    have hmem : ℓ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, h2⟩
    rw [hne] at hmem
    exact Finset.notMem_empty ℓ hmem

end HeightArithmetic

section BarrierPropagation

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

omit [T2Space M] in
/-- If `χ i x = 1`, `g x = F x`, and `|F x - v (layer i)| < (3/2) Δ i`, then `x ∈ W i`. -/
lemma mem_W_of_chi_eq_one {ι : Type*} {N : ℕ} {K W : ι → Set M} {F g : M → ℝ}
    {Y : SmoothVectorField 5 M} {layer : ι → Fin N}
    (B : FlowBoxBarrierData5D K W g Y layer) (i : ι) {x : M}
    (hχ : B.χ i x = 1) (hg : g x = F x)
    (hband : |F x - B.v (layer i)| < (3 / 2 : ℝ) * B.Δ i) :
    x ∈ W i := by
  apply B.hsupport i
  apply subset_closure
  change B.χ i x * layerSqueezeCutoff (B.Δ i) (g x - B.v (layer i)) ≠ 0
  rw [hχ, one_mul, hg]
  exact (layerSqueezeCutoff_pos_of_abs_lt (B.hΔ i) hband).ne'

/-- Along an open interval `(a, b)` where an `X`-integral curve `γ` avoids a closed set `U_K`
outside which `(g, Y) = (F, X)`, if `γ` stays strictly inside the `(3/2) Δ i` height band
of `B`, then `B.χ i ∘ γ` is constant on `[a, b]`, and `g = F` at the endpoints whenever `a < b`. -/
lemma flowBox_chi_const_on_avoiding_Icc
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F g : M → ℝ}
    {X Y : SmoothVectorField 5 M} {layer : ι → Fin N}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    (B : FlowBoxBarrierData5D K W g Y layer) (i : ι)
    {U_K : Set M} (hUK_cl : IsClosed U_K)
    (hg_out : ∀ x ∉ U_K, g x = F x)
    (hY_out : ∀ x ∉ U_K, Y.toFun x = X.toFun x)
    {γ : ℝ → M} (hγ : X.IsIntegralCurve γ Set.univ)
    (hband : ∀ t : ℝ, |F (γ t) - B.v (layer i)| < (3 / 2 : ℝ) * B.Δ i)
    {a b : ℝ} (hab : a ≤ b) (havoid : ∀ t ∈ Set.Ioo a b, γ t ∉ U_K) :
    B.χ i (γ b) = B.χ i (γ a) ∧ (a < b → g (γ a) = F (γ a) ∧ g (γ b) = F (γ b)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact ⟨rfl, fun h => (lt_irrefl _ h).elim⟩
  have hγ_cont : Continuous γ := continuousOn_univ.mp hγ.1
  have hγ_Y : Y.IsIntegralCurve γ (Set.Ioo a b) := by
    refine ⟨hγ_cont.continuousOn, fun t ht e he hsrc => ?_⟩
    have hch : chartVec e Y.toFun (e (γ t)) = chartVec e X.toFun (e (γ t)) := by
      unfold chartVec
      rw [e.left_inv hsrc, hY_out (γ t) (havoid t ht)]
    rw [hch]
    exact hγ.2 t (Set.mem_univ t) e he hsrc
  have hderiv_zero : ∀ t ∈ Set.Ioo a b, HasDerivAt (B.χ i ∘ γ) 0 t := by
    intro t ht
    have hd : HasDerivAt (B.χ i ∘ γ) (Y.lieDeriv (B.χ i) (γ t)) t :=
      hγ_Y.hasDerivAt_comp isOpen_Ioo (B.hχ i) ht
    have hzero : Y.lieDeriv (B.χ i) (γ t) = 0 := by
      by_cases hχ0 : B.χ i (γ t) = 0
      · have hmin : IsLocalMin (B.χ i ∘ γ) t :=
          Filter.Eventually.of_forall fun u => by
            change B.χ i (γ t) ≤ B.χ i (γ u)
            rw [hχ0]; exact (B.hχ_range i (γ u)).1
        rw [← hd.deriv]
        exact hmin.deriv_eq_zero
      · have hw : γ t ∈ W i := by
          apply B.hsupport i
          apply subset_closure
          change B.χ i (γ t) * layerSqueezeCutoff (B.Δ i) (g (γ t) - B.v (layer i)) ≠ 0
          rw [hg_out (γ t) (havoid t ht)]
          exact mul_ne_zero hχ0 (layerSqueezeCutoff_pos_of_abs_lt (B.hΔ i) (hband t)).ne'
        exact B.hχ_inv i (γ t) hw
    rwa [hzero] at hd
  have hconst : B.χ i (γ b) = B.χ i (γ a) := by
    have hcont : ContinuousOn (B.χ i ∘ γ) (Set.Icc a b) :=
      ((B.hχ i).continuous.comp hγ_cont).continuousOn
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (B.χ i ∘ γ) (fun _ => 0) hlt hcont hderiv_zero
    have h0 := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hlt).ne'
    dsimp only [Function.comp_apply] at h0
    linarith
  have hga : g (γ a) = F (γ a) := by
    have hseq : ∀ n : ℕ, g (γ (a + (b - a) / ((n : ℝ) + 2))) = F (γ (a + (b - a) / ((n : ℝ) + 2))) := fun n => by
      apply hg_out
      apply havoid
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlt) hpos
      have hdiv_lt : (b - a) / ((n : ℝ) + 2) < b - a := by rw [div_lt_iff₀ hpos]; nlinarith
      exact ⟨by linarith, by linarith⟩
    have htend : Tendsto (fun n : ℕ => a + (b - a) / ((n : ℝ) + 2)) atTop (𝓝 a) := by
      have h1 : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h1
    have h1 : Tendsto (fun n : ℕ => g (γ (a + (b - a) / ((n : ℝ) + 2)))) atTop (𝓝 (g (γ a))) :=
      (hg.continuous.comp hγ_cont).continuousAt.tendsto.comp htend
    have h2 : Tendsto (fun n : ℕ => F (γ (a + (b - a) / ((n : ℝ) + 2)))) atTop (𝓝 (F (γ a))) :=
      (hF.continuous.comp hγ_cont).continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique h1 (h2.congr fun n => (hseq n).symm)
  have hgb : g (γ b) = F (γ b) := by
    have hseq : ∀ n : ℕ, g (γ (b - (b - a) / ((n : ℝ) + 2))) = F (γ (b - (b - a) / ((n : ℝ) + 2))) := fun n => by
      apply hg_out
      apply havoid
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hlt) hpos
      have hdiv_lt : (b - a) / ((n : ℝ) + 2) < b - a := by rw [div_lt_iff₀ hpos]; nlinarith
      exact ⟨by linarith, by linarith⟩
    have htend : Tendsto (fun n : ℕ => b - (b - a) / ((n : ℝ) + 2)) atTop (𝓝 b) := by
      have h1 : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h1
    have h1 : Tendsto (fun n : ℕ => g (γ (b - (b - a) / ((n : ℝ) + 2)))) atTop (𝓝 (g (γ b))) :=
      (hg.continuous.comp hγ_cont).continuousAt.tendsto.comp htend
    have h2 : Tendsto (fun n : ℕ => F (γ (b - (b - a) / ((n : ℝ) + 2)))) atTop (𝓝 (F (γ b))) :=
      (hF.continuous.comp hγ_cont).continuousAt.tendsto.comp htend
    exact tendsto_nhds_unique h1 (h2.congr fun n => (hseq n).symm)
  exact ⟨hconst, fun _ => ⟨hga, hgb⟩⟩

/-- Forward no-escape from a point `t₀`: if `γ t₀ ∈ W i`, `B.χ i (γ t₀) = 1`, and `γ t ∉ K i`
for all `t > t₀`, then `γ` avoids `U_K` on `(t₀, ∞)` and reaches `q_hi ∈ W i` with `B.χ i q_hi = 1`. -/
lemma flowBox_no_escape_forward_from_pt
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F g : M → ℝ}
    {X Y : SmoothVectorField 5 M} {layer : ι → Fin N}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    (B : FlowBoxBarrierData5D K W g Y layer) (i : ι)
    (hW_open : IsOpen (W i))
    {U_K : Set M} (hUK_cl : IsClosed U_K)
    (hUK_W : ∀ x ∈ W i, x ∈ U_K → x ∈ K i)
    (hg_out : ∀ x ∉ U_K, g x = F x)
    (hY_out : ∀ x ∉ U_K, Y.toFun x = X.toFun x)
    {γ : ℝ → M} (hγ : X.IsIntegralCurve γ Set.univ) {q_hi : M}
    (hhi : Tendsto γ atTop (𝓝 q_hi))
    (hband : ∀ t : ℝ, |F (γ t) - B.v (layer i)| < (3 / 2 : ℝ) * B.Δ i)
    (hband_hi : |F q_hi - B.v (layer i)| < (3 / 2 : ℝ) * B.Δ i)
    {t₀ : ℝ} (hχ₀ : B.χ i (γ t₀) = 1) (hW₀ : γ t₀ ∈ W i)
    (hnoKi : ∀ t : ℝ, t₀ < t → γ t ∉ K i) :
    (∀ t : ℝ, t₀ < t → γ t ∉ U_K) ∧ B.χ i q_hi = 1 ∧ q_hi ∈ W i := by
  have hγ_cont : Continuous γ := continuousOn_univ.mp hγ.1
  have havoid : ∀ t : ℝ, t₀ < t → γ t ∉ U_K := by
    by_contra hnot
    push Not at hnot
    let Hit : Set ℝ := {t : ℝ | t₀ < t ∧ γ t ∈ U_K}
    have hHit_ne : Hit.Nonempty := hnot
    have hnear := hγ_cont.continuousAt.eventually (hW_open.mem_nhds hW₀)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
    have hHit_bdd : ∀ t ∈ Hit, t₀ + δ / 2 ≤ t := by
      intro t ht
      by_contra hlt
      push Not at hlt
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith
      exact hnoKi t ht.1 (hUK_W (γ t) (hball hdist) ht.2)
    let t₁ : ℝ := sInf Hit
    have ht₁_ge : t₀ + δ / 2 ≤ t₁ := le_csInf hHit_ne hHit_bdd
    have ht₁_gt : t₀ < t₁ := by linarith
    have ht₁_mem : γ t₁ ∈ U_K := by
      have hcl : IsClosed {t : ℝ | t₀ + δ / 2 ≤ t ∧ γ t ∈ U_K} :=
        isClosed_Ici.inter (hUK_cl.preimage hγ_cont)
      have hEq : Hit = {t : ℝ | t₀ + δ / 2 ≤ t ∧ γ t ∈ U_K} := by
        ext t; constructor
        · intro ht; exact ⟨hHit_bdd t ht, ht.2⟩
        · intro ht; exact ⟨by linarith [ht.1], ht.2⟩
      change γ (sInf Hit) ∈ U_K
      rw [hEq] at hHit_ne ⊢
      exact (hcl.csInf_mem hHit_ne ⟨t₀ + δ / 2, fun _ h => h.1⟩).2
    have hIoo_out : ∀ t ∈ Set.Ioo t₀ t₁, γ t ∉ U_K := fun t ht htUK =>
      not_lt.mpr (csInf_le ⟨t₀ + δ / 2, hHit_bdd⟩ ⟨ht.1, htUK⟩) ht.2
    obtain ⟨hconst, hge⟩ :=
      flowBox_chi_const_on_avoiding_Icc hF hg B i hUK_cl hg_out hY_out hγ hband ht₁_gt.le hIoo_out
    have hχ₁ : B.χ i (γ t₁) = 1 := hconst.trans hχ₀
    have hW₁ : γ t₁ ∈ W i := mem_W_of_chi_eq_one B i hχ₁ (hge ht₁_gt).2 (hband t₁)
    exact hnoKi t₁ ht₁_gt (hUK_W (γ t₁) hW₁ ht₁_mem)
  have hχ_all : ∀ t : ℝ, t₀ < t → B.χ i (γ t) = 1 := fun t ht => by
    have h := (flowBox_chi_const_on_avoiding_Icc hF hg B i hUK_cl hg_out hY_out hγ hband ht.le
      (fun s hs => havoid s hs.1)).1
    exact h.trans hχ₀
  have hχ_hi : B.χ i q_hi = 1 := by
    have h1 : Tendsto (B.χ i ∘ γ) atTop (𝓝 (B.χ i q_hi)) :=
      (B.hχ i).continuous.continuousAt.tendsto.comp hhi
    have h2 : Tendsto (B.χ i ∘ γ) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (Filter.eventually_gt_atTop t₀ |>.mono fun t ht => (hχ_all t ht).symm)
    exact tendsto_nhds_unique h1 h2
  have hg_hi : g q_hi = F q_hi := by
    have h1 : Tendsto (g ∘ γ) atTop (𝓝 (g q_hi)) := hg.continuous.continuousAt.tendsto.comp hhi
    have h2 : Tendsto (F ∘ γ) atTop (𝓝 (F q_hi)) := hF.continuous.continuousAt.tendsto.comp hhi
    have h3 : Tendsto (g ∘ γ) atTop (𝓝 (F q_hi)) :=
      h2.congr' (Filter.eventually_gt_atTop t₀ |>.mono fun t ht => (hg_out (γ t) (havoid t ht)).symm)
    exact tendsto_nhds_unique h1 h3
  exact ⟨havoid, hχ_hi, mem_W_of_chi_eq_one B i hχ_hi hg_hi hband_hi⟩

/-- Backward no-escape from a point `t₀`: symmetric counterpart of
`flowBox_no_escape_forward_from_pt`. -/
lemma flowBox_no_escape_backward_from_pt
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F g : M → ℝ}
    {X Y : SmoothVectorField 5 M} {layer : ι → Fin N}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    (B : FlowBoxBarrierData5D K W g Y layer) (i : ι)
    (hW_open : IsOpen (W i))
    {U_K : Set M} (hUK_cl : IsClosed U_K)
    (hUK_W : ∀ x ∈ W i, x ∈ U_K → x ∈ K i)
    (hg_out : ∀ x ∉ U_K, g x = F x)
    (hY_out : ∀ x ∉ U_K, Y.toFun x = X.toFun x)
    {γ : ℝ → M} (hγ : X.IsIntegralCurve γ Set.univ) {q_lo : M}
    (hlo : Tendsto γ atBot (𝓝 q_lo))
    (hband : ∀ t : ℝ, |F (γ t) - B.v (layer i)| < (3 / 2 : ℝ) * B.Δ i)
    (hband_lo : |F q_lo - B.v (layer i)| < (3 / 2 : ℝ) * B.Δ i)
    {t₀ : ℝ} (hχ₀ : B.χ i (γ t₀) = 1) (hW₀ : γ t₀ ∈ W i)
    (hnoKi : ∀ t : ℝ, t < t₀ → γ t ∉ K i) :
    (∀ t : ℝ, t < t₀ → γ t ∉ U_K) ∧ B.χ i q_lo = 1 ∧ q_lo ∈ W i := by
  have hγ_cont : Continuous γ := continuousOn_univ.mp hγ.1
  have havoid : ∀ t : ℝ, t < t₀ → γ t ∉ U_K := by
    by_contra hnot
    push Not at hnot
    let Hit : Set ℝ := {t : ℝ | t < t₀ ∧ γ t ∈ U_K}
    have hHit_ne : Hit.Nonempty := hnot
    have hnear := hγ_cont.continuousAt.eventually (hW_open.mem_nhds hW₀)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
    have hHit_bdd : ∀ t ∈ Hit, t ≤ t₀ - δ / 2 := by
      intro t ht
      by_contra hgt
      push Not at hgt
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.1)]; linarith
      exact hnoKi t ht.1 (hUK_W (γ t) (hball hdist) ht.2)
    let t₁ : ℝ := sSup Hit
    have ht₁_le : t₁ ≤ t₀ - δ / 2 := csSup_le hHit_ne hHit_bdd
    have ht₁_lt : t₁ < t₀ := by linarith
    have ht₁_mem : γ t₁ ∈ U_K := by
      have hcl : IsClosed {t : ℝ | t ≤ t₀ - δ / 2 ∧ γ t ∈ U_K} :=
        isClosed_Iic.inter (hUK_cl.preimage hγ_cont)
      have hEq : Hit = {t : ℝ | t ≤ t₀ - δ / 2 ∧ γ t ∈ U_K} := by
        ext t; constructor
        · intro ht; exact ⟨hHit_bdd t ht, ht.2⟩
        · intro ht; exact ⟨by linarith [ht.1], ht.2⟩
      change γ (sSup Hit) ∈ U_K
      rw [hEq] at hHit_ne ⊢
      exact (hcl.csSup_mem hHit_ne ⟨t₀ - δ / 2, fun _ h => h.1⟩).2
    have hIoo_out : ∀ t ∈ Set.Ioo t₁ t₀, γ t ∉ U_K := fun t ht htUK =>
      not_lt.mpr (le_csSup ⟨t₀ - δ / 2, hHit_bdd⟩ ⟨ht.2, htUK⟩) ht.1
    obtain ⟨hconst, hge⟩ :=
      flowBox_chi_const_on_avoiding_Icc hF hg B i hUK_cl hg_out hY_out hγ hband ht₁_lt.le hIoo_out
    have hχ₁ : B.χ i (γ t₁) = 1 := by linarith [hconst, hχ₀]
    have hW₁ : γ t₁ ∈ W i := mem_W_of_chi_eq_one B i hχ₁ (hge ht₁_lt).1 (hband t₁)
    exact hnoKi t₁ ht₁_lt (hUK_W (γ t₁) hW₁ ht₁_mem)
  have hχ_all : ∀ t : ℝ, t < t₀ → B.χ i (γ t) = 1 := fun t ht => by
    have h := (flowBox_chi_const_on_avoiding_Icc hF hg B i hUK_cl hg_out hY_out hγ hband ht.le
      (fun s hs => havoid s hs.2)).1
    linarith
  have hχ_lo : B.χ i q_lo = 1 := by
    have h1 : Tendsto (B.χ i ∘ γ) atBot (𝓝 (B.χ i q_lo)) :=
      (B.hχ i).continuous.continuousAt.tendsto.comp hlo
    have h2 : Tendsto (B.χ i ∘ γ) atBot (𝓝 1) :=
      tendsto_const_nhds.congr' (Filter.eventually_lt_atBot t₀ |>.mono fun t ht => (hχ_all t ht).symm)
    exact tendsto_nhds_unique h1 h2
  have hg_lo : g q_lo = F q_lo := by
    have h1 : Tendsto (g ∘ γ) atBot (𝓝 (g q_lo)) := hg.continuous.continuousAt.tendsto.comp hlo
    have h2 : Tendsto (F ∘ γ) atBot (𝓝 (F q_lo)) := hF.continuous.continuousAt.tendsto.comp hlo
    have h3 : Tendsto (g ∘ γ) atBot (𝓝 (F q_lo)) :=
      h2.congr' (Filter.eventually_lt_atBot t₀ |>.mono fun t ht => (hg_out (γ t) (havoid t ht)).symm)
    exact tendsto_nhds_unique h1 h3
  exact ⟨havoid, hχ_lo, mem_W_of_chi_eq_one B i hχ_lo hg_lo hband_lo⟩

/-- Forward no-escape from the `-∞` limit `q_lo`. -/
lemma flowBox_no_escape_forward_from_bot
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F g : M → ℝ}
    {X Y : SmoothVectorField 5 M} {layer : ι → Fin N}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    (B : FlowBoxBarrierData5D K W g Y layer) (i : ι)
    (hW_open : IsOpen (W i))
    {U_K : Set M} (hUK_cl : IsClosed U_K)
    (hUK_W : ∀ x ∈ W i, x ∈ U_K → x ∈ K i)
    (hg_out : ∀ x ∉ U_K, g x = F x)
    (hY_out : ∀ x ∉ U_K, Y.toFun x = X.toFun x)
    {γ : ℝ → M} (hγ : X.IsIntegralCurve γ Set.univ) {q_lo q_hi : M}
    (hlo : Tendsto γ atBot (𝓝 q_lo)) (hhi : Tendsto γ atTop (𝓝 q_hi))
    (hband : ∀ t : ℝ, |F (γ t) - B.v (layer i)| < (3 / 2 : ℝ) * B.Δ i)
    (hband_hi : |F q_hi - B.v (layer i)| < (3 / 2 : ℝ) * B.Δ i)
    (hχ_lo : B.χ i q_lo = 1) (hW_lo : q_lo ∈ W i)
    (hnoKi : ∀ t : ℝ, γ t ∉ K i) :
    (∀ t : ℝ, γ t ∉ U_K) ∧ B.χ i q_hi = 1 ∧ q_hi ∈ W i := by
  have hbotW := hlo.eventually (hW_open.mem_nhds hW_lo)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atBot.mp hbotW
  have hbot_out : ∀ t ≤ T₀, γ t ∉ U_K := fun t ht htUK => hnoKi t (hUK_W (γ t) (hT₀ t ht) htUK)
  have hχ_T₀ : B.χ i (γ T₀) = 1 := by
    have hconst : ∀ t ≤ T₀, B.χ i (γ T₀) = B.χ i (γ t) := fun t ht =>
      (flowBox_chi_const_on_avoiding_Icc hF hg B i hUK_cl hg_out hY_out hγ hband ht
        (fun s hs => hbot_out s hs.2.le)).1
    have h1 : Tendsto (B.χ i ∘ γ) atBot (𝓝 (B.χ i q_lo)) :=
      (B.hχ i).continuous.continuousAt.tendsto.comp hlo
    have h2 : Tendsto (B.χ i ∘ γ) atBot (𝓝 (B.χ i (γ T₀))) :=
      tendsto_const_nhds.congr' (Filter.eventually_le_atBot T₀ |>.mono fun t ht => hconst t ht)
    exact (tendsto_nhds_unique h2 h1).trans hχ_lo
  obtain ⟨hgt, hχ_hi, hW_hi⟩ :=
    flowBox_no_escape_forward_from_pt hF hg B i hW_open hUK_cl hUK_W hg_out hY_out hγ hhi
      hband hband_hi hχ_T₀ (hT₀ T₀ le_rfl) (fun t _ => hnoKi t)
  refine ⟨fun t => ?_, hχ_hi, hW_hi⟩
  rcases le_or_gt t T₀ with hle | hlt
  · exact hbot_out t hle
  · exact hgt t hlt

/-- Backward no-escape from the `+∞` limit `q_hi`. -/
lemma flowBox_no_escape_backward_from_top
    {ι : Type*} {N : ℕ} {K W : ι → Set M} {F g : M → ℝ}
    {X Y : SmoothVectorField 5 M} {layer : ι → Fin N}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    (B : FlowBoxBarrierData5D K W g Y layer) (i : ι)
    (hW_open : IsOpen (W i))
    {U_K : Set M} (hUK_cl : IsClosed U_K)
    (hUK_W : ∀ x ∈ W i, x ∈ U_K → x ∈ K i)
    (hg_out : ∀ x ∉ U_K, g x = F x)
    (hY_out : ∀ x ∉ U_K, Y.toFun x = X.toFun x)
    {γ : ℝ → M} (hγ : X.IsIntegralCurve γ Set.univ) {q_lo q_hi : M}
    (hlo : Tendsto γ atBot (𝓝 q_lo)) (hhi : Tendsto γ atTop (𝓝 q_hi))
    (hband : ∀ t : ℝ, |F (γ t) - B.v (layer i)| < (3 / 2 : ℝ) * B.Δ i)
    (hband_lo : |F q_lo - B.v (layer i)| < (3 / 2 : ℝ) * B.Δ i)
    (hχ_hi : B.χ i q_hi = 1) (hW_hi : q_hi ∈ W i)
    (hnoKi : ∀ t : ℝ, γ t ∉ K i) :
    (∀ t : ℝ, γ t ∉ U_K) ∧ B.χ i q_lo = 1 ∧ q_lo ∈ W i := by
  have htopW := hhi.eventually (hW_open.mem_nhds hW_hi)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp htopW
  have htop_out : ∀ t ≥ T₀, γ t ∉ U_K := fun t ht htUK => hnoKi t (hUK_W (γ t) (hT₀ t ht) htUK)
  have hχ_T₀ : B.χ i (γ T₀) = 1 := by
    have hconst : ∀ t ≥ T₀, B.χ i (γ t) = B.χ i (γ T₀) := fun t ht =>
      (flowBox_chi_const_on_avoiding_Icc hF hg B i hUK_cl hg_out hY_out hγ hband ht
        (fun s hs => htop_out s hs.1.le)).1
    have h1 : Tendsto (B.χ i ∘ γ) atTop (𝓝 (B.χ i q_hi)) :=
      (B.hχ i).continuous.continuousAt.tendsto.comp hhi
    have h2 : Tendsto (B.χ i ∘ γ) atTop (𝓝 (B.χ i (γ T₀))) :=
      tendsto_const_nhds.congr' (Filter.eventually_ge_atTop T₀ |>.mono fun t ht => (hconst t ht).symm)
    exact (tendsto_nhds_unique h2 h1).trans hχ_hi
  obtain ⟨hlt, hχ_lo, hW_lo⟩ :=
    flowBox_no_escape_backward_from_pt hF hg B i hW_open hUK_cl hUK_W hg_out hY_out hγ hlo
      hband hband_lo hχ_T₀ (hT₀ T₀ le_rfl) (fun t _ => hnoKi t)
  refine ⟨fun t => ?_, hχ_lo, hW_lo⟩
  rcases lt_or_ge t T₀ with hlt' | hge
  · exact hlt t hlt'
  · exact htop_out t hge

end BarrierPropagation

section ZigZagObstruction

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- An infinite zig-zag tail of critical points accumulating in height at `2` while escaping
radially to `+∞`, connected by alternating unbroken integral curves `α k : p(2k+1) → p(2k)`
and `β k : p(2k+1) → p(2k+2)`. -/
def HasIndex2ZigZagTail5D (S : BoundedSpreadMorseStructure5D hU D eU δ) : Prop :=
  ∃ (k₀ : ℕ) (p : ℕ → CappedInterior U) (α β : ℕ → ℝ → CappedInterior U),
    (∀ n, 2 * k₀ ≤ n → IsCriticalPt 5 (S.F_self ∘ Subtype.val) (p n)) ∧
    Tendsto (fun n => S.r_sm (p n).1) atTop atTop ∧
    (∀ k, k₀ ≤ k → S.F_self (p (2 * k)).1 = zigZagHeightEven k) ∧
    (∀ k, k₀ ≤ k → S.F_self (p (2 * k + 1)).1 = zigZagHeightOdd k) ∧
    (∀ k, k₀ ≤ k → S.X_self.IsIntegralCurve (α k) Set.univ ∧
      Tendsto (α k) atBot (𝓝 (p (2 * k + 1))) ∧ Tendsto (α k) atTop (𝓝 (p (2 * k)))) ∧
    (∀ k, k₀ ≤ k → S.X_self.IsIntegralCurve (β k) Set.univ ∧
      Tendsto (β k) atBot (𝓝 (p (2 * k + 1))) ∧ Tendsto (β k) atTop (𝓝 (p (2 * k + 2))))

/-- Along any full integral curve of `S.X_self` from `q_lo` to `q_hi`, height stays in
`[F(q_lo), F(q_hi)]` and `r_sm` stays within `S.R_spread` of `r_sm(q_hi)`. -/
private lemma integralCurve_height_and_radius_bounds
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    {γ : ℝ → CappedInterior U} (hγ : S.X_self.IsIntegralCurve γ Set.univ)
    {q_lo q_hi : CappedInterior U}
    (hlo : Tendsto γ atBot (𝓝 q_lo)) (hhi : Tendsto γ atTop (𝓝 q_hi)) (t : ℝ) :
    S.F_self q_lo.1 ≤ S.F_self (γ t).1 ∧ S.F_self (γ t).1 ≤ S.F_self q_hi.1 ∧
    |S.r_sm (γ t).1 - S.r_sm q_hi.1| ≤ S.R_spread := by
  have hmono : Monotone (fun s : ℝ => S.F_self (γ s).1) := by
    refine monotone_of_deriv_nonneg ?_ ?_
    · intro s
      exact (hγ.hasDerivAt_comp isOpen_univ S.F_self_smooth_int (Set.mem_univ s)).differentiableAt
    · intro s
      have hd := hγ.hasDerivAt_comp isOpen_univ S.F_self_smooth_int (Set.mem_univ s)
      change HasDerivAt (fun τ => S.F_self (γ τ).1) _ s at hd
      rw [hd.deriv]
      exact S.X_self_nn (γ s)
  have hF_lo : S.F_self q_lo.1 ≤ S.F_self (γ t).1 := by
    have h1 : Tendsto (fun s => S.F_self (γ s).1) atBot (𝓝 (S.F_self q_lo.1)) :=
      S.F_self_smooth_int.continuous.continuousAt.tendsto.comp hlo
    exact le_of_tendsto h1 (Filter.eventually_le_atBot t |>.mono fun s hs => hmono hs)
  have hF_hi : S.F_self (γ t).1 ≤ S.F_self q_hi.1 := by
    have h1 : Tendsto (fun s => S.F_self (γ s).1) atTop (𝓝 (S.F_self q_hi.1)) :=
      S.F_self_smooth_int.continuous.continuousAt.tendsto.comp hhi
    exact ge_of_tendsto h1 (Filter.eventually_ge_atTop t |>.mono fun s hs => hmono hs)
  have hr_bd : |S.r_sm (γ t).1 - S.r_sm q_hi.1| ≤ S.R_spread := by
    have h1 : Tendsto (fun s => |S.r_sm (γ s).1 - S.r_sm (γ t).1|) atTop
        (𝓝 |S.r_sm q_hi.1 - S.r_sm (γ t).1|) :=
      ((S.r_sm_smooth_int.continuous.sub continuous_const).abs).continuousAt.tendsto.comp hhi
    have hle : |S.r_sm q_hi.1 - S.r_sm (γ t).1| ≤ S.R_spread :=
      le_of_tendsto h1 (Filter.eventually_ge_atTop t |>.mono fun s hs =>
        S.X_self_spread t s hs γ (isPosCollinearCurve_of_isIntegralCurve_univ hγ))
    rwa [abs_sub_comm] at hle
  exact ⟨hF_lo, hF_hi, hr_bd⟩

/-- The `k`-th zig-zag link `Z_k := {p(2k), p(2k+1), p(2k+2)} ∪ range(α k) ∪ range(β k)`. -/
private def zigZagLink (p : ℕ → CappedInterior U) (α β : ℕ → ℝ → CappedInterior U) (k : ℕ) :
    Set (CappedInterior U) :=
  {p (2 * k), p (2 * k + 1), p (2 * k + 2)} ∪ Set.range (α k) ∪ Set.range (β k)

/-- Any compact subset of `CappedInterior U` meets only finitely many zig-zag links `Z_k`. -/
private lemma zigZagLink_disjoint_compact_eventually
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    {k₀ : ℕ} {p : ℕ → CappedInterior U} {α β : ℕ → ℝ → CappedInterior U}
    (hr_top : Tendsto (fun n => S.r_sm (p n).1) atTop atTop)
    (hα : ∀ k, k₀ ≤ k → S.X_self.IsIntegralCurve (α k) Set.univ ∧
      Tendsto (α k) atBot (𝓝 (p (2 * k + 1))) ∧ Tendsto (α k) atTop (𝓝 (p (2 * k))))
    (hβ : ∀ k, k₀ ≤ k → S.X_self.IsIntegralCurve (β k) Set.univ ∧
      Tendsto (β k) atBot (𝓝 (p (2 * k + 1))) ∧ Tendsto (β k) atTop (𝓝 (p (2 * k + 2))))
    {K : Set (CappedInterior U)} (hK : IsCompact K) :
    ∃ k_bd : ℕ, ∀ k, k_bd ≤ k → Disjoint (zigZagLink p α β k) K := by
  have hM : ∃ M : ℝ, ∀ x ∈ K, S.r_sm x.1 ≤ M := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, fun _ h => h.elim⟩
    · obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn hne S.r_sm_smooth_int.continuous.continuousOn
      exact ⟨S.r_sm x₀.1, fun x hx => hx₀ hx⟩
  obtain ⟨M, hM⟩ := hM
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hr_top.eventually (Filter.eventually_gt_atTop (M + S.R_spread)))
  refine ⟨max k₀ N₀, fun k hk => Set.disjoint_left.mpr fun x hxZ hxK => ?_⟩
  have hkk₀ : k₀ ≤ k := le_trans (le_max_left _ _) hk
  have hkN₀ : N₀ ≤ k := le_trans (le_max_right _ _) hk
  have hrK : S.r_sm x.1 ≤ M := hM x hxK
  have hr_gt : ∀ n, N₀ ≤ n → M + S.R_spread < S.r_sm (p n).1 := hN₀
  rcases hxZ with (hpts | ⟨t, rfl⟩) | ⟨t, rfl⟩
  · rcases hpts with rfl | rfl | rfl
    · linarith [hr_gt (2 * k) (by omega), S.R_spread_pos]
    · linarith [hr_gt (2 * k + 1) (by omega), S.R_spread_pos]
    · linarith [hr_gt (2 * k + 2) (by omega), S.R_spread_pos]
  · obtain ⟨hγ, hlo, hhi⟩ := hα k hkk₀
    have hsp := (integralCurve_height_and_radius_bounds S hγ hlo hhi t).2.2
    linarith [(abs_le.mp hsp).1, hr_gt (2 * k) (by omega)]
  · obtain ⟨hγ, hlo, hhi⟩ := hβ k hkk₀
    have hsp := (integralCurve_height_and_radius_bounds S hγ hlo hhi t).2.2
    linarith [(abs_le.mp hsp).1, hr_gt (2 * k + 2) (by omega)]

omit [SecondCountableTopology P] in
/-- If every link `Z_k` (`k ≥ k₁`) is disjoint from a closed set `U_K` outside which `(g, Y)` agrees
with `(S.F_self, S.X_self)`, then the zig-zag tail survives in `S'`. -/
private lemma hasIndex2ZigZagTail_of_disjoint_closed
    {S S' : BoundedSpreadMorseStructure5D hU D eU δ}
    (hr_eq : S'.r_sm = S.r_sm)
    {U_K : Set (CappedInterior U)} (hUK_cl : IsClosed U_K)
    (hF_out : ∀ x ∉ U_K, S'.F_self x.1 = S.F_self x.1)
    (hX_out : ∀ x ∉ U_K, S'.X_self.toFun x = S.X_self.toFun x)
    {k₀ k₁ : ℕ} (hk₀₁ : k₀ ≤ k₁)
    {p : ℕ → CappedInterior U} {α β : ℕ → ℝ → CappedInterior U}
    (hcrit : ∀ n, 2 * k₀ ≤ n → IsCriticalPt 5 (S.F_self ∘ Subtype.val) (p n))
    (hr_top : Tendsto (fun n => S.r_sm (p n).1) atTop atTop)
    (hF_even : ∀ k, k₀ ≤ k → S.F_self (p (2 * k)).1 = zigZagHeightEven k)
    (hF_odd : ∀ k, k₀ ≤ k → S.F_self (p (2 * k + 1)).1 = zigZagHeightOdd k)
    (hα : ∀ k, k₀ ≤ k → S.X_self.IsIntegralCurve (α k) Set.univ ∧
      Tendsto (α k) atBot (𝓝 (p (2 * k + 1))) ∧ Tendsto (α k) atTop (𝓝 (p (2 * k))))
    (hβ : ∀ k, k₀ ≤ k → S.X_self.IsIntegralCurve (β k) Set.univ ∧
      Tendsto (β k) atBot (𝓝 (p (2 * k + 1))) ∧ Tendsto (β k) atTop (𝓝 (p (2 * k + 2))))
    (hdisj : ∀ k, k₁ ≤ k → Disjoint (zigZagLink p α β k) U_K) :
    HasIndex2ZigZagTail5D S' := by
  have hp_out : ∀ n, 2 * k₁ ≤ n → p n ∉ U_K := by
    intro n hn
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact Set.disjoint_left.mp (hdisj k (by omega)) (Or.inl (Or.inl (Or.inl rfl)))
    · exact Set.disjoint_left.mp (hdisj k (by omega)) (Or.inl (Or.inl (Or.inr (Or.inl rfl))))
  have hF_ev : ∀ x ∉ U_K, (S'.F_self ∘ Subtype.val) =ᶠ[𝓝 x] (S.F_self ∘ Subtype.val) := fun x hx => by
    filter_upwards [hUK_cl.isOpen_compl.mem_nhds hx] with y hy
    exact hF_out y hy
  refine ⟨k₁, p, α, β, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [isCriticalPt_congr_of_eventuallyEq (hF_ev (p n) (hp_out n hn))]
    exact hcrit n (by omega)
  · simpa only [hr_eq] using hr_top
  · intro k hk
    rw [hF_out (p (2 * k)) (hp_out (2 * k) (by omega))]
    exact hF_even k (hk₀₁.trans hk)
  · intro k hk
    rw [hF_out (p (2 * k + 1)) (hp_out (2 * k + 1) (by omega))]
    exact hF_odd k (hk₀₁.trans hk)
  · intro k hk
    obtain ⟨hγ, hlo, hhi⟩ := hα k (hk₀₁.trans hk)
    refine ⟨⟨hγ.1, fun t ht e he hsrc => ?_⟩, hlo, hhi⟩
    have hnot : α k t ∉ U_K :=
      Set.disjoint_left.mp (hdisj k hk) (Or.inl (Or.inr ⟨t, rfl⟩))
    have hch : chartVec e S'.X_self.toFun (e (α k t)) = chartVec e S.X_self.toFun (e (α k t)) := by
      unfold chartVec; rw [e.left_inv hsrc, hX_out (α k t) hnot]
    rw [hch]
    exact hγ.2 t ht e he hsrc
  · intro k hk
    obtain ⟨hγ, hlo, hhi⟩ := hβ k (hk₀₁.trans hk)
    refine ⟨⟨hγ.1, fun t ht e he hsrc => ?_⟩, hlo, hhi⟩
    have hnot : β k t ∉ U_K :=
      Set.disjoint_left.mp (hdisj k hk) (Or.inr ⟨t, rfl⟩)
    have hch : chartVec e S'.X_self.toFun (e (β k t)) = chartVec e S.X_self.toFun (e (β k t)) := by
      unfold chartVec; rw [e.left_inv hsrc, hX_out (β k t) hnot]
    rw [hch]
    exact hγ.2 t ht e he hsrc

/-- **Persistence under `W2LocalEditCertificate5D`**: every local flow-box edit preserves
`HasIndex2ZigZagTail5D`. -/
theorem hasIndex2ZigZagTail_of_edit
    {S : BoundedSpreadMorseStructure5D hU D eU δ} {C : BoundedSpreadBoundaryCollar5D S}
    (E : W2LocalEditCertificate5D S) (R : W2LocalEditResult5D E C)
    (hZ : HasIndex2ZigZagTail5D S) :
    HasIndex2ZigZagTail5D R.S' := by
  classical
  obtain ⟨k₀, p, α, β, hcrit, hr_top, hF_even, hF_odd, hα, hβ⟩ := hZ
  have hF_even2 : ∀ k, k₀ ≤ k → S.F_self (p (2 * k + 2)).1 = zigZagHeightEven (k + 1) := fun k hk => by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega]
    exact hF_even (k + 1) (by omega)
  let U_K : Set (CappedInterior U) := ⋃ j, E.K j
  have hK_lf : LocallyFinite E.K := E.hlf.subset E.hKW
  have hUK_cl : IsClosed U_K := hK_lf.isClosed_iUnion fun j => (E.hK_cpt j).isClosed
  have hg_out : ∀ x ∉ U_K, E.g x = S.F_self x.1 := fun x hx =>
    E.hg_out x fun j hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have hY_out : ∀ x ∉ U_K, E.Y.toFun x = S.X_self.toFun x := fun x hx =>
    E.hY_out x fun j hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have hF_out : ∀ x ∉ U_K, R.S'.F_self x.1 = S.F_self x.1 := fun x hx => by
    have h := congrFun R.F_eq x
    simpa only [Function.comp_apply] using h.trans (hg_out x hx)
  have hX_out : ∀ x ∉ U_K, R.S'.X_self.toFun x = S.X_self.toFun x := fun x hx => by
    rw [R.X_eq]; exact hY_out x hx
  have hUK_W : ∀ i, ∀ x ∈ E.W i, x ∈ U_K → x ∈ E.K i := fun i x hxW hxUK => by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxUK
    by_cases hij : i = j
    · subst hij; exact hj
    · exact (Set.disjoint_left.mp (E.hdisj hij) hxW (E.hKW j hj)).elim
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_sep_from_two_fin E.B.v
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (10 / ε₀)
  let k₁ : ℕ := max k₀ N₁
  have hk₀₁ : k₀ ≤ k₁ := le_max_left _ _
  have hk₁_eps : 10 / (10 * (k₁ : ℝ) + 100) < ε₀ / 10 := by
    have h1 : (N₁ : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have h2 : 10 / ε₀ < (k₁ : ℝ) := lt_of_lt_of_le hN₁ h1
    have h3 : 10 < (k₁ : ℝ) * ε₀ := (div_lt_iff₀ hε₀).mp h2
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- If no link `k ≥ k₁` hits `U_K`, we are done immediately.
  by_cases hhit : ∃ k, k₁ ≤ k ∧ (zigZagLink p α β k ∩ U_K).Nonempty
  · obtain ⟨k_hit, hk_hit_ge, x_hit, hx_hitZ, hx_hitU⟩ := hhit
    obtain ⟨i, hx_hitKi⟩ := Set.mem_iUnion.mp hx_hitU
    -- Find the largest `k_last ≥ k₁` such that `Z_{k_last}` meets `E.K i`.
    obtain ⟨k_bd, hk_bd⟩ := zigZagLink_disjoint_compact_eventually S hr_top hα hβ (E.hK_cpt i)
    let S_i : Finset ℕ := (Finset.Icc k₁ k_bd).filter fun k => (zigZagLink p α β k ∩ E.K i).Nonempty
    have hkhit_lt : k_hit ≤ k_bd := by
      by_contra hgt
      push Not at hgt
      exact Set.disjoint_left.mp (hk_bd k_hit hgt.le) hx_hitZ hx_hitKi
    have hSi_ne : S_i.Nonempty :=
      ⟨k_hit, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_hit_ge, hkhit_lt⟩, ⟨x_hit, hx_hitZ, hx_hitKi⟩⟩⟩
    let k_last : ℕ := S_i.max' hSi_ne
    have hk_last_mem : k_last ∈ S_i := Finset.max'_mem S_i hSi_ne
    have hk_last_ge : k₁ ≤ k_last := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_last_mem).1).1
    have hk_last_hit : (zigZagLink p α β k_last ∩ E.K i).Nonempty := (Finset.mem_filter.mp hk_last_mem).2
    have hnoKi_after : ∀ k, k_last < k → Disjoint (zigZagLink p α β k) (E.K i) := by
      intro k hk
      by_cases hle : k ≤ k_bd
      · refine Set.disjoint_left.mpr fun x hxZ hxKi => ?_
        have hmem : k ∈ S_i := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, ⟨x, hxZ, hxKi⟩⟩
        exact not_le_of_gt hk (Finset.le_max' S_i k hmem)
      · exact hk_bd k (by omega)
    have hkk₀_last : k₀ ≤ k_last := hk₀₁.trans hk_last_ge
    -- Helper: height bounds on `α k` and `β k` for `k ≥ k_last`.
    have hα_bds : ∀ k, k_last ≤ k → ∀ t : ℝ,
        zigZagHeightOdd k_last ≤ S.F_self (α k t).1 ∧ S.F_self (α k t).1 ≤ zigZagHeightEven k := by
      intro k hk t
      obtain ⟨hγ, hlo, hhi⟩ := hα k (hkk₀_last.trans hk)
      have hb := integralCurve_height_and_radius_bounds S hγ hlo hhi t
      rw [hF_odd k (hkk₀_last.trans hk), hF_even k (hkk₀_last.trans hk)] at hb
      exact ⟨(zigZagHeightOdd_mono hk).trans hb.1, hb.2.1⟩
    have hβ_bds : ∀ k, k_last ≤ k → ∀ t : ℝ,
        zigZagHeightOdd k_last ≤ S.F_self (β k t).1 ∧ S.F_self (β k t).1 ≤ zigZagHeightEven (k + 1) := by
      intro k hk t
      obtain ⟨hγ, hlo, hhi⟩ := hβ k (hkk₀_last.trans hk)
      have hb := integralCurve_height_and_radius_bounds S hγ hlo hhi t
      rw [hF_odd k (hkk₀_last.trans hk), hF_even2 k (hkk₀_last.trans hk)] at hb
      exact ⟨(zigZagHeightOdd_mono hk).trans hb.1, hb.2.1⟩
    -- Note `p (2 * k_last + 2) ∉ E.K i` by maximality of `k_last`!
    have hp2_not_Ki : p (2 * k_last + 2) ∉ E.K i := by
      have hmem : p (2 * k_last + 2) ∈ zigZagLink p α β (k_last + 1) := by
        have hEq : 2 * (k_last + 1) = 2 * k_last + 2 := by omega
        rw [← hEq]
        exact Or.inl (Or.inl (Or.inl rfl))
      exact Set.disjoint_left.mp (hnoKi_after (k_last + 1) (Nat.lt_succ_self _)) hmem
    -- Extract a uniform `(3/2) Δ i` window on `[zigZagHeightOdd k_last, 2)` AND
    -- `p (2 * k_last + 2) ∈ E.W i ∧ E.B.χ i (p (2 * k_last + 2)) = 1`.
    have hwindow_of_y₀ : ∀ y₀ : ℝ, zigZagHeightOdd k_last ≤ y₀ → y₀ ≤ zigZagHeightEven (k_last + 1) →
        |y₀ - E.B.v (E.layer i)| < E.B.Δ i →
        ∀ y : ℝ, zigZagHeightOdd k_last ≤ y → y < 2 → |y - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i :=
      fun y₀ hlo hhi hΔ =>
        zigZagHeight_window_bound hε₀ hk_last_ge hk₁_eps (E.B.hΔ i) (hsep (E.layer i)) hlo hhi hΔ
    have hstep_start :
        (∀ y : ℝ, zigZagHeightOdd k_last ≤ y → y < 2 → |y - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i) ∧
        E.B.χ i (p (2 * k_last + 2)) = 1 ∧ p (2 * k_last + 2) ∈ E.W i := by
      obtain ⟨hβ_ic, hβ_lo, hβ_hi⟩ := hβ k_last hkk₀_last
      obtain ⟨hα_ic, hα_lo, hα_hi⟩ := hα k_last hkk₀_last
      have hβ_cont : Continuous (β k_last) := continuousOn_univ.mp hβ_ic.1
      have hα_cont : Continuous (α k_last) := continuousOn_univ.mp hα_ic.1
      by_cases hβ_hit : (Set.range (β k_last) ∩ E.K i).Nonempty
      · -- Subcase A: `β k_last` meets `E.K i`. Take `t_* = sSup {t | β k_last t ∈ E.K i}`.
        let A : Set ℝ := {t : ℝ | β k_last t ∈ E.K i}
        have hA_ne : A.Nonempty := by rcases hβ_hit with ⟨_, ⟨t, rfl⟩, ht⟩; exact ⟨t, ht⟩
        have hA_cl : IsClosed A := (E.hK_cpt i).isClosed.preimage hβ_cont
        obtain ⟨T_hi, hT_hi⟩ := Filter.eventually_atTop.mp
          (hβ_hi.eventually ((E.hK_cpt i).isClosed.isOpen_compl.mem_nhds hp2_not_Ki))
        have hA_bdd : BddAbove A := ⟨T_hi, fun t ht => by
          by_contra hgt; push Not at hgt; exact hT_hi t hgt.le ht⟩
        let t_star : ℝ := sSup A
        have ht_star_mem : β k_last t_star ∈ E.K i := hA_cl.csSup_mem hA_ne hA_bdd
        have ht_gt_notKi : ∀ t : ℝ, t_star < t → β k_last t ∉ E.K i := fun t ht hmem =>
          not_le_of_gt ht (le_csSup hA_bdd hmem)
        have hW_star : β k_last t_star ∈ E.W i := E.hKW i ht_star_mem
        have hχ_star : E.B.χ i (β k_last t_star) = 1 := (E.B.hχ_one i _ ht_star_mem).eq_of_nhds
        -- Immediately to the right of `t_star`, `β k_last t ∈ E.W i \ E.K i`, hence `∉ U_K`!
        obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
          (hβ_cont.continuousAt.eventually ((E.hW i).mem_nhds hW_star))
        have hg_star : E.g (β k_last t_star) = S.F_self (β k_last t_star).1 := by
          have hseq : ∀ n : ℕ, E.g (β k_last (t_star + δ₁ / ((n : ℝ) + 2))) =
              S.F_self (β k_last (t_star + δ₁ / ((n : ℝ) + 2))).1 := fun n => by
            apply hg_out
            intro hUK
            have hpos : (0 : ℝ) < δ₁ / ((n : ℝ) + 2) := by positivity
            have hlt : δ₁ / ((n : ℝ) + 2) < δ₁ := by
              rw [div_lt_iff₀ (by positivity)]
              have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
              nlinarith
            have hdist : dist (t_star + δ₁ / ((n : ℝ) + 2)) t_star < δ₁ := by
              rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]; exact hlt
            exact ht_gt_notKi _ (by linarith) (hUK_W i _ (hball₁ hdist) hUK)
          have htend : Tendsto (fun n : ℕ => t_star + δ₁ / ((n : ℝ) + 2)) atTop (𝓝 t_star) := by
            have h1 : Tendsto (fun n : ℕ => δ₁ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.add h1
          have h1 : Tendsto (fun n : ℕ => E.g (β k_last (t_star + δ₁ / ((n : ℝ) + 2)))) atTop
              (𝓝 (E.g (β k_last t_star))) :=
            (E.hg.continuous.comp hβ_cont).continuousAt.tendsto.comp htend
          have h2 : Tendsto (fun n : ℕ => S.F_self (β k_last (t_star + δ₁ / ((n : ℝ) + 2))).1) atTop
              (𝓝 (S.F_self (β k_last t_star).1)) :=
            (S.F_self_smooth_int.continuous.comp hβ_cont).continuousAt.tendsto.comp htend
          exact tendsto_nhds_unique h1 (h2.congr fun n => (hseq n).symm)
        have hΔ_star : |S.F_self (β k_last t_star).1 - E.B.v (E.layer i)| < E.B.Δ i := by
          rw [← hg_star]; exact E.B.hheight i _ ht_star_mem
        have hwin := hwindow_of_y₀ (S.F_self (β k_last t_star).1)
          (hβ_bds k_last le_rfl t_star).1 (hβ_bds k_last le_rfl t_star).2 hΔ_star
        have hband_β : ∀ t : ℝ, |S.F_self (β k_last t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
          hwin _ (hβ_bds k_last le_rfl t).1 ((hβ_bds k_last le_rfl t).2.trans_lt (zigZagHeightEven_lt_two _))
        have hband_p2 : |S.F_self (p (2 * k_last + 2)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
          rw [hF_even2 k_last hkk₀_last]
          exact hwin _ (zigZagHeightOdd_lt_even_succ k_last).le (zigZagHeightEven_lt_two _)
        obtain ⟨_, hχ2, hW2⟩ :=
          flowBox_no_escape_forward_from_pt S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
            (hUK_W i) hg_out hY_out hβ_ic hβ_hi hband_β hband_p2 hχ_star hW_star ht_gt_notKi
        exact ⟨hwin, hχ2, hW2⟩
      · -- `β k_last` does not meet `E.K i`.
        have hβ_noKi : ∀ t : ℝ, β k_last t ∉ E.K i := fun t ht => hβ_hit ⟨β k_last t, ⟨t, rfl⟩, ht⟩
        by_cases hp1_Ki : p (2 * k_last + 1) ∈ E.K i
        · -- Subcase B: `p (2 * k_last + 1) ∈ E.K i`.
          have hW1 : p (2 * k_last + 1) ∈ E.W i := E.hKW i hp1_Ki
          have hχ1 : E.B.χ i (p (2 * k_last + 1)) = 1 := (E.B.hχ_one i _ hp1_Ki).eq_of_nhds
          obtain ⟨T₀, hT₀⟩ := Filter.eventually_atBot.mp (hβ_lo.eventually ((E.hW i).mem_nhds hW1))
          have hg1 : E.g (p (2 * k_last + 1)) = S.F_self (p (2 * k_last + 1)).1 := by
            have h1 := E.hg.continuous.continuousAt.tendsto.comp hβ_lo
            have h2 := S.F_self_smooth_int.continuous.continuousAt.tendsto.comp hβ_lo
            have h3 : Tendsto (E.g ∘ β k_last) atBot (𝓝 (S.F_self (p (2 * k_last + 1)).1)) :=
              h2.congr' (Filter.eventually_le_atBot T₀ |>.mono fun t ht =>
                (hg_out _ fun hUK => hβ_noKi t (hUK_W i _ (hT₀ t ht) hUK)).symm)
            exact tendsto_nhds_unique h1 h3
          have hΔ1 : |S.F_self (p (2 * k_last + 1)).1 - E.B.v (E.layer i)| < E.B.Δ i := by
            rw [← hg1]; exact E.B.hheight i _ hp1_Ki
          have hwin := hwindow_of_y₀ (S.F_self (p (2 * k_last + 1)).1)
            (by rw [hF_odd k_last hkk₀_last])
            (by rw [hF_odd k_last hkk₀_last]; exact (zigZagHeightOdd_lt_even_succ k_last).le) hΔ1
          have hband_β : ∀ t : ℝ, |S.F_self (β k_last t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
            hwin _ (hβ_bds k_last le_rfl t).1 ((hβ_bds k_last le_rfl t).2.trans_lt (zigZagHeightEven_lt_two _))
          have hband_p2 : |S.F_self (p (2 * k_last + 2)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
            rw [hF_even2 k_last hkk₀_last]
            exact hwin _ (zigZagHeightOdd_lt_even_succ k_last).le (zigZagHeightEven_lt_two _)
          obtain ⟨_, hχ2, hW2⟩ :=
            flowBox_no_escape_forward_from_bot S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
              (hUK_W i) hg_out hY_out hβ_ic hβ_lo hβ_hi hband_β hband_p2 hχ1 hW1 hβ_noKi
          exact ⟨hwin, hχ2, hW2⟩
        · by_cases hα_hit : (Set.range (α k_last) ∩ E.K i).Nonempty
          · -- Subcase C: `α k_last` meets `E.K i`. Take `t_* = sInf {t | α k_last t ∈ E.K i}`.
            let A : Set ℝ := {t : ℝ | α k_last t ∈ E.K i}
            have hA_ne : A.Nonempty := by rcases hα_hit with ⟨_, ⟨t, rfl⟩, ht⟩; exact ⟨t, ht⟩
            have hA_cl : IsClosed A := (E.hK_cpt i).isClosed.preimage hα_cont
            obtain ⟨T_lo, hT_lo⟩ := Filter.eventually_atBot.mp
              (hα_lo.eventually ((E.hK_cpt i).isClosed.isOpen_compl.mem_nhds hp1_Ki))
            have hA_bdd : BddBelow A := ⟨T_lo, fun t ht => by
              by_contra hlt; push Not at hlt; exact hT_lo t hlt.le ht⟩
            let t_star : ℝ := sInf A
            have ht_star_mem : α k_last t_star ∈ E.K i := hA_cl.csInf_mem hA_ne hA_bdd
            have ht_lt_notKi : ∀ t : ℝ, t < t_star → α k_last t ∉ E.K i := fun t ht hmem =>
              not_le_of_gt ht (csInf_le hA_bdd hmem)
            have hW_star : α k_last t_star ∈ E.W i := E.hKW i ht_star_mem
            have hχ_star : E.B.χ i (α k_last t_star) = 1 := (E.B.hχ_one i _ ht_star_mem).eq_of_nhds
            obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
              (hα_cont.continuousAt.eventually ((E.hW i).mem_nhds hW_star))
            have hg_star : E.g (α k_last t_star) = S.F_self (α k_last t_star).1 := by
              have hseq : ∀ n : ℕ, E.g (α k_last (t_star - δ₁ / ((n : ℝ) + 2))) =
                  S.F_self (α k_last (t_star - δ₁ / ((n : ℝ) + 2))).1 := fun n => by
                apply hg_out
                intro hUK
                have hpos : (0 : ℝ) < δ₁ / ((n : ℝ) + 2) := by positivity
                have hlt : δ₁ / ((n : ℝ) + 2) < δ₁ := by
                  rw [div_lt_iff₀ (by positivity)]
                  have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                  nlinarith
                have hdist : dist (t_star - δ₁ / ((n : ℝ) + 2)) t_star < δ₁ := by
                  rw [Real.dist_eq, show t_star - δ₁ / ((n : ℝ) + 2) - t_star = -(δ₁ / ((n : ℝ) + 2)) by ring,
                    abs_neg, abs_of_pos hpos]; exact hlt
                exact ht_lt_notKi _ (by linarith) (hUK_W i _ (hball₁ hdist) hUK)
              have htend : Tendsto (fun n : ℕ => t_star - δ₁ / ((n : ℝ) + 2)) atTop (𝓝 t_star) := by
                have h1 : Tendsto (fun n : ℕ => δ₁ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
                  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
                simpa using tendsto_const_nhds.sub h1
              have h1 : Tendsto (fun n : ℕ => E.g (α k_last (t_star - δ₁ / ((n : ℝ) + 2)))) atTop
                  (𝓝 (E.g (α k_last t_star))) :=
                (E.hg.continuous.comp hα_cont).continuousAt.tendsto.comp htend
              have h2 : Tendsto (fun n : ℕ => S.F_self (α k_last (t_star - δ₁ / ((n : ℝ) + 2))).1) atTop
                  (𝓝 (S.F_self (α k_last t_star).1)) :=
                (S.F_self_smooth_int.continuous.comp hα_cont).continuousAt.tendsto.comp htend
              exact tendsto_nhds_unique h1 (h2.congr fun n => (hseq n).symm)
            have hΔ_star : |S.F_self (α k_last t_star).1 - E.B.v (E.layer i)| < E.B.Δ i := by
              rw [← hg_star]; exact E.B.hheight i _ ht_star_mem
            have hwin := hwindow_of_y₀ (S.F_self (α k_last t_star).1)
              (hα_bds k_last le_rfl t_star).1
              ((hα_bds k_last le_rfl t_star).2.trans (zigZagHeightEven_mono (Nat.le_succ _))) hΔ_star
            have hband_α : ∀ t : ℝ, |S.F_self (α k_last t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
              hwin _ (hα_bds k_last le_rfl t).1 ((hα_bds k_last le_rfl t).2.trans_lt (zigZagHeightEven_lt_two _))
            have hband_p1 : |S.F_self (p (2 * k_last + 1)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
              rw [hF_odd k_last hkk₀_last]; exact hwin _ le_rfl (zigZagHeightOdd_lt_two _)
            have hband_β : ∀ t : ℝ, |S.F_self (β k_last t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
              hwin _ (hβ_bds k_last le_rfl t).1 ((hβ_bds k_last le_rfl t).2.trans_lt (zigZagHeightEven_lt_two _))
            have hband_p2 : |S.F_self (p (2 * k_last + 2)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
              rw [hF_even2 k_last hkk₀_last]
              exact hwin _ (zigZagHeightOdd_lt_even_succ k_last).le (zigZagHeightEven_lt_two _)
            obtain ⟨_, hχ1, hW1⟩ :=
              flowBox_no_escape_backward_from_pt S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
                (hUK_W i) hg_out hY_out hα_ic hα_lo hband_α hband_p1 hχ_star hW_star ht_lt_notKi
            obtain ⟨_, hχ2, hW2⟩ :=
              flowBox_no_escape_forward_from_bot S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
                (hUK_W i) hg_out hY_out hβ_ic hβ_lo hβ_hi hband_β hband_p2 hχ1 hW1 hβ_noKi
            exact ⟨hwin, hχ2, hW2⟩
          · -- Subcase D: only `p (2 * k_last) ∈ E.K i`.
            have hα_noKi : ∀ t : ℝ, α k_last t ∉ E.K i := fun t ht => hα_hit ⟨α k_last t, ⟨t, rfl⟩, ht⟩
            have hp0_Ki : p (2 * k_last) ∈ E.K i := by
              rcases hk_last_hit with ⟨x, hxZ, hxKi⟩
              rcases hxZ with (hpts | ⟨t, rfl⟩) | ⟨t, rfl⟩
              · rcases hpts with rfl | rfl | rfl
                · exact hxKi
                · exact (hp1_Ki hxKi).elim
                · exact (hp2_not_Ki hxKi).elim
              · exact (hα_noKi t hxKi).elim
              · exact (hβ_noKi t hxKi).elim
            have hW0 : p (2 * k_last) ∈ E.W i := E.hKW i hp0_Ki
            have hχ0 : E.B.χ i (p (2 * k_last)) = 1 := (E.B.hχ_one i _ hp0_Ki).eq_of_nhds
            obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hα_hi.eventually ((E.hW i).mem_nhds hW0))
            have hg0 : E.g (p (2 * k_last)) = S.F_self (p (2 * k_last)).1 := by
              have h1 := E.hg.continuous.continuousAt.tendsto.comp hα_hi
              have h2 := S.F_self_smooth_int.continuous.continuousAt.tendsto.comp hα_hi
              have h3 : Tendsto (E.g ∘ α k_last) atTop (𝓝 (S.F_self (p (2 * k_last)).1)) :=
                h2.congr' (Filter.eventually_ge_atTop T₀ |>.mono fun t ht =>
                  (hg_out _ fun hUK => hα_noKi t (hUK_W i _ (hT₀ t ht) hUK)).symm)
              exact tendsto_nhds_unique h1 h3
            have hΔ0 : |S.F_self (p (2 * k_last)).1 - E.B.v (E.layer i)| < E.B.Δ i := by
              rw [← hg0]; exact E.B.hheight i _ hp0_Ki
            have hwin := hwindow_of_y₀ (S.F_self (p (2 * k_last)).1)
              (by rw [hF_even k_last hkk₀_last]; exact (zigZagHeightOdd_lt_even k_last).le)
              (by rw [hF_even k_last hkk₀_last]; exact zigZagHeightEven_mono (Nat.le_succ _)) hΔ0
            have hband_α : ∀ t : ℝ, |S.F_self (α k_last t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
              hwin _ (hα_bds k_last le_rfl t).1 ((hα_bds k_last le_rfl t).2.trans_lt (zigZagHeightEven_lt_two _))
            have hband_p1 : |S.F_self (p (2 * k_last + 1)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
              rw [hF_odd k_last hkk₀_last]; exact hwin _ le_rfl (zigZagHeightOdd_lt_two _)
            have hband_β : ∀ t : ℝ, |S.F_self (β k_last t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
              hwin _ (hβ_bds k_last le_rfl t).1 ((hβ_bds k_last le_rfl t).2.trans_lt (zigZagHeightEven_lt_two _))
            have hband_p2 : |S.F_self (p (2 * k_last + 2)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
              rw [hF_even2 k_last hkk₀_last]
              exact hwin _ (zigZagHeightOdd_lt_even_succ k_last).le (zigZagHeightEven_lt_two _)
            obtain ⟨_, hχ1, hW1⟩ :=
              flowBox_no_escape_backward_from_top S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
                (hUK_W i) hg_out hY_out hα_ic hα_lo hα_hi hband_α hband_p1 hχ0 hW0 hα_noKi
            obtain ⟨_, hχ2, hW2⟩ :=
              flowBox_no_escape_forward_from_bot S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
                (hUK_W i) hg_out hY_out hβ_ic hβ_lo hβ_hi hband_β hband_p2 hχ1 hW1 hβ_noKi
            exact ⟨hwin, hχ2, hW2⟩
    obtain ⟨hwin, hχ_init, hW_init⟩ := hstep_start
    -- Propagate by induction across all `k = k_last + 1 + m`.
    have hind : ∀ m : ℕ,
        E.B.χ i (p (2 * (k_last + 1 + m))) = 1 ∧ p (2 * (k_last + 1 + m)) ∈ E.W i ∧
        Disjoint (zigZagLink p α β (k_last + 1 + m)) U_K := by
      intro m
      induction m with
      | zero =>
        have hEq : 2 * (k_last + 1 + 0) = 2 * k_last + 2 := by omega
        have hχa : E.B.χ i (p (2 * (k_last + 1 + 0))) = 1 := hEq ▸ hχ_init
        have hWa : p (2 * (k_last + 1 + 0)) ∈ E.W i := hEq ▸ hW_init
        let k := k_last + 1 + 0
        have hk_gt : k_last < k := by omega
        have hnoKi : Disjoint (zigZagLink p α β k) (E.K i) := hnoKi_after k hk_gt
        obtain ⟨hα_ic, hα_lo, hα_hi⟩ := hα k (by omega)
        obtain ⟨hβ_ic, hβ_lo, hβ_hi⟩ := hβ k (by omega)
        have hband_α : ∀ t, |S.F_self (α k t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
          hwin _ (hα_bds k (by omega) t).1 ((hα_bds k (by omega) t).2.trans_lt (zigZagHeightEven_lt_two _))
        have hband_p1 : |S.F_self (p (2 * k + 1)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
          rw [hF_odd k (by omega)]; exact hwin _ (zigZagHeightOdd_mono (by omega)) (zigZagHeightOdd_lt_two _)
        have hband_β : ∀ t, |S.F_self (β k t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
          hwin _ (hβ_bds k (by omega) t).1 ((hβ_bds k (by omega) t).2.trans_lt (zigZagHeightEven_lt_two _))
        have hband_p2 : |S.F_self (p (2 * k + 2)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
          rw [hF_even2 k (by omega)]
          exact hwin _ ((zigZagHeightOdd_mono (by omega)).trans (zigZagHeightOdd_lt_even_succ k).le)
            (zigZagHeightEven_lt_two _)
        obtain ⟨hα_out, hχ1, hW1⟩ :=
          flowBox_no_escape_backward_from_top S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
            (hUK_W i) hg_out hY_out hα_ic hα_lo hα_hi hband_α hband_p1 hχa hWa
            (fun t => Set.disjoint_left.mp hnoKi (Or.inl (Or.inr ⟨t, rfl⟩)))
        obtain ⟨hβ_out, _, hW2⟩ :=
          flowBox_no_escape_forward_from_bot S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
            (hUK_W i) hg_out hY_out hβ_ic hβ_lo hβ_hi hband_β hband_p2 hχ1 hW1
            (fun t => Set.disjoint_left.mp hnoKi (Or.inr ⟨t, rfl⟩))
        refine ⟨hχa, hWa, Set.disjoint_left.mpr fun x hxZ hxUK => ?_⟩
        rcases hxZ with (hpts | ⟨t, rfl⟩) | ⟨t, rfl⟩
        · rcases hpts with rfl | rfl | rfl
          · exact Set.disjoint_left.mp hnoKi (Or.inl (Or.inl (Or.inl rfl))) (hUK_W i _ hWa hxUK)
          · exact Set.disjoint_left.mp hnoKi (Or.inl (Or.inl (Or.inr (Or.inl rfl)))) (hUK_W i _ hW1 hxUK)
          · exact Set.disjoint_left.mp hnoKi (Or.inl (Or.inl (Or.inr (Or.inr rfl)))) (hUK_W i _ hW2 hxUK)
        · exact hα_out t hxUK
        · exact hβ_out t hxUK
      | succ m ih =>
        obtain ⟨hχ_prev, hW_prev, _⟩ := ih
        let kprev := k_last + 1 + m
        have hnoKi_prev : Disjoint (zigZagLink p α β kprev) (E.K i) := hnoKi_after kprev (by omega)
        obtain ⟨hαp_ic, hαp_lo, hαp_hi⟩ := hα kprev (by omega)
        obtain ⟨hβp_ic, hβp_lo, hβp_hi⟩ := hβ kprev (by omega)
        have hband_αp : ∀ t, |S.F_self (α kprev t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
          hwin _ (hα_bds kprev (by omega) t).1 ((hα_bds kprev (by omega) t).2.trans_lt (zigZagHeightEven_lt_two _))
        have hband_p1p : |S.F_self (p (2 * kprev + 1)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
          rw [hF_odd kprev (by omega)]; exact hwin _ (zigZagHeightOdd_mono (by omega)) (zigZagHeightOdd_lt_two _)
        have hband_βp : ∀ t, |S.F_self (β kprev t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
          hwin _ (hβ_bds kprev (by omega) t).1 ((hβ_bds kprev (by omega) t).2.trans_lt (zigZagHeightEven_lt_two _))
        have hband_p2p : |S.F_self (p (2 * kprev + 2)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
          rw [hF_even2 kprev (by omega)]
          exact hwin _ ((zigZagHeightOdd_mono (by omega)).trans (zigZagHeightOdd_lt_even_succ kprev).le)
            (zigZagHeightEven_lt_two _)
        obtain ⟨_, hχ1p, hW1p⟩ :=
          flowBox_no_escape_backward_from_top S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
            (hUK_W i) hg_out hY_out hαp_ic hαp_lo hαp_hi hband_αp hband_p1p hχ_prev hW_prev
            (fun t => Set.disjoint_left.mp hnoKi_prev (Or.inl (Or.inr ⟨t, rfl⟩)))
        obtain ⟨_, hχ2p, hW2p⟩ :=
          flowBox_no_escape_forward_from_bot S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
            (hUK_W i) hg_out hY_out hβp_ic hβp_lo hβp_hi hband_βp hband_p2p hχ1p hW1p
            (fun t => Set.disjoint_left.mp hnoKi_prev (Or.inr ⟨t, rfl⟩))
        have hEq : 2 * (k_last + 1 + (m + 1)) = 2 * kprev + 2 := by omega
        have hχa : E.B.χ i (p (2 * (k_last + 1 + (m + 1)))) = 1 := hEq ▸ hχ2p
        have hWa : p (2 * (k_last + 1 + (m + 1))) ∈ E.W i := hEq ▸ hW2p
        let k := k_last + 1 + (m + 1)
        have hnoKi : Disjoint (zigZagLink p α β k) (E.K i) := hnoKi_after k (by omega)
        obtain ⟨hα_ic, hα_lo, hα_hi⟩ := hα k (by omega)
        obtain ⟨hβ_ic, hβ_lo, hβ_hi⟩ := hβ k (by omega)
        have hband_α : ∀ t, |S.F_self (α k t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
          hwin _ (hα_bds k (by omega) t).1 ((hα_bds k (by omega) t).2.trans_lt (zigZagHeightEven_lt_two _))
        have hband_p1 : |S.F_self (p (2 * k + 1)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
          rw [hF_odd k (by omega)]; exact hwin _ (zigZagHeightOdd_mono (by omega)) (zigZagHeightOdd_lt_two _)
        have hband_β : ∀ t, |S.F_self (β k t).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := fun t =>
          hwin _ (hβ_bds k (by omega) t).1 ((hβ_bds k (by omega) t).2.trans_lt (zigZagHeightEven_lt_two _))
        have hband_p2 : |S.F_self (p (2 * k + 2)).1 - E.B.v (E.layer i)| < (3 / 2 : ℝ) * E.B.Δ i := by
          rw [hF_even2 k (by omega)]
          exact hwin _ ((zigZagHeightOdd_mono (by omega)).trans (zigZagHeightOdd_lt_even_succ k).le)
            (zigZagHeightEven_lt_two _)
        obtain ⟨hα_out, hχ1, hW1⟩ :=
          flowBox_no_escape_backward_from_top S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
            (hUK_W i) hg_out hY_out hα_ic hα_lo hα_hi hband_α hband_p1 hχa hWa
            (fun t => Set.disjoint_left.mp hnoKi (Or.inl (Or.inr ⟨t, rfl⟩)))
        obtain ⟨hβ_out, _, hW2⟩ :=
          flowBox_no_escape_forward_from_bot S.F_self_smooth_int E.hg E.B i (E.hW i) hUK_cl
            (hUK_W i) hg_out hY_out hβ_ic hβ_lo hβ_hi hband_β hband_p2 hχ1 hW1
            (fun t => Set.disjoint_left.mp hnoKi (Or.inr ⟨t, rfl⟩))
        refine ⟨hχa, hWa, Set.disjoint_left.mpr fun x hxZ hxUK => ?_⟩
        rcases hxZ with (hpts | ⟨t, rfl⟩) | ⟨t, rfl⟩
        · rcases hpts with rfl | rfl | rfl
          · exact Set.disjoint_left.mp hnoKi (Or.inl (Or.inl (Or.inl rfl))) (hUK_W i _ hWa hxUK)
          · exact Set.disjoint_left.mp hnoKi (Or.inl (Or.inl (Or.inr (Or.inl rfl)))) (hUK_W i _ hW1 hxUK)
          · exact Set.disjoint_left.mp hnoKi (Or.inl (Or.inl (Or.inr (Or.inr rfl)))) (hUK_W i _ hW2 hxUK)
        · exact hα_out t hxUK
        · exact hβ_out t hxUK
    refine hasIndex2ZigZagTail_of_disjoint_closed R.r_sm_eq hUK_cl hF_out hX_out
      (by omega : k₀ ≤ k_last + 1) hcrit hr_top hF_even hF_odd hα hβ ?_
    intro k hk
    have hEq : k_last + 1 + (k - (k_last + 1)) = k := by omega
    rw [← hEq]
    exact (hind (k - (k_last + 1))).2.2
  · push Not at hhit
    refine hasIndex2ZigZagTail_of_disjoint_closed R.r_sm_eq hUK_cl hF_out hX_out
      hk₀₁ hcrit hr_top hF_even hF_odd hα hβ ?_
    intro k hk
    exact Set.disjoint_iff_inter_eq_empty.mpr (hhit k hk)

/-- **Persistence under `W2CancellationBatch5D`**: every flow-box cancellation batch preserves
`HasIndex2ZigZagTail5D`. -/
theorem hasIndex2ZigZagTail_of_cancel
    {S : BoundedSpreadMorseStructure5D hU D eU δ} {C : BoundedSpreadBoundaryCollar5D S}
    (B : W2CancellationBatch5D S) (R : W2CancellationResult5D B C)
    (hZ : HasIndex2ZigZagTail5D S) :
    HasIndex2ZigZagTail5D R.S' := by
  classical
  obtain ⟨k₀, p, α, β, hcrit, hr_top, hF_even, hF_odd, hα, hβ⟩ := hZ
  have hF_even2 : ∀ k, k₀ ≤ k → S.F_self (p (2 * k + 2)).1 = zigZagHeightEven (k + 1) := fun k hk => by
    rw [show 2 * k + 2 = 2 * (k + 1) by omega]
    exact hF_even (k + 1) (by omega)
  let U_K : Set (CappedInterior U) := ⋃ j, R.K_supp j
  have hK_lf : LocallyFinite R.K_supp := B.hW_lf.subset fun j => (R.supports j).2.1.trans (B.hW₀W j)
  have hUK_cl : IsClosed U_K := hK_lf.isClosed_iUnion fun j => (R.supports j).1.isClosed
  have hF_out : ∀ x ∉ U_K, R.S'.F_self x.1 = S.F_self x.1 := fun x hx =>
    R.F_out x fun j hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have hX_out : ∀ x ∉ U_K, R.S'.X_self.toFun x = S.X_self.toFun x := fun x hx =>
    R.X_out x fun j hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
  obtain ⟨ε₀, hε₀, hsep⟩ := exists_sep_from_two_fin B.B.v
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (10 / ε₀)
  let k₁ : ℕ := max k₀ N₁
  have hk₀₁ : k₀ ≤ k₁ := le_max_left _ _
  have hk₁_eps : 10 / (10 * (k₁ : ℝ) + 100) < ε₀ / 10 := by
    have h1 : (N₁ : ℝ) ≤ (k₁ : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have h2 : 10 / ε₀ < (k₁ : ℝ) := lt_of_lt_of_le hN₁ h1
    have h3 : 10 < (k₁ : ℝ) * ε₀ := (div_lt_iff₀ hε₀).mp h2
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  by_cases hhit : ∃ k, k₁ ≤ k ∧ (zigZagLink p α β k ∩ U_K).Nonempty
  · obtain ⟨k_star, hk_star_ge, x₀, hx₀Z, hx₀U⟩ := hhit
    obtain ⟨i, hx₀Ki⟩ := Set.mem_iUnion.mp hx₀U
    have hx₀W₀ : x₀ ∈ B.W₀ i := (R.supports i).2.1 hx₀Ki
    have hkk₀_star : k₀ ≤ k_star := hk₀₁.trans hk_star_ge
    have hα_bds : ∀ k, k_star ≤ k → ∀ t : ℝ,
        zigZagHeightOdd k_star ≤ S.F_self (α k t).1 ∧ S.F_self (α k t).1 ≤ zigZagHeightEven k := by
      intro k hk t
      obtain ⟨hγ, hlo, hhi⟩ := hα k (hkk₀_star.trans hk)
      have hb := integralCurve_height_and_radius_bounds S hγ hlo hhi t
      rw [hF_odd k (hkk₀_star.trans hk), hF_even k (hkk₀_star.trans hk)] at hb
      exact ⟨(zigZagHeightOdd_mono hk).trans hb.1, hb.2.1⟩
    have hβ_bds : ∀ k, k_star ≤ k → ∀ t : ℝ,
        zigZagHeightOdd k_star ≤ S.F_self (β k t).1 ∧ S.F_self (β k t).1 ≤ zigZagHeightEven (k + 1) := by
      intro k hk t
      obtain ⟨hγ, hlo, hhi⟩ := hβ k (hkk₀_star.trans hk)
      have hb := integralCurve_height_and_radius_bounds S hγ hlo hhi t
      rw [hF_odd k (hkk₀_star.trans hk), hF_even2 k (hkk₀_star.trans hk)] at hb
      exact ⟨(zigZagHeightOdd_mono hk).trans hb.1, hb.2.1⟩
    -- `x₀ ∈ Z_{k_star} ∩ B.W₀ i` directly gives the height window for `B.B` (which uses `S.F_self, S.X_self`!).
    have hx₀_bds : zigZagHeightOdd k_star ≤ S.F_self x₀.1 ∧ S.F_self x₀.1 ≤ zigZagHeightEven (k_star + 1) := by
      rcases hx₀Z with (hpts | ⟨t, rfl⟩) | ⟨t, rfl⟩
      · rcases hpts with rfl | rfl | rfl
        · rw [hF_even k_star hkk₀_star]
          exact ⟨(zigZagHeightOdd_lt_even k_star).le, zigZagHeightEven_mono (Nat.le_succ _)⟩
        · rw [hF_odd k_star hkk₀_star]
          exact ⟨le_rfl, (zigZagHeightOdd_lt_even_succ k_star).le⟩
        · rw [hF_even2 k_star hkk₀_star]
          exact ⟨(zigZagHeightOdd_lt_even_succ k_star).le, le_rfl⟩
      · exact ⟨(hα_bds k_star le_rfl t).1, (hα_bds k_star le_rfl t).2.trans (zigZagHeightEven_mono (Nat.le_succ _))⟩
      · exact hβ_bds k_star le_rfl t
    have hwin : ∀ y : ℝ, zigZagHeightOdd k_star ≤ y → y < 2 →
        |y - B.B.v (B.layer i)| < (3 / 2 : ℝ) * B.B.Δ i :=
      zigZagHeight_window_bound hε₀ hk_star_ge hk₁_eps (B.B.hΔ i) (hsep (B.layer i))
        hx₀_bds.1 hx₀_bds.2 (B.B.hheight i x₀ hx₀W₀)
    -- Propagation with empty `U_K = ∅` shows `B.B.χ i = 1` on EVERY integral curve of `S.X_self` in the window!
    have hcurve_const : ∀ {γ : ℝ → CappedInterior U} {q_lo q_hi : CappedInterior U},
        S.X_self.IsIntegralCurve γ Set.univ →
        Tendsto γ atBot (𝓝 q_lo) → Tendsto γ atTop (𝓝 q_hi) →
        (∀ t, |S.F_self (γ t).1 - B.B.v (B.layer i)| < (3 / 2 : ℝ) * B.B.Δ i) →
        ∀ s t : ℝ, B.B.χ i (γ s) = B.B.χ i (γ t) := by
      intro γ q_lo q_hi hγ _ _ hband s t
      rcases le_total s t with hst | hts
      · exact (flowBox_chi_const_on_avoiding_Icc S.F_self_smooth_int S.F_self_smooth_int B.B i
          isClosed_empty (fun _ _ => rfl) (fun _ _ => rfl) hγ hband hst (fun _ _ h => h)).1.symm
      · exact (flowBox_chi_const_on_avoiding_Icc S.F_self_smooth_int S.F_self_smooth_int B.B i
          isClosed_empty (fun _ _ => rfl) (fun _ _ => rfl) hγ hband hts (fun _ _ h => h)).1
    have hcurve_eq_lim : ∀ {γ : ℝ → CappedInterior U} {q_lo q_hi : CappedInterior U},
        S.X_self.IsIntegralCurve γ Set.univ →
        Tendsto γ atBot (𝓝 q_lo) → Tendsto γ atTop (𝓝 q_hi) →
        (∀ t, |S.F_self (γ t).1 - B.B.v (B.layer i)| < (3 / 2 : ℝ) * B.B.Δ i) →
        ∀ t : ℝ, B.B.χ i (γ t) = B.B.χ i q_lo ∧ B.B.χ i (γ t) = B.B.χ i q_hi := by
      intro γ q_lo q_hi hγ hlo hhi hband t
      have hc := hcurve_const hγ hlo hhi hband t
      have h1 : Tendsto (B.B.χ i ∘ γ) atBot (𝓝 (B.B.χ i q_lo)) :=
        (B.B.hχ i).continuous.continuousAt.tendsto.comp hlo
      have h2 : Tendsto (B.B.χ i ∘ γ) atBot (𝓝 (B.B.χ i (γ t))) :=
        tendsto_const_nhds.congr (fun s => hc s)
      have h3 : Tendsto (B.B.χ i ∘ γ) atTop (𝓝 (B.B.χ i q_hi)) :=
        (B.B.hχ i).continuous.continuousAt.tendsto.comp hhi
      have h4 : Tendsto (B.B.χ i ∘ γ) atTop (𝓝 (B.B.χ i (γ t))) :=
        tendsto_const_nhds.congr (fun s => hc s)
      exact ⟨tendsto_nhds_unique h2 h1, tendsto_nhds_unique h4 h3⟩
    have hlink_eq : ∀ k, k_star ≤ k →
        ∀ x ∈ zigZagLink p α β k, B.B.χ i x = B.B.χ i (p (2 * k)) ∧
          B.B.χ i (p (2 * k + 1)) = B.B.χ i (p (2 * k)) ∧
          B.B.χ i (p (2 * k + 2)) = B.B.χ i (p (2 * k)) := by
      intro k hk
      obtain ⟨hα_ic, hα_lo, hα_hi⟩ := hα k (hkk₀_star.trans hk)
      obtain ⟨hβ_ic, hβ_lo, hβ_hi⟩ := hβ k (hkk₀_star.trans hk)
      have hband_α : ∀ t, |S.F_self (α k t).1 - B.B.v (B.layer i)| < (3 / 2 : ℝ) * B.B.Δ i := fun t =>
        hwin _ (hα_bds k hk t).1 ((hα_bds k hk t).2.trans_lt (zigZagHeightEven_lt_two _))
      have hband_β : ∀ t, |S.F_self (β k t).1 - B.B.v (B.layer i)| < (3 / 2 : ℝ) * B.B.Δ i := fun t =>
        hwin _ (hβ_bds k hk t).1 ((hβ_bds k hk t).2.trans_lt (zigZagHeightEven_lt_two _))
      have hα0 := hcurve_eq_lim hα_ic hα_lo hα_hi hband_α 0
      have hβ0 := hcurve_eq_lim hβ_ic hβ_lo hβ_hi hband_β 0
      have h10 : B.B.χ i (p (2 * k + 1)) = B.B.χ i (p (2 * k)) := hα0.1.symm.trans hα0.2
      have h20 : B.B.χ i (p (2 * k + 2)) = B.B.χ i (p (2 * k)) := (hβ0.2.symm.trans hβ0.1).trans h10
      intro x hx
      refine ⟨?_, h10, h20⟩
      rcases hx with (hpts | ⟨t, rfl⟩) | ⟨t, rfl⟩
      · rcases hpts with rfl | rfl | rfl
        · rfl
        · exact h10
        · exact h20
      · exact (hcurve_eq_lim hα_ic hα_lo hα_hi hband_α t).2
      · exact (hcurve_eq_lim hβ_ic hβ_lo hβ_hi hband_β t).2.trans h20
    have hχ_start : B.B.χ i (p (2 * k_star)) = 1 := by
      have h1 := (hlink_eq k_star le_rfl x₀ hx₀Z).1
      have h2 := (B.B.hχ_one i x₀ hx₀W₀).eq_of_nhds
      linarith
    have hχ_all_even : ∀ m : ℕ, B.B.χ i (p (2 * (k_star + m))) = 1 := by
      intro m
      induction m with
      | zero => simpa using hχ_start
      | succ m ih =>
        have hEq : 2 * (k_star + (m + 1)) = 2 * (k_star + m) + 2 := by omega
        rw [hEq, (hlink_eq (k_star + m) (by omega) _ (Or.inl (Or.inl (Or.inl rfl)))).2.2, ih]
    have hsub_Wi : ∀ k, k_star ≤ k → zigZagLink p α β k ⊆ B.W i := by
      intro k hk x hx
      have hEq : k_star + (k - k_star) = k := by omega
      have hχx : B.B.χ i x = 1 :=
        (hlink_eq k hk x hx).1.trans (hEq ▸ hχ_all_even (k - k_star))
      have hFx : |S.F_self x.1 - B.B.v (B.layer i)| < (3 / 2 : ℝ) * B.B.Δ i := by
        rcases hx with (hpts | ⟨t, rfl⟩) | ⟨t, rfl⟩
        · rcases hpts with rfl | rfl | rfl
          · rw [hF_even k (hkk₀_star.trans hk)]
            exact hwin _ ((zigZagHeightOdd_mono hk).trans (zigZagHeightOdd_lt_even k).le)
              (zigZagHeightEven_lt_two _)
          · rw [hF_odd k (hkk₀_star.trans hk)]
            exact hwin _ (zigZagHeightOdd_mono hk) (zigZagHeightOdd_lt_two _)
          · rw [hF_even2 k (by omega)]
            exact hwin _ ((zigZagHeightOdd_mono hk).trans (zigZagHeightOdd_lt_even_succ k).le)
              (zigZagHeightEven_lt_two _)
        · exact hwin _ (hα_bds k hk t).1 ((hα_bds k hk t).2.trans_lt (zigZagHeightEven_lt_two _))
        · exact hwin _ (hβ_bds k hk t).1 ((hβ_bds k hk t).2.trans_lt (zigZagHeightEven_lt_two _))
      exact mem_W_of_chi_eq_one B.B i hχx rfl hFx
    obtain ⟨k_bd, hk_bd⟩ := zigZagLink_disjoint_compact_eventually S hr_top hα hβ (R.supports i).1
    refine hasIndex2ZigZagTail_of_disjoint_closed R.r_sm_eq hUK_cl hF_out hX_out
      (by omega : k₀ ≤ max k_star k_bd) hcrit hr_top hF_even hF_odd hα hβ ?_
    intro k hk
    refine Set.disjoint_left.mpr fun x hxZ hxUK => ?_
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxUK
    by_cases hij : i = j
    · subst hij
      exact Set.disjoint_left.mp (hk_bd k (le_trans (le_max_right _ _) hk)) hxZ hj
    · exact Set.disjoint_left.mp (B.hW_disj hij)
        (hsub_Wi k (le_trans (le_max_left _ _) hk) hxZ)
        (B.hW₀W j ((R.supports j).2.1 hj))
  · push Not at hhit
    refine hasIndex2ZigZagTail_of_disjoint_closed R.r_sm_eq hUK_cl hF_out hX_out
      hk₀₁ hcrit hr_top hF_even hF_odd hα hβ ?_
    intro k hk
    exact Set.disjoint_iff_inter_eq_empty.mpr (hhit k hk)

/-- **Main Obstruction Theorem**: no `BoundedSpreadMorseStructure5D` possessing an infinite
index-2 zig-zag tail admits a `W2SurgeryPlan5D` reaching `W2Pure23 ∧ W2SameLevel`. -/
theorem not_w2SurgeryPlan_sameLevel_of_zigZag_5d
    {S : BoundedSpreadMorseStructure5D hU D eU δ} {C : BoundedSpreadBoundaryCollar5D S}
    (hZ : HasIndex2ZigZagTail5D S) :
    ¬ W2SurgeryPlan5D (fun S' => W2Pure23 S' ∧ W2SameLevel S') S C := by
  intro plan
  revert hZ
  induction plan with
  | done hgoal =>
    intro hZ
    obtain ⟨k₀, p, _, _, hcrit, _, hF_even, _, _, _⟩ := hZ
    have hc := hcrit (2 * k₀) le_rfl
    have hval := hgoal.2 (p (2 * k₀)) hc
    rw [hF_even k₀ le_rfl] at hval
    have hlt := zigZagHeightEven_lt_two k₀
    rcases hgoal.1 (p (2 * k₀)) hc with h2 | h3
    · rw [h2] at hval; norm_num at hval; linarith
    · rw [h3] at hval; norm_num at hval; linarith
  | edit E next ih =>
    intro hZ
    obtain ⟨R⟩ := E.realizeResult _
    exact ih R (hasIndex2ZigZagTail_of_edit E R hZ)
  | cancel B next ih =>
    intro hZ
    obtain ⟨R⟩ := B.realize _
    exact ih R (hasIndex2ZigZagTail_of_cancel B R hZ)

end ZigZagObstruction

#print axioms zigZagHeight_window_bound
#print axioms hasIndex2ZigZagTail_of_edit
#print axioms hasIndex2ZigZagTail_of_cancel
#print axioms not_w2SurgeryPlan_sameLevel_of_zigZag_5d

end Poincare4DModern.Outer
