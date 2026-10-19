import WhiteheadSpanningDiskBoxHeight

/-!
# Re-leveling a height function on finitely many compact pieces (input A of the Cantor sub-induction)

Freedman 1982, p. 408: "Now change `qθ` only over `qθ⁻¹(X_{q+k+1})` to make `q+1θ` assume distinct constant values
`∈ C.S.⁻` on the components of `qθ⁻¹(X_{q+k+2})`. Do this so that sup. dist. `(qθ, q+1θ) < ε_{k+1}`", and p. 409:
"Since these sequences are uniformly convergent, let `{θ}` be the set of limiting functions" with `θ|Γ` injective.
This file proves the three stage-independent ingredients, for an arbitrary metric space `X`:

* `exists_relevel`: if `θ` is continuous and `= c` on an open `U`, and `K i ⊆ U` (`i` in a finite type) are pairwise
  disjoint nonempty compact sets with target values `v i`, `|v i - c| ≤ M`, then there are `r > 0` and a continuous `θ'` with
  `θ' = v i` on `K i`, `θ' = θ` off `⋃ i, thickening r (K i)`, these thickenings pairwise disjoint and inside `U`,
  and `|θ' - θ| ≤ M` everywhere (`0 ≤ M`) (explicitly `θ' = θ + Σ i, bump r (K i) · (v i - c)`);
* `exists_uniform_limit`: steps of size `≤ ε q` with `ε` summable converge uniformly to a continuous limit, within the
  tail `∑' j, ε (j + q)` of every stage;
* `limit_ne_of_separated`: if two points are `3τ` apart at stage `q` and the remaining tail is `≤ τ`, their limit
  values differ; `injOn_limit_of_pieces`: with stage-wise constant values on pieces, `3τ_q`-separated across
  distinct pieces of a stage, and any two points of `Γ` eventually in distinct pieces, the limit is injective on `Γ`.

The stage geometry (which compact pieces, and the actual descendant stages) is NOT fixed here.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Topology Filter

section ReLevel

variable {X : Type*} [MetricSpace X]

/-- The bump `max 0 (1 - infDist x K / r)`: `1` on `K`, `0` off `thickening r K`. -/
def bump (r : ℝ) (K : Set X) (x : X) : ℝ := max 0 (1 - infDist x K / r)

theorem continuous_bump (r : ℝ) (K : Set X) : Continuous (bump r K) :=
  continuous_const.max (continuous_const.sub (continuous_infDist_pt K |>.div_const r))

theorem bump_nonneg (r : ℝ) (K : Set X) (x : X) : 0 ≤ bump r K x := le_max_left _ _

theorem bump_le_one {r : ℝ} (hr : 0 < r) (K : Set X) (x : X) : bump r K x ≤ 1 :=
  max_le zero_le_one (by have := infDist_nonneg (x := x) (s := K); have := div_nonneg this hr.le; linarith)

theorem bump_of_mem (r : ℝ) {K : Set X} {x : X} (hx : x ∈ K) : bump r K x = 1 := by
  rw [bump, infDist_zero_of_mem hx, zero_div, sub_zero, max_eq_right zero_le_one]

theorem bump_of_not_mem_thickening {r : ℝ} (hr : 0 < r) {K : Set X} (hK : K.Nonempty) {x : X}
    (hx : x ∉ thickening r K) : bump r K x = 0 := by
  rw [bump, max_eq_left]
  have h : r ≤ infDist x K := by
    by_contra hc
    push Not at hc
    exact hx ((mem_thickening_iff_infDist_lt hK).2 hc)
  rw [sub_nonpos, le_div_iff₀ hr, one_mul]
  exact h

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r, 0 < r ∧ ∀ i, r ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩

/-- A common radius: the thickenings of finitely many pairwise disjoint compact sets inside an open set are inside it
and pairwise disjoint. -/
theorem exists_common_radius {ι : Type*} [Finite ι] {K : ι → Set X} (hK : ∀ i, IsCompact (K i)) {U : Set X}
    (hU : IsOpen U) (hKU : ∀ i, K i ⊆ U) (hdisj : Pairwise fun i j => Disjoint (K i) (K j)) :
    ∃ r, 0 < r ∧ (∀ i, thickening r (K i) ⊆ U) ∧
      Pairwise fun i j => Disjoint (thickening r (K i)) (thickening r (K j)) := by
  choose r₁ hr₁ hr₁U using fun i => (hK i).exists_thickening_subset_open hU (hKU i)
  have hpair : ∀ p : ι × ι, ∃ δ : ℝ, 0 < δ ∧ (p.1 ≠ p.2 → Disjoint (thickening δ (K p.1)) (thickening δ (K p.2))) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, fun h => (h hp).elim⟩
    · obtain ⟨δ, hδ, h⟩ := (hdisj hp).exists_thickenings (hK p.1) (hK p.2).isClosed
      exact ⟨δ, hδ, fun _ => h⟩
  choose δ hδ hδdisj using hpair
  obtain ⟨a, ha, hai⟩ := exists_pos_le_of_finite r₁ hr₁
  obtain ⟨b, hb, hbi⟩ := exists_pos_le_of_finite δ hδ
  refine ⟨min a b, lt_min ha hb, fun i => (thickening_mono ((min_le_left _ _).trans (hai i)) _).trans (hr₁U i),
    fun i j hij => ?_⟩
  exact ((hδdisj (i, j) hij).mono (thickening_mono ((min_le_right _ _).trans (hbi (i, j))) _)
    (thickening_mono ((min_le_right _ _).trans (hbi (i, j))) _))

/-- **The re-leveling lemma.** -/
theorem exists_relevel {θ : X → ℝ} (hθ : Continuous θ) {U : Set X} (hU : IsOpen U) {c : ℝ}
    (hc : ∀ x ∈ U, θ x = c) {ι : Type*} [Fintype ι] {K : ι → Set X} (hK : ∀ i, IsCompact (K i))
    (hKne : ∀ i, (K i).Nonempty)
    (hKU : ∀ i, K i ⊆ U) (hdisj : Pairwise fun i j => Disjoint (K i) (K j)) (v : ι → ℝ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ i, |v i - c| ≤ M) :
    ∃ r, 0 < r ∧ (∀ i, thickening r (K i) ⊆ U) ∧
      (Pairwise fun i j => Disjoint (thickening r (K i)) (thickening r (K j))) ∧
      ∃ θ' : X → ℝ, Continuous θ' ∧ (∀ i, ∀ x ∈ K i, θ' x = v i) ∧
        (∀ x, (∀ i, x ∉ thickening r (K i)) → θ' x = θ x) ∧ (∀ x, |θ' x - θ x| ≤ M) := by
  obtain ⟨r, hr, hrU, hrdisj⟩ := exists_common_radius hK hU hKU hdisj
  refine ⟨r, hr, hrU, hrdisj, fun x => θ x + ∑ i, bump r (K i) x * (v i - c),
    hθ.add (continuous_finsetSum _ fun i _ => (continuous_bump r (K i)).mul continuous_const), ?_, ?_, ?_⟩
  · -- on `K i` only the `i`-th bump survives
    intro i x hx
    show θ x + ∑ j, bump r (K j) x * (v j - c) = v i
    have hxU : x ∈ U := hKU i hx
    have hsum : ∑ j, bump r (K j) x * (v j - c) = bump r (K i) x * (v i - c) := by
      refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => (h (Finset.mem_univ i)).elim)
      have hxj : x ∉ thickening r (K j) := fun hxj =>
        Set.disjoint_left.1 (hrdisj (Ne.symm hji)) (self_subset_thickening hr _ hx) hxj
      rw [bump_of_not_mem_thickening hr (hKne j) hxj, zero_mul]
    rw [hsum, bump_of_mem r hx, one_mul, hc x hxU]
    ring
  · intro x hx
    show θ x + ∑ j, bump r (K j) x * (v j - c) = θ x
    rw [Finset.sum_eq_zero fun i _ => by rw [bump_of_not_mem_thickening hr (hKne i) (hx i), zero_mul], add_zero]
  · intro x
    show |θ x + ∑ j, bump r (K j) x * (v j - c) - θ x| ≤ M
    rw [add_sub_cancel_left]
    by_cases hx : ∃ i, x ∈ thickening r (K i)
    · obtain ⟨i, hi⟩ := hx
      have hxU : x ∈ U := hrU i hi
      have hsum : ∑ j, bump r (K j) x * (v j - c) = bump r (K i) x * (v i - c) := by
        refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => (h (Finset.mem_univ i)).elim)
        have hxj : x ∉ thickening r (K j) := fun hxj => Set.disjoint_left.1 (hrdisj (Ne.symm hji)) hi hxj
        rw [bump_of_not_mem_thickening hr (hKne j) hxj, zero_mul]
      rw [hsum, abs_mul, abs_of_nonneg (bump_nonneg r (K i) x)]
      calc bump r (K i) x * |v i - c| ≤ 1 * M :=
            mul_le_mul (bump_le_one hr _ x) (hM i) (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    · push Not at hx
      rw [Finset.sum_eq_zero fun i _ => by rw [bump_of_not_mem_thickening hr (hKne i) (hx i), zero_mul], abs_zero]
      exact hM0

end ReLevel

section Limit

variable {X : Type*} [TopologicalSpace X]

/-- **Uniform limits of summable re-levelings.** -/
theorem exists_uniform_limit (θ : ℕ → X → ℝ) (hθ : ∀ q, Continuous (θ q)) (ε : ℕ → ℝ) (hε : Summable ε)
    (hstep : ∀ q x, |θ (q + 1) x - θ q x| ≤ ε q) :
    ∃ θl : X → ℝ, Continuous θl ∧ ∀ q x, |θl x - θ q x| ≤ ∑' j, ε (j + q) := by
  have hdist : ∀ x q, dist (θ q x) (θ q.succ x) ≤ ε q := fun x q => by
    rw [Real.dist_eq, abs_sub_comm]; exact hstep q x
  have hcauchy : ∀ x, CauchySeq fun q => θ q x := fun x => cauchySeq_of_dist_le_of_summable ε (hdist x) hε
  choose lim hlim using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  have hbound : ∀ q x, |lim x - θ q x| ≤ ∑' j, ε (j + q) := by
    intro q x
    have h := dist_le_tsum_of_dist_le_of_tendsto ε (hdist x) hε (hlim x) q
    rw [Real.dist_eq, abs_sub_comm] at h
    rwa [tsum_congr fun m => by rw [add_comm q m]] at h
  refine ⟨lim, ?_, hbound⟩
  have hunif : TendstoUniformly θ lim atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [(tendsto_sum_nat_add ε).eventually (gt_mem_nhds hδ)] with q hq x
    rw [Real.dist_eq]
    exact (hbound q x).trans_lt hq
  exact hunif.continuous (Eventually.of_forall hθ).frequently

end Limit

/-- **Separation survives the limit**: values `3τ` apart at a stage whose remaining tail is `≤ τ` stay distinct. -/
theorem limit_ne_of_separated {X : Type*} {θl θq : X → ℝ} {p p' : X} {τ : ℝ} (h1 : |θl p - θq p| ≤ τ)
    (h2 : |θl p' - θq p'| ≤ τ) (hsep : 3 * τ ≤ |θq p - θq p'|) (hτ : 0 < τ) : θl p ≠ θl p' := by
  intro h
  have h1' : |θq p - θl p| ≤ τ := by rwa [abs_sub_comm]
  have : |θq p - θq p'| ≤ 2 * τ := by
    calc |θq p - θq p'| ≤ |θq p - θl p| + |θl p - θq p'| := abs_sub_le _ _ _
      _ = |θq p - θl p| + |θl p' - θq p'| := by rw [h]
      _ ≤ 2 * τ := by linarith
  linarith

/-- **Injectivity on a nested limit set.** If the limit is within `τ q` of stage `q`, stage `q` is constant `= val q i`
on its pieces `K q i`, distinct pieces of one stage carry values at least `3 τ q` apart, and any two distinct points
of `Γ` lie in distinct pieces of some stage, then the limit is injective on `Γ` (Freedman p. 409, `θ|Γ` injective). -/
theorem injOn_limit_of_pieces {X : Type*} {θ : ℕ → X → ℝ} {θl : X → ℝ} {τ : ℕ → ℝ} (hτ : ∀ q, 0 < τ q)
    (htail : ∀ q x, |θl x - θ q x| ≤ τ q) {ι : ℕ → Type*} (K : ∀ q, ι q → Set X) (val : ∀ q, ι q → ℝ)
    (hconst : ∀ q i, ∀ x ∈ K q i, θ q x = val q i)
    (hsepv : ∀ q (i j : ι q), i ≠ j → 3 * τ q ≤ |val q i - val q j|) {Γ : Set X}
    (hΓ : ∀ p ∈ Γ, ∀ p' ∈ Γ, p ≠ p' → ∃ q, ∃ i j : ι q, i ≠ j ∧ p ∈ K q i ∧ p' ∈ K q j) :
    InjOn θl Γ := by
  intro p hp p' hp' h
  by_contra hne
  obtain ⟨q, i, j, hij, hpi, hpj⟩ := hΓ p hp p' hp' hne
  have hsep : 3 * τ q ≤ |θ q p - θ q p'| := by
    rw [hconst q i p hpi, hconst q j p' hpj]; exact hsepv q i j hij
  exact limit_ne_of_separated (htail q p) (htail q p') hsep (hτ q) h

end Poincare4D.BingShrinking.Whitehead
