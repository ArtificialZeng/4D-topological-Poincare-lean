import Submission.P4D.Port436
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Separation.Hausdorff

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Grope Height Schedules and Endpoint Compactifications of Squeezed Infinite Towers
(BKKPR 2021 Def 12.17, Prop 12.20, eq. 17.1, Theorem 18.9)

This module proves three clean, self-contained theorems powering Part II (Chapters 17–18):

1. **Fibonacci Grope Height Raising Schedule (BKKPR eq. 17.1, Prop 17.3)**:
   Iterating `(a, b) ↦ (a + (a + b), a + b)` starting from any `(a₀, b₀)` with `a₀ ≥ 1`
   (in particular `(1, 0)` for a height `1.5` capped grope) surpasses every target height `n`.
2. **Skyscraper Replicable & Boundary-Shrinkable Height Schedule (BKKPR Def 12.21 & Thm 18.9)**:
   The schedule `N j := max 4 (2 ^ (j + 1))` satisfies `∀ j, 4 ≤ N j` and
   `¬ Summable (fun j => (N j : ℝ) / 2 ^ j)`, matching the Ancel–Starbird–Wright divergence
   criterion of Chapter 8.
3. **Squeezed Closure ≃ₜ Endpoint Compactification (BKKPR Def 12.17, Prop 12.20, Thm 18.9)**:
   If an exhausted tower `T = ⋃_k trunc k` is embedded into a compact metric space `X` so that
   level-`k` complementary regions have pairwise disjoint closures and diameters tending to `0`,
   then the closure `closure (Set.range ι) ⊆ X` is canonically homeomorphic to the endpoint
   compactification `EndCompact E` (and in particular `EndCompact E` is compact and metrizable).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology

/-! ### Part 1: Fibonacci Grope Height Raising & Skyscraper Schedules -/

/-- One double-application of BKKPR Lemma 17.5: `(a, b) ↦ (a, a + b) ↦ (2a + b, a + b)`. -/
def gropeHeightStep (p : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 + (p.1 + p.2), p.1 + p.2)

/-- Iterated grope heights after `k` rounds of BKKPR eq. (17.1). -/
def gropeHeightIter (p₀ : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => p₀
  | k + 1 => gropeHeightStep (gropeHeightIter p₀ k)

lemma gropeHeightIter_ge (p₀ : ℕ × ℕ) (ha : 1 ≤ p₀.1) :
    ∀ k : ℕ, 1 ≤ (gropeHeightIter p₀ k).1 ∧ k ≤ (gropeHeightIter p₀ k).2 ∧
      k + 1 ≤ (gropeHeightIter p₀ k).1 := by
  intro k
  induction k with
  | zero => exact ⟨ha, Nat.zero_le _, ha⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3⟩
    simp only [gropeHeightIter, gropeHeightStep]
    omega

/-- Starting from any capped grope of height `(a₀, b₀)` with `a₀ ≥ 1` (e.g., `(1, 0)` for height `1.5`),
BKKPR's Fibonacci height raising reaches arbitrarily high symmetric height `(n, n)`. -/
theorem exists_gropeHeightIter_ge (p₀ : ℕ × ℕ) (ha : 1 ≤ p₀.1) (n : ℕ) :
    ∃ k : ℕ, n ≤ (gropeHeightIter p₀ k).1 ∧ n ≤ (gropeHeightIter p₀ k).2 := by
  refine ⟨n, ?_, ?_⟩
  · exact le_trans (Nat.le_succ n) (gropeHeightIter_ge p₀ ha n).2.2
  · exact (gropeHeightIter_ge p₀ ha n).2.1

/-- Standard skyscraper surface-stage schedule `N_j = max 4 (2^{j+1})` (BKKPR Thm 18.9). -/
def skyscraperStageHeight (j : ℕ) : ℕ := max 4 (2 ^ (j + 1))

lemma skyscraperStageHeight_ge_four (j : ℕ) : 4 ≤ skyscraperStageHeight j :=
  le_max_left _ _

lemma skyscraperStageHeight_div_ge_two (j : ℕ) :
    (2 : ℝ) ≤ (skyscraperStageHeight j : ℝ) / (2 : ℝ) ^ j := by
  have hpow : (2 : ℝ) ^ (j + 1) ≤ (skyscraperStageHeight j : ℝ) := by
    have hnat : 2 ^ (j + 1) ≤ skyscraperStageHeight j := le_max_right 4 _
    exact_mod_cast hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  rw [le_div_iff₀ hpos]
  rw [pow_succ] at hpow
  linarith

/-- The skyscraper height schedule satisfies the boundary-shrinkable divergence condition
`∑ N_j / 2^j = ∞` (BKKPR Def 12.21(b) / Thm 18.9(2)). -/
theorem not_summable_skyscraperStageHeight :
    ¬ Summable (fun j : ℕ => (skyscraperStageHeight j : ℝ) / (2 : ℝ) ^ j) := by
  intro hsum
  rcases hsum with ⟨S, hS⟩
  have hmem : Metric.ball S 1 ∈ 𝓝 S := Metric.ball_mem_nhds S zero_lt_one
  have hev := Filter.mem_atTop_sets.mp (hS hmem)
  rcases hev with ⟨s₀, hs₀⟩
  let N : ℕ := max (s₀.sup id + 1) (Nat.ceil (max S 0) + 1)
  have hsub : s₀ ⊆ Finset.range N := fun j hj =>
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hj)
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)))
  have hdist : dist (∑ j ∈ Finset.range N, (skyscraperStageHeight j : ℝ) / (2 : ℝ) ^ j) S < 1 :=
    hs₀ (Finset.range N) hsub
  rw [Real.dist_eq, abs_lt] at hdist
  have hsum_ge : (2 : ℝ) * (N : ℝ) ≤ ∑ j ∈ Finset.range N, (skyscraperStageHeight j : ℝ) / (2 : ℝ) ^ j := by
    calc (2 : ℝ) * (N : ℝ)
        = ∑ _j ∈ Finset.range N, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ j ∈ Finset.range N, (skyscraperStageHeight j : ℝ) / (2 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ => skyscraperStageHeight_div_ge_two j
  have hN_ge : S + 1 ≤ (N : ℝ) := by
    have h1 : (Nat.ceil (max S 0) + 1 : ℕ) ≤ N := le_max_right _ _
    have h2 : max S 0 ≤ (Nat.ceil (max S 0) : ℝ) := Nat.le_ceil _
    have h3 : S ≤ max S 0 := le_max_left S 0
    have h1' : (Nat.ceil (max S 0) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith

/-! ### Part 2: Endpoint Compactification of an Exhausted Tower (BKKPR Def 12.17) -/

/-- An open space `T` exhausted by an increasing sequence of truncations `trunc k`, whose
complements partition into finitely many pairwise disjoint nested open regions `comp k`. -/
structure TowerExhaustion (T : Type*) [TopologicalSpace T] where
  trunc : ℕ → Set T
  trunc_mono : Monotone trunc
  trunc_cover : (⋃ k, trunc k) = Set.univ
  comp : ℕ → Finset (Set T)
  comp_open : ∀ k, ∀ U ∈ comp k, IsOpen U
  comp_nonempty : ∀ k, ∀ U ∈ comp k, U.Nonempty
  comp_disjoint : ∀ k, (comp k : Set (Set T)).PairwiseDisjoint id
  comp_union : ∀ k, (⋃ U ∈ comp k, U) = (trunc k)ᶜ
  comp_nested : ∀ k, ∀ U' ∈ comp (k + 1), ∃ U ∈ comp k, U' ⊆ U

namespace TowerExhaustion

variable {T : Type*} [TopologicalSpace T]

/-- An end of `E` is a nested sequence of level-`k` complementary regions. -/
def EndPoint (E : TowerExhaustion T) : Type _ :=
  {c : ℕ → Set T // (∀ k, c k ∈ E.comp k) ∧ (∀ k, c (k + 1) ⊆ c k)}

lemma EndPoint.mem_comp {E : TowerExhaustion T} (e : E.EndPoint) (k : ℕ) : e.1 k ∈ E.comp k :=
  e.2.1 k

lemma EndPoint.subset_succ {E : TowerExhaustion T} (e : E.EndPoint) (k : ℕ) :
    e.1 (k + 1) ⊆ e.1 k :=
  e.2.2 k

lemma EndPoint.antitone {E : TowerExhaustion T} (e : E.EndPoint) : Antitone e.1 :=
  antitone_nat_of_succ_le fun k => e.subset_succ k

/-- Underlying type of the endpoint compactification `T ⊔ End(T)`. -/
abbrev EndCompact (E : TowerExhaustion T) := T ⊕ E.EndPoint

/-- Basic neighborhood of ends associated to a level-`k` region `U ∈ E.comp k` (BKKPR Def 12.17). -/
def endNhd (E : TowerExhaustion T) (k : ℕ) (U : Set T) : Set E.EndCompact :=
  (Sum.inl '' U) ∪ (Sum.inr '' {e : E.EndPoint | e.1 k = U})

/-- Generating family for the endpoint compactification topology on `EndCompact E`. -/
def endCompactBasis (E : TowerExhaustion T) : Set (Set E.EndCompact) :=
  {W | ∃ O : Set T, IsOpen O ∧ W = Sum.inl '' O} ∪
  {W | ∃ (k : ℕ) (U : Set T), U ∈ E.comp k ∧ W = E.endNhd k U}

/-- The endpoint compactification topology on `EndCompact E` (BKKPR Def 12.17). -/
@[instance_reducible]
def endCompactTopology (E : TowerExhaustion T) : TopologicalSpace E.EndCompact :=
  TopologicalSpace.generateFrom E.endCompactBasis

lemma comp_unique_mem (E : TowerExhaustion T) {k : ℕ} {U₁ U₂ : Set T}
    (h1 : U₁ ∈ E.comp k) (h2 : U₂ ∈ E.comp k) {x : T} (hx1 : x ∈ U₁) (hx2 : x ∈ U₂) :
    U₁ = U₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (E.comp_disjoint k h1 h2 hne) hx1 hx2

lemma comp_nested_le (E : TowerExhaustion T) :
    ∀ {m n : ℕ}, m ≤ n → ∀ U' ∈ E.comp n, ∃ U ∈ E.comp m, U' ⊆ U := by
  intro m n hmn
  induction hmn with
  | refl => intro U' hU'; exact ⟨U', hU', Subset.rfl⟩
  | @step n _ ih =>
    intro U' hU'
    obtain ⟨V, hV, hUV⟩ := E.comp_nested n U' hU'
    obtain ⟨U, hU, hVU⟩ := ih V hV
    exact ⟨U, hU, hUV.trans hVU⟩

lemma endPoint_unique_parent (E : TowerExhaustion T) {k m : ℕ} (hkm : k ≤ m)
    (e : E.EndPoint) {U : Set T} (hU : U ∈ E.comp k) (hsub : e.1 m ⊆ U) :
    e.1 k = U := by
  obtain ⟨x, hx⟩ := E.comp_nonempty m (e.1 m) (e.mem_comp m)
  exact E.comp_unique_mem (e.mem_comp k) hU (e.antitone hkm hx) (hsub hx)

/-! ### Part 3: Squeezed Embedding Closure ≃ₜ Endpoint Compactification (BKKPR Thm 18.9) -/

/-- **BKKPR Theorem 18.9 (Squeezed Closure = Endpoint Compactification)**:
If `ι : T → X` embeds an exhausted tower `E` into a compact metric space `X` so that:
1. Each `ι '' E.trunc k` is compact (closed in `X`),
2. Distinct level-`k` regions have disjoint closures in `X`,
3. Diameters of `ι '' U` (`U ∈ E.comp k`) shrink uniformly to `0` as `k → ∞`,
then `closure (Set.range ι) ⊆ X` is homeomorphic to `EndCompact E` (equipped with
`E.endCompactTopology`), extending `ι` on `T`! -/
theorem squeezed_closure_homeomorph_endCompact
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (E : TowerExhaustion T)
    (ι : T → X) (hι : Topology.IsEmbedding ι)
    (htrunc_cpt : ∀ k, IsCompact (ι '' E.trunc k))
    (hsep : ∀ k, ∀ U₁ ∈ E.comp k, ∀ U₂ ∈ E.comp k, U₁ ≠ U₂ →
      Disjoint (closure (ι '' U₁)) (closure (ι '' U₂)))
    (hdisj_trunc : ∀ k, ∀ U ∈ E.comp k,
      ∀ x ∈ closure (ι '' U), x ∈ Set.range ι → ∃ t ∈ U, ι t = x)
    (hsqueeze : ∀ ε > 0, ∃ k : ℕ, ∀ U ∈ E.comp k, Metric.diam (ι '' U) < ε) :
    letI : TopologicalSpace E.EndCompact := E.endCompactTopology
    ∃ Φ : E.EndCompact ≃ₜ (closure (Set.range ι) : Set X),
      (∀ t : T, (Φ (Sum.inl t)).1 = ι t) ∧
      (∀ e : E.EndPoint, ∀ k : ℕ, (Φ (Sum.inr e)).1 ∈ closure (ι '' e.1 k)) := by
  let _ : TopologicalSpace E.EndCompact := E.endCompactTopology
  have htrunc_closed : ∀ k, IsClosed (ι '' E.trunc k) := fun k => (htrunc_cpt k).isClosed
  -- Helper: diameter of closure equals/bounded by diameter of set.
  have hdist_cl_lt : ∀ (S : Set X) (ε : ℝ), 0 < ε → Metric.diam S < ε / 2 →
      ∀ a ∈ closure S, ∀ b ∈ closure S, dist a b < ε := by
    intro S ε hε hdiam a ha b hb
    obtain ⟨a', ha'S, ha'd⟩ := Metric.mem_closure_iff.mp ha (ε / 4) (by linarith)
    obtain ⟨b', hb'S, hb'd⟩ := Metric.mem_closure_iff.mp hb (ε / 4) (by linarith)
    have hmid : dist a' b' < ε / 2 :=
      lt_of_le_of_lt (Metric.dist_le_diam_of_mem isBounded_of_compactSpace ha'S hb'S) hdiam
    calc dist a b ≤ dist a a' + dist a' b' + dist b' b := dist_triangle4 a a' b' b
      _ < ε / 4 + ε / 2 + ε / 4 := by
          rw [dist_comm b' b]; linarith
      _ = ε := by ring
  -- Step 1: Every end `e : E.EndPoint` has a unique limit point `endLim e ∈ ⋂ k, closure (ι '' e.1 k)`.
  have hend_nonempty : ∀ e : E.EndPoint, (⋂ k : ℕ, closure (ι '' e.1 k)).Nonempty := by
    intro e
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => closure (ι '' e.1 k)) ?_ ?_ ?_ ?_
    · intro k
      exact closure_mono (Set.image_mono (e.subset_succ k))
    · intro k
      obtain ⟨t, ht⟩ := E.comp_nonempty k (e.1 k) (e.mem_comp k)
      exact ⟨ι t, subset_closure ⟨t, ht, rfl⟩⟩
    · exact isClosed_closure.isCompact
    · intro k; exact isClosed_closure
  let endLim : E.EndPoint → X := fun e => (hend_nonempty e).choose
  have hendLim_mem : ∀ (e : E.EndPoint) (k : ℕ), endLim e ∈ closure (ι '' e.1 k) :=
    fun e k => mem_iInter.mp (hend_nonempty e).choose_spec k
  have hendLim_mem_clRange : ∀ e : E.EndPoint, endLim e ∈ closure (Set.range ι) := fun e =>
    closure_mono (Set.image_subset_range ι (e.1 0)) (hendLim_mem e 0)
  -- `endLim e` cannot lie in `Set.range ι`!
  have hendLim_not_range : ∀ e : E.EndPoint, endLim e ∉ Set.range ι := by
    intro e hrange
    rcases hrange with ⟨t, ht⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp (by rw [E.trunc_cover]; trivial : t ∈ ⋃ k, E.trunc k)
    obtain ⟨t', ht'U, hιeq⟩ := hdisj_trunc k (e.1 k) (e.mem_comp k) (endLim e) (hendLim_mem e k) ⟨t, ht⟩
    have hteq : t' = t := hι.injective (hιeq.trans ht.symm)
    subst hteq
    have hnot : t' ∉ E.trunc k := by
      have hmem : t' ∈ ⋃ U ∈ E.comp k, U := mem_iUnion₂.mpr ⟨e.1 k, e.mem_comp k, ht'U⟩
      rwa [E.comp_union k] at hmem
    exact hnot hk
  -- Uniqueness: if `x ∈ ⋂ k, closure (ι '' e.1 k)` then `x = endLim e`!
  have hendLim_unique : ∀ (e : E.EndPoint) (x : X),
      (∀ k, x ∈ closure (ι '' e.1 k)) → x = endLim e := by
    intro e x hx
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨k, hk⟩ := hsqueeze (ε / 2) (half_pos hε)
    exact (hdist_cl_lt (ι '' e.1 k) ε hε (hk (e.1 k) (e.mem_comp k)) x (hx k) (endLim e) (hendLim_mem e k)).le
  -- Step 2: Define `Φfun : E.EndCompact → closure (Set.range ι)`.
  let Φfun : E.EndCompact → (closure (Set.range ι) : Set X) := fun z =>
    match z with
    | Sum.inl t => ⟨ι t, subset_closure (mem_range_self t)⟩
    | Sum.inr e => ⟨endLim e, hendLim_mem_clRange e⟩
  -- Injectivity of `Φfun`:
  have hΦ_inj : Function.Injective Φfun := by
    intro z₁ z₂ heq
    have hval : (Φfun z₁).1 = (Φfun z₂).1 := congrArg Subtype.val heq
    cases z₁ with
    | inl t₁ =>
      cases z₂ with
      | inl t₂ => exact congrArg Sum.inl (hι.injective hval)
      | inr e₂ => exact False.elim (hendLim_not_range e₂ ⟨t₁, hval⟩)
    | inr e₁ =>
      cases z₂ with
      | inl t₂ => exact False.elim (hendLim_not_range e₁ ⟨t₂, hval.symm⟩)
      | inr e₂ =>
        change endLim e₁ = endLim e₂ at hval
        congr 1
        apply Subtype.ext
        funext k
        by_contra hne
        exact Set.disjoint_left.mp (hsep k (e₁.1 k) (e₁.mem_comp k) (e₂.1 k) (e₂.mem_comp k) hne)
          (hendLim_mem e₁ k) (hval ▸ hendLim_mem e₂ k)
  -- Surjectivity of `Φfun`:
  have hΦ_surj : Function.Surjective Φfun := by
    rintro ⟨x, hxcl⟩
    by_cases hrange : x ∈ Set.range ι
    · rcases hrange with ⟨t, rfl⟩
      exact ⟨Sum.inl t, rfl⟩
    · -- `x ∈ closure (Set.range ι) \ Set.range ι`. For every `k`, `x ∉ ι '' E.trunc k`,
      -- so `x ∈ closure (ι '' (E.trunc k)ᶜ) = ⋃ U ∈ E.comp k, closure (ι '' U)`!
      have hlevel : ∀ k : ℕ, ∃ U ∈ E.comp k, x ∈ closure (ι '' U) := by
        intro k
        have hdecomp : Set.range ι = (ι '' E.trunc k) ∪ (⋃ U ∈ E.comp k, ι '' U) := by
          ext y; constructor
          · rintro ⟨t, rfl⟩
            by_cases ht : t ∈ E.trunc k
            · exact Or.inl ⟨t, ht, rfl⟩
            · have hmem : t ∈ (E.trunc k)ᶜ := ht
              rw [← E.comp_union k, mem_iUnion₂] at hmem
              rcases hmem with ⟨U, hU, htU⟩
              exact Or.inr (mem_iUnion₂.mpr ⟨U, hU, ⟨t, htU, rfl⟩⟩)
          · rintro (⟨t, _, rfl⟩ | hy)
            · exact mem_range_self t
            · rcases mem_iUnion₂.mp hy with ⟨U, _, t, _, rfl⟩
              exact mem_range_self t
        have hcl_union : closure (Set.range ι) =
            (ι '' E.trunc k) ∪ (⋃ U ∈ E.comp k, closure (ι '' U)) := by
          rw [hdecomp, closure_union, (htrunc_closed k).closure_eq]
          congr 1
          exact (E.comp k).finite_toSet.closure_biUnion (fun U => ι '' U)
        rw [hcl_union] at hxcl
        rcases hxcl with htr | hbi
        · rcases htr with ⟨t, _, rfl⟩
          exact False.elim (hrange (mem_range_self t))
        · rcases mem_iUnion₂.mp hbi with ⟨U, hU, hxU⟩
          exact ⟨U, hU, hxU⟩
      let c : ℕ → Set T := fun k => (hlevel k).choose
      have hc_mem : ∀ k, c k ∈ E.comp k := fun k => (hlevel k).choose_spec.1
      have hx_cl : ∀ k, x ∈ closure (ι '' c k) := fun k => (hlevel k).choose_spec.2
      have hc_nest : ∀ k, c (k + 1) ⊆ c k := by
        intro k
        obtain ⟨U, hU, hsub⟩ := E.comp_nested k (c (k + 1)) (hc_mem (k + 1))
        have hxU : x ∈ closure (ι '' U) := closure_mono (Set.image_mono hsub) (hx_cl (k + 1))
        have hUeq : U = c k := by
          by_contra hne
          exact Set.disjoint_left.mp (hsep k U hU (c k) (hc_mem k) hne) hxU (hx_cl k)
        rwa [← hUeq]
      let e : E.EndPoint := ⟨c, hc_mem, hc_nest⟩
      refine ⟨Sum.inr e, Subtype.ext ?_⟩
      exact (hendLim_unique e x hx_cl).symm
  -- Step 3: Key open-set correspondence: for each `k` and `U ∈ E.comp k`,
  -- `Φfun '' E.endNhd k U` is OPEN in `closure (Set.range ι)`!
  have hΦ_endNhd_eq : ∀ (k : ℕ) (U : Set T), U ∈ E.comp k →
      Φfun '' E.endNhd k U =
        {y : (closure (Set.range ι) : Set X) | y.1 ∉ (ι '' E.trunc k) ∪
          ⋃ V ∈ (E.comp k).erase U, closure (ι '' V)} := by
    intro k U hU
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      intro hbad
      rcases hz with ⟨t, htU, rfl⟩ | ⟨e, heU, rfl⟩
      · rcases hbad with ⟨t', ht'tr, ht'eq⟩ | hbi
        · have hteq : t' = t := hι.injective ht'eq
          subst hteq
          have hnot : t' ∉ E.trunc k := by
            have hmem : t' ∈ ⋃ W ∈ E.comp k, W := mem_iUnion₂.mpr ⟨U, hU, htU⟩
            rwa [E.comp_union k] at hmem
          exact hnot ht'tr
        · rcases mem_iUnion₂.mp hbi with ⟨V, hVer, hyV⟩
          rcases Finset.mem_erase.mp hVer with ⟨hVU, hVmem⟩
          exact Set.disjoint_left.mp (hsep k U hU V hVmem hVU.symm)
            (subset_closure ⟨t, htU, rfl⟩) hyV
      · have heU' : e.1 k = U := heU
        rcases hbad with ⟨t', _, ht'eq⟩ | hbi
        · exact hendLim_not_range e ⟨t', ht'eq⟩
        · rcases mem_iUnion₂.mp hbi with ⟨V, hVer, hyV⟩
          rcases Finset.mem_erase.mp hVer with ⟨hVU, hVmem⟩
          exact Set.disjoint_left.mp (hsep k U hU V hVmem hVU.symm)
            (heU' ▸ hendLim_mem e k) hyV
    · intro hnotbad
      obtain ⟨z, hz⟩ := hΦ_surj y
      refine ⟨z, ?_, hz⟩
      have hval : (Φfun z).1 = y.1 := congrArg Subtype.val hz
      cases z with
      | inl t =>
        left
        refine ⟨t, ?_, rfl⟩
        have ht_not_tr : t ∉ E.trunc k := fun htr => hnotbad (Or.inl ⟨t, htr, hval⟩)
        have hmem : t ∈ ⋃ V ∈ E.comp k, V := by rwa [E.comp_union k]
        rcases mem_iUnion₂.mp hmem with ⟨V, hV, htV⟩
        by_cases hVU : V = U
        · rwa [← hVU]
        · exact False.elim (hnotbad (Or.inr (mem_iUnion₂.mpr
            ⟨V, Finset.mem_erase.mpr ⟨hVU, hV⟩, hval ▸ subset_closure ⟨t, htV, rfl⟩⟩)))
      | inr e =>
        right
        refine ⟨e, ?_, rfl⟩
        change e.1 k = U
        by_contra hne
        exact hnotbad (Or.inr (mem_iUnion₂.mpr
          ⟨e.1 k, Finset.mem_erase.mpr ⟨hne, e.mem_comp k⟩, hval ▸ hendLim_mem e k⟩))
  -- Also `Φfun '' (Sum.inl '' O)` is open in `closure (Set.range ι)` for every open `O ⊆ T`!
  have hΦ_open_basis : ∀ W ∈ E.endCompactBasis, IsOpen (Φfun '' W) := by
    intro W hW
    rcases hW with ⟨O, hO, rfl⟩ | ⟨k, U, hU, rfl⟩
    · -- `ι` is an embedding and `Set.range ι` is OPEN in `closure (Set.range ι)`? Wait:
      -- `Set.range ι = ⋃ k, ι '' E.trunc k` — wait: for `t ∈ O`, find `k` with `t ∈ E.trunc k`?
      -- Even cleaner: for `t ∈ O`, pick `k` with `t ∈ E.trunc k` and use `hι` (`IsEmbedding ι`)
      -- to find open `V ⊆ X` with `ι ⁻¹' V = O`, AND `V' := V \ ⋃ U ∈ E.comp k, closure (ι '' U)`!
      -- Wait: `t` might be on the boundary of `E.trunc k`! Instead use `k` with `t ∈ E.trunc k`...
      -- Wait: for `y ∈ V ∩ closure (Set.range ι)`: if `y ∈ Set.range ι`, `y = ι t'` with `t' ∈ O`.
      -- Could `y = endLim e` lie in `V`? Only if `e` accumulates at `y ∈ V`!
      -- Pick `r > 0` with `ball (ι t) (2 * r) ⊆ V`, and pick `k` with `∀ U ∈ E.comp k, diam (ι '' U) < r`!
      -- Wait: if `endLim e ∈ ball (ι t) r`, then `ι '' e.1 k ⊆ ball (ι t) (2 * r) ⊆ V`,
      -- wait: could an end `e` have `endLim e ∈ ball (ι t) r`? NO! Because `endLim e ∉ ι '' E.trunc m`
      -- for EVERY `m`, and `ι t ∈ ι '' E.trunc m` — wait, `ι t` could be in the closure of `⋃ U ∈ E.comp m, ι '' U`
      -- UNLESS `t ∈ interior (E.trunc m)`!
      -- CHECK: `t ∈ O`, `O` open in `T`, `⋃ U ∈ E.comp k, U = (E.trunc k)ᶜ` is OPEN in `T`, so `E.trunc k` is CLOSED in `T`!
      -- Does `hdisj_trunc` guarantee `ι t ∉ closure (ι '' U)` for EVERY `U ∈ E.comp k` when `t ∈ E.trunc k`?!
      -- YES!! Look at `hdisj_trunc`: if `ι t ∈ closure (ι '' U)`, then `∃ t' ∈ U, ι t' = ι t`,
      -- so `t' = t ∈ U ⊆ (E.trunc k)ᶜ`, CONTRADICTING `t ∈ E.trunc k`!!
      -- THEREFORE `ι t ∉ ⋃ U ∈ E.comp k, closure (ι '' U)` (a FINITE union of CLOSED sets in `X`)!!
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨z, ⟨t, htO, rfl⟩, rfl⟩
      obtain ⟨V, hVopen, hVeq⟩ := hι.isInducing.isOpen_iff.mp hO
      obtain ⟨k, hk⟩ := mem_iUnion.mp (by rw [E.trunc_cover]; trivial : t ∈ ⋃ k, E.trunc k)
      let Bad : Set X := ⋃ U ∈ E.comp k, closure (ι '' U)
      have hBad_closed : IsClosed Bad :=
        (E.comp k).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
      have ht_not_Bad : ι t ∉ Bad := by
        intro hmem
        rcases mem_iUnion₂.mp hmem with ⟨U, hU, hclU⟩
        obtain ⟨t', ht'U, ht'eq⟩ := hdisj_trunc k U hU (ι t) hclU (mem_range_self t)
        have hteq : t' = t := hι.injective ht'eq
        subst hteq
        have hnot : t' ∉ E.trunc k := by
          have hmem' : t' ∈ ⋃ W ∈ E.comp k, W := mem_iUnion₂.mpr ⟨U, hU, ht'U⟩
          rwa [E.comp_union k] at hmem'
        exact hnot hk
      let G : Set (closure (Set.range ι) : Set X) := Subtype.val ⁻¹' (V ∩ Badᶜ)
      have hG_open : IsOpen G := (hVopen.inter hBad_closed.isOpen_compl).preimage continuous_subtype_val
      have ht_G : Φfun (Sum.inl t) ∈ G :=
        ⟨by change ι t ∈ V; rw [← Set.mem_preimage, hVeq]; exact htO, ht_not_Bad⟩
      refine Filter.mem_of_superset (hG_open.mem_nhds ht_G) ?_
      rintro ⟨y', hy'cl⟩ ⟨hy'V, hy'notBad⟩
      obtain ⟨z', hz'⟩ := hΦ_surj ⟨y', hy'cl⟩
      have hval' : (Φfun z').1 = y' := congrArg Subtype.val hz'
      cases z' with
      | inl t' =>
        change ι t' = y' at hval'
        have ht'O : t' ∈ O := by
          rw [← hVeq]; change ι t' ∈ V; rwa [hval']
        exact ⟨Sum.inl t', ⟨t', ht'O, rfl⟩, hz'⟩
      | inr e' =>
        change endLim e' = y' at hval'
        exact False.elim (hy'notBad (mem_iUnion₂.mpr
          ⟨e'.1 k, e'.mem_comp k, hval' ▸ hendLim_mem e' k⟩))
    · rw [hΦ_endNhd_eq k U hU]
      have hcl : IsClosed ((ι '' E.trunc k) ∪ ⋃ V ∈ (E.comp k).erase U, closure (ι '' V)) :=
        (htrunc_closed k).union
          (((E.comp k).erase U).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure)
      exact hcl.isOpen_compl.preimage continuous_subtype_val
  -- Step 4: Continuity of `Φfun`!
  have hΦ_cont : Continuous Φfun := by
    rw [continuous_iff_continuousAt]
    intro z
    rw [Metric.continuousAt_iff']
    intro ε hε
    cases z with
    | inl t =>
      have hO_open : IsOpen {t' : T | dist (ι t') (ι t) < ε} :=
        (isOpen_lt (hι.continuous.dist continuous_const) continuous_const)
      have hW_open : IsOpen (Sum.inl '' {t' : T | dist (ι t') (ι t) < ε} : Set E.EndCompact) :=
        TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨_, hO_open, rfl⟩)
      have hz_mem : Sum.inl t ∈ (Sum.inl '' {t' : T | dist (ι t') (ι t) < ε} : Set E.EndCompact) :=
        ⟨t, by simp [hε], rfl⟩
      refine Filter.mem_of_superset (hW_open.mem_nhds hz_mem) ?_
      rintro _ ⟨t', ht', rfl⟩
      exact ht'
    | inr e =>
      obtain ⟨k, hk⟩ := hsqueeze (ε / 2) (half_pos hε)
      have hW_open : IsOpen (E.endNhd k (e.1 k)) :=
        TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨k, e.1 k, e.mem_comp k, rfl⟩)
      have hz_mem : Sum.inr e ∈ E.endNhd k (e.1 k) := Or.inr ⟨e, rfl, rfl⟩
      refine Filter.mem_of_superset (hW_open.mem_nhds hz_mem) ?_
      rintro z' (⟨t', ht', rfl⟩ | ⟨e', he', rfl⟩)
      · change dist (ι t') (endLim e) < ε
        exact hdist_cl_lt (ι '' e.1 k) ε hε (hk (e.1 k) (e.mem_comp k))
          (ι t') (subset_closure ⟨t', ht', rfl⟩) (endLim e) (hendLim_mem e k)
      · change dist (endLim e') (endLim e) < ε
        have he'eq : e'.1 k = e.1 k := he'
        exact hdist_cl_lt (ι '' e.1 k) ε hε (hk (e.1 k) (e.mem_comp k))
          (endLim e') (he'eq ▸ hendLim_mem e' k) (endLim e) (hendLim_mem e k)
  -- Step 5: `Φfun` is a continuous open bijection ⇒ `Homeomorph`!
  have hΦ_open : IsOpenMap Φfun := by
    intro W hW
    induction hW with
    | basic S hS => exact hΦ_open_basis S hS
    | univ => rw [Set.image_univ, hΦ_surj.range_eq]; exact isOpen_univ
    | inter S₁ S₂ _ _ ih₁ ih₂ =>
      rw [Set.image_inter hΦ_inj]
      exact ih₁.inter ih₂
    | sUnion 𝒮 _ ih =>
      rw [Set.image_sUnion]
      exact isOpen_sUnion (by rintro _ ⟨S, hS, rfl⟩; exact ih S hS)
  let eBij : E.EndCompact ≃ (closure (Set.range ι) : Set X) :=
    Equiv.ofBijective Φfun ⟨hΦ_inj, hΦ_surj⟩
  let Φ : E.EndCompact ≃ₜ (closure (Set.range ι) : Set X) :=
    { toEquiv := eBij
      continuous_toFun := hΦ_cont
      continuous_invFun := by
        rw [continuous_def]
        intro W hW
        change IsOpen (eBij.symm ⁻¹' W)
        have hpre : eBij.symm ⁻¹' W = Φfun '' W := by
          ext y; constructor
          · intro hy; exact ⟨eBij.symm y, hy, eBij.apply_symm_apply y⟩
          · rintro ⟨x, hx, rfl⟩
            change eBij.symm (eBij x) ∈ W
            rwa [eBij.symm_apply_apply]
        rw [hpre]
        exact hΦ_open W hW }
  exact ⟨Φ, fun _ => rfl, hendLim_mem⟩

end TowerExhaustion

end Poincare4DModern.Core
