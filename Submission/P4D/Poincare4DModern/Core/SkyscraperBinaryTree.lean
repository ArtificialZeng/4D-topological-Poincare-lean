import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.CantorDesignCombinatorics
import Submission.P4D.Poincare4DModern.Core.EndpointCompactification
import Submission.P4D.Poincare4DModern.Core.SmoothGropeTower4D
import Submission.P4D.Poincare4DModern.Core.SkyscraperDesignGeometry
import Submission.P4D.Poincare4DModern.Decomposition.USC
import Mathlib.Topology.UnitInterval

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Binary Tree of Nested Collared Skyscrapers, Scholium 28.5, Lemma 28.6, and Gap⁺ Nullity
(BKKPR 2021 Chapter 28, §§28.3.1–28.3.3 & §28.6.3)

This module formalizes BKKPR Section 28.3 and its nullity consequences for gaps⁺:

1. **Part 1 — Collared Skyscrapers & Single Binary Branching Step (BKKPR §§28.3.1–28.3.2)**:
   - `CollaredSkyscraperData S`: open sub-skyscraper `openSky ⊆ S`, 1-based level filtration
     `level : ℕ → Set S` (`trunc k := ⋃ j ≤ k, level j`, `level 0 = ∅`), vertical boundary
     `vertBdry ⊆ openSky`, and level-preserving collar `collar : vertBdry → unitInterval → S`.
   - Constructive Branch `0` (`CollaredSkyscraperData.branchZero`): preserves `openSky` and `level`
     and rescales the collar to `[0, 1/3]` (`c_{I·0}(x, t) = c_I(x, t / 3)`).
   - `BranchOneOutput` and `BinaryBranchStep` (`BinarySkyscraperStep`): Branch `1` (`I · 1`)
     discards levels above `|I| + 2`, scrapes off `c_I(∂₊ S_I × [0, 2/3))`, embeds new squeezed
     skyscrapers inside level `|I| + 2` whose higher levels lie in mutually disjoint closed
     connected metric balls of diameter `< 1 / (|I| + 1)` with positive pairwise distances, and
     equips `S_{I·1}` with a level-preserving collar extending `c_I|_{[2/3, 1]}` on levels
     `≤ |I| + 1`.
   - `branchOne_skyscrapers_from_theorem18_10`: direct Theorem 18.10 bridge invoking
     `SmoothGropeTower4D.theorem18_10_skyscraper_in_two_storeys` and
     `SmoothGropeTower4D.theorem18_10_disjoint_nested_pair` inside mutually disjoint balls.

2. **Part 2 — Recursive Binary Tree & BKKPR Scholium 28.5**:
   - `BinarySkyscraperTree S`: recursively defines `treeData I`, `treeSky I`, `treeCollar I`, and
     `designPiece I := c_I '' (∂₊ S_I^{|I|+1} × [0, 1])` for every `I : FinWord`.
   - Proves prefix monotonicity (`treeSky_subset_of_prefix`), collar disjointness
     (`collar_zero_disjoint_one`), and **BKKPR Scholium 28.5** (`scholium_28_5_diam_bound`):
     whenever the `k`-th digit (`1 ≤ k ≤ |I|`) of `I` is `true`, every connected component of
     `closure (treeSky I \ treeTrunc I (k + 1))` lies inside one of the mutually disjoint closed
     balls of diameter `< 1 / k` with positive pairwise distances.

3. **Part 3 — Infinite Binary Words & BKKPR Lemma 28.6**:
   - Defines `infOpenSky I := ⋂ k, treeSky (infPrefix I k)`, `infTrunc I j`, and the exhausted
     open tower `infOpenTower I := ⋃ j, infTrunc I j`.
   - **Case 1 (Essentially finite `I`)**: proves `infOpenSky I = treeSky (infPrefix I K)` and
     `closure (infOpenSky I) = closure (treeSky (infPrefix I K))`.
   - **Case 2 (Infinitely many `true` digits — BKKPR Lemma 28.6)**: proves tail diameter decay,
     `closure (infOpenTower I) = closure (infOpenSky I)`, constructs `TowerExhaustion`, and
     invokes `SmoothGropeTower4D.TowerExhaustion.squeezed_closure_homeomorph_endCompact_strict_in_metric`
     to prove `infWord_closure_homeo_endCompact` and `lemma_28_6_infWord_skyscraper_homeomorph`.

4. **Part 4 — Gap⁺ Nullity, Boundary Containment, and Packaging for `SkyscraperDesignPackage`**:
   - Proves `gapsPlus_isNullCollection_of_scholium_28_5` (via `isNullCollection_of_finWord_decay`),
     `gapsPlus_isNullCollection_of_branchBalls`, the full BKKPR Lemma 28.24 splitting
     `gapsPlus_isNullCollection_lemma_28_24`, `closure_designUnion_contains_boundary`, and
     `gapsPlus_decomposition_of_binaryTree`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Poincare4DModern.Decomposition

/-! ## Point-Set & Metric Utilities -/

section MetricHelpers

/-- Any connected subset of a finite union of pairwise disjoint closed sets is contained in one
of those closed sets. -/
lemma isConnected_subset_mem_of_subset_biUnion_closed
    {X : Type*} [TopologicalSpace X]
    {ℬ : Finset (Set X)} (hclosed : ∀ B ∈ ℬ, IsClosed B)
    (hdisj : (ℬ : Set (Set X)).PairwiseDisjoint id)
    {C : Set X} (hC : IsConnected C) (hsub : C ⊆ ⋃ B ∈ ℬ, B) :
    ∃ B ∈ ℬ, C ⊆ B := by
  classical
  obtain ⟨x, hxC⟩ := hC.nonempty
  obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp (hsub hxC)
  refine ⟨B, hB, ?_⟩
  let V : Set X := ⋃ B' ∈ ℬ.erase B, B'
  have hV_closed : IsClosed V :=
    (ℬ.erase B).finite_toSet.isClosed_biUnion fun B' hB' =>
      hclosed B' (Finset.mem_of_mem_erase hB')
  have hUV_cover : C ⊆ B ∪ V := by
    intro y hyC
    obtain ⟨B', hB', hyB'⟩ := mem_iUnion₂.mp (hsub hyC)
    by_cases hEq : B' = B
    · exact Or.inl (hEq ▸ hyB')
    · exact Or.inr (mem_iUnion₂.mpr ⟨B', Finset.mem_erase.mpr ⟨hEq, hB'⟩, hyB'⟩)
  have hBV_disj : Disjoint B V := by
    rw [Set.disjoint_left]
    intro y hyB hyV
    obtain ⟨B', hB', hyB'⟩ := mem_iUnion₂.mp hyV
    rcases Finset.mem_erase.mp hB' with ⟨hne, hB'mem⟩
    exact Set.disjoint_left.mp (hdisj hB hB'mem hne.symm) hyB hyB'
  intro y hyC
  by_contra hyNotB
  have hcov : C ⊆ Vᶜ ∪ Bᶜ := by
    intro z hzC
    rcases hUV_cover hzC with hzB | hzV
    · exact Or.inl fun hzV => Set.disjoint_left.mp hBV_disj hzB hzV
    · exact Or.inr fun hzB => Set.disjoint_left.mp hBV_disj hzB hzV
  have hx_in : (C ∩ Vᶜ).Nonempty :=
    ⟨x, hxC, fun hxV => Set.disjoint_left.mp hBV_disj hxB hxV⟩
  have hy_in : (C ∩ Bᶜ).Nonempty := ⟨y, hyC, hyNotB⟩
  obtain ⟨z, hzC, hzNotV, hzNotB⟩ :=
    hC.isPreconnected Vᶜ Bᶜ hV_closed.isOpen_compl (hclosed B hB).isOpen_compl hcov hx_in hy_in
  rcases hUV_cover hzC with hzB | hzV
  · exact hzNotB hzB
  · exact hzNotV hzV

/-- Disjoint compact subsets of a metric space are separated by a strictly positive distance. -/
lemma pos_dist_of_disjoint_isCompact {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) (hdisj : Disjoint A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ A, ∀ y ∈ B, δ ≤ dist x y := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    · have hAB_cpt : IsCompact (A ×ˢ B) := hA.prod hB
      have hAB_ne : (A ×ˢ B).Nonempty := hAne.prod hBne
      have hcont : ContinuousOn (fun p : X × X => dist p.1 p.2) (A ×ˢ B) :=
        (continuous_fst.dist continuous_snd).continuousOn
      obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hmin⟩ := hAB_cpt.exists_isMinOn hAB_ne hcont
      have hne : a ≠ b := hdisj.ne_of_mem ha hb
      exact ⟨dist a b, dist_pos.mpr hne, fun x hx y hy => hmin (show (x, y) ∈ A ×ˢ B from ⟨hx, hy⟩)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hBne
      exact ⟨1, zero_lt_one, fun _ _ y hy => False.elim (by rw [hBne] at hy; exact hy)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    exact ⟨1, zero_lt_one, fun x hx _ _ => False.elim (by rw [hAne] at hx; exact hx)⟩

/-- If two bounded sets intersect, the diameter of their union is at most the sum of their
diameters (used in BKKPR Proposition 28.21 and Lemma 28.24 for `gap ∪ spanningDisc`). -/
lemma diam_union_le_of_inter_nonempty {X : Type*} [PseudoMetricSpace X]
    {A B : Set X} (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hinter : (A ∩ B).Nonempty) :
    Metric.diam (A ∪ B) ≤ Metric.diam A + Metric.diam B := by
  rcases hinter with ⟨z, hzA, hzB⟩
  refine Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg Metric.diam_nonneg) ?_
  intro x hx y hy
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · exact le_trans (Metric.dist_le_diam_of_mem hA hxA hyA)
      (le_add_of_nonneg_right Metric.diam_nonneg)
  · calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ ≤ Metric.diam A + Metric.diam B :=
          add_le_add (Metric.dist_le_diam_of_mem hA hxA hzA)
            (Metric.dist_le_diam_of_mem hB hzB hyB)
  · calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
      _ ≤ Metric.diam B + Metric.diam A :=
          add_le_add (Metric.dist_le_diam_of_mem hB hxB hzB)
            (Metric.dist_le_diam_of_mem hA hzA hyA)
      _ = Metric.diam A + Metric.diam B := add_comm _ _
  · exact le_trans (Metric.dist_le_diam_of_mem hB hxB hyB)
      (le_add_of_nonneg_left Metric.diam_nonneg)

/-- Rescaling map `t ↦ t / 3` on the unit interval `[0, 1]` (BKKPR §28.3.2, Branch `0`). -/
def scaleThird : unitInterval → unitInterval :=
  fun t => ⟨(t : ℝ) / 3, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

lemma scaleThird_zero : scaleThird 0 = 0 := by
  apply Subtype.ext
  change ((0 : unitInterval) : ℝ) / 3 = 0
  norm_num

lemma scaleThird_isEmbedding : Topology.IsEmbedding scaleThird := by
  have hcont : Continuous scaleThird :=
    continuous_induced_rng.mpr (continuous_subtype_val.div_const 3)
  have hinj : Function.Injective scaleThird := by
    intro t₁ t₂ h
    have hval : (t₁ : ℝ) / 3 = (t₂ : ℝ) / 3 := congrArg Subtype.val h
    exact Subtype.ext (by linarith)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- The point `2/3 ∈ [0, 1]` where the scraped collar `[0, 2/3)` meets `[2/3, 1]`. -/
def twoThirdsUnit : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩

/-- Affine map `t ↦ 2/3 + t / 3` mapping `[0, 1]` onto `[2/3, 1]` (BKKPR §28.3.2, Branch `1`). -/
def shiftLastThird : unitInterval → unitInterval :=
  fun t => ⟨2 / 3 + (t : ℝ) / 3, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

lemma shiftLastThird_zero : shiftLastThird 0 = twoThirdsUnit := by
  apply Subtype.ext
  change (2 : ℝ) / 3 + ((0 : unitInterval) : ℝ) / 3 = 2 / 3
  norm_num

lemma shiftLastThird_mem_Icc (t : unitInterval) :
    (shiftLastThird t : ℝ) ∈ Set.Icc (2 / 3 : ℝ) 1 :=
  ⟨by change (2 : ℝ) / 3 ≤ 2 / 3 + (t : ℝ) / 3; linarith [t.2.1],
    by change (2 : ℝ) / 3 + (t : ℝ) / 3 ≤ 1; linarith [t.2.2]⟩

end MetricHelpers

/-! ## Part 1: Collared Skyscrapers and the Binary Branching Step (BKKPR §§28.3.1–28.3.2) -/

/-- An open sub-skyscraper `openSky ⊆ S` inside a metric skyscraper `(S, d)`, equipped with its
1-based level filtration `level : ℕ → Set S` (`level 0 = ∅`, `trunc k = ⋃ j ≤ k, level j`),
vertical boundary `vertBdry ⊆ openSky`, and level-preserving collar
`collar : vertBdry → unitInterval → S` (BKKPR §§28.3.1–28.3.2). -/
structure CollaredSkyscraperData (S : Type*) [MetricSpace S] where
  /-- The underlying open sub-skyscraper `S_I ⊆ Ŝ`. -/
  openSky : Set S
  /-- The `ℓ`-th level `S_I^ℓ` (1-based American numbering: ground floor is `level 1`). -/
  level : ℕ → Set S
  /-- Ground floor starts at level 1 (`level 0 = ∅`, BKKPR p. 417). -/
  level_zero : level 0 = ∅
  /-- Every level lies inside `openSky`. -/
  level_subset_openSky : ∀ ℓ, level ℓ ⊆ openSky
  /-- The levels exhaust `openSky`. -/
  iUnion_level_eq_openSky : (⋃ ℓ : ℕ, level ℓ) = openSky
  /-- Every finite truncation `⋃ j ≤ k, level j` is compact in `Ŝ` (BKKPR p. 418). -/
  isCompact_trunc : ∀ k : ℕ, IsCompact (⋃ j ≤ k, level j)
  /-- The vertical boundary `∂₊ S_I ⊆ S_I`. -/
  vertBdry : Set S
  /-- `∂₊ S_I ⊆ S_I`. -/
  vertBdry_subset : vertBdry ⊆ openSky
  /-- Level-preserving collar `c_I : ∂₊ S_I × [0, 1] → S_I`. -/
  collar : vertBdry → unitInterval → S
  /-- `c_I` is a topological embedding on `∂₊ S_I × [0, 1]`. -/
  collar_isEmbedding : Topology.IsEmbedding (Function.uncurry collar)
  /-- `c_I(x, 0) = x`. -/
  collar_zero : ∀ x : vertBdry, collar x 0 = x.1
  /-- `c_I` maps into `openSky`. -/
  collar_mem_openSky : ∀ (x : vertBdry) (t : unitInterval), collar x t ∈ openSky
  /-- Level preservation (BKKPR §28.3.1): `c_I((∂₊ S_I ∩ S_I^ℓ) × [0, 1]) ⊆ S_I^ℓ`. -/
  collar_level_preserving : ∀ (ℓ : ℕ) (x : vertBdry) (t : unitInterval),
    x.1 ∈ level ℓ → collar x t ∈ level ℓ

namespace CollaredSkyscraperData

variable {S : Type*} [MetricSpace S]

/-- The `k`-th finite truncation `S_I^{≤ k} = ⋃ j ≤ k, S_I^j`. -/
def trunc (D : CollaredSkyscraperData S) (k : ℕ) : Set S :=
  ⋃ j ≤ k, D.level j

/-- The `ℓ`-th level slice `∂₊ S_I^ℓ := ∂₊ S_I ∩ S_I^ℓ` of the vertical boundary. -/
def vertBdryLevel (D : CollaredSkyscraperData S) (ℓ : ℕ) : Set S :=
  D.vertBdry ∩ D.level ℓ

/-- Full collar image `c_I(∂₊ S_I × [0, 1])`. -/
def collarImg (D : CollaredSkyscraperData S) : Set S :=
  Set.range (Function.uncurry D.collar)

/-- Subset `c_I(∂₊ S_I × (I ∩ [0, 1]))` of the collar for a parameter interval `I ⊆ ℝ`. -/
def collarSlice (D : CollaredSkyscraperData S) (I : Set ℝ) : Set S :=
  {y | ∃ (x : D.vertBdry) (t : unitInterval), (t : ℝ) ∈ I ∧ D.collar x t = y}

/-- First-third collar `c_I(∂₊ S_I × [0, 1/3])` kept by Branch `0` (`I · 0`). -/
def collarFirstThird (D : CollaredSkyscraperData S) : Set S :=
  D.collarSlice (Set.Icc 0 (1 / 3))

/-- Scraped-off collar `c_I(∂₊ S_I × [0, 2/3))` removed in Branch `1` (`I · 1`). -/
def collarScraped (D : CollaredSkyscraperData S) : Set S :=
  D.collarSlice (Set.Ico 0 (2 / 3))

/-- Final-third collar `c_I(∂₊ S_I × [2/3, 1])` extended by `c_{I·1}` on lower levels. -/
def collarLastThird (D : CollaredSkyscraperData S) : Set S :=
  D.collarSlice (Set.Icc (2 / 3) 1)

/-- Level-restricted collar image `c_I(∂₊ S_I^ℓ × [0, 1])`. -/
def collarLevelImg (D : CollaredSkyscraperData S) (ℓ : ℕ) : Set S :=
  Function.uncurry D.collar '' {p : D.vertBdry × unitInterval | p.1.1 ∈ D.level ℓ}

lemma trunc_mono (D : CollaredSkyscraperData S) : Monotone D.trunc := by
  intro j k hjk x hx
  rcases mem_iUnion₂.mp hx with ⟨ℓ, hℓj, hxℓ⟩
  exact mem_iUnion₂.mpr ⟨ℓ, le_trans hℓj hjk, hxℓ⟩

lemma level_subset_trunc (D : CollaredSkyscraperData S) {ℓ k : ℕ} (h : ℓ ≤ k) :
    D.level ℓ ⊆ D.trunc k :=
  fun _ hx => mem_iUnion₂.mpr ⟨ℓ, h, hx⟩

lemma trunc_subset_openSky (D : CollaredSkyscraperData S) (k : ℕ) :
    D.trunc k ⊆ D.openSky :=
  iUnion₂_subset fun ℓ _ => D.level_subset_openSky ℓ

lemma iUnion_trunc_eq_openSky (D : CollaredSkyscraperData S) :
    (⋃ k : ℕ, D.trunc k) = D.openSky := by
  apply Subset.antisymm
  · exact iUnion_subset fun k => D.trunc_subset_openSky k
  · intro x hx
    rw [← D.iUnion_level_eq_openSky] at hx
    rcases mem_iUnion.mp hx with ⟨ℓ, hxℓ⟩
    exact mem_iUnion.mpr ⟨ℓ, D.level_subset_trunc le_rfl hxℓ⟩

lemma isClosed_trunc (D : CollaredSkyscraperData S) (k : ℕ) : IsClosed (D.trunc k) :=
  (D.isCompact_trunc k).isClosed

lemma collarSlice_subset_collarImg (D : CollaredSkyscraperData S) (I : Set ℝ) :
    D.collarSlice I ⊆ D.collarImg := by
  rintro y ⟨x, t, _, rfl⟩
  exact ⟨(x, t), rfl⟩

lemma collarFirstThird_subset_collarScraped (D : CollaredSkyscraperData S) :
    D.collarFirstThird ⊆ D.collarScraped := by
  rintro y ⟨x, t, ⟨ht0, ht1⟩, rfl⟩
  exact ⟨x, t, ⟨ht0, by linarith⟩, rfl⟩

lemma collarScraped_subset_collarImg (D : CollaredSkyscraperData S) :
    D.collarScraped ⊆ D.collarImg :=
  D.collarSlice_subset_collarImg _

lemma collarLastThird_subset_collarImg (D : CollaredSkyscraperData S) :
    D.collarLastThird ⊆ D.collarImg :=
  D.collarSlice_subset_collarImg _

lemma collarImg_subset_openSky (D : CollaredSkyscraperData S) :
    D.collarImg ⊆ D.openSky := by
  rintro _ ⟨⟨x, t⟩, rfl⟩
  exact D.collar_mem_openSky x t

lemma collarLevelImg_subset_level (D : CollaredSkyscraperData S) (ℓ : ℕ) :
    D.collarLevelImg ℓ ⊆ D.level ℓ := by
  rintro _ ⟨⟨x, t⟩, hxℓ, rfl⟩
  exact D.collar_level_preserving ℓ x t hxℓ

lemma collarLevelImg_subset_openSky (D : CollaredSkyscraperData S) (ℓ : ℕ) :
    D.collarLevelImg ℓ ⊆ D.openSky :=
  (D.collarLevelImg_subset_level ℓ).trans (D.level_subset_openSky ℓ)

lemma vertBdryLevel_subset_collarLevelImg (D : CollaredSkyscraperData S) (ℓ : ℕ) :
    D.vertBdryLevel ℓ ⊆ D.collarLevelImg ℓ := by
  rintro x ⟨hxB, hxℓ⟩
  exact ⟨(⟨x, hxB⟩, 0), hxℓ, D.collar_zero ⟨x, hxB⟩⟩

/-- **Branch `0` (`I · 0`, BKKPR §28.3.2)**: keeps the exact same skyscraper `S_{I·0} = S_I` and
level filtration, and rescales the collar to `[0, 1/3]` via `c_{I·0}(x, t) := c_I(x, t / 3)`. -/
def branchZero (D : CollaredSkyscraperData S) : CollaredSkyscraperData S where
  openSky := D.openSky
  level := D.level
  level_zero := D.level_zero
  level_subset_openSky := D.level_subset_openSky
  iUnion_level_eq_openSky := D.iUnion_level_eq_openSky
  isCompact_trunc := D.isCompact_trunc
  vertBdry := D.vertBdry
  vertBdry_subset := D.vertBdry_subset
  collar := fun x t => D.collar x (scaleThird t)
  collar_isEmbedding := by
    have hcomp :
        Function.uncurry (fun x t => D.collar x (scaleThird t)) =
          Function.uncurry D.collar ∘ Prod.map id scaleThird := rfl
    rw [hcomp]
    exact D.collar_isEmbedding.comp (Topology.IsEmbedding.id.prodMap scaleThird_isEmbedding)
  collar_zero := fun x => by
    rw [scaleThird_zero, D.collar_zero]
  collar_mem_openSky := fun x t => D.collar_mem_openSky x (scaleThird t)
  collar_level_preserving := fun ℓ x t hxℓ => D.collar_level_preserving ℓ x (scaleThird t) hxℓ

@[simp] lemma branchZero_openSky (D : CollaredSkyscraperData S) :
    D.branchZero.openSky = D.openSky := rfl

@[simp] lemma branchZero_level (D : CollaredSkyscraperData S) (ℓ : ℕ) :
    D.branchZero.level ℓ = D.level ℓ := rfl

@[simp] lemma branchZero_trunc (D : CollaredSkyscraperData S) (k : ℕ) :
    D.branchZero.trunc k = D.trunc k := rfl

@[simp] lemma branchZero_vertBdry (D : CollaredSkyscraperData S) :
    D.branchZero.vertBdry = D.vertBdry := rfl

lemma branchZero_collarImg_eq (D : CollaredSkyscraperData S) :
    D.branchZero.collarImg = D.collarFirstThird := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, rfl⟩
    refine ⟨x, scaleThird t, ⟨?_, ?_⟩, rfl⟩
    · change (0 : ℝ) ≤ (t : ℝ) / 3
      linarith [t.2.1]
    · change (t : ℝ) / 3 ≤ 1 / 3
      linarith [t.2.2]
  · rintro ⟨x, s, ⟨hs0, hs1⟩, rfl⟩
    let t : unitInterval := ⟨3 * (s : ℝ), ⟨by linarith, by linarith⟩⟩
    refine ⟨(x, t), ?_⟩
    change D.collar x (scaleThird t) = D.collar x s
    congr 1
    apply Subtype.ext
    change (3 * (s : ℝ)) / 3 = (s : ℝ)
    ring

lemma branchZero_collarImg_subset_scraped (D : CollaredSkyscraperData S) :
    D.branchZero.collarImg ⊆ D.collarScraped := by
  rw [D.branchZero_collarImg_eq]
  exact D.collarFirstThird_subset_collarScraped

lemma branchZero_collarImg_subset (D : CollaredSkyscraperData S) :
    D.branchZero.collarImg ⊆ D.collarImg :=
  D.branchZero_collarImg_subset_scraped.trans D.collarScraped_subset_collarImg

end CollaredSkyscraperData

/-- Output of the **Branch `1` (`I · 1`)** step at word length `m = |I|` (BKKPR §28.3.2, p. 414):
discards everything above level `m + 2`, scrapes off `c_I(∂₊ S_I × [0, 2/3))`, embeds new squeezed
skyscrapers inside level `m + 2` whose higher levels (`> m + 2`) lie in mutually disjoint closed
connected balls of diameter `< 1 / (m + 1)`, and equips `S_{I·1}` with a level-preserving collar
extending `c_I|_{[2/3, 1]}` on lower levels. -/
structure BranchOneOutput (S : Type*) [MetricSpace S]
    (D : CollaredSkyscraperData S) (m : ℕ) where
  /-- The newly embedded collared skyscraper `S_{I·1}`. -/
  next : CollaredSkyscraperData S
  /-- The mutually disjoint closed metric balls `B_{I, j}` of diameter `< 1 / (|I| + 1)` inside
  level `|I| + 2` of `S_I`. -/
  balls : Finset (Set S)
  /-- Each ball `B ∈ balls` is closed (hence compact in compact `S`). -/
  balls_closed : ∀ B ∈ balls, IsClosed B
  /-- Each ball `B ∈ balls` is connected. -/
  balls_connected : ∀ B ∈ balls, IsConnected B
  /-- Each ball `B ∈ balls` has diameter strictly less than `1 / (|I| + 1)`. -/
  balls_diam : ∀ B ∈ balls, Metric.diam B < 1 / ((m : ℝ) + 1)
  /-- Distinct balls in `balls` are pairwise disjoint. -/
  balls_disjoint : (balls : Set (Set S)).PairwiseDisjoint id
  /-- Each ball sits inside level `|I| + 2` of `S_I`. -/
  balls_subset_level : ∀ B ∈ balls, B ⊆ D.level (m + 2)
  /-- Each ball is disjoint from `S_I^{≤ |I| + 1}` (positive distance from attaching region). -/
  balls_disjoint_trunc : ∀ B ∈ balls, Disjoint B (D.trunc (m + 1))
  /-- Each ball is disjoint from the collar image `Im(c_I)` (BKKPR p. 414). -/
  balls_disjoint_collar : ∀ B ∈ balls, Disjoint B D.collarImg
  /-- Inside each ball `B`, the first level of the newly embedded skyscraper (`next.trunc (m + 2)`)
  contains a point outside `Im(c_{I·1})`, ensuring limit points in `B` lie in the closure of the
  exhausted tower. -/
  balls_meet_next_core : ∀ B ∈ balls, ((B ∩ next.trunc (m + 2)) \ next.collarImg).Nonempty
  /-- `S_{I·1} ⊆ S_I^{≤ |I| + 2} \ c_I(∂₊ S_I × [0, 2/3))`. -/
  next_openSky_subset : next.openSky ⊆ D.trunc (m + 2) \ D.collarScraped
  /-- Levels `≤ |I| + 1` of `S_{I·1}` are obtained by scraping off `c_I(∂₊ S_I × [0, 2/3))`. -/
  next_level_le : ∀ ℓ ≤ m + 1, next.level ℓ = D.level ℓ \ D.collarScraped
  /-- Everything in `S_{I·1}` above level `|I| + 2` lies inside `⋃ B ∈ balls, B`. -/
  next_tail_subset_balls : next.openSky \ next.trunc (m + 2) ⊆ ⋃ B ∈ balls, B
  /-- On levels `≤ |I| + 1`, the collar `c_{I·1}` agrees with the restriction `c_I|_{[2/3, 1]}`. -/
  next_collar_extends_map : ∀ (x : D.vertBdry), x.1 ∈ D.trunc (m + 1) →
    ∃ x' : next.vertBdry, x'.1 = D.collar x twoThirdsUnit ∧
      ∀ t : unitInterval, next.collar x' t = D.collar x (shiftLastThird t)
  /-- On levels `≤ |I| + 1`, the image of `c_{I·1}` stays inside `c_I(∂₊ S_I × [2/3, 1])`. -/
  next_collar_le_subset : ∀ ℓ ≤ m + 1, next.collarImg ∩ next.level ℓ ⊆ D.collarLastThird

namespace BranchOneOutput

variable {S : Type*} [MetricSpace S] {D : CollaredSkyscraperData S} {m : ℕ}

lemma next_openSky_subset_openSky (B1 : BranchOneOutput S D m) :
    B1.next.openSky ⊆ D.openSky :=
  B1.next_openSky_subset.trans (Set.sdiff_subset.trans (D.trunc_subset_openSky (m + 2)))

lemma next_openSky_disjoint_scraped (B1 : BranchOneOutput S D m) :
    Disjoint B1.next.openSky D.collarScraped := by
  rw [Set.disjoint_left]
  intro x hx
  exact (B1.next_openSky_subset hx).2

lemma next_trunc_eq_of_le (B1 : BranchOneOutput S D m) {j : ℕ} (hj : j ≤ m + 1) :
    B1.next.trunc j = D.trunc j \ D.collarScraped := by
  ext x
  simp only [CollaredSkyscraperData.trunc, mem_iUnion, mem_sdiff]
  constructor
  · rintro ⟨ℓ, hℓj, hxℓ⟩
    rw [B1.next_level_le ℓ (le_trans hℓj hj)] at hxℓ
    exact ⟨⟨ℓ, hℓj, hxℓ.1⟩, hxℓ.2⟩
  · rintro ⟨⟨ℓ, hℓj, hxℓ⟩, hxnot⟩
    refine ⟨ℓ, hℓj, ?_⟩
    rw [B1.next_level_le ℓ (le_trans hℓj hj)]
    exact ⟨hxℓ, hxnot⟩

lemma next_trunc_subset (B1 : BranchOneOutput S D m) (j : ℕ) :
    B1.next.trunc j ⊆ D.trunc j := by
  by_cases hj : j ≤ m + 1
  · rw [B1.next_trunc_eq_of_le hj]
    exact Set.sdiff_subset
  · have hge : m + 2 ≤ j := by omega
    exact (B1.next.trunc_subset_openSky j).trans
      (B1.next_openSky_subset.trans (Set.sdiff_subset.trans (D.trunc_mono hge)))

lemma next_sdiff_trunc_subset (B1 : BranchOneOutput S D m) {j : ℕ} (hj : j ≤ m + 1) :
    B1.next.openSky \ B1.next.trunc j ⊆ D.openSky \ D.trunc j := by
  rintro x ⟨hxOpen, hxNotTr⟩
  refine ⟨B1.next_openSky_subset_openSky hxOpen, fun hxDtr => hxNotTr ?_⟩
  rw [B1.next_trunc_eq_of_le hj]
  exact ⟨hxDtr, (B1.next_openSky_subset hxOpen).2⟩

lemma balls_pos_dist [CompactSpace S] (B1 : BranchOneOutput S D m)
    {B₁ B₂ : Set S} (hB₁ : B₁ ∈ B1.balls) (hB₂ : B₂ ∈ B1.balls) (hne : B₁ ≠ B₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B₁, ∀ y ∈ B₂, δ ≤ dist x y :=
  pos_dist_of_disjoint_isCompact (B1.balls_closed B₁ hB₁).isCompact
    (B1.balls_closed B₂ hB₂).isCompact (B1.balls_disjoint hB₁ hB₂ hne)

end BranchOneOutput

/-- Single binary branching step oracle (BKKPR §28.3.2): Branch `0` is constructed canonically via
`CollaredSkyscraperData.branchZero`, while Branch `1` produces a `BranchOneOutput` at each finite
binary word `w : FinWord`. -/
structure BinaryBranchStep (S : Type*) [MetricSpace S] where
  /-- Branch `1` (`w · 1`) construction from the skyscraper at finite word `w`. -/
  branchOne : ∀ (w : FinWord) (D : CollaredSkyscraperData S), BranchOneOutput S D w.length

/-- Alias matching the BKKPR §28.3.2 binary skyscraper step terminology. -/
abbrev BinarySkyscraperStep := BinaryBranchStep

/-- **Theorem 18.10 Bridge for Branch `1` (BKKPR §28.3.2 & Theorem 18.10)**:
Given an ambient squeezed skyscraper `S` built from `permit : TowerBuildingPermit T₀` and finitely
many mutually disjoint closed balls `B : Fin r → Set M` inside two consecutive storeys
`(squeezedTowerSeq permit (j + 1)).openInt` of diameter `< 1 / (m + 1)` hosting 1-storey capped
towers `T_sub i` with `TowerBuildingPermit`, invoking
`SmoothGropeTower4D.theorem18_10_skyscraper_in_two_storeys` and
`SmoothGropeTower4D.theorem18_10_disjoint_nested_pair` produces `r` mutually disjoint squeezed
embedded skyscrapers whose ranges lie inside the mutually disjoint balls `B i` of diameter
`< 1 / (m + 1)` with positive pairwise distances! -/
theorem branchOne_skyscrapers_from_theorem18_10
    {M : Type} [MetricSpace M] {K : Set M}
    {b : FramedDiskBoundary M K} {h : ℕ}
    {T₀ : OneStoreyCappedTower M (Set.range b.map) h}
    (permit : TowerBuildingPermit T₀)
    (S : EmbeddedSkyscraper b)
    (hS_range : Set.range S.embed =
      closure (Set.range (Subtype.val : squeezedTowerSpace permit → M)))
    (hS_int : S.embed '' S.interiorSet = ⋃ k, (squeezedTowerSeq permit k).openInt)
    (hS_disjK : Disjoint (Set.range S.embed) K)
    (j m r : ℕ)
    (b' : Fin r → FramedDiskBoundary M K)
    (h' : Fin r → ℕ)
    (B : Fin r → Set M)
    (hB_cpt : ∀ i, IsCompact (B i))
    (hB_diam : ∀ i, Metric.diam (B i) < 1 / ((m : ℝ) + 1))
    (hB_disj : Pairwise fun i₁ i₂ => Disjoint (B i₁) (B i₂))
    (T_sub : ∀ i, OneStoreyCappedTower M (Set.range (b' i).map) (h' i))
    (hT_sub_B : ∀ i, (T_sub i).carrier ⊆ B i)
    (hT_sub_storeys : ∀ i, (T_sub i).carrier ⊆ (squeezedTowerSeq permit (j + 1)).openInt)
    (permit' : ∀ i, TowerBuildingPermit (T_sub i)) :
    ∃ S' : ∀ i, EmbeddedSkyscraper (b' i),
      (∀ i, Set.range (S' i).embed ⊆ B i) ∧
      (∀ i, Metric.diam (Set.range (S' i).embed) < 1 / ((m : ℝ) + 1)) ∧
      (∀ i, Set.range (S' i).embed ⊆ S.embed '' S.interiorSet) ∧
      (∀ i, IsSqueezedSkyscraper (S' i)) ∧
      (Pairwise fun i₁ i₂ => Disjoint (Set.range (S' i₁).embed) (Set.range (S' i₂).embed)) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.range (S' i₁).embed, ∀ y ∈ Set.range (S' i₂).embed,
          δ ≤ dist x y) := by
  have hsingle : ∀ i : Fin r,
      ∃ Si : EmbeddedSkyscraper (b' i),
        Set.range Si.embed ⊆ B i ∧
        Set.range Si.embed ⊆ S.embed '' S.interiorSet ∧
        IsSqueezedSkyscraper Si := by
    intro i
    obtain ⟨Si, hSi_T, _, hSi_int, _, _, hSi_sq, _, _⟩ :=
      theorem18_10_skyscraper_in_two_storeys permit S hS_range hS_int hS_disjK j
        (T_sub i) (hT_sub_storeys i) (permit' i)
    exact ⟨Si, hSi_T.trans (hT_sub_B i), hSi_int, hSi_sq⟩
  choose S' hS'_B hS'_int hS'_sq using hsingle
  have hdisj : Pairwise fun i₁ i₂ =>
      Disjoint (Set.range (S' i₁).embed) (Set.range (S' i₂).embed) := by
    intro i₁ i₂ hne
    exact (hB_disj hne).mono (hS'_B i₁) (hS'_B i₂)
  refine ⟨S', hS'_B, ?_, hS'_int, hS'_sq, hdisj, ?_⟩
  · intro i
    exact lt_of_le_of_lt (Metric.diam_mono (hS'_B i) (hB_cpt i).isBounded) (hB_diam i)
  · intro i₁ i₂ hne
    obtain ⟨δ, hδ, hdist⟩ := pos_dist_of_disjoint_isCompact (hB_cpt i₁) (hB_cpt i₂) (hB_disj hne)
    exact ⟨δ, hδ, fun x hx y hy => hdist x (hS'_B i₁ hx) y (hS'_B i₂ hy)⟩

/-- Pairwise branching specialization directly invoking
`SmoothGropeTower4D.theorem18_10_disjoint_nested_pair` inside two disjoint closed balls of
diameter `< 1 / (m + 1)`. -/
theorem branchOne_disjoint_pair_from_theorem18_10
    {M : Type} [MetricSpace M] {K : Set M}
    {b b₁ b₂ : FramedDiskBoundary M K} {h h₁ h₂ : ℕ}
    {T₀ : OneStoreyCappedTower M (Set.range b.map) h}
    (permit : TowerBuildingPermit T₀)
    (S : EmbeddedSkyscraper b)
    (hS_range : Set.range S.embed =
      closure (Set.range (Subtype.val : squeezedTowerSpace permit → M)))
    (hS_int : S.embed '' S.interiorSet = ⋃ k, (squeezedTowerSeq permit k).openInt)
    (hS_disjK : Disjoint (Set.range S.embed) K)
    (j m : ℕ)
    (B₁ B₂ : Set M)
    (hB₁_cpt : IsCompact B₁) (hB₂_cpt : IsCompact B₂)
    (hB₁_diam : Metric.diam B₁ < 1 / ((m : ℝ) + 1))
    (hB₂_diam : Metric.diam B₂ < 1 / ((m : ℝ) + 1))
    (hB_disj : Disjoint B₁ B₂)
    (T₁ : OneStoreyCappedTower M (Set.range b₁.map) h₁)
    (T₂ : OneStoreyCappedTower M (Set.range b₂.map) h₂)
    (hT₁_B : T₁.carrier ⊆ B₁) (hT₂_B : T₂.carrier ⊆ B₂)
    (hT₁_in : T₁.carrier ⊆ (squeezedTowerSeq permit (j + 1)).openInt)
    (hT₂_in : T₂.carrier ⊆ (squeezedTowerSeq permit (j + 1)).openInt)
    (permit₁ : TowerBuildingPermit T₁) (permit₂ : TowerBuildingPermit T₂) :
    ∃ (S₁ : EmbeddedSkyscraper b₁) (S₂ : EmbeddedSkyscraper b₂),
      Disjoint (Set.range S₁.embed) (Set.range S₂.embed) ∧
      Set.range S₁.embed ⊆ S.embed '' S.interiorSet ∧
      Set.range S₂.embed ⊆ S.embed '' S.interiorSet ∧
      IsSqueezedSkyscraper S₁ ∧ IsSqueezedSkyscraper S₂ ∧
      Metric.diam B₁ < 1 / ((m : ℝ) + 1) ∧ Metric.diam B₂ < 1 / ((m : ℝ) + 1) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B₁, ∀ y ∈ B₂, δ ≤ dist x y := by
  obtain ⟨S₁, S₂, hdisj, h1int, h2int, h1sq, h2sq⟩ :=
    theorem18_10_disjoint_nested_pair permit S hS_range hS_int hS_disjK j
      T₁ T₂ hT₁_in hT₂_in (hB_disj.mono hT₁_B hT₂_B) permit₁ permit₂
  exact ⟨S₁, S₂, hdisj, h1int, h2int, h1sq, h2sq, hB₁_diam, hB₂_diam,
    pos_dist_of_disjoint_isCompact hB₁_cpt hB₂_cpt hB_disj⟩

/-! ## Part 2: Recursive Binary Tree of Nested Collared Skyscrapers & BKKPR Scholium 28.5 -/

/-- The complete binary tree of nested collared skyscrapers `S_I`, level-preserving collars `c_I`,
and design pieces `D_I` indexed by all finite binary words `I : FinWord` (BKKPR §28.3.2). -/
structure BinarySkyscraperTree (S : Type*) [MetricSpace S] where
  /-- Root collared skyscraper `S_∅` (empty binary word, BKKPR §28.3.1). -/
  root : CollaredSkyscraperData S
  /-- Binary branching step producing Branch `0` (`branchZero`) and Branch `1` (`branchOne`). -/
  step : BinaryBranchStep S

namespace BinarySkyscraperTree

variable {S : Type*} [MetricSpace S]

/-- Auxiliary right-to-left recursion on reversed binary words so that `treeData (w ++ [b])`
computes directly by a single step from `treeData w`. -/
def treeDataRev (T : BinarySkyscraperTree S) : List Bool → CollaredSkyscraperData S
  | [] => T.root
  | false :: r => (T.treeDataRev r).branchZero
  | true :: r => (T.step.branchOne r.reverse (T.treeDataRev r)).next

/-- The collared skyscraper `S_I` at finite binary word `I : FinWord`. -/
def treeData (T : BinarySkyscraperTree S) (I : FinWord) : CollaredSkyscraperData S :=
  T.treeDataRev I.reverse

/-- The open sub-skyscraper `S_I ⊆ Ŝ` at finite binary word `I : FinWord`. -/
def treeSky (T : BinarySkyscraperTree S) (I : FinWord) : Set S :=
  (T.treeData I).openSky

/-- The `ℓ`-th level `S_I^ℓ` of `S_I`. -/
def treeLevel (T : BinarySkyscraperTree S) (I : FinWord) (ℓ : ℕ) : Set S :=
  (T.treeData I).level ℓ

/-- The `k`-th finite truncation `S_I^{≤ k}` of `S_I`. -/
def treeTrunc (T : BinarySkyscraperTree S) (I : FinWord) (k : ℕ) : Set S :=
  (T.treeData I).trunc k

/-- The vertical boundary `∂₊ S_I` of `S_I`. -/
def treeVertBdry (T : BinarySkyscraperTree S) (I : FinWord) : Set S :=
  (T.treeData I).vertBdry

/-- The level-preserving collar `c_I : ∂₊ S_I × [0, 1] → S_I` at finite binary word `I`. -/
def treeCollar (T : BinarySkyscraperTree S) (I : FinWord) :
    (T.treeData I).vertBdry → unitInterval → S :=
  (T.treeData I).collar

/-- The mutually disjoint closed balls `B_I` produced at the `I · 1` branching step. -/
def branchBalls (T : BinarySkyscraperTree S) (I : FinWord) : Finset (Set S) :=
  (T.step.branchOne I (T.treeData I)).balls

/-- **Design piece `D_I := c_I(∂₊ S_I^{|I|+1} × [0, 1])`** for a finite binary word `I : FinWord`
(BKKPR p. 417). -/
def designPiece (T : BinarySkyscraperTree S) (I : FinWord) : Set S :=
  (T.treeData I).collarLevelImg (I.length + 1)

/-- The finite part of the design `D_{<∞} = ⋃_{|I| < ∞} D_I ⊆ Ŝ` (BKKPR p. 420). -/
def finiteDesignUnion (T : BinarySkyscraperTree S) : Set S :=
  ⋃ I : FinWord, T.designPiece I

@[simp] lemma treeData_nil (T : BinarySkyscraperTree S) :
    T.treeData [] = T.root := rfl

@[simp] lemma treeData_append_false (T : BinarySkyscraperTree S) (I : FinWord) :
    T.treeData (I ++ [false]) = (T.treeData I).branchZero := by
  simp [treeData, treeDataRev]

@[simp] lemma treeData_append_true (T : BinarySkyscraperTree S) (I : FinWord) :
    T.treeData (I ++ [true]) = (T.step.branchOne I (T.treeData I)).next := by
  rw [treeData, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    treeDataRev, treeData]
  have hcong : ∀ (w₁ w₂ : FinWord) (D : CollaredSkyscraperData S), w₁ = w₂ →
      (T.step.branchOne w₁ D).next = (T.step.branchOne w₂ D).next := by
    rintro _ _ _ rfl
    rfl
  exact hcong _ _ _ (List.reverse_reverse I)

lemma treeSky_append_false (T : BinarySkyscraperTree S) (I : FinWord) :
    T.treeSky (I ++ [false]) = T.treeSky I := by
  simp [treeSky]

lemma treeLevel_append_false (T : BinarySkyscraperTree S) (I : FinWord) (ℓ : ℕ) :
    T.treeLevel (I ++ [false]) ℓ = T.treeLevel I ℓ := by
  simp [treeLevel]

lemma treeTrunc_append_false (T : BinarySkyscraperTree S) (I : FinWord) (k : ℕ) :
    T.treeTrunc (I ++ [false]) k = T.treeTrunc I k := by
  simp [treeTrunc]

lemma treeSky_append_replicate_false (T : BinarySkyscraperTree S) (I : FinWord) :
    ∀ n : ℕ, T.treeSky (I ++ List.replicate n false) = T.treeSky I
  | 0 => by simp
  | n + 1 => by
    have h : I ++ List.replicate (n + 1) false = (I ++ List.replicate n false) ++ [false] := by
      simp [List.replicate_succ']
    rw [h, T.treeSky_append_false, T.treeSky_append_replicate_false I n]

lemma treeLevel_append_replicate_false (T : BinarySkyscraperTree S) (I : FinWord) (ℓ : ℕ) :
    ∀ n : ℕ, T.treeLevel (I ++ List.replicate n false) ℓ = T.treeLevel I ℓ
  | 0 => by simp
  | n + 1 => by
    have h : I ++ List.replicate (n + 1) false = (I ++ List.replicate n false) ++ [false] := by
      simp [List.replicate_succ']
    rw [h, T.treeLevel_append_false, T.treeLevel_append_replicate_false I ℓ n]

lemma treeVertBdry_append_replicate_false (T : BinarySkyscraperTree S) (I : FinWord) :
    ∀ n : ℕ, T.treeVertBdry (I ++ List.replicate n false) = T.treeVertBdry I
  | 0 => by simp
  | n + 1 => by
    have h : I ++ List.replicate (n + 1) false = (I ++ List.replicate n false) ++ [false] := by
      simp [List.replicate_succ']
    rw [h, treeVertBdry, T.treeData_append_false, CollaredSkyscraperData.branchZero_vertBdry]
    exact T.treeVertBdry_append_replicate_false I n

lemma treeSky_append_subset (T : BinarySkyscraperTree S) (I : FinWord) (b : Bool) :
    T.treeSky (I ++ [b]) ⊆ T.treeSky I := by
  cases b
  · rw [T.treeSky_append_false]
  · change (T.treeData (I ++ [true])).openSky ⊆ (T.treeData I).openSky
    rw [T.treeData_append_true]
    exact (T.step.branchOne I (T.treeData I)).next_openSky_subset_openSky

lemma treeTrunc_append_subset (T : BinarySkyscraperTree S) (I : FinWord) (b : Bool) (k : ℕ) :
    T.treeTrunc (I ++ [b]) k ⊆ T.treeTrunc I k := by
  cases b
  · rw [T.treeTrunc_append_false]
  · change (T.treeData (I ++ [true])).trunc k ⊆ (T.treeData I).trunc k
    rw [T.treeData_append_true]
    exact (T.step.branchOne I (T.treeData I)).next_trunc_subset k

/-- **Monotonicity along binary word extensions**: if `I` is a prefix of `J`, then
`treeSky J ⊆ treeSky I` and `treeTrunc J k ⊆ treeTrunc I k`. -/
theorem treeSky_subset_of_prefix (T : BinarySkyscraperTree S) {I J : FinWord}
    (hpref : I <+: J) :
    T.treeSky J ⊆ T.treeSky I := by
  rcases hpref with ⟨u, rfl⟩
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [← List.append_assoc]
    exact (T.treeSky_append_subset (I ++ u) b).trans ih

lemma treeTrunc_subset_of_prefix (T : BinarySkyscraperTree S) {I J : FinWord}
    (hpref : I <+: J) (k : ℕ) :
    T.treeTrunc J k ⊆ T.treeTrunc I k := by
  rcases hpref with ⟨u, rfl⟩
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [← List.append_assoc]
    exact (T.treeTrunc_append_subset (I ++ u) b k).trans ih

/-- Infinite-word prefix monotonicity: `treeSky (infPrefix I (k + 1)) ⊆ treeSky (infPrefix I k)`. -/
theorem treeSky_infPrefix_antitone (T : BinarySkyscraperTree S) (I : InfWord) :
    Antitone (fun k : ℕ => T.treeSky (infPrefix I k)) :=
  antitone_nat_of_succ_le fun k => by
    rw [infPrefix_succ]
    exact T.treeSky_append_subset (infPrefix I k) (I k)

lemma treeTrunc_infPrefix_antitone (T : BinarySkyscraperTree S) (I : InfWord) (j : ℕ) :
    Antitone (fun k : ℕ => T.treeTrunc (infPrefix I k) j) :=
  antitone_nat_of_succ_le fun k => by
    rw [infPrefix_succ]
    exact T.treeTrunc_append_subset (infPrefix I k) (I k) j

/-- **Collar Disjointness (`collar_zero_disjoint_one`, BKKPR §28.3.2)**:
the rescaled Branch-`0` collar `c_{I·0}(∂₊ S_{I·0} × [0, 1]) = c_I(∂₊ S_I × [0, 1/3])` is
completely disjoint from the Branch-`1` skyscraper `S_{I·1}` (which scraped off `[0, 2/3)`). -/
theorem collar_zero_disjoint_one (T : BinarySkyscraperTree S) (I : FinWord) :
    Disjoint (T.treeData (I ++ [false])).collarImg (T.treeSky (I ++ [true])) := by
  rw [T.treeData_append_false]
  change Disjoint (T.treeData I).branchZero.collarImg (T.treeData (I ++ [true])).openSky
  rw [T.treeData_append_true]
  exact ((T.step.branchOne I (T.treeData I)).next_openSky_disjoint_scraped.symm).mono_left
    (T.treeData I).branchZero_collarImg_subset_scraped

lemma treeSky_sdiff_trunc_append_subset (T : BinarySkyscraperTree S)
    (I : FinWord) (b : Bool) {j : ℕ} (hj : j ≤ I.length + 1) :
    T.treeSky (I ++ [b]) \ T.treeTrunc (I ++ [b]) j ⊆ T.treeSky I \ T.treeTrunc I j := by
  cases b
  · rw [T.treeSky_append_false, T.treeTrunc_append_false]
  · change (T.treeData (I ++ [true])).openSky \ (T.treeData (I ++ [true])).trunc j ⊆
      (T.treeData I).openSky \ (T.treeData I).trunc j
    rw [T.treeData_append_true]
    exact (T.step.branchOne I (T.treeData I)).next_sdiff_trunc_subset hj

lemma treeSky_sdiff_trunc_subset_of_append (T : BinarySkyscraperTree S)
    (w u : FinWord) {j : ℕ} (hj : j ≤ w.length + 1) :
    T.treeSky (w ++ u) \ T.treeTrunc (w ++ u) j ⊆ T.treeSky w \ T.treeTrunc w j := by
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [← List.append_assoc]
    have hj' : j ≤ (w ++ u).length + 1 := by simp; omega
    exact (T.treeSky_sdiff_trunc_append_subset (w ++ u) b hj').trans ih

private lemma list_take_succ_eq_append {α : Type*} (l : List α) {n : ℕ} (hn : n < l.length) :
    l.take (n + 1) = l.take n ++ [l[n]] := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hn]
  · intro i hi1 _
    simp only [List.getElem_take, List.getElem_append, List.length_take]
    have hmin : min n l.length = n := Nat.min_eq_left (Nat.le_of_lt hn)
    split_ifs with hlt
    · simp
    · have hi_eq : i = n := by
        simp only [List.length_take] at hi1
        omega
      subst hi_eq
      simp [hmin]

/-- **Tail Containment for BKKPR Scholium 28.5**: if the `k`-th digit (`1 ≤ k ≤ |I|`, 1-based) of
`I` is `true`, then `closure (treeSky I \ treeTrunc I (k + 1))` lies inside the finite disjoint
union of closed balls `branchBalls (I.take (k - 1))`, each of diameter `< 1 / k`. -/
theorem closure_sdiff_trunc_subset_branchBalls (T : BinarySkyscraperTree S)
    (I : FinWord) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ I.length)
    (hdigit : I[k - 1]'(by omega) = true) :
    closure (T.treeSky I \ T.treeTrunc I (k + 1)) ⊆
      ⋃ B ∈ T.branchBalls (I.take (k - 1)), B := by
  let P : FinWord := I.take (k - 1)
  have hP_len : P.length = k - 1 := List.length_take_of_le (by omega)
  have htake_k : I.take k = P ++ [true] := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq]
    rw [list_take_succ_eq_append I (by omega : k - 1 < I.length), hdigit]
  have hI_split : I = (P ++ [true]) ++ I.drop k := by
    rw [← htake_k, List.take_append_drop]
  have htail_sub :
      T.treeSky I \ T.treeTrunc I (k + 1) ⊆
        T.treeSky (P ++ [true]) \ T.treeTrunc (P ++ [true]) (P.length + 2) := by
    have hkp1 : k + 1 = P.length + 2 := by omega
    have hj_le : P.length + 2 ≤ (P ++ [true]).length + 1 := by simp
    conv_lhs => rw [hI_split, hkp1]
    exact T.treeSky_sdiff_trunc_subset_of_append (P ++ [true]) (I.drop k) hj_le
  have hballs_sub :
      T.treeSky (P ++ [true]) \ T.treeTrunc (P ++ [true]) (P.length + 2) ⊆
        ⋃ B ∈ T.branchBalls P, B := by
    change (T.treeData (P ++ [true])).openSky \ (T.treeData (P ++ [true])).trunc (P.length + 2) ⊆
      ⋃ B ∈ (T.step.branchOne P (T.treeData P)).balls, B
    rw [T.treeData_append_true]
    exact (T.step.branchOne P (T.treeData P)).next_tail_subset_balls
  have hclosed_union : IsClosed (⋃ B ∈ T.branchBalls P, B) :=
    (T.branchBalls P).finite_toSet.isClosed_biUnion fun B hB =>
      (T.step.branchOne P (T.treeData P)).balls_closed B hB
  exact closure_minimal (htail_sub.trans hballs_sub) hclosed_union

/-- **BKKPR Scholium 28.5 (`scholium_28_5_diam_bound`, p. 417)**:
For any finite binary word `I : FinWord` and any index `k` (`1 ≤ k ≤ |I|`) where the `k`-th digit
of `I` is `true` (`1`):
1. The balls `ℬ := branchBalls (I.take (k - 1))` are finitely many pairwise disjoint closed
   connected balls of diameter `< 1 / k` with strictly positive pairwise distances.
2. Every connected subset `C ⊆ closure (treeSky I \ treeTrunc I (k + 1))` (and in particular every
   connected component of `closure (treeSky I \ treeTrunc I (k + 1))`) lies inside a single ball
   `B ∈ ℬ`, and therefore satisfies `Metric.diam C < 1 / k`! -/
theorem scholium_28_5_diam_bound [CompactSpace S] (T : BinarySkyscraperTree S)
    (I : FinWord) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ I.length)
    (hdigit : I[k - 1]'(by omega) = true) :
    let ℬ := T.branchBalls (I.take (k - 1))
    (∀ B ∈ ℬ, IsClosed B ∧ IsConnected B ∧ Metric.diam B < 1 / (k : ℝ)) ∧
    (ℬ : Set (Set S)).PairwiseDisjoint id ∧
    (∀ B₁ ∈ ℬ, ∀ B₂ ∈ ℬ, B₁ ≠ B₂ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ B₁, ∀ y ∈ B₂, δ ≤ dist x y) ∧
    (∀ C : Set S, IsConnected C → C ⊆ closure (T.treeSky I \ T.treeTrunc I (k + 1)) →
      ∃ B ∈ ℬ, C ⊆ B ∧ Metric.diam C < 1 / (k : ℝ)) := by
  let P : FinWord := I.take (k - 1)
  let B1 := T.step.branchOne P (T.treeData P)
  have hP_len : P.length = k - 1 := List.length_take_of_le (by omega)
  have hk_cast : ((P.length : ℝ) + 1) = (k : ℝ) := by
    rw [hP_len]
    have hnat : k - 1 + 1 = k := by omega
    exact_mod_cast hnat
  have hball_props : ∀ B ∈ B1.balls, IsClosed B ∧ IsConnected B ∧ Metric.diam B < 1 / (k : ℝ) := by
    intro B hB
    refine ⟨B1.balls_closed B hB, B1.balls_connected B hB, ?_⟩
    have hd := B1.balls_diam B hB
    rwa [hk_cast] at hd
  refine ⟨hball_props, B1.balls_disjoint, fun B₁ hB₁ B₂ hB₂ hne => B1.balls_pos_dist hB₁ hB₂ hne, ?_⟩
  intro C hC hCsub
  have hsub_u : C ⊆ ⋃ B ∈ B1.balls, B :=
    hCsub.trans (T.closure_sdiff_trunc_subset_branchBalls I hk1 hkl hdigit)
  obtain ⟨B, hB, hCB⟩ :=
    isConnected_subset_mem_of_subset_biUnion_closed B1.balls_closed B1.balls_disjoint hC hsub_u
  have hdiam_C : Metric.diam C < 1 / (k : ℝ) :=
    lt_of_le_of_lt (Metric.diam_mono hCB isBounded_of_compactSpace) (hball_props B hB).2.2
  exact ⟨B, hB, hCB, hdiam_C⟩

/-- Connected-component corollary of BKKPR Scholium 28.5: for any point
`x ∈ closure (treeSky I \ treeTrunc I (k + 1))`, its connected component
`connectedComponentIn (closure (treeSky I \ treeTrunc I (k + 1))) x` lies inside a single ball
of `branchBalls (I.take (k - 1))` and has diameter `< 1 / k`. -/
theorem scholium_28_5_connectedComponent [CompactSpace S] (T : BinarySkyscraperTree S)
    (I : FinWord) {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ I.length)
    (hdigit : I[k - 1]'(by omega) = true)
    {x : S} (hx : x ∈ closure (T.treeSky I \ T.treeTrunc I (k + 1))) :
    ∃ B ∈ T.branchBalls (I.take (k - 1)),
      connectedComponentIn (closure (T.treeSky I \ T.treeTrunc I (k + 1))) x ⊆ B ∧
      Metric.diam (connectedComponentIn (closure (T.treeSky I \ T.treeTrunc I (k + 1))) x) <
        1 / (k : ℝ) := by
  have hsch := T.scholium_28_5_diam_bound I hk1 hkl hdigit
  exact hsch.2.2.2 _ ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
    (connectedComponentIn_subset _ x)

/-! ## Part 3: Infinite Binary Words & BKKPR Lemma 28.6 -/

/-- The infinite nested intersection `⋂ k, S_{I|_k}` for an infinite binary word `I : InfWord`
(BKKPR §28.3.3). -/
def infOpenSky (T : BinarySkyscraperTree S) (I : InfWord) : Set S :=
  ⋂ k : ℕ, T.treeSky (infPrefix I k)

/-- The `j`-th finite truncation `S_I^{≤ j} := ⋂ k, S_{I|_k}^{≤ j}` of the limit skyscraper along
`I : InfWord`. -/
def infTrunc (T : BinarySkyscraperTree S) (I : InfWord) (j : ℕ) : Set S :=
  ⋂ k : ℕ, T.treeTrunc (infPrefix I k) j

/-- The exhausted open tower `⋃ j, S_I^{≤ j}` of the limit skyscraper along `I : InfWord`.
For essentially finite `I`, `infOpenTower I = infOpenSky I`; for `I` with infinitely many `true`s,
`infOpenTower I ⊆ infOpenSky I ⊆ closure (infOpenTower I)`, so
`closure (infOpenTower I) = closure (infOpenSky I)`. -/
def infOpenTower (T : BinarySkyscraperTree S) (I : InfWord) : Set S :=
  ⋃ j : ℕ, T.infTrunc I j

lemma infTrunc_mono (T : BinarySkyscraperTree S) (I : InfWord) :
    Monotone (T.infTrunc I) := by
  intro j₁ j₂ hj x hx
  rw [infTrunc, mem_iInter] at hx ⊢
  intro k
  exact (T.treeData (infPrefix I k)).trunc_mono hj (hx k)

lemma infTrunc_subset_infOpenSky (T : BinarySkyscraperTree S) (I : InfWord) (j : ℕ) :
    T.infTrunc I j ⊆ T.infOpenSky I := by
  intro x hx
  rw [infOpenSky, mem_iInter]
  intro k
  exact (T.treeData (infPrefix I k)).trunc_subset_openSky j (mem_iInter.mp hx k)

lemma infOpenTower_subset_infOpenSky (T : BinarySkyscraperTree S) (I : InfWord) :
    T.infOpenTower I ⊆ T.infOpenSky I :=
  iUnion_subset fun j => T.infTrunc_subset_infOpenSky I j

lemma isClosed_infTrunc (T : BinarySkyscraperTree S) (I : InfWord) (j : ℕ) :
    IsClosed (T.infTrunc I j) :=
  isClosed_iInter fun k => (T.treeData (infPrefix I k)).isClosed_trunc j

lemma isCompact_infTrunc [CompactSpace S] (T : BinarySkyscraperTree S) (I : InfWord) (j : ℕ) :
    IsCompact (T.infTrunc I j) :=
  (T.isClosed_infTrunc I j).isCompact

/-! ### Case 1: Essentially Finite Infinite Binary Words (Eventually `false`) -/

lemma treeSky_infPrefix_eq_of_eventually_false (T : BinarySkyscraperTree S) (I : InfWord)
    {K : ℕ} (hK : ∀ k ≥ K, I k = false) :
    ∀ k ≥ K, T.treeSky (infPrefix I k) = T.treeSky (infPrefix I K) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [infPrefix_succ, hK k hk, T.treeSky_append_false, ih]

lemma treeTrunc_infPrefix_eq_of_eventually_false (T : BinarySkyscraperTree S) (I : InfWord)
    {K : ℕ} (hK : ∀ k ≥ K, I k = false) (j : ℕ) :
    ∀ k ≥ K, T.treeTrunc (infPrefix I k) j = T.treeTrunc (infPrefix I K) j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [infPrefix_succ, hK k hk, T.treeTrunc_append_false, ih]

/-- **BKKPR §28.3.3 Case 1 (Essentially finite words)**: if `I k = false` for all `k ≥ K`, then
`infOpenSky I = treeSky (infPrefix I K)`, `infOpenTower I = infOpenSky I`, and
`closure (infOpenSky I) = closure (treeSky (infPrefix I K))`. -/
theorem infOpenSky_eq_of_eventually_false (T : BinarySkyscraperTree S) (I : InfWord)
    {K : ℕ} (hK : ∀ k ≥ K, I k = false) :
    T.infOpenSky I = T.treeSky (infPrefix I K) ∧
    T.infOpenTower I = T.treeSky (infPrefix I K) ∧
    closure (T.infOpenSky I) = closure (T.treeSky (infPrefix I K)) := by
  have hsky : T.infOpenSky I = T.treeSky (infPrefix I K) := by
    apply Subset.antisymm
    · exact iInter_subset (fun k => T.treeSky (infPrefix I k)) K
    · intro x hx
      rw [infOpenSky, mem_iInter]
      intro k
      by_cases hle : k ≤ K
      · exact T.treeSky_infPrefix_antitone I hle hx
      · rw [T.treeSky_infPrefix_eq_of_eventually_false I hK k (le_of_not_ge hle)]
        exact hx
  have htr : ∀ j : ℕ, T.infTrunc I j = T.treeTrunc (infPrefix I K) j := by
    intro j
    apply Subset.antisymm
    · exact iInter_subset (fun k => T.treeTrunc (infPrefix I k) j) K
    · intro x hx
      rw [infTrunc, mem_iInter]
      intro k
      by_cases hle : k ≤ K
      · exact T.treeTrunc_infPrefix_antitone I j hle hx
      · rw [T.treeTrunc_infPrefix_eq_of_eventually_false I hK j k (le_of_not_ge hle)]
        exact hx
  have htow : T.infOpenTower I = T.treeSky (infPrefix I K) := by
    unfold infOpenTower
    simp_rw [htr]
    exact (T.treeData (infPrefix I K)).iUnion_trunc_eq_openSky
  exact ⟨hsky, htow, congrArg closure hsky⟩

/-! ### Case 2: Infinite Binary Words with Infinitely Many `true`s (BKKPR Lemma 28.6) -/

/-- Strictly increasing enumeration of indices `k` where `I k = true`. -/
def trueIndex (I : InfWord) (hInf : ∀ N : ℕ, ∃ k ≥ N, I k = true) : ℕ → ℕ
  | 0 => Nat.find (hInf 0)
  | n + 1 => Nat.find (hInf (trueIndex I hInf n + 1))

lemma trueIndex_spec (I : InfWord) (hInf : ∀ N : ℕ, ∃ k ≥ N, I k = true) (n : ℕ) :
    I (trueIndex I hInf n) = true := by
  cases n with
  | zero => exact (Nat.find_spec (hInf 0)).2
  | succ n => exact (Nat.find_spec (hInf (trueIndex I hInf n + 1))).2

lemma trueIndex_strictMono (I : InfWord) (hInf : ∀ N : ℕ, ∃ k ≥ N, I k = true) :
    StrictMono (trueIndex I hInf) :=
  strictMono_nat_of_lt_succ fun n => by
    have hge : trueIndex I hInf n + 1 ≤ Nat.find (hInf (trueIndex I hInf n + 1)) :=
      (Nat.find_spec (hInf (trueIndex I hInf n + 1))).1
    exact Nat.lt_of_succ_le hge

lemma le_trueIndex (I : InfWord) (hInf : ∀ N : ℕ, ∃ k ≥ N, I k = true) (n : ℕ) :
    n ≤ trueIndex I hInf n :=
  (trueIndex_strictMono I hInf).id_le n

lemma infPrefix_prefix_of_le (I : InfWord) {m n : ℕ} (hmn : m ≤ n) :
    infPrefix I m <+: infPrefix I n := by
  induction n, hmn using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n hmn ih =>
    rw [infPrefix_succ]
    exact ih.trans (List.prefix_append _ _)

/-- Persistence lemma: any point of `infOpenSky I` lying in `treeTrunc (infPrefix I m) j` with
`j ≤ m + 1` persists in `treeTrunc (infPrefix I r) j` for ALL `r`, hence lies in `infTrunc I j`. -/
lemma mem_infTrunc_of_mem_infOpenSky_mem_trunc (T : BinarySkyscraperTree S) (I : InfWord)
    {x : S} (hx : x ∈ T.infOpenSky I) {m j : ℕ} (hj : j ≤ m + 1)
    (hxm : x ∈ T.treeTrunc (infPrefix I m) j) :
    x ∈ T.infTrunc I j := by
  rw [infTrunc, mem_iInter]
  intro r
  by_cases hrm : r ≤ m
  · exact T.treeTrunc_infPrefix_antitone I j hrm hxm
  · have hmr : m ≤ r := le_of_not_ge hrm
    clear hrm
    induction r, hmr using Nat.le_induction with
    | base => exact hxm
    | succ r hmr ih =>
      rw [infPrefix_succ]
      cases hbit : I r
      · rw [T.treeTrunc_append_false]
        exact ih
      · have hjr : j ≤ (infPrefix I r).length + 1 := by simp; omega
        change x ∈ (T.treeData (infPrefix I r ++ [true])).trunc j
        rw [T.treeData_append_true,
          (T.step.branchOne (infPrefix I r) (T.treeData (infPrefix I r))).next_trunc_eq_of_le hjr]
        refine ⟨ih, ?_⟩
        have hx_next : x ∈ T.treeSky (infPrefix I (r + 1)) := mem_iInter.mp hx (r + 1)
        rw [infPrefix_succ, hbit] at hx_next
        change x ∈ (T.treeData (infPrefix I r ++ [true])).openSky at hx_next
        rw [T.treeData_append_true] at hx_next
        exact ((T.step.branchOne (infPrefix I r) (T.treeData (infPrefix I r))).next_openSky_subset
          hx_next).2

/-- Collar-avoidance persistence lemma: any point of `treeTrunc (infPrefix I m) j \ collarImg`
with `j ≤ m + 1` avoids all future scraped collars and therefore survives into `infTrunc I j`. -/
lemma mem_infTrunc_of_mem_trunc_not_collar (T : BinarySkyscraperTree S) (I : InfWord)
    {y : S} {m j : ℕ} (hj : j ≤ m + 1)
    (hym : y ∈ T.treeTrunc (infPrefix I m) j)
    (hynot : y ∉ (T.treeData (infPrefix I m)).collarImg) :
    y ∈ T.infTrunc I j := by
  have hge : ∀ r : ℕ, m ≤ r →
      y ∈ T.treeTrunc (infPrefix I r) j ∧ y ∉ (T.treeData (infPrefix I r)).collarImg := by
    intro r hmr
    induction r, hmr using Nat.le_induction with
    | base => exact ⟨hym, hynot⟩
    | succ r hmr ih =>
      rcases ih with ⟨hyr, hynotr⟩
      rw [infPrefix_succ]
      cases hbit : I r
      · rw [T.treeTrunc_append_false, T.treeData_append_false]
        exact ⟨hyr, fun hc => hynotr ((T.treeData (infPrefix I r)).branchZero_collarImg_subset hc)⟩
      · let w := infPrefix I r
        let B1 := T.step.branchOne w (T.treeData w)
        have hjw : j ≤ w.length + 1 := by simp [w]; omega
        have hy_not_scr : y ∉ (T.treeData w).collarScraped :=
          fun hs => hynotr ((T.treeData w).collarScraped_subset_collarImg hs)
        have hy_tr : y ∈ T.treeTrunc (w ++ [true]) j := by
          change y ∈ (T.treeData (w ++ [true])).trunc j
          rw [T.treeData_append_true, B1.next_trunc_eq_of_le hjw]
          exact ⟨hyr, hy_not_scr⟩
        refine ⟨hy_tr, ?_⟩
        intro hc
        change y ∈ (T.treeData (w ++ [true])).collarImg at hc
        rw [T.treeData_append_true] at hc
        change y ∈ (T.treeData (w ++ [true])).trunc j at hy_tr
        rw [T.treeData_append_true] at hy_tr
        rcases mem_iUnion₂.mp hy_tr with ⟨ℓ, hℓj, hyℓ⟩
        have hlast := B1.next_collar_le_subset ℓ (le_trans hℓj hjw) ⟨hc, hyℓ⟩
        exact hynotr ((T.treeData w).collarLastThird_subset_collarImg hlast)
  rw [infTrunc, mem_iInter]
  intro r
  by_cases hrm : r ≤ m
  · exact T.treeTrunc_infPrefix_antitone I j hrm hym
  · exact (hge r (le_of_not_ge hrm)).1

/-- At any `true` digit `I k = true`, the tail of `infOpenSky I` above `infTrunc I (k + 2)` is
contained in the mutually disjoint closed balls `branchBalls (infPrefix I k)`. -/
lemma infOpenSky_sdiff_infTrunc_subset_balls (T : BinarySkyscraperTree S) (I : InfWord)
    {k : ℕ} (hk : I k = true) :
    T.infOpenSky I \ T.infTrunc I (k + 2) ⊆ ⋃ B ∈ T.branchBalls (infPrefix I k), B := by
  rintro x ⟨hxOpen, hxNotTr⟩
  have hx_not_k1 : x ∉ T.treeTrunc (infPrefix I (k + 1)) (k + 2) := fun htr =>
    hxNotTr (T.mem_infTrunc_of_mem_infOpenSky_mem_trunc I hxOpen (by omega) htr)
  have hx_sky : x ∈ T.treeSky (infPrefix I (k + 1)) := mem_iInter.mp hxOpen (k + 1)
  rw [infPrefix_succ, hk] at hx_sky hx_not_k1
  have hlen : (infPrefix I k).length + 2 = k + 2 := by simp
  rw [← hlen] at hx_not_k1
  change x ∈ (T.treeData (infPrefix I k ++ [true])).openSky at hx_sky
  change x ∉ (T.treeData (infPrefix I k ++ [true])).trunc ((infPrefix I k).length + 2) at hx_not_k1
  rw [T.treeData_append_true] at hx_sky hx_not_k1
  exact (T.step.branchOne (infPrefix I k) (T.treeData (infPrefix I k))).next_tail_subset_balls
    ⟨hx_sky, hx_not_k1⟩

/-- For any infinite binary word with infinitely many `true`s, `infOpenTower I` is dense in
`infOpenSky I`, so `closure (infOpenTower I) = closure (infOpenSky I)`. -/
theorem closure_infOpenTower_eq_closure_infOpenSky [CompactSpace S]
    (T : BinarySkyscraperTree S) (I : InfWord)
    (hInf : ∀ N : ℕ, ∃ k ≥ N, I k = true) :
    closure (T.infOpenTower I) = closure (T.infOpenSky I) := by
  apply Subset.antisymm
  · exact closure_mono (T.infOpenTower_subset_infOpenSky I)
  · refine closure_minimal ?_ isClosed_closure
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    obtain ⟨k, hkN, hktrue⟩ := hInf N
    by_cases hxtr : x ∈ T.infTrunc I (k + 2)
    · exact ⟨x, mem_iUnion.mpr ⟨k + 2, hxtr⟩, by simpa using hε⟩
    · have hx_balls : x ∈ ⋃ B ∈ T.branchBalls (infPrefix I k), B :=
        T.infOpenSky_sdiff_infTrunc_subset_balls I hktrue ⟨hx, hxtr⟩
      rcases mem_iUnion₂.mp hx_balls with ⟨B, hB, hxB⟩
      let w := infPrefix I k
      let B1 := T.step.branchOne w (T.treeData w)
      obtain ⟨y, ⟨hyB, hyTr⟩, hyNotCol⟩ := B1.balls_meet_next_core B hB
      have hy_tr' : y ∈ T.treeTrunc (infPrefix I (k + 1)) (k + 2) := by
        rw [infPrefix_succ, hktrue]
        change y ∈ (T.treeData (w ++ [true])).trunc (k + 2)
        rw [T.treeData_append_true]
        simpa [w] using hyTr
      have hy_notcol' : y ∉ (T.treeData (infPrefix I (k + 1))).collarImg := by
        rw [infPrefix_succ, hktrue]
        rw [T.treeData_append_true]
        exact hyNotCol
      have hy_inf : y ∈ T.infOpenTower I :=
        mem_iUnion.mpr ⟨k + 2,
          T.mem_infTrunc_of_mem_trunc_not_collar I (by omega) hy_tr' hy_notcol'⟩
      have hdiamB : Metric.diam B < ε := by
        have h1 : Metric.diam B < 1 / ((w.length : ℝ) + 1) := B1.balls_diam B hB
        have hlen : (w.length : ℝ) = (k : ℝ) := by simp [w]
        rw [hlen] at h1
        have hNk : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by
          have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
          linarith
        have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hNk
        exact lt_trans (lt_of_lt_of_le h1 hle) hN
      have hdist : dist x y < ε :=
        lt_of_le_of_lt (Metric.dist_le_diam_of_mem isBounded_of_compactSpace hxB hyB) hdiamB
      exact ⟨y, hy_inf, hdist⟩

/-- Tail-diameter shrinking for infinite binary words with infinitely many `true`s (used in
BKKPR Lemma 28.6): for every `ε > 0`, there is `k` with `I k = true` such that every connected
component of `closure (infOpenSky I \ infTrunc I (k + 2))` lies in a closed ball of diameter `< ε`. -/
theorem infWord_tail_diam_shrinks [CompactSpace S] (T : BinarySkyscraperTree S) (I : InfWord)
    (hInf : ∀ N : ℕ, ∃ k ≥ N, I k = true) :
    ∀ ε > 0, ∃ k : ℕ, I k = true ∧
      ∀ C : Set S, IsConnected C → C ⊆ closure (T.infOpenSky I \ T.infTrunc I (k + 2)) →
        ∃ B ∈ T.branchBalls (infPrefix I k), C ⊆ B ∧ Metric.diam C < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hkN, hktrue⟩ := hInf N
  let w := infPrefix I k
  let B1 := T.step.branchOne w (T.treeData w)
  have hcl_sub : closure (T.infOpenSky I \ T.infTrunc I (k + 2)) ⊆ ⋃ B ∈ B1.balls, B :=
    closure_minimal (T.infOpenSky_sdiff_infTrunc_subset_balls I hktrue)
      (B1.balls.finite_toSet.isClosed_biUnion fun B hB => B1.balls_closed B hB)
  refine ⟨k, hktrue, fun C hC hCsub => ?_⟩
  obtain ⟨B, hB, hCB⟩ :=
    isConnected_subset_mem_of_subset_biUnion_closed B1.balls_closed B1.balls_disjoint hC
      (hCsub.trans hcl_sub)
  have hdiam_B : Metric.diam B < ε := by
    have h1 : Metric.diam B < 1 / ((w.length : ℝ) + 1) := B1.balls_diam B hB
    have hlen : (w.length : ℝ) = (k : ℝ) := by simp [w]
    rw [hlen] at h1
    have hNk : (N : ℝ) + 1 ≤ (k : ℝ) + 1 := by
      have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
      linarith
    exact lt_trans (lt_of_lt_of_le h1 (one_div_le_one_div_of_le (by positivity) hNk)) hN
  exact ⟨B, hB, hCB, lt_of_le_of_lt (Metric.diam_mono hCB isBounded_of_compactSpace) hdiam_B⟩

/-- Explicit `TowerExhaustion` on `infOpenTower I` along the `true`-digit subsequence
`k_n := trueIndex I hInf n` for any `I : InfWord` with infinitely many `true`s (BKKPR Lemma 28.6). -/
def infTowerExhaustion (T : BinarySkyscraperTree S) (I : InfWord)
    (hInf : ∀ N : ℕ, ∃ k ≥ N, I k = true) :
    TowerExhaustion (T.infOpenTower I) := by
  classical
  let k : ℕ → ℕ := trueIndex I hInf
  let w : ℕ → FinWord := fun n => infPrefix I (k n)
  let ι : (T.infOpenTower I) → S := Subtype.val
  have htail : ∀ n : ℕ,
      T.infOpenTower I \ T.infTrunc I (k n + 2) ⊆ ⋃ B ∈ T.branchBalls (w n), B := fun n =>
    (Set.sdiff_subset_sdiff_left (T.infOpenTower_subset_infOpenSky I)).trans
      (T.infOpenSky_sdiff_infTrunc_subset_balls I (trueIndex_spec I hInf n))
  refine
    { trunc := fun n => ι ⁻¹' (T.infTrunc I (k n + 2))
      trunc_mono := fun m n hmn =>
        preimage_mono (T.infTrunc_mono I (Nat.add_le_add_right ((trueIndex_strictMono I hInf).monotone hmn) 2))
      trunc_cover := by
        ext t
        simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
        rcases mem_iUnion.mp t.2 with ⟨j, hj⟩
        refine ⟨j, T.infTrunc_mono I ?_ hj⟩
        have hlj : j ≤ k j := le_trueIndex I hInf j
        omega
      comp := fun n =>
        ((T.branchBalls (w n)).image
          (fun B => ι ⁻¹' (B \ T.infTrunc I (k n + 2)))).filter (fun U => U.Nonempty)
      comp_open := by
        intro n U hU
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hU).1 with ⟨B, hB, rfl⟩
        let B1 := T.step.branchOne (w n) (T.treeData (w n))
        let F : Set S := T.infTrunc I (k n + 2) ∪ ⋃ B' ∈ B1.balls.erase B, B'
        have hF_closed : IsClosed F :=
          (T.isClosed_infTrunc I (k n + 2)).union
            ((B1.balls.erase B).finite_toSet.isClosed_biUnion fun B' hB' =>
              B1.balls_closed B' (Finset.mem_of_mem_erase hB'))
        have heq : ι ⁻¹' (B \ T.infTrunc I (k n + 2)) = ι ⁻¹' Fᶜ := by
          ext t
          simp only [mem_preimage, mem_sdiff, mem_compl_iff, F, mem_union, mem_iUnion, not_or]
          constructor
          · rintro ⟨htB, htNotTr⟩
            refine ⟨htNotTr, ?_⟩
            rintro ⟨B', hB'er, htB'⟩
            rcases Finset.mem_erase.mp hB'er with ⟨hB'ne, hB'mem⟩
            exact Set.disjoint_left.mp (B1.balls_disjoint hB hB'mem hB'ne.symm) htB htB'
          · rintro ⟨htNotTr, htNotOther⟩
            refine ⟨?_, htNotTr⟩
            rcases mem_iUnion₂.mp (htail n ⟨t.2, htNotTr⟩) with ⟨B', hB'mem, htB'⟩
            by_cases hEq : B' = B
            · rwa [← hEq]
            · exact False.elim (htNotOther ⟨B', Finset.mem_erase.mpr ⟨hEq, hB'mem⟩, htB'⟩)
        rw [heq]
        exact hF_closed.isOpen_compl.preimage continuous_subtype_val
      comp_nonempty := fun _ _ hU => (Finset.mem_filter.mp hU).2
      comp_disjoint := by
        intro n U₁ hU₁ U₂ hU₂ hne
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hU₁).1 with ⟨B₁, hB₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hU₂).1 with ⟨B₂, hB₂, rfl⟩
        have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
        change Disjoint _ _
        rw [Set.disjoint_left]
        intro t ht₁ ht₂
        exact Set.disjoint_left.mp
          ((T.step.branchOne (w n) (T.treeData (w n))).balls_disjoint hB₁ hB₂ hBne) ht₁.1 ht₂.1
      comp_union := by
        intro n
        ext t
        simp only [mem_iUnion, mem_compl_iff, mem_preimage]
        constructor
        · rintro ⟨U, hU, htU⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hU).1 with ⟨B, _, rfl⟩
          exact htU.2
        · intro htNotTr
          rcases mem_iUnion₂.mp (htail n ⟨t.2, htNotTr⟩) with ⟨B, hB, htB⟩
          refine ⟨ι ⁻¹' (B \ T.infTrunc I (k n + 2)), ?_, htB, htNotTr⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hB, ⟨t, htB, htNotTr⟩⟩
      comp_nested := by
        intro n U' hU'
        have hU'_ne : U'.Nonempty := (Finset.mem_filter.mp hU').2
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hU').1 with ⟨B', hB', rfl⟩
        let B1_next := T.step.branchOne (w (n + 1)) (T.treeData (w (n + 1)))
        let B1_cur := T.step.branchOne (w n) (T.treeData (w n))
        have hkn_lt : k n < k (n + 1) := trueIndex_strictMono I hInf (Nat.lt_succ_self n)
        -- `B' ⊆ treeSky (w (n + 1)) \ treeTrunc (w (n + 1)) (k n + 2)`
        have hB'_sub_sky : B' ⊆ T.treeSky (w (n + 1)) :=
          (B1_next.balls_subset_level B' hB').trans
            ((T.treeData (w (n + 1))).level_subset_openSky _)
        have hB'_disj_tr : Disjoint B' (T.treeTrunc (w (n + 1)) (k n + 2)) := by
          have hle : k n + 2 ≤ (w (n + 1)).length + 1 := by simp [w]; omega
          exact (B1_next.balls_disjoint_trunc B' hB').mono_right
            ((T.treeData (w (n + 1))).trunc_mono hle)
        have hB'_sdiff : B' ⊆ T.treeSky (w (n + 1)) \ T.treeTrunc (w (n + 1)) (k n + 2) :=
          fun x hx => ⟨hB'_sub_sky hx, fun htr => Set.disjoint_left.mp hB'_disj_tr hx htr⟩
        -- Since `w n ++ [true] = infPrefix I (k n + 1) <+: w (n + 1)`, `B' ⊆ ⋃ B ∈ B1_cur.balls, B`.
        have hpref : infPrefix I (k n + 1) <+: w (n + 1) :=
          infPrefix_prefix_of_le I (by omega : k n + 1 ≤ k (n + 1))
        rcases hpref with ⟨u, hu⟩
        have hB'_in_cur : B' ⊆ ⋃ B ∈ B1_cur.balls, B := by
          have hstep1 :
              T.treeSky (w (n + 1)) \ T.treeTrunc (w (n + 1)) (k n + 2) ⊆
                T.treeSky (infPrefix I (k n + 1)) \ T.treeTrunc (infPrefix I (k n + 1)) (k n + 2) := by
            rw [← hu]
            exact T.treeSky_sdiff_trunc_subset_of_append (infPrefix I (k n + 1)) u (by simp)
          have hstep2 :
              T.treeSky (infPrefix I (k n + 1)) \ T.treeTrunc (infPrefix I (k n + 1)) (k n + 2) ⊆
                ⋃ B ∈ B1_cur.balls, B := by
            rw [infPrefix_succ, trueIndex_spec I hInf n]
            have hlen : (w n).length + 2 = k n + 2 := by simp [w]
            rw [← hlen]
            change (T.treeData (w n ++ [true])).openSky \
                (T.treeData (w n ++ [true])).trunc ((w n).length + 2) ⊆ ⋃ B ∈ B1_cur.balls, B
            rw [T.treeData_append_true]
            exact B1_cur.next_tail_subset_balls
          exact hB'_sdiff.trans (hstep1.trans hstep2)
        obtain ⟨B, hB, hB'B⟩ :=
          isConnected_subset_mem_of_subset_biUnion_closed B1_cur.balls_closed B1_cur.balls_disjoint
            (B1_next.balls_connected B' hB') hB'_in_cur
        have hsub : ι ⁻¹' (B' \ T.infTrunc I (k (n + 1) + 2)) ⊆
            ι ⁻¹' (B \ T.infTrunc I (k n + 2)) := by
          intro t ⟨htB', htNot⟩
          exact ⟨hB'B htB', fun htr => htNot (T.infTrunc_mono I (by omega) htr)⟩
        exact ⟨ι ⁻¹' (B \ T.infTrunc I (k n + 2)),
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hB, hU'_ne.mono hsub⟩, hsub⟩ }

/-- **BKKPR Lemma 28.6 (`infWord_closure_homeo_endCompact`, pp. 417–419)**:
For any infinite binary word `I : InfWord` with infinitely many `true` digits, the closure
`closure (infOpenSky I)` is canonically homeomorphic to the endpoint compactification
`E.EndCompact` of `E := infTowerExhaustion I hInf` via
`SmoothGropeTower4D.TowerExhaustion.squeezed_closure_homeomorph_endCompact_strict_in_metric`,
extending the inclusion `infOpenTower I ↪ closure (infOpenSky I)` and mapping every end
`e : E.EndPoint` into `⋂ n, closure (Subtype.val '' e.1 n)`! -/
theorem infWord_closure_homeo_endCompact [CompactSpace S]
    (T : BinarySkyscraperTree S) (I : InfWord)
    (hInf : ∀ N : ℕ, ∃ k ≥ N, I k = true) :
    let E := T.infTowerExhaustion I hInf
    letI : TopologicalSpace E.EndCompact := E.endCompactTopology
    ∃ Φ : E.EndCompact ≃ₜ (closure (T.infOpenSky I) : Set S),
      (∀ t : T.infOpenTower I, (Φ (Sum.inl t)).1 = t.1) ∧
      (∀ e : E.EndPoint, ∀ n : ℕ, (Φ (Sum.inr e)).1 ∈ closure (Subtype.val '' e.1 n)) := by
  classical
  let E := T.infTowerExhaustion I hInf
  let _ : TopologicalSpace E.EndCompact := E.endCompactTopology
  let ι : (T.infOpenTower I) → S := Subtype.val
  let k : ℕ → ℕ := trueIndex I hInf
  let w : ℕ → FinWord := fun n => infPrefix I (k n)
  have hι_emb : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
  have hK_cpt : IsCompact (closure (Set.range ι)) := isClosed_closure.isCompact
  have htrunc_cpt : ∀ n : ℕ, IsCompact (ι '' E.trunc n) := by
    intro n
    have himg : ι '' E.trunc n = T.infTrunc I (k n + 2) := by
      ext x
      simp only [mem_image, mem_preimage, E, infTowerExhaustion, ι]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hx; exact ⟨⟨x, mem_iUnion.mpr ⟨k n + 2, hx⟩⟩, hx, rfl⟩
    rw [himg]
    exact T.isCompact_infTrunc I (k n + 2)
  have hsep : ∀ n : ℕ, ∀ U₁ ∈ E.comp n, ∀ U₂ ∈ E.comp n, U₁ ≠ U₂ →
      Disjoint (closure (ι '' U₁)) (closure (ι '' U₂)) := by
    intro n U₁ hU₁ U₂ hU₂ hne
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hU₁).1 with ⟨B₁, hB₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hU₂).1 with ⟨B₂, hB₂, rfl⟩
    have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
    let B1 := T.step.branchOne (w n) (T.treeData (w n))
    have hsub₁ : closure (ι '' (ι ⁻¹' (B₁ \ T.infTrunc I (k n + 2)))) ⊆ B₁ :=
      closure_minimal (fun _ ⟨t, ht, htx⟩ => htx ▸ ht.1) (B1.balls_closed B₁ hB₁)
    have hsub₂ : closure (ι '' (ι ⁻¹' (B₂ \ T.infTrunc I (k n + 2)))) ⊆ B₂ :=
      closure_minimal (fun _ ⟨t, ht, htx⟩ => htx ▸ ht.1) (B1.balls_closed B₂ hB₂)
    exact (B1.balls_disjoint hB₁ hB₂ hBne).mono hsub₁ hsub₂
  have hstrict : ∀ t : T.infOpenTower I, ∃ n : ℕ, ∀ U ∈ E.comp n, ι t ∉ closure (ι '' U) := by
    intro t
    rcases mem_iUnion.mp t.2 with ⟨j, htj⟩
    refine ⟨j, fun U hU hcl => ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hU).1 with ⟨B, hB, rfl⟩
    let B1 := T.step.branchOne (w j) (T.treeData (w j))
    have hsub : closure (ι '' (ι ⁻¹' (B \ T.infTrunc I (k j + 2)))) ⊆ B :=
      closure_minimal (fun _ ⟨s, hs, hsx⟩ => hsx ▸ hs.1) (B1.balls_closed B hB)
    have ht_tr : t.1 ∈ T.treeTrunc (w j) ((w j).length + 1) := by
      have hlj : j ≤ (w j).length + 1 := by
        have := le_trueIndex I hInf j
        simp [w, k]; omega
      exact (T.treeData (w j)).trunc_mono hlj (mem_iInter.mp htj (k j))
    exact Set.disjoint_left.mp (B1.balls_disjoint_trunc B hB) (hsub hcl) ht_tr
  have hsqueeze : ∀ ε > 0, ∃ n : ℕ, ∀ U ∈ E.comp n, Metric.diam (ι '' U) < ε := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n, fun U hU => ?_⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hU).1 with ⟨B, hB, rfl⟩
    let B1 := T.step.branchOne (w n) (T.treeData (w n))
    have hsub : ι '' (ι ⁻¹' (B \ T.infTrunc I (k n + 2))) ⊆ B :=
      fun _ ⟨s, hs, hsx⟩ => hsx ▸ hs.1
    have hdiam_le : Metric.diam (ι '' (ι ⁻¹' (B \ T.infTrunc I (k n + 2)))) ≤ Metric.diam B :=
      Metric.diam_mono hsub isBounded_of_compactSpace
    have hB_lt : Metric.diam B < 1 / ((w n).length + 1 : ℝ) := B1.balls_diam B hB
    have hlen : ((w n).length : ℝ) = (k n : ℝ) := by simp [w]
    rw [hlen] at hB_lt
    have hkn : (n : ℝ) + 1 ≤ (k n : ℝ) + 1 := by
      have : (n : ℝ) ≤ (k n : ℝ) := Nat.cast_le.mpr (le_trueIndex I hInf n)
      linarith
    exact lt_trans (lt_of_le_of_lt hdiam_le
      (lt_of_lt_of_le hB_lt (one_div_le_one_div_of_le (by positivity) hkn))) hn
  obtain ⟨Φ₀, hΦ₀_inl, hΦ₀_inr⟩ :=
    E.squeezed_closure_homeomorph_endCompact_strict_in_metric ι hι_emb hK_cpt htrunc_cpt
      hsep hstrict hsqueeze
  have hcl_eq : closure (Set.range ι) = closure (T.infOpenSky I) := by
    rw [Subtype.range_coe]
    exact T.closure_infOpenTower_eq_closure_infOpenSky I hInf
  let Φ : E.EndCompact ≃ₜ (closure (T.infOpenSky I) : Set S) :=
    Φ₀.trans (Homeomorph.setCongr hcl_eq)
  refine ⟨Φ, ?_, ?_⟩
  · intro t
    exact hΦ₀_inl t
  · intro e n
    exact hΦ₀_inr e n

/-- **BKKPR Lemma 28.6 (`lemma_28_6_infWord_skyscraper_homeomorph`, p. 417)**:
For any infinite binary word `I` with infinitely many `true` digits, the endpoint compactification
`E.EndCompact` of `E := T.infTowerExhaustion I hInf` is homeomorphic to `closure (T.infOpenSky I)`. -/
theorem lemma_28_6_infWord_skyscraper_homeomorph [CompactSpace S]
    (T : BinarySkyscraperTree S) (I : InfWord)
    (hInf : ∀ N : ℕ, ∃ k ≥ N, I k = true) :
    let E := T.infTowerExhaustion I hInf
    letI : TopologicalSpace E.EndCompact := E.endCompactTopology
    Nonempty (E.EndCompact ≃ₜ (closure (T.infOpenSky I) : Set S)) := by
  let _ : TopologicalSpace (T.infTowerExhaustion I hInf).EndCompact :=
    (T.infTowerExhaustion I hInf).endCompactTopology
  obtain ⟨Φ, -, -⟩ := T.infWord_closure_homeo_endCompact I hInf
  exact ⟨Φ⟩

/-! ## Part 4: Boundary Containment, Gap⁺ Nullity, and `SkyscraperDesignPackage` Packaging -/

lemma designPiece_subset_level (T : BinarySkyscraperTree S) (I : FinWord) :
    T.designPiece I ⊆ T.treeLevel I (I.length + 1) :=
  (T.treeData I).collarLevelImg_subset_level (I.length + 1)

lemma designPiece_subset_treeSky (T : BinarySkyscraperTree S) (I : FinWord) :
    T.designPiece I ⊆ T.treeSky I :=
  (T.treeData I).collarLevelImg_subset_openSky (I.length + 1)

/-- Every point of the root open vertical boundary `∂₊ S_∅` lies in `designPiece (0^{ℓ-1})` for
some `ℓ ≥ 1`, hence `∂₊ S_∅ ⊆ finiteDesignUnion` (BKKPR p. 419). -/
theorem root_vertBdry_subset_finiteDesignUnion (T : BinarySkyscraperTree S) :
    T.root.vertBdry ⊆ T.finiteDesignUnion := by
  intro x hxB
  have hxOpen : x ∈ T.root.openSky := T.root.vertBdry_subset hxB
  rw [← T.root.iUnion_level_eq_openSky] at hxOpen
  rcases mem_iUnion.mp hxOpen with ⟨ℓ, hxℓ⟩
  have hℓpos : 1 ≤ ℓ := by
    by_contra hlt
    have hℓ0 : ℓ = 0 := by omega
    subst hℓ0
    rw [T.root.level_zero] at hxℓ
    exact hxℓ
  let w : FinWord := List.replicate (ℓ - 1) false
  have hw_len : w.length + 1 = ℓ := by simp [w]; omega
  have hB_eq : (T.treeData w).vertBdry = T.root.vertBdry := by
    simpa [w, treeVertBdry] using T.treeVertBdry_append_replicate_false [] (ℓ - 1)
  have hL_eq : (T.treeData w).level ℓ = T.root.level ℓ := by
    simpa [w, treeLevel] using T.treeLevel_append_replicate_false [] ℓ (ℓ - 1)
  refine mem_iUnion.mpr ⟨w, ?_⟩
  unfold designPiece
  rw [hw_len]
  exact (T.treeData w).vertBdryLevel_subset_collarLevelImg ℓ ⟨hB_eq.symm ▸ hxB, hL_eq.symm ▸ hxℓ⟩

/-- **Boundary Containment in the Closed Design (`closure_designUnion_contains_boundary`, BKKPR
pp. 419–420)**: the closure of the finite design union (together with the attaching collar
`c₋(∂₋ S_∅ × [0, 1])`) contains the entire boundary `∂₋ S_∅ ∪ closure (∂₊ S_∅)` of `Ŝ`. -/
theorem closure_designUnion_contains_boundary (T : BinarySkyscraperTree S)
    {attachingBdry : Set S}
    (collarMinus : attachingBdry → unitInterval → S)
    (hcollarMinus_zero : ∀ p : attachingBdry, collarMinus p 0 = p.1) :
    closure T.root.vertBdry ⊆ closure T.finiteDesignUnion ∧
    attachingBdry ∪ closure T.root.vertBdry ⊆
      closure (Set.range (Function.uncurry collarMinus) ∪ T.finiteDesignUnion) := by
  have h1 : closure T.root.vertBdry ⊆ closure T.finiteDesignUnion :=
    closure_mono T.root_vertBdry_subset_finiteDesignUnion
  refine ⟨h1, union_subset ?_ ?_⟩
  · intro x hxA
    refine subset_closure (Or.inl ?_)
    exact ⟨(⟨x, hxA⟩, 0), hcollarMinus_zero ⟨x, hxA⟩⟩
  · exact h1.trans (closure_mono subset_union_right)

end BinarySkyscraperTree

export BinarySkyscraperTree (treeSky treeCollar designPiece treeSky_subset_of_prefix
  collar_zero_disjoint_one scholium_28_5_diam_bound infOpenSky infTrunc
  infWord_closure_homeo_endCompact lemma_28_6_infWord_skyscraper_homeomorph
  closure_designUnion_contains_boundary)

/-! ### Gap⁺ Nullity Theorems (BKKPR Scholium 28.5 & Lemma 28.24) -/

/-- **BKKPR Lemma 28.24 König-Tree Sublemma (p. 441)**:
For any exhausted tower `E : TowerExhaustion T` embedded into a compact metric space `S` via
`ι : T → S` such that every end `e : E.EndPoint` has a singleton limit set
`Subsingleton (⋂ k, closure (ι '' e.1 k))`, the entire family of closures of tail components
`⋃ k, (fun U => closure (ι '' U)) '' (E.comp k : Set (Set T))` is an `IsNullCollection` in `S`. -/
theorem isNullCollection_tower_tail_components_of_singleton_ends
    {T S : Type*} [TopologicalSpace T] [MetricSpace S] [CompactSpace S]
    (E : TowerExhaustion T) (ι : T → S)
    (hsingle : ∀ e : E.EndPoint, Set.Subsingleton (⋂ k : ℕ, closure (ι '' e.1 k))) :
    IsNullCollection (⋃ k : ℕ, (fun U => closure (ι '' U)) '' (E.comp k : Set (Set T))) := by
  classical
  -- Step 1: Along any end `e`, the diameters of `closure (ι '' e.1 k)` tend to `0`.
  have hend_diam : ∀ (e : E.EndPoint) (ε : ℝ), 0 < ε →
      ∃ k : ℕ, Metric.diam (closure (ι '' e.1 k)) < ε := by
    intro e ε hε
    by_contra hnot
    push Not at hnot
    have hpair : ∀ k : ℕ, ∃ a ∈ closure (ι '' e.1 k), ∃ b ∈ closure (ι '' e.1 k),
        ε / 2 < dist a b := by
      intro k
      by_contra hall
      push Not at hall
      have hle : Metric.diam (closure (ι '' e.1 k)) ≤ ε / 2 :=
        Metric.diam_le_of_forall_dist_le (by positivity) hall
      linarith [hnot k]
    choose a ha b hb hdist using hpair
    obtain ⟨p, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set (S × S))).tendsto_subseq
        (x := fun k => (a k, b k)) (fun _ => mem_univ _)
    have ha_lim : Filter.Tendsto (fun n => a (φ n)) Filter.atTop (𝓝 p.1) :=
      (continuous_fst.tendsto p).comp hφ_lim
    have hb_lim : Filter.Tendsto (fun n => b (φ n)) Filter.atTop (𝓝 p.2) :=
      (continuous_snd.tendsto p).comp hφ_lim
    have hp1 : p.1 ∈ ⋂ m : ℕ, closure (ι '' e.1 m) := by
      rw [mem_iInter]
      intro m
      refine isClosed_closure.mem_of_tendsto ha_lim ?_
      rw [Filter.eventually_atTop]
      refine ⟨m, fun n hnm => ?_⟩
      exact closure_mono (Set.image_mono (e.antitone (le_trans hnm (hφ_mono.id_le n)))) (ha (φ n))
    have hp2 : p.2 ∈ ⋂ m : ℕ, closure (ι '' e.1 m) := by
      rw [mem_iInter]
      intro m
      refine isClosed_closure.mem_of_tendsto hb_lim ?_
      rw [Filter.eventually_atTop]
      refine ⟨m, fun n hnm => ?_⟩
      exact closure_mono (Set.image_mono (e.antitone (le_trans hnm (hφ_mono.id_le n)))) (hb (φ n))
    have hpeq : p.1 = p.2 := hsingle e hp1 hp2
    have hdist_lim : Filter.Tendsto (fun n => dist (a (φ n)) (b (φ n))) Filter.atTop (𝓝 (dist p.1 p.2)) :=
      ha_lim.dist hb_lim
    have hge : ε / 2 ≤ dist p.1 p.2 :=
      ge_of_tendsto' hdist_lim fun n => (hdist (φ n)).le
    rw [hpeq, dist_self] at hge
    linarith
  -- Step 2: König's lemma — if infinitely many tail components had diameter `> ε`, there would
  -- be an end `e` with `ε < diam (closure (ι '' e.1 k))` for all `k`.
  intro ε hε
  by_contra hinf
  let 𝒞 : Set (Set S) := ⋃ k : ℕ, (fun U => closure (ι '' U)) '' (E.comp k : Set (Set T))
  let Big : Set (Set S) := {C ∈ 𝒞 | ε < Metric.diam C}
  have hBig_inf : Big.Infinite := hinf
  let Rich : ℕ → Set T → Prop := fun k U =>
    U ∈ E.comp k ∧
    {C ∈ Big | ∃ m ≥ k, ∃ V ∈ E.comp m, V ⊆ U ∧ C = closure (ι '' V)}.Infinite
  have hstep0 : ∃ U₀ : Set T, Rich 0 U₀ := by
    have hcov : Big ⊆ ⋃ U ∈ E.comp 0,
        {C ∈ Big | ∃ m ≥ 0, ∃ V ∈ E.comp m, V ⊆ U ∧ C = closure (ι '' V)} := by
      rintro C ⟨hCmem, hCdiam⟩
      rcases mem_iUnion.mp hCmem with ⟨m, V, hVm, rfl⟩
      obtain ⟨U, hU, hVU⟩ := E.comp_nested_le (Nat.zero_le m) V hVm
      exact mem_iUnion₂.mpr ⟨U, hU, ⟨hCmem, hCdiam⟩, m, Nat.zero_le m, V, hVm, hVU, rfl⟩
    by_contra hno
    push Not at hno
    have hfin : (⋃ U ∈ E.comp 0,
        {C ∈ Big | ∃ m ≥ 0, ∃ V ∈ E.comp m, V ⊆ U ∧ C = closure (ι '' V)}).Finite := by
      refine (E.comp 0).finite_toSet.biUnion fun U hU => ?_
      by_contra hinfU
      exact hno U ⟨hU, hinfU⟩
    exact hBig_inf (hfin.subset hcov)
  have hstep_succ : ∀ k U, Rich k U → ∃ U', Rich (k + 1) U' ∧ U' ⊆ U := by
    intro k U ⟨hUk, hinfU⟩
    let S_U : Set (Set S) := {C ∈ Big | ∃ m ≥ k, ∃ V ∈ E.comp m, V ⊆ U ∧ C = closure (ι '' V)}
    let atK : Set (Set S) := (fun V => closure (ι '' V)) '' (E.comp k : Set (Set T))
    let children : Finset (Set T) := (E.comp (k + 1)).filter (fun U' => U' ⊆ U)
    have hcov : S_U ⊆ atK ∪ ⋃ U' ∈ children,
        {C ∈ Big | ∃ m ≥ k + 1, ∃ V ∈ E.comp m, V ⊆ U' ∧ C = closure (ι '' V)} := by
      rintro C ⟨hCBig, m, hmk, V, hVm, hVU, rfl⟩
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · exact Or.inl ⟨V, hVm, rfl⟩
      · obtain ⟨U', hU', hVU'⟩ := E.comp_nested_le hlt V hVm
        obtain ⟨W, hW, hU'W⟩ := E.comp_nested k U' hU'
        have hWU : W = U := by
          obtain ⟨t, htV⟩ := E.comp_nonempty m V hVm
          exact E.comp_unique_mem hW hUk (hU'W (hVU' htV)) (hVU htV)
        subst hWU
        exact Or.inr (mem_iUnion₂.mpr
          ⟨U', Finset.mem_filter.mpr ⟨hU', hU'W⟩, hCBig, m, hlt, V, hVm, hVU', rfl⟩)
    have hatK_fin : atK.Finite := (E.comp k).finite_toSet.image _
    by_contra hno
    push Not at hno
    have hfin : (atK ∪ ⋃ U' ∈ children,
        {C ∈ Big | ∃ m ≥ k + 1, ∃ V ∈ E.comp m, V ⊆ U' ∧ C = closure (ι '' V)}).Finite := by
      refine hatK_fin.union (children.finite_toSet.biUnion fun U' hU' => ?_)
      rcases Finset.mem_filter.mp hU' with ⟨hU'mem, hU'sub⟩
      by_contra hinfU'
      exact hno U' ⟨hU'mem, hinfU'⟩ hU'sub
    exact hinfU (hfin.subset hcov)
  let seq : (k : ℕ) → {U : Set T // Rich k U} :=
    Nat.rec ⟨hstep0.choose, hstep0.choose_spec⟩ fun k prev =>
      ⟨(hstep_succ k prev.1 prev.2).choose, (hstep_succ k prev.1 prev.2).choose_spec.1⟩
  have hnest : ∀ k, (seq (k + 1)).1 ⊆ (seq k).1 := fun k =>
    (hstep_succ k (seq k).1 (seq k).2).choose_spec.2
  let e : E.EndPoint := ⟨fun k => (seq k).1, fun k => (seq k).2.1, hnest⟩
  obtain ⟨k, hk⟩ := hend_diam e ε hε
  obtain ⟨C, ⟨_, hCdiam⟩, _, _, V, _, hVU, rfl⟩ := (seq k).2.2.nonempty
  have hle : Metric.diam (closure (ι '' V)) ≤ Metric.diam (closure (ι '' e.1 k)) :=
    Metric.diam_mono (closure_mono (Set.image_mono hVU)) isBounded_of_compactSpace
  linarith

/-- **Gap⁺ Nullity from Scholium 28.5 (`gapsPlus_isNullCollection_of_scholium_28_5`)**:
Any finite-word-indexed family `G : FinWord → Finset (Set S)` of gaps⁺ whose diameters obey the
Scholium 28.5 bound `Metric.diam g < 1 / (|w| + 1)` forms a null collection
`IsNullCollection (⋃ w, G w)` via `CantorDesignCombinatorics.isNullCollection_of_finWord_decay`. -/
theorem gapsPlus_isNullCollection_of_scholium_28_5
    {S : Type*} [PseudoMetricSpace S]
    (G : FinWord → Finset (Set S))
    (hbound : ∀ w : FinWord, ∀ g ∈ G w, Metric.diam g < 1 / ((w.length : ℝ) + 1)) :
    IsNullCollection (⋃ w : FinWord, (G w : Set (Set S))) := by
  refine isNullCollection_of_finWord_decay G fun ε hε => ?_
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
  refine ⟨K, fun w hw g hg => ?_⟩
  have hKw : (K : ℝ) + 1 ≤ (w.length : ℝ) + 1 := by
    have : (K : ℝ) ≤ (w.length : ℝ) := Nat.cast_le.mpr hw
    linarith
  exact lt_trans (lt_of_lt_of_le (hbound w g hg) (one_div_le_one_div_of_le (by positivity) hKw)) hK

/-- Direct Scholium 28.5 ball-containment form: if every `g ∈ G w` lies inside one of the
mutually disjoint balls `T.branchBalls w` of diameter `< 1 / (|w| + 1)`, then `⋃ w, G w` is a
null collection in the compact metric space `S`. -/
theorem gapsPlus_isNullCollection_of_branchBalls
    {S : Type*} [MetricSpace S] [CompactSpace S]
    (T : BinarySkyscraperTree S)
    (G : FinWord → Finset (Set S))
    (hsub : ∀ w : FinWord, ∀ g ∈ G w, ∃ B ∈ T.branchBalls w, g ⊆ B) :
    IsNullCollection (⋃ w : FinWord, (G w : Set (Set S))) := by
  refine gapsPlus_isNullCollection_of_scholium_28_5 G fun w g hg => ?_
  obtain ⟨B, hB, hgB⟩ := hsub w g hg
  exact lt_of_le_of_lt (Metric.diam_mono hgB isBounded_of_compactSpace)
    ((T.step.branchOne w (T.treeData w)).balls_diam B hB)

/-- **Full BKKPR Lemma 28.24 Splitting (pp. 440–441)**:
If a finite-word-indexed family `G : FinWord → Finset (Set S)` satisfies:
1. For every word `w` with a `true` digit at 1-based position `k` (`1 ≤ k ≤ |w|`), every `g ∈ G w`
   lies in some Scholium 28.5 ball `B ∈ T.branchBalls (w.take (k - 1))` (of diameter `< 1 / k`),
2. For each fixed prefix `u : FinWord`, the `false`-tail subfamily
   `⋃ m : ℕ, (G (u ++ List.replicate m false) : Set (Set S))` (components at increasing truncations
   of the single skyscraper `S_u`) is null,
then `⋃ w : FinWord, (G w : Set (Set S))` is an `IsNullCollection` in `S`! -/
theorem gapsPlus_isNullCollection_lemma_28_24
    {S : Type*} [MetricSpace S] [CompactSpace S]
    (T : BinarySkyscraperTree S)
    (G : FinWord → Finset (Set S))
    (hscholium : ∀ (w : FinWord) (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ w.length),
      w[k - 1]'(by omega) = true → ∀ g ∈ G w, ∃ B ∈ T.branchBalls (w.take (k - 1)), g ⊆ B)
    (hfalse_tail : ∀ u : FinWord,
      IsNullCollection (⋃ m : ℕ, (G (u ++ List.replicate m false) : Set (Set S)))) :
    IsNullCollection (⋃ w : FinWord, (G w : Set (Set S))) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let Short : Set (Set S) := ⋃ w ∈ {w : FinWord | w.length < N}, (G w : Set (Set S))
  let TailN : Set (Set S) :=
    ⋃ u ∈ {u : FinWord | u.length < N + 1},
      {g ∈ ⋃ m : ℕ, (G (u ++ List.replicate m false) : Set (Set S)) | ε < Metric.diam g}
  have hShort_fin : Short.Finite :=
    (finite_finWord_length_lt N).biUnion fun w _ => (G w).finite_toSet
  have hTailN_fin : TailN.Finite :=
    (finite_finWord_length_lt (N + 1)).biUnion fun u _ => hfalse_tail u ε hε
  refine (hShort_fin.union hTailN_fin).subset ?_
  rintro g ⟨hgMem, hgDiam⟩
  rcases mem_iUnion.mp hgMem with ⟨w, hgw⟩
  by_cases hlen : w.length < N
  · exact Or.inl (mem_iUnion₂.mpr ⟨w, hlen, hgw⟩)
  · have hNle : N ≤ w.length := not_lt.mp hlen
    by_cases hex : ∃ i : ℕ, ∃ hi : i < w.length, N ≤ i ∧ w[i]'hi = true
    · exfalso
      rcases hex with ⟨i, hi, hNi, hwi⟩
      obtain ⟨B, hB, hgB⟩ := hscholium w (i + 1) (by omega) (by omega) (by simpa using hwi) g hgw
      have hP_len : (w.take i).length = i := List.length_take_of_le (le_of_lt hi)
      have hdiamB : Metric.diam B < 1 / ((i : ℝ) + 1) := by
        have h1 := (T.step.branchOne (w.take i) (T.treeData (w.take i))).balls_diam B hB
        simpa [hP_len] using h1
      have hle : 1 / ((i : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        have : (N : ℝ) + 1 ≤ (i : ℝ) + 1 := by
          have : (N : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hNi
          linarith
        exact one_div_le_one_div_of_le (by positivity) this
      have hg_lt : Metric.diam g < ε :=
        lt_trans (lt_of_le_of_lt (Metric.diam_mono hgB isBounded_of_compactSpace)
          (lt_of_lt_of_le hdiamB hle)) hN
      linarith
    · -- No `true` at any index `i ≥ N`, so `w = w.take N ++ List.replicate (w.length - N) false`!
      push Not at hex
      have hw_eq : w = w.take N ++ List.replicate (w.length - N) false := by
        apply List.ext_getElem
        · simp [List.length_take_of_le hNle]; omega
        · intro i hi1 hi2
          rw [List.getElem_append]
          have htake_len : (w.take N).length = N := List.length_take_of_le hNle
          split_ifs with hlt
          · simp [List.getElem_take]
          · simp only [List.getElem_replicate]
            have hNi : N ≤ i := by omega
            have hne := hex i hi1 hNi
            cases hbit : w[i]'hi1
            · rfl
            · exact False.elim (hne hbit)
      refine Or.inr (mem_iUnion₂.mpr ⟨w.take N, ?_, ?_, hgDiam⟩)
      · rw [mem_ofPred_eq, List.length_take_of_le hNle]
        omega
      · exact mem_iUnion.mpr ⟨w.length - N, hw_eq ▸ hgw⟩

/-- Combining a null collection of gaps with a null collection of intersecting spanning discs
(e.g., transported from `Design_H` via `isNullCollection_image_of_homeomorph`) yields a null
collection of gaps⁺ `gap i ∪ disc i` (BKKPR Lemma 28.24, p. 440). -/
theorem isNullCollection_gap_union_disc
    {S ι : Type*} [MetricSpace S] [CompactSpace S]
    (gap disc : ι → Set S)
    (hinter : ∀ i, (gap i ∩ disc i).Nonempty)
    (hgap_null : ∀ ε > 0, {i : ι | ε < Metric.diam (gap i)}.Finite)
    (hdisc_null : ∀ ε > 0, {i : ι | ε < Metric.diam (disc i)}.Finite) :
    IsNullCollection (Set.range fun i => gap i ∪ disc i) := by
  intro ε hε
  have hfin : ({i : ι | ε / 2 < Metric.diam (gap i)} ∪ {i : ι | ε / 2 < Metric.diam (disc i)}).Finite :=
    (hgap_null (ε / 2) (half_pos hε)).union (hdisc_null (ε / 2) (half_pos hε))
  refine (hfin.image (fun i => gap i ∪ disc i)).subset ?_
  rintro _ ⟨⟨i, rfl⟩, hdiam⟩
  refine ⟨i, ?_, rfl⟩
  by_contra hnot
  rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or, not_lt, not_lt] at hnot
  have hle : Metric.diam (gap i ∪ disc i) ≤ Metric.diam (gap i) + Metric.diam (disc i) :=
    diam_union_le_of_inter_nonempty isBounded_of_compactSpace isBounded_of_compactSpace (hinter i)
  linarith [hnot.1, hnot.2]

/-- Skyscraper-side gaps⁺ decomposition package ready to pair with `StandardHandleDesign` inside
`SkyscraperStandard.SkyscraperDesignPackage`. -/
structure SkyscraperGapsPlusData (S : Type*) [tS : TopologicalSpace S] where
  /-- The gaps⁺ decomposition `G_plus` of `S`. -/
  G_plus : Decomposition S
  /-- Every gap⁺ is closed in `S`. -/
  G_plus_closed : ∀ Δ ∈ G_plus.elements, IsClosed Δ
  /-- `G_plus.elements` is null with respect to a compatible metric on `S` (exact signature of
  `SkyscraperStandard.SkyscraperDesignPackage.G_plus_null`). -/
  G_plus_null : ∃ m : MetricSpace S,
    m.toUniformSpace.toTopologicalSpace = tS ∧
    @IsNullCollection S m.toPseudoMetricSpace G_plus.elements
  /-- `G_plus` is upper semicontinuous (BKKPR Lemma 9.3). -/
  G_plus_isUSC : G_plus.IsUSC

/-- **Skyscraper Gaps⁺ Packaging (`gapsPlus_decomposition_of_binaryTree`)**:
Given a binary skyscraper tree `T` on a compact metric skyscraper `(S, d)` and a pairwise disjoint
finite-word-indexed family `G : FinWord → Finset (Set S)` of closed gaps⁺ contained in the
Scholium 28.5 balls `T.branchBalls w` (or satisfying `Metric.diam g < 1 / (|w| + 1)`), packages
`(G_plus, G_plus_closed, G_plus_null, G_plus_isUSC)` directly matching the skyscraper side of
`SkyscraperStandard.SkyscraperDesignPackage`, together with homeomorphism invariance of nullity
via `SkyscraperDesignGeometry.isNullCollection_image_of_homeomorph`! -/
def gapsPlus_decomposition_of_binaryTree
    {S : Type*} [mS : MetricSpace S] [CompactSpace S]
    (T : BinarySkyscraperTree S)
    (G : FinWord → Finset (Set S))
    (hclosed : ∀ w : FinWord, ∀ g ∈ G w, IsClosed g)
    (hdisj : (⋃ w : FinWord, (G w : Set (Set S))).PairwiseDisjoint id)
    (hsub : ∀ w : FinWord, ∀ g ∈ G w, ∃ B ∈ T.branchBalls w, g ⊆ B) :
    SkyscraperGapsPlusData S := by
  let G_plus : Decomposition S :=
    { elements := ⋃ w : FinWord, (G w : Set (Set S))
      pairwiseDisjoint := hdisj }
  have hG_closed : ∀ Δ ∈ G_plus.elements, IsClosed Δ := by
    intro Δ hΔ
    rcases mem_iUnion.mp hΔ with ⟨w, hw⟩
    exact hclosed w Δ hw
  have hG_null : IsNullCollection G_plus.elements :=
    gapsPlus_isNullCollection_of_branchBalls T G hsub
  have hG_usc : G_plus.IsUSC :=
    Decomposition.isUSC_of_isNull G_plus hG_null fun Δ hΔ => (hG_closed Δ hΔ).isCompact
  exact
    { G_plus := G_plus
      G_plus_closed := hG_closed
      G_plus_null := ⟨mS, rfl, hG_null⟩
      G_plus_isUSC := hG_usc }

/-- Transporting the binary-tree gaps⁺ nullity across any homeomorphism `f : S ≃ₜ X` to another
compact metric space `X` (e.g., `S ∪ ∂S × [0, 1] ≃ₜ Ball4`, BKKPR Lemma 28.22 & Lemma 28.24). -/
theorem gapsPlus_null_image_of_homeomorph
    {S X : Type*} [MetricSpace S] [CompactSpace S] [MetricSpace X] [CompactSpace X]
    (T : BinarySkyscraperTree S)
    (G : FinWord → Finset (Set S))
    (hclosed : ∀ w : FinWord, ∀ g ∈ G w, IsClosed g)
    (hdisj : (⋃ w : FinWord, (G w : Set (Set S))).PairwiseDisjoint id)
    (hsub : ∀ w : FinWord, ∀ g ∈ G w, ∃ B ∈ T.branchBalls w, g ⊆ B)
    (f : S ≃ₜ X) :
    IsNullCollection
      ((fun Δ => f '' Δ) '' (gapsPlus_decomposition_of_binaryTree T G hclosed hdisj hsub).G_plus.elements) := by
  have hnull : IsNullCollection
      (gapsPlus_decomposition_of_binaryTree T G hclosed hdisj hsub).G_plus.elements :=
    gapsPlus_isNullCollection_of_branchBalls T G hsub
  exact (isNullCollection_image_of_homeomorph f _).mp hnull

end Poincare4DModern.Core
