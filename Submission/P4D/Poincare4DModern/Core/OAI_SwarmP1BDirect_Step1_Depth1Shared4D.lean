import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Depth1Prep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_FlatBaseTr4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_BasisPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 5d): Shared Depth-1 Family & Base-Hit Utilities
(`OAI_SwarmP1BDirect_Step1_Depth1Shared4D`)

Shared modular machinery used by BOTH BKKPR Lemma 17.4 (`Lemma17_4_4D`) and Lemma 17.5
(`Lemma17_5_4D`):
1. `step1_locallyFinite_disjoint_open_nbhds` and 1-hop room calculus (`step1_oneHop` +
   `isOpen`/`disjoint`/`locallyFinite`/`finHit`).
2. `step1_compose_disjoint_diffeos`: finite-support composition of pairwise-disjointly-supported
   `SmoothDiffeo4D M`.
3. `step1_standardize_asymGrope_family` and `step1_prepare_exterior_family`: simultaneous collar
   standardization and exterior `(G_kept, T_ext, D_ext)` preparation across a countable `(a+1, 1)`
   asymmetric grope family.
4. `step1_cap_prepare_base_hits`, `step1_thin_meridAnnulus_clear_core`, and
   `step1_cap_multiScale_clear_core`: local injectivity, far-collar thinning, and 3-zone radial
   normal scaling achieving complete `S_B.coreSurface` clearance on both start caps and end meridians!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — LocallyFinite Disjoint Open Neighborhoods & 1-Hop Rooms -/

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Separates any locally finite family of pairwise-disjoint compact sets `C i ⊆ U i`
(into open `U i`) by pairwise-disjoint open neighborhoods `O i` with `C i ⊆ O i ⊆ U i`. -/
theorem step1_locallyFinite_disjoint_open_nbhds
    {ι : Type*} (C U : ι → Set M)
    (hC_cpt : ∀ i, IsCompact (C i)) (hU_open : ∀ i, IsOpen (U i))
    (hC_sub : ∀ i, C i ⊆ U i)
    (hC_pw : Pairwise fun i j => Disjoint (C i) (C j))
    (hC_lf : LocallyFinite C) :
    ∃ O : ι → Set M,
      (∀ i, IsOpen (O i)) ∧ (∀ i, C i ⊆ O i) ∧ (∀ i, O i ⊆ U i) ∧
      Pairwise fun i j => Disjoint (O i) (O j) := by
  classical
  let C_oth (i j : ι) : Set M := if j = i then ∅ else C j
  have hZ_cl (i : ι) : IsClosed (⋃ j : ι, C_oth i j) := by
    refine (hC_lf.subset fun j => ?_).isClosed_iUnion fun j => ?_
    · dsimp only [C_oth]; split_ifs <;> simp
    · dsimp only [C_oth]; split_ifs
      · exact isClosed_empty
      · exact (hC_cpt j).isClosed
  have hr_ex : ∀ (i : ι) (x : C i), ∃ r : ℝ, 0 < r ∧
      Metric.ball x.1 (2 * r) ⊆ U i \ ⋃ j : ι, C_oth i j := fun i x => by
    have hOpen : IsOpen (U i \ ⋃ j : ι, C_oth i j) := (hU_open i).sdiff (hZ_cl i)
    have hmem : x.1 ∈ U i \ ⋃ j : ι, C_oth i j := by
      refine ⟨hC_sub i x.2, fun hU => ?_⟩
      rcases mem_iUnion.mp hU with ⟨j, hj⟩
      dsimp only [C_oth] at hj; split_ifs at hj with hji
      · exact hj
      · exact Set.disjoint_left.mp (hC_pw hji) hj x.2
    obtain ⟨ε, hε0, hε_sub⟩ := Metric.isOpen_iff.mp hOpen x.1 hmem
    exact ⟨ε / 2, half_pos hε0, by simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hε_sub⟩
  choose r hr_pos hr_sub using hr_ex
  let O (i : ι) : Set M := ⋃ x : C i, Metric.ball x.1 (r i x)
  refine ⟨O, fun i => isOpen_iUnion fun x => Metric.isOpen_ball,
    fun i x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos i ⟨x, hx⟩)⟩,
    fun i => iUnion_subset fun x =>
      (Metric.ball_subset_ball (by linarith [hr_pos i x])).trans ((hr_sub i x).trans sdiff_subset),
    fun i₁ i₂ hne => ?_⟩
  dsimp only; rw [Set.disjoint_left]
  rintro y hy₁ hy₂
  rcases mem_iUnion.mp hy₁ with ⟨x₁, hx₁⟩
  rcases mem_iUnion.mp hy₂ with ⟨x₂, hx₂⟩
  have hd : dist x₁.1 x₂.1 < r i₁ x₁ + r i₂ x₂ := by
    calc dist x₁.1 x₂.1 ≤ dist x₁.1 y + dist y x₂.1 := dist_triangle x₁.1 y x₂.1
      _ = dist y x₁.1 + dist y x₂.1 := by rw [dist_comm x₁.1 y]
      _ < r i₁ x₁ + r i₂ x₂ := add_lt_add (Metric.mem_ball.mp hx₁) (Metric.mem_ball.mp hx₂)
  rcases le_total (r i₁ x₁) (r i₂ x₂) with hle | hle
  · have hmem : x₁.1 ∈ Metric.ball x₂.1 (2 * r i₂ x₂) := by
      rw [Metric.mem_ball]; linarith
    exact (hr_sub i₂ x₂ hmem).2 (mem_iUnion.mpr ⟨i₁, by
      dsimp only [C_oth]; rw [ite_eq_right_iff.mpr fun h => absurd h hne]; exact x₁.2⟩)
  · have hmem : x₂.1 ∈ Metric.ball x₁.1 (2 * r i₁ x₁) := by
      rw [Metric.mem_ball, dist_comm]; linarith
    exact (hr_sub i₁ x₁ hmem).2 (mem_iUnion.mpr ⟨i₂, by
      dsimp only [C_oth]; rw [ite_eq_right_iff.mpr fun h => absurd h hne.symm]; exact x₂.2⟩)

/-- 1-hop room expansion of `S` along a family `W : ι → Set M`. -/
def step1_oneHop {N : Type*} {ι : Type*} (W : ι → Set N) (S : Set N) : Set N :=
  S ∪ ⋃ (l : ι) (_ : (S ∩ W l).Nonempty), W l

lemma step1_subset_oneHop {N : Type*} {ι : Type*} (W : ι → Set N) (S : Set N) :
    S ⊆ step1_oneHop W S :=
  subset_union_left

lemma step1_oneHop_mono {N : Type*} {ι : Type*} (W : ι → Set N) {S₁ S₂ : Set N} (h : S₁ ⊆ S₂) :
    step1_oneHop W S₁ ⊆ step1_oneHop W S₂ := by
  rintro y (hy | hy)
  · exact Or.inl (h hy)
  · rcases mem_iUnion₂.mp hy with ⟨l, ⟨x, hxS, hxW⟩, hyW⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨l, ⟨x, h hxS, hxW⟩, hyW⟩)

lemma step1_oneHop_isOpen {N : Type*} [TopologicalSpace N] {ι : Type*} {W : ι → Set N} {S : Set N}
    (hS : IsOpen S) (hW : ∀ l, IsOpen (W l)) : IsOpen (step1_oneHop W S) :=
  hS.union (isOpen_iUnion fun l => isOpen_iUnion fun _ => hW l)

lemma step1_oneHop_disjoint {N : Type*} {ι : Type*} {W : ι → Set N} {S Z : Set N}
    (hS : Disjoint S Z) (hW : ∀ l, Disjoint (W l) Z) : Disjoint (step1_oneHop W S) Z :=
  Disjoint.union_left hS (disjoint_iUnion_left.mpr fun l => disjoint_iUnion_left.mpr fun _ => hW l)

lemma step1_oneHop_locallyFinite {N : Type*} [TopologicalSpace N] {ι : Type*} {W : ι → Set N}
    (hW_lf : LocallyFinite W) (hW_finHit : ∀ k, {l : ι | (W k ∩ W l).Nonempty}.Finite) :
    LocallyFinite (fun k => step1_oneHop W (W k)) := by
  intro x
  obtain ⟨U, hUm, hUf⟩ := hW_lf x
  refine ⟨U, hUm, (hUf.union (hUf.biUnion fun l _ => hW_finHit l)).subset ?_⟩
  rintro k ⟨y, (hy | hy), hyU⟩
  · exact Or.inl ⟨y, hy, hyU⟩
  · rcases mem_iUnion₂.mp hy with ⟨l, ⟨z, hz1, hz2⟩, hyW⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨l, ⟨y, hyW, hyU⟩, ⟨z, hz2, hz1⟩⟩)

lemma step1_oneHop_finHit {N : Type*} {ι : Type*} {W : ι → Set N}
    (hW_finHit : ∀ k, {l : ι | (W k ∩ W l).Nonempty}.Finite) :
    ∀ k, {l : ι | (step1_oneHop W (W k) ∩ step1_oneHop W (W l)).Nonempty}.Finite := fun k => by
  let F1 : Set ι := {k} ∪ {a : ι | (W k ∩ W a).Nonempty}
  have hF1 : F1.Finite := (Set.finite_singleton k).union (hW_finHit k)
  let F2 : Set ι := ⋃ a ∈ F1, ({a} ∪ {b : ι | (W a ∩ W b).Nonempty})
  have hF2 : F2.Finite := hF1.biUnion fun a _ => (Set.finite_singleton a).union (hW_finHit a)
  let F3 : Set ι := ⋃ b ∈ F2, ({b} ∪ {l : ι | (W b ∩ W l).Nonempty})
  have hF3 : F3.Finite := hF2.biUnion fun b _ => (Set.finite_singleton b).union (hW_finHit b)
  refine hF3.subset fun l ⟨y, hyk, hyl⟩ => ?_
  have hk_ex : ∃ a ∈ F1, y ∈ W a := by
    rcases hyk with h | h
    · exact ⟨k, Or.inl rfl, h⟩
    · rcases mem_iUnion₂.mp h with ⟨a, ha, hya⟩; exact ⟨a, Or.inr ha, hya⟩
  have hl_ex : ∃ b, (b = l ∨ (W l ∩ W b).Nonempty) ∧ y ∈ W b := by
    rcases hyl with h | h
    · exact ⟨l, Or.inl rfl, h⟩
    · rcases mem_iUnion₂.mp h with ⟨b, hb, hyb⟩; exact ⟨b, Or.inr hb, hyb⟩
  obtain ⟨a, haF1, hya⟩ := hk_ex
  obtain ⟨b, hb, hyb⟩ := hl_ex
  have hbF2 : b ∈ F2 := mem_iUnion₂.mpr ⟨a, haF1, Or.inr ⟨y, hya, hyb⟩⟩
  refine mem_iUnion₂.mpr ⟨b, hbF2, ?_⟩
  rcases hb with rfl | ⟨z, hzl, hzb⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨z, hzb, hzl⟩

lemma step1_locallyFinite_sigma_of_finite {N : Type*} [TopologicalSpace N] {κ : Type*} {J : κ → Type*}
    {A : κ → Set N} (hLF : LocallyFinite A) (hFin : ∀ k, Finite (J k)) :
    LocallyFinite (fun h : Σ k, J k => A h.1) := by
  intro x
  obtain ⟨U, hUm, hUf⟩ := hLF x
  have hSetFin : {h : Σ k, J k | h.1 ∈ {k | (A k ∩ U).Nonempty}}.Finite := by
    refine (hUf.biUnion fun k _ => (Set.finite_univ (α := J k)).image (Sigma.mk k)).subset ?_
    intro h hh; exact mem_iUnion₂.mpr ⟨h.1, hh, h.2, trivial, rfl⟩
  exact ⟨U, hUm, hSetFin⟩

/-! ## Section 2 — Finite Composition of Pairwise-Disjointly-Supported `SmoothDiffeo4D` -/

/-- Composes a finite subfamily `F : Finset H` of `SmoothDiffeo4D M`s supported in pairwise-disjoint
sets `O h`. On each `O h` (`h ∈ F`), the composite equals `Φ h`; outside `⋃ h ∈ F, O h`, it is `id`. -/
theorem step1_compose_disjoint_diffeos
    {H : Type*} (O : H → Set M) (Φ : H → SmoothDiffeo4D M)
    (hO_pw : Pairwise fun h₁ h₂ => Disjoint (O h₁) (O h₂))
    (hΦ_supp : ∀ h x, x ∉ O h → Φ h x = x)
    (F : Finset H) :
    ∃ Ψ : SmoothDiffeo4D M,
      (∀ x, (∀ h ∈ F, x ∉ O h) → Ψ x = x) ∧
      (∀ h ∈ F, ∀ x ∈ O h, Ψ x = Φ h x) ∧
      (∀ h ∈ F, MapsTo Ψ (O h) (O h)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨SmoothDiffeo4D.refl M, fun _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert h₀ s hh₀ ih =>
    obtain ⟨Ψ₀, hΨ₀_out, hΨ₀_in, hΨ₀_maps⟩ := ih
    let Ψ : SmoothDiffeo4D M := Ψ₀.trans (Φ h₀)
    have hmaps₀ : MapsTo (Φ h₀) (O h₀) (O h₀) := fun x hx => by
      by_contra hnot
      have h1 : Φ h₀ (Φ h₀ x) = Φ h₀ x := hΦ_supp h₀ (Φ h₀ x) hnot
      exact hnot (((Φ h₀).injective h1).symm ▸ hx)
    refine ⟨Ψ, ?_, ?_, ?_⟩
    · intro x hx
      have hx0 : x ∉ O h₀ := hx h₀ (Finset.mem_insert_self h₀ s)
      have hxs : ∀ h ∈ s, x ∉ O h := fun h hh => hx h (Finset.mem_insert_of_mem hh)
      change Φ h₀ (Ψ₀ x) = x
      rw [hΨ₀_out x hxs, hΦ_supp h₀ x hx0]
    · intro h hh x hx
      change Φ h₀ (Ψ₀ x) = Φ h x
      rcases Finset.mem_insert.mp hh with heq | hhs
      · rw [heq] at hx ⊢
        have hxs : ∀ h' ∈ s, x ∉ O h' := fun h' hh' hx' =>
          Set.disjoint_left.mp (hO_pw (show h₀ ≠ h' from fun h1 => hh₀ (h1 ▸ hh'))) hx hx'
        rw [hΨ₀_out x hxs]
      · have hmem : Ψ₀ x ∈ O h := hΨ₀_maps h hhs hx
        have hnot0 : Ψ₀ x ∉ O h₀ := fun h0 =>
          Set.disjoint_left.mp (hO_pw (show h₀ ≠ h from fun h1 => hh₀ (h1 ▸ hhs))) h0 hmem
        rw [hΦ_supp h₀ _ hnot0, hΨ₀_in h hhs x hx]
    · intro h hh x hx
      rcases Finset.mem_insert.mp hh with heq | hhs
      · rw [heq] at hx ⊢
        have hxs : ∀ h' ∈ s, x ∉ O h' := fun h' hh' hx' =>
          Set.disjoint_left.mp (hO_pw (show h₀ ≠ h' from fun h1 => hh₀ (h1 ▸ hh'))) hx hx'
        change Φ h₀ (Ψ₀ x) ∈ O h₀
        rw [hΨ₀_out x hxs]; exact hmaps₀ hx
      · have hmem : Ψ₀ x ∈ O h := hΨ₀_maps h hhs hx
        have hnot0 : Ψ₀ x ∉ O h₀ := fun h0 =>
          Set.disjoint_left.mp (hO_pw (show h₀ ≠ h from fun h1 => hh₀ (h1 ▸ hhs))) h0 hmem
        change Φ h₀ (Ψ₀ x) ∈ O h
        rw [hΦ_supp h₀ _ hnot0]; exact hmem

/-! ## Section 3 — Standardizing Outer Collars of a Countable `(a + 1, 1)` Family -/

/-- Open interior of A-caps of an asymmetric grope `G`. -/
def SmoothModelAsymGrope4D.openCapsACarrier
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (G : SmoothModelAsymGrope4D b a b') : Set M :=
  ⋃ j, SmoothModelGrope4D.openCapsCarrier (G.childA j)

/-- Open interior of B-caps of an asymmetric grope `G`. -/
def SmoothModelAsymGrope4D.openCapsBCarrier
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (G : SmoothModelAsymGrope4D b a b') : Set M :=
  ⋃ j, SmoothModelGrope4D.openCapsCarrier (G.childB j)

lemma step1_height1_bodyCarrier_eq_thickening {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 1) :
    SmoothModelGrope4D.bodyCarrier G = G.stage.toThickened.thickening := by
  apply Subset.antisymm
  · refine union_subset (union_subset Subset.rfl ?_) ?_
    · exact iUnion_subset fun l => G.stage.toThickened.basisA_subset l
    · exact iUnion_subset fun l => G.stage.toThickened.basisB_subset l
  · exact subset_union_left.trans subset_union_left

lemma step1_grope_caps_sub_open_union_children {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (h + 1)),
      SmoothModelGrope4D.capsCarrier G ⊆
        SmoothModelGrope4D.openCapsCarrier G ∪
          (⋃ l, SmoothModelGrope4D.bodyCarrier (G.childA l)) ∪
          (⋃ l, SmoothModelGrope4D.bodyCarrier (G.childB l)) := by
  intro h b G y hy
  rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap] at hy
  rcases mem_iUnion.mp hy with ⟨idx, ⟨p, rfl⟩⟩
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1
  · left; left
    rw [SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap]
    exact mem_iUnion.mpr ⟨idx, ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩⟩
  · have h1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
    have hmem : (SmoothModelGrope4D.leafCap G idx).disc.framing p ∈
        Set.range (SmoothModelGrope4D.leafBdy G idx).map :=
      ⟨q, ((SmoothModelGrope4D.leafCap G idx).disc.agrees_boundary q).symm⟩
    rcases idx with ⟨l, idx'⟩ | ⟨l, idx'⟩
    · left; right
      exact mem_iUnion.mpr ⟨l, SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childA l) idx' hmem⟩
    · right
      exact mem_iUnion.mpr ⟨l, SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childB l) idx' hmem⟩

lemma step1_grope_caps_disj_outerBdy {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (h + 1)) :
    Disjoint (SmoothModelGrope4D.capsCarrier G) (Set.range b.map) := by
  refine Disjoint.mono_left (step1_grope_caps_sub_open_union_children G) ?_
  refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
  · exact (step1_grope_openCaps_disj_body G).mono_right
      (G.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left))
  · refine disjoint_iUnion_left.mpr fun l => Set.disjoint_left.mpr fun x hxA hxb => ?_
    have hm : x ∈ SmoothModelGrope4D.bodyCarrier (G.childA l) ∩ G.stage.toThickened.thickening :=
      ⟨hxA, G.stage.toThickened.bdry_subset hxb⟩
    rw [G.childA_inter_stage l] at hm
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage l) (G.stage.basisA_subset_bdry l hm).1 hxb
  · refine disjoint_iUnion_left.mpr fun l => Set.disjoint_left.mpr fun x hxB hxb => ?_
    have hm : x ∈ SmoothModelGrope4D.bodyCarrier (G.childB l) ∩ G.stage.toThickened.thickening :=
      ⟨hxB, G.stage.toThickened.bdry_subset hxb⟩
    rw [G.childB_inter_stage l] at hm
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage l) (G.stage.basisB_subset_bdry l hm).1 hxb

/-- In any family of `(a + 1, 1)` asymmetric gropes with pairwise-disjoint bodies and open-caps
disjoint from all bodies, ALL caps (`capsACarrier ∪ capsBCarrier`) are disjoint from EVERY Stage-1
thickening `(G k').stage.toThickened.thickening`! -/
lemma step1_asymGrope_allCaps_disj_stages
    {K : Set M} {κ : Type*} {a : ℕ} {b : κ → FramedDiskBoundary M K}
    (G : ∀ k : κ, SmoothModelAsymGrope4D (b k) (a + 1) 1)
    (hBody_pw : Pairwise fun k₁ k₂ => Disjoint (G k₁).bodyCarrier (G k₂).bodyCarrier)
    (hOpenCaps_disj : ∀ k₁ k₂,
      Disjoint ((G k₁).openCapsACarrier ∪ (G k₁).openCapsBCarrier) (G k₂).bodyCarrier) :
    ∀ k₁ k₂, Disjoint ((G k₁).capsACarrier ∪ (G k₁).capsBCarrier)
      (G k₂).stage.toThickened.thickening := by
  intro k₁ k₂
  have hStage_sub (k : κ) : (G k).stage.toThickened.thickening ⊆ (G k).bodyCarrier :=
    subset_union_left.trans subset_union_left
  refine Disjoint.union_left (disjoint_iUnion_left.mpr fun j => ?_) (disjoint_iUnion_left.mpr fun j => ?_)
  · refine Disjoint.mono_left (step1_grope_caps_sub_open_union_children ((G k₁).childA j)) ?_
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact (hOpenCaps_disj k₁ k₂).mono
        ((subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier ((G k₁).childA l)) j).trans subset_union_left)
        (hStage_sub k₂)
    · refine disjoint_iUnion_left.mpr fun l => Set.disjoint_left.mpr fun x hx hS => ?_
      have hxBody : x ∈ SmoothModelGrope4D.bodyCarrier ((G k₁).childA j) :=
        subset_union_left (subset_union_right (mem_iUnion.mpr ⟨l, hx⟩))
      by_cases hkk : k₁ = k₂
      · subst hkk
        have hm : x ∈ SmoothModelGrope4D.bodyCarrier ((G k₁).childA j) ∩
            (G k₁).stage.toThickened.thickening := ⟨hxBody, hS⟩
        rw [(G k₁).childA_inter_stage j] at hm
        have hch : x ∈ SmoothModelGrope4D.bodyCarrier (((G k₁).childA j).childA l) ∩
            ((G k₁).childA j).stage.toThickened.thickening :=
          ⟨hx, ((G k₁).childA j).stage.toThickened.bdry_subset hm⟩
        rw [((G k₁).childA j).childA_inter_stage l] at hch
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy ((G k₁).childA j).stage l)
          (((G k₁).childA j).stage.basisA_subset_bdry l hch).1 hm
      · exact Set.disjoint_left.mp (hBody_pw hkk)
          (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨j, hxBody⟩))) (hStage_sub k₂ hS)
    · refine disjoint_iUnion_left.mpr fun l => Set.disjoint_left.mpr fun x hx hS => ?_
      have hxBody : x ∈ SmoothModelGrope4D.bodyCarrier ((G k₁).childA j) :=
        subset_union_right (mem_iUnion.mpr ⟨l, hx⟩)
      by_cases hkk : k₁ = k₂
      · subst hkk
        have hm : x ∈ SmoothModelGrope4D.bodyCarrier ((G k₁).childA j) ∩
            (G k₁).stage.toThickened.thickening := ⟨hxBody, hS⟩
        rw [(G k₁).childA_inter_stage j] at hm
        have hch : x ∈ SmoothModelGrope4D.bodyCarrier (((G k₁).childA j).childB l) ∩
            ((G k₁).childA j).stage.toThickened.thickening :=
          ⟨hx, ((G k₁).childA j).stage.toThickened.bdry_subset hm⟩
        rw [((G k₁).childA j).childB_inter_stage l] at hch
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy ((G k₁).childA j).stage l)
          (((G k₁).childA j).stage.basisB_subset_bdry l hch).1 hm
      · exact Set.disjoint_left.mp (hBody_pw hkk)
          (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨j, hxBody⟩))) (hStage_sub k₂ hS)
  · refine Disjoint.mono_left (step1_grope_caps_sub_open_union_children ((G k₁).childB j)) ?_
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · exact (hOpenCaps_disj k₁ k₂).mono
        ((subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier ((G k₁).childB l)) j).trans subset_union_right)
        (hStage_sub k₂)
    · refine disjoint_iUnion_left.mpr fun l => Set.disjoint_left.mpr fun x hx hS => ?_
      have hxBody : x ∈ SmoothModelGrope4D.bodyCarrier ((G k₁).childB j) :=
        subset_union_left (subset_union_right (mem_iUnion.mpr ⟨l, hx⟩))
      by_cases hkk : k₁ = k₂
      · subst hkk
        have hm : x ∈ SmoothModelGrope4D.bodyCarrier ((G k₁).childB j) ∩
            (G k₁).stage.toThickened.thickening := ⟨hxBody, hS⟩
        rw [(G k₁).childB_inter_stage j] at hm
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy ((G k₁).childB j).stage l)
          (((G k₁).childB j).stage.basisA_subset_bdry l hx).1 hm
      · exact Set.disjoint_left.mp (hBody_pw hkk)
          (subset_union_right (mem_iUnion.mpr ⟨j, hxBody⟩)) (hStage_sub k₂ hS)
    · refine disjoint_iUnion_left.mpr fun l => Set.disjoint_left.mpr fun x hx hS => ?_
      have hxBody : x ∈ SmoothModelGrope4D.bodyCarrier ((G k₁).childB j) :=
        subset_union_right (mem_iUnion.mpr ⟨l, hx⟩)
      by_cases hkk : k₁ = k₂
      · subst hkk
        have hm : x ∈ SmoothModelGrope4D.bodyCarrier ((G k₁).childB j) ∩
            (G k₁).stage.toThickened.thickening := ⟨hxBody, hS⟩
        rw [(G k₁).childB_inter_stage j] at hm
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy ((G k₁).childB j).stage l)
          (((G k₁).childB j).stage.basisB_subset_bdry l hx).1 hm
      · exact Set.disjoint_left.mp (hBody_pw hkk)
          (subset_union_right (mem_iUnion.mpr ⟨j, hxBody⟩)) (hStage_sub k₂ hS)

lemma step1_isCompact_asymCaps {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (G : SmoothModelAsymGrope4D b a b') :
    IsCompact ((G.capsACarrier ∪ G.capsBCarrier)) :=
  (isCompact_iUnion fun j => step1_isCompact_gropeCaps (G.childA j)).union
    (isCompact_iUnion fun j => step1_isCompact_gropeCaps (G.childB j))

lemma step1_isCompact_asymBody {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (G : SmoothModelAsymGrope4D b a b') : IsCompact G.bodyCarrier :=
  (G.stage.toThickened.isCompact_thickening.union
    (isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_bodyCarrier (G.childA j))).union
    (isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_bodyCarrier (G.childB j))

/-- Simultaneous outer-collar standardization across a countable family of `(a + 1, 1)` asymmetric
gropes, preserving every Stage-1 surface `stage`, all caps identically, `W k` containment,
pairwise body disjointness, and open-cap/body disjointness! -/
theorem step1_standardize_asymGrope_family
    {K : Set M} {κ : Type} {a : ℕ} {b : κ → FramedDiskBoundary M K}
    (G : ∀ k : κ, SmoothModelAsymGrope4D (b k) (a + 1) 1)
    (W : κ → Set M)
    (hW_open : ∀ k, IsOpen (W k))
    (hW_K : ∀ k, Disjoint (W k) K)
    (hBody_sub : ∀ k, (G k).bodyCarrier \ Set.range (b k).map ⊆ W k)
    (hCaps_sub : ∀ k, (G k).openCapsACarrier ∪ (G k).openCapsBCarrier ⊆ W k)
    (hBody_pw : Pairwise fun k₁ k₂ => Disjoint (G k₁).bodyCarrier (G k₂).bodyCarrier)
    (hOpenCaps_disj : ∀ k₁ k₂,
      Disjoint ((G k₁).openCapsACarrier ∪ (G k₁).openCapsBCarrier) (G k₂).bodyCarrier)
    (hW_lf : LocallyFinite fun k => W k ∪ Set.range (b k).map) :
    ∃ (G_std : ∀ k : κ, SmoothModelAsymGrope4D (b k) (a + 1) 1)
      (hStage : ∀ k, (G_std k).stage = (G k).stage)
      (δ_A Λ_A δ_B Λ_B : ∀ k, Fin (G k).stage.toThickened.genus → ℝ),
      (∀ k j, 0 < δ_A k j ∧ δ_A k j ≤ 1 / 8 ∧ 0 < Λ_A k j ∧ Λ_A k j ≤ 1 / 2) ∧
      (∀ k j, 0 < δ_B k j ∧ δ_B k j ≤ 1 / 8 ∧ 0 < Λ_B k j ∧ Λ_B k j ≤ 1 / 2) ∧
      (∀ k j (p : StandardHandle), 1 - δ_A k j / 4 ≤ ‖(p.1 : Euc2)‖ →
        ((G_std k).childA (hStage k ▸ j)).stage.baseMap (handleToEuc4 p) =
          (G k).stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A k j) (handleToEuc4 p)))) ∧
      (∀ k j (p : StandardHandle), 1 - δ_B k j / 4 ≤ ‖(p.1 : Euc2)‖ →
        ((G_std k).childB (hStage k ▸ j)).stage.baseMap (handleToEuc4 p) =
          (G k).stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B k j) (handleToEuc4 p)))) ∧
      (∀ k, (G_std k).bodyCarrier \ Set.range (b k).map ⊆ W k) ∧
      (∀ k, (G_std k).capsACarrier = (G k).capsACarrier) ∧
      (∀ k, (G_std k).capsBCarrier = (G k).capsBCarrier) ∧
      (∀ k, (G_std k).openCapsACarrier = (G k).openCapsACarrier) ∧
      (∀ k, (G_std k).openCapsBCarrier = (G k).openCapsBCarrier) ∧
      (Pairwise fun k₁ k₂ => Disjoint (G_std k₁).bodyCarrier (G_std k₂).bodyCarrier) ∧
      (∀ k₁ k₂, Disjoint ((G_std k₁).openCapsACarrier ∪ (G_std k₁).openCapsBCarrier) (G_std k₂).bodyCarrier) := by
  classical
  let AllCaps : Set M := ⋃ k : κ, ((G k).capsACarrier ∪ (G k).capsBCarrier)
  have hCaps_in_W : ∀ k, (G k).capsACarrier ∪ (G k).capsBCarrier ⊆ W k ∪ Set.range (b k).map := fun k y hy => by
    have hBody_in : (G k).bodyCarrier ⊆ W k ∪ Set.range (b k).map := fun z hz => by
      by_cases hb : z ∈ Set.range (b k).map
      · exact Or.inr hb
      · exact Or.inl (hBody_sub k ⟨hz, hb⟩)
    rcases hy with hyA | hyB
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      rcases step1_grope_caps_sub_open_union_children ((G k).childA j) hj with (ho | hcA) | hcB
      · exact Or.inl (hCaps_sub k (Or.inl (mem_iUnion.mpr ⟨j, ho⟩)))
      · rcases mem_iUnion.mp hcA with ⟨l, hl⟩
        exact hBody_in (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨j,
          subset_union_left (subset_union_right (mem_iUnion.mpr ⟨l, hl⟩))⟩)))
      · rcases mem_iUnion.mp hcB with ⟨l, hl⟩
        exact hBody_in (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨j,
          subset_union_right (mem_iUnion.mpr ⟨l, hl⟩)⟩)))
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      rcases step1_grope_caps_sub_open_union_children ((G k).childB j) hj with (ho | hcA) | hcB
      · exact Or.inl (hCaps_sub k (Or.inr (mem_iUnion.mpr ⟨j, ho⟩)))
      · rcases mem_iUnion.mp hcA with ⟨l, hl⟩
        exact hBody_in (subset_union_right (mem_iUnion.mpr ⟨j,
          subset_union_left (subset_union_right (mem_iUnion.mpr ⟨l, hl⟩))⟩))
      · rcases mem_iUnion.mp hcB with ⟨l, hl⟩
        exact hBody_in (subset_union_right (mem_iUnion.mpr ⟨j,
          subset_union_right (mem_iUnion.mpr ⟨l, hl⟩)⟩))
  have hAllCaps_cl : IsClosed AllCaps :=
    (hW_lf.subset hCaps_in_W).isClosed_iUnion fun k => (step1_isCompact_asymCaps (G k)).isClosed
  have hAllCaps_disj_stage : ∀ k, Disjoint AllCaps (G k).stage.toThickened.thickening := fun k =>
    disjoint_iUnion_left.mpr fun k₁ => step1_asymGrope_allCaps_disj_stages G hBody_pw hOpenCaps_disj k₁ k
  let Idx := Σ k : κ, Fin (G k).stage.toThickened.genus × Bool
  let bdyOf (i : Idx) : Set M :=
    Set.range (if i.2.2 then (G i.1).stage.toThickened.basisB i.2.1
      else (G i.1).stage.toThickened.basisA i.2.1).map
  let childBodyOf (i : Idx) : Set M :=
    if i.2.2 then SmoothModelGrope4D.bodyCarrier ((G i.1).childB i.2.1)
    else SmoothModelGrope4D.bodyCarrier ((G i.1).childA i.2.1)
  have hbdy_sub_stage (i : Idx) : bdyOf i ⊆ (G i.1).stage.toThickened.thickening := by
    dsimp only [bdyOf]; split_ifs
    · exact (G i.1).stage.toThickened.basisB_subset i.2.1
    · exact (G i.1).stage.toThickened.basisA_subset i.2.1
  have hbdy_disj_outer (i : Idx) : Disjoint (bdyOf i) (Set.range (b i.1).map) := by
    dsimp only [bdyOf]; split_ifs
    · exact (torusMap_disjoint_bdy (G i.1).stage i.2.1).mono_left fun y hy =>
        ((G i.1).stage.basisB_subset_bdry i.2.1 hy).1
    · exact (torusMap_disjoint_bdy (G i.1).stage i.2.1).mono_left fun y hy =>
        ((G i.1).stage.basisA_subset_bdry i.2.1 hy).1
  have hbdy_sub_W (i : Idx) : bdyOf i ⊆ W i.1 := fun y hy =>
    hBody_sub i.1 ⟨subset_union_left (subset_union_left (hbdy_sub_stage i hy)),
      Set.disjoint_left.mp (hbdy_disj_outer i) hy⟩
  have hbdy_cpt (i : Idx) : IsCompact (bdyOf i) := by
    let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
    dsimp only [bdyOf]; split_ifs <;> exact isCompact_range (FramedDiskBoundary.isEmbedding _).continuous
  have hChildBody_pw : Pairwise fun i₁ i₂ : Idx => Disjoint (childBodyOf i₁) (childBodyOf i₂) := by
    intro i₁ i₂ hne
    by_cases hk : i₁.1 = i₂.1
    · rcases i₁ with ⟨k₁, j₁, s₁⟩; rcases i₂ with ⟨k₂, j₂, s₂⟩
      dsimp only at hk; subst hk
      let toSum : Fin (G k₁).stage.toThickened.genus × Bool →
          Fin (G k₁).stage.toThickened.genus ⊕ Fin (G k₁).stage.toThickened.genus :=
        fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      have hneS : toSum (j₁, s₁) ≠ toSum (j₂, s₂) := fun heq => hne (by
        cases s₁ <;> cases s₂ <;> simp [toSum] at heq; subst heq; rfl; subst heq; rfl)
      have h := (G k₁).child_body_pw hneS
      cases s₁ <;> cases s₂ <;> simpa [childBodyOf, toSum] using h
    · refine (hBody_pw hk).mono ?_ ?_
      · dsimp only [childBodyOf, SmoothModelAsymGrope4D.bodyCarrier]; split_ifs
        · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G i₁.1).childB l)) i₁.2.1).trans subset_union_right
        · exact ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G i₁.1).childA l)) i₁.2.1).trans subset_union_right).trans subset_union_left
      · dsimp only [childBodyOf, SmoothModelAsymGrope4D.bodyCarrier]; split_ifs
        · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G i₂.1).childB l)) i₂.2.1).trans subset_union_right
        · exact ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G i₂.1).childA l)) i₂.2.1).trans subset_union_right).trans subset_union_left
  have hbdy_sub_child (i : Idx) : bdyOf i ⊆ childBodyOf i := by
    dsimp only [bdyOf, childBodyOf]; split_ifs
    · exact ((G i.1).childB_inter_stage i.2.1) ▸ inter_subset_left
    · exact ((G i.1).childA_inter_stage i.2.1) ▸ inter_subset_left
  have hbdy_pw : Pairwise fun i₁ i₂ : Idx => Disjoint (bdyOf i₁) (bdyOf i₂) := fun i₁ i₂ hne =>
    (hChildBody_pw hne).mono (hbdy_sub_child i₁) (hbdy_sub_child i₂)
  have hBody_lf : LocallyFinite (fun k => (G k).bodyCarrier) := hW_lf.subset fun k y hy => by
    by_cases hb : y ∈ Set.range (b k).map
    · exact Or.inr hb
    · exact Or.inl (hBody_sub k ⟨hy, hb⟩)
  have hIdx_lf_W : LocallyFinite (fun i : Idx => W i.1 ∪ Set.range (b i.1).map) :=
    step1_locallyFinite_sigma_of_finite hW_lf fun k => inferInstance
  let OthBody (i : Idx) : Set M :=
    (⋃ k' : κ, if k' = i.1 then ∅ else (G k').bodyCarrier) ∪
    (⋃ p : Fin (G i.1).stage.toThickened.genus × Bool,
      if p = i.2 then ∅ else childBodyOf ⟨i.1, p⟩)
  have hOth_cl (i : Idx) : IsClosed (OthBody i) := by
    refine IsClosed.union ?_ ?_
    · refine (hBody_lf.subset fun k' => by split_ifs <;> simp).isClosed_iUnion fun k' => ?_
      split_ifs
      · exact isClosed_empty
      · exact (step1_isCompact_asymBody (G k')).isClosed
    · refine isClosed_iUnion_of_finite fun p => ?_
      split_ifs
      · exact isClosed_empty
      · dsimp only [childBodyOf]; split_ifs <;> exact (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed
  have hbdy_disj_Oth (i : Idx) : Disjoint (bdyOf i) (OthBody i) := by
    refine Disjoint.union_right (disjoint_iUnion_right.mpr fun k' => ?_)
      (disjoint_iUnion_right.mpr fun p => ?_)
    · split_ifs with hk
      · exact disjoint_empty _
      · exact (hBody_pw (Ne.symm hk)).mono_left
          (hbdy_sub_stage i |>.trans (subset_union_left.trans subset_union_left))
    · split_ifs with hp
      · exact disjoint_empty _
      · rcases i with ⟨k, q⟩
        exact (hChildBody_pw (show (⟨k, q⟩ : Idx) ≠ ⟨k, p⟩ from fun h =>
          hp (eq_of_heq (Sigma.mk.inj h).2).symm)).mono_left (hbdy_sub_child ⟨k, q⟩)
  let U_col (i : Idx) : Set M := (W i.1 \ (AllCaps ∪ OthBody i)) \ Set.range (b i.1).map
  have hUcol_open (i : Idx) : IsOpen (U_col i) := by
    let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
    exact ((hW_open i.1).sdiff (hAllCaps_cl.union (hOth_cl i))).sdiff
      (isCompact_range (b i.1).isEmbedding.continuous).isClosed
  have hbdy_sub_U (i : Idx) : bdyOf i ⊆ U_col i := fun y hy =>
    ⟨⟨hbdy_sub_W i hy, fun h => h.elim
      (fun hC => Set.disjoint_left.mp (hAllCaps_disj_stage i.1) hC (hbdy_sub_stage i hy))
      (fun hO => Set.disjoint_left.mp (hbdy_disj_Oth i) hy hO)⟩,
      Set.disjoint_left.mp (hbdy_disj_outer i) hy⟩
  obtain ⟨V_col, hVcol_open, hVcol_bdy, hVcol_sub, hVcol_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds bdyOf U_col hbdy_cpt hUcol_open hbdy_sub_U hbdy_pw
      (hIdx_lf_W.subset fun i => (hbdy_sub_W i).trans subset_union_left)
  have hA_ex : ∀ k j, ∃ (GA : SmoothModelGrope4D ((G k).stage.toThickened.basisA j) (a + 1)) (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        GA.stage.baseMap (handleToEuc4 p) =
          (G k).stage.torusMap j (extBasisModel4D false (collarLinMap Λ (handleToEuc4 p)))) ∧
      SmoothModelGrope4D.bodyCarrier GA ⊆
        SmoothModelGrope4D.bodyCarrier ((G k).childA j) ∪ (V_col ⟨k, j, false⟩ \ (G k).stage.toThickened.thickening) ∧
      SmoothModelGrope4D.bodyCarrier GA ∩ (G k).stage.toThickened.thickening =
        Set.range ((G k).stage.toThickened.basisA j).map ∧
      SmoothModelGrope4D.capsCarrier GA = SmoothModelGrope4D.capsCarrier ((G k).childA j) ∧
      SmoothModelGrope4D.openCapsCarrier GA = SmoothModelGrope4D.openCapsCarrier ((G k).childA j) := fun k j => by
    obtain ⟨GA, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, -, hcol, hbody, hinter, hcaps, hocaps, -⟩ :=
      exists_grope_standardized_extCollar (G k).stage j false ((G k).childA j)
        (fun p => (G k).stage.basisA_eq j p) ((G k).childA_inter_stage j)
        (V_col ⟨k, j, false⟩) (hVcol_open _) (by simpa [bdyOf] using hVcol_bdy ⟨k, j, false⟩)
        ((hW_K k).mono_left ((hVcol_sub _).trans (sdiff_subset.trans sdiff_subset)))
        (Set.disjoint_left.mpr fun y hyV hyO => (hVcol_sub _ hyV).1.2 (Or.inl (mem_iUnion.mpr ⟨k,
          Or.inl (mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hyO⟩)⟩)))
        ∅ isClosed_empty (empty_disjoint _)
    exact ⟨GA, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, hcol, hbody, hinter, hcaps, hocaps⟩
  have hB_ex : ∀ k j, ∃ (GB : SmoothModelGrope4D ((G k).stage.toThickened.basisB j) 1) (δ Λ : ℝ),
      0 < δ ∧ δ ≤ 1 / 8 ∧ 0 < Λ ∧ Λ ≤ 1 / 2 ∧
      (∀ p : StandardHandle, 1 - δ / 4 ≤ ‖(p.1 : Euc2)‖ →
        GB.stage.baseMap (handleToEuc4 p) =
          (G k).stage.torusMap j (extBasisModel4D true (collarLinMap Λ (handleToEuc4 p)))) ∧
      SmoothModelGrope4D.bodyCarrier GB ⊆
        SmoothModelGrope4D.bodyCarrier ((G k).childB j) ∪ (V_col ⟨k, j, true⟩ \ (G k).stage.toThickened.thickening) ∧
      SmoothModelGrope4D.bodyCarrier GB ∩ (G k).stage.toThickened.thickening =
        Set.range ((G k).stage.toThickened.basisB j).map ∧
      SmoothModelGrope4D.capsCarrier GB = SmoothModelGrope4D.capsCarrier ((G k).childB j) ∧
      SmoothModelGrope4D.openCapsCarrier GB = SmoothModelGrope4D.openCapsCarrier ((G k).childB j) := fun k j => by
    obtain ⟨GB, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, -, hcol, hbody, hinter, hcaps, hocaps, -⟩ :=
      exists_grope_standardized_extCollar (G k).stage j true ((G k).childB j)
        (fun p => (G k).stage.basisB_eq j p) ((G k).childB_inter_stage j)
        (V_col ⟨k, j, true⟩) (hVcol_open _) (by simpa [bdyOf] using hVcol_bdy ⟨k, j, true⟩)
        ((hW_K k).mono_left ((hVcol_sub _).trans (sdiff_subset.trans sdiff_subset)))
        (Set.disjoint_left.mpr fun y hyV hyO => (hVcol_sub _ hyV).1.2 (Or.inl (mem_iUnion.mpr ⟨k,
          Or.inr (mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hyO⟩)⟩)))
        ∅ isClosed_empty (empty_disjoint _)
    exact ⟨GB, δ, Λ, hδ0, hδ8, hΛ0, hΛ2, hcol, hbody, hinter, hcaps, hocaps⟩
  choose GA δ_A Λ_A hδA0 hδA8 hΛA0 hΛA2 hGA_col hGA_body hGA_inter hGA_caps hGA_ocaps using hA_ex
  choose GB δ_B Λ_B hδB0 hδB8 hΛB0 hΛB2 hGB_col hGB_body hGB_inter hGB_caps hGB_ocaps using hB_ex
  have hNewChild_pw : ∀ (i₁ i₂ : Idx), i₁ ≠ i₂ →
      Disjoint (if i₁.2.2 then SmoothModelGrope4D.bodyCarrier (GB i₁.1 i₁.2.1)
          else SmoothModelGrope4D.bodyCarrier (GA i₁.1 i₁.2.1))
        (if i₂.2.2 then SmoothModelGrope4D.bodyCarrier (GB i₂.1 i₂.2.1)
          else SmoothModelGrope4D.bodyCarrier (GA i₂.1 i₂.2.1)) := fun i₁ i₂ hne => by
    have hsub (i : Idx) : (if i.2.2 then SmoothModelGrope4D.bodyCarrier (GB i.1 i.2.1)
        else SmoothModelGrope4D.bodyCarrier (GA i.1 i.2.1)) ⊆ childBodyOf i ∪ V_col i := by
      rcases i with ⟨k, j, s⟩; cases s
      · exact (hGA_body k j).trans (union_subset_union_right _ sdiff_subset)
      · exact (hGB_body k j).trans (union_subset_union_right _ sdiff_subset)
    refine (Disjoint.union_left (Disjoint.union_right (hChildBody_pw hne) ?_)
        (Disjoint.union_right ?_ (hVcol_pw hne))).mono (hsub i₁) (hsub i₂)
    · rw [Set.disjoint_left]; intro y hy1 hyV
      apply (hVcol_sub i₂ hyV).1.2; right
      by_cases hk : i₁.1 = i₂.1
      · rcases i₁ with ⟨k₁, p₁⟩; rcases i₂ with ⟨k₂, p₂⟩; dsimp only at hk; subst hk
        right; refine mem_iUnion.mpr ⟨p₁, ?_⟩
        rw [ite_eq_right_iff.mpr (fun hp => absurd (by subst hp; rfl) hne)]; exact hy1
      · left; refine mem_iUnion.mpr ⟨i₁.1, ?_⟩
        rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
        dsimp only [childBodyOf] at hy1; split_ifs at hy1
        · exact subset_union_right (mem_iUnion.mpr ⟨i₁.2.1, hy1⟩)
        · exact subset_union_left (subset_union_right (mem_iUnion.mpr ⟨i₁.2.1, hy1⟩))
    · rw [Set.disjoint_left]; intro y hyV hy2
      apply (hVcol_sub i₁ hyV).1.2; right
      by_cases hk : i₂.1 = i₁.1
      · rcases i₁ with ⟨k₁, p₁⟩; rcases i₂ with ⟨k₂, p₂⟩; dsimp only at hk; subst hk
        right; refine mem_iUnion.mpr ⟨p₂, ?_⟩
        rw [ite_eq_right_iff.mpr (fun hp => absurd (by subst hp; rfl) hne)]; exact hy2
      · left; refine mem_iUnion.mpr ⟨i₂.1, ?_⟩
        rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
        dsimp only [childBodyOf] at hy2; split_ifs at hy2
        · exact subset_union_right (mem_iUnion.mpr ⟨i₂.2.1, hy2⟩)
        · exact subset_union_left (subset_union_right (mem_iUnion.mpr ⟨i₂.2.1, hy2⟩))
  have hNewBody_sub_orig_V : ∀ k,
      (G k).stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (GA k j)) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (GB k j)) ⊆
      (G k).bodyCarrier ∪ ⋃ (j : Fin (G k).stage.toThickened.genus) (s : Bool), V_col ⟨k, j, s⟩ := by
    intro k y hy
    rcases hy with (hS | hA) | hB
    · exact Or.inl (subset_union_left (subset_union_left hS))
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      rcases hGA_body k j hj with h1 | h2
      · exact Or.inl (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨j, h1⟩)))
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, false, h2.1⟩)
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      rcases hGB_body k j hj with h1 | h2
      · exact Or.inl (subset_union_right (mem_iUnion.mpr ⟨j, h1⟩))
      · exact Or.inr (mem_iUnion₂.mpr ⟨j, true, h2.1⟩)
  let G_std : ∀ k : κ, SmoothModelAsymGrope4D (b k) (a + 1) 1 := fun k =>
    { stage := (G k).stage
      childA := GA k
      childB := GB k
      childA_inter_stage := hGA_inter k
      childB_inter_stage := hGB_inter k
      child_body_pw := fun x y hxy => by
        cases x with
        | inl j₁ =>
          cases y with
          | inl j₂ =>
            exact hNewChild_pw ⟨k, j₁, false⟩ ⟨k, j₂, false⟩ (fun h => hxy (by cases h; rfl))
          | inr j₂ =>
            exact hNewChild_pw ⟨k, j₁, false⟩ ⟨k, j₂, true⟩ (fun h => by cases h)
        | inr j₁ =>
          cases y with
          | inl j₂ =>
            exact hNewChild_pw ⟨k, j₁, true⟩ ⟨k, j₂, false⟩ (fun h => by cases h)
          | inr j₂ =>
            exact hNewChild_pw ⟨k, j₁, true⟩ ⟨k, j₂, true⟩ (fun h => hxy (by cases h; rfl))
      child_openCaps_disj_body := fun x => by
        refine Set.disjoint_left.mpr fun y hyO hyB => ?_
        have hyOrig : y ∈ (G k).openCapsACarrier ∪ (G k).openCapsBCarrier := by
          cases x with
          | inl j => exact Or.inl (mem_iUnion.mpr ⟨j, by simpa [hGA_ocaps k j] using hyO⟩)
          | inr j => exact Or.inr (mem_iUnion.mpr ⟨j, by simpa [hGB_ocaps k j] using hyO⟩)
        rcases hNewBody_sub_orig_V k hyB with hOrig | hV
        · exact Set.disjoint_left.mp (hOpenCaps_disj k k) hyOrig hOrig
        · rcases mem_iUnion₂.mp hV with ⟨j, s, hyVj⟩
          apply (hVcol_sub ⟨k, j, s⟩ hyVj).1.2; left
          refine mem_iUnion.mpr ⟨k, ?_⟩
          rcases hyOrig with hA | hB
          · rcases mem_iUnion.mp hA with ⟨j', hj'⟩
            exact Or.inl (mem_iUnion.mpr ⟨j', step1_grope_openCaps_sub_caps _ hj'⟩)
          · rcases mem_iUnion.mp hB with ⟨j', hj'⟩
            exact Or.inr (mem_iUnion.mpr ⟨j', step1_grope_openCaps_sub_caps _ hj'⟩) }
  refine ⟨G_std, fun _ => rfl, δ_A, Λ_A, δ_B, Λ_B,
    fun k j => ⟨hδA0 k j, hδA8 k j, hΛA0 k j, hΛA2 k j⟩,
    fun k j => ⟨hδB0 k j, hδB8 k j, hΛB0 k j, hΛB2 k j⟩,
    hGA_col, hGB_col, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k y ⟨hyB, hyNotb⟩
    rcases hNewBody_sub_orig_V k hyB with hOrig | hV
    · exact hBody_sub k ⟨hOrig, hyNotb⟩
    · rcases mem_iUnion₂.mp hV with ⟨j, s, hyVj⟩
      exact (hVcol_sub ⟨k, j, s⟩ hyVj).1.1
  · intro k; simp only [SmoothModelAsymGrope4D.capsACarrier, G_std, hGA_caps]
  · intro k; simp only [SmoothModelAsymGrope4D.capsBCarrier, G_std, hGB_caps]
  · intro k; simp only [SmoothModelAsymGrope4D.openCapsACarrier, G_std, hGA_ocaps]
  · intro k; simp only [SmoothModelAsymGrope4D.openCapsBCarrier, G_std, hGB_ocaps]
  · intro k₁ k₂ hne
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ => ?_
    rcases hNewBody_sub_orig_V k₁ hy₁ with hO₁ | hV₁ <;>
    rcases hNewBody_sub_orig_V k₂ hy₂ with hO₂ | hV₂
    · exact Set.disjoint_left.mp (hBody_pw hne) hO₁ hO₂
    · rcases mem_iUnion₂.mp hV₂ with ⟨j, s, hyV⟩
      exact (hVcol_sub ⟨k₂, j, s⟩ hyV).1.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k₁, by rw [ite_eq_right_iff.mpr fun h => absurd h hne]; exact hO₁⟩)))
    · rcases mem_iUnion₂.mp hV₁ with ⟨j, s, hyV⟩
      exact (hVcol_sub ⟨k₁, j, s⟩ hyV).1.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k₂, by rw [ite_eq_right_iff.mpr fun h => absurd h hne.symm]; exact hO₂⟩)))
    · rcases mem_iUnion₂.mp hV₁ with ⟨j₁, s₁, hy₁V⟩
      rcases mem_iUnion₂.mp hV₂ with ⟨j₂, s₂, hy₂V⟩
      exact Set.disjoint_left.mp (hVcol_pw (show (⟨k₁, j₁, s₁⟩ : Idx) ≠ ⟨k₂, j₂, s₂⟩ from fun h => hne (by cases h; rfl))) hy₁V hy₂V
  · intro k₁ k₂
    refine Set.disjoint_left.mpr fun y hyO hyB => ?_
    have hyO' : y ∈ (G k₁).openCapsACarrier ∪ (G k₁).openCapsBCarrier := by
      simpa only [SmoothModelAsymGrope4D.openCapsACarrier, SmoothModelAsymGrope4D.openCapsBCarrier,
        G_std, hGA_ocaps, hGB_ocaps] using hyO
    rcases hNewBody_sub_orig_V k₂ hyB with hOrig | hV
    · exact Set.disjoint_left.mp (hOpenCaps_disj k₁ k₂) hyO' hOrig
    · rcases mem_iUnion₂.mp hV with ⟨j, s, hyVj⟩
      apply (hVcol_sub ⟨k₂, j, s⟩ hyVj).1.2; left
      refine mem_iUnion.mpr ⟨k₁, ?_⟩
      rcases hyO' with hA | hB
      · rcases mem_iUnion.mp hA with ⟨j', hj'⟩
        exact Or.inl (mem_iUnion.mpr ⟨j', step1_grope_openCaps_sub_caps _ hj'⟩)
      · rcases mem_iUnion.mp hB with ⟨j', hj'⟩
        exact Or.inr (mem_iUnion.mpr ⟨j', step1_grope_openCaps_sub_caps _ hj'⟩)

end Poincare4DModern.Core
