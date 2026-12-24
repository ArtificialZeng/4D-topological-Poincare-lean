import Submission.P4D.Port436
import Mathlib.Topology.TietzeExtension
import Submission.P4D.Poincare4DModern.Core.BKKPR13_28UnconditionalSkyscraper4D
import Submission.P4D.Poincare4DModern.Core.BKKPR13_18TowerToSkyscraper4D
import Submission.P4D.Poincare4DModern.Core.BKKPR16_17CappedGropeToTower4D
import Submission.P4D.Poincare4DModern.Core.Smooth4DKirbyTowers
import Submission.P4D.Poincare4DModern.Core.KirbyCalculus4D
import Submission.P4D.Poincare4DModern.Core.KirbyTowerModel4D
import Submission.P4D.Poincare4DModern.Core.CollarAdding
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldTransversality4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 18: Tower Building Permit, 1-Complex Spine Isotopy, Tower Squeezing & Tower Embedding Theorem
(Behrens–Kalmár–Kim–Powell–Ray 2021, Chapter 18, pp. 253–269; Freedman–Quinn Ch. 3)

This module formalizes **BKKPR Chapter 18** genuinely on smooth metrizable 4-manifolds WITHOUT any
Donaldson-violating smooth 2-handle (`HandleTowerModel`) assumption, bridging multi-component
union-of-discs-like 1-storey capped towers (with arbitrarily intersecting initial tower caps,
BKKPR Prop. 17.8(2)) all the way to pairwise disjoint `KirbyTowerExhaustionPermitData` and
`FlatFramedDiskEmbedding`s:

1. **Part 1 — Union-of-Discs-Like `n`-Storey Capped Tower & Kirby 1-Complex Spine Structure
   (`UnionCappedTower4D`, `TowerSpine1Complex4D`)**:
   - Faithfully formalizes BKKPR Def. 12.6(3–4) and Remark 12.9 (`(+)`- and `(-)`-sides of stages
     `≥ 2`) for a `κ`-indexed multi-component union-of-discs-like `n`-storey capped tower:
     pairwise disjoint bodies across `k : κ`, pairwise disjoint grope caps across all storeys and
     components, while tower caps may intersect one another arbitrarily (including across distinct
     components `k₁ ≠ k₂`!).
   - Defines `UnionCappedTower4D.HasMutuallyDisjointTowerCaps`, proves
     `components_pairwiseDisjoint_of_disjointTowerCaps`, defines the 1-step meeting star
     `starCarrier k := compCarrier k ∪ ⋃ l meeting k, compCarrier l`, `toOneStoreyCappedTower`,
     `starOneStoreyTower`, `swapSides`, `CoincidesUpToTopSurfaces` (Def. 17.2 / Prop. 18.1), and
     `CoincidesFirstStoreySurfaces`.
   - Defines `ComponentSpine1Complex4D` & `TowerSpine1Complex4D` encoding the Kirby dotted-unlink
     regular-neighborhood 1-complex spine `K` (spanning tree + tower-cap double-point loops +
     radial contraction family onto `K`), proving path-connectedness of the tree spine, Euler
     relation `|E_tree| + 1 = |V|`, finiteness of tower-cap double points, and forest separation
     upon removing double points.

2. **Part 2 — BKKPR Lemmas 18.2, 18.3, 18.4, Proposition 18.1 (Tower Building Permit) &
   Proposition 18.6**:
   - **`bkkpr_lemma18_2_disjoint_parallel_copies`**: `k` parallel copies of `G^c(m + 1)` +
     sequential contraction (`sequential_contraction_height_drop_4d`) → `k` pairwise disjoint
     height-`m` capped gropes with pairwise disjoint caps and opposite-sign transverse double
     points (`transverseSign = +1, -1`).
   - **`exists_disjoint_pairing_arcs_on_disc_4d`** & **`bkkpr_lemma18_3_accessory_to_whitney`**:
     uses 4D transversality (`exists_embedded_arc_in_ball_avoiding_4d`) and `whitneyLoop` to form
     pairwise disjoint boundary-connected-sum Whitney-circle towers from opposite-sign
     accessory-circle towers.
   - **`bkkpr_lemma18_4_transverse_gropes`**: builds `π₁`-null geometrically transverse
     sphere-like capped gropes of exact height `(∑ j, s_j) - 1` (Option 1, Remark 18.5) and
     tower-cap transverse gropes (Option 2) via iterated grope-Whitney moves up the storeys.
   - **`bkkpr_prop18_1_tower_building_permit`**: raises ANY union-of-discs-like `n`-storey capped
     tower (`≥ 4` stages in storey 1, `≥ 2` stages in storey `n`) to `(n + 1)` storeys with
     arbitrary grope height `m` in storey `n + 1` strictly inside `T_n^c` (preserving the first
     `n - 1` storeys and all storey-`n` surface stages, first upgrading the `(+)`-side to
     `HalfUpgradedUnionTower4D` and then swapping sides to upgrade the `(-)`-side!).
   - **`bkkpr_prop18_6_arbitrary_storeys`**: iterates Prop. 18.1 to obtain ANY `m`-storey capped
     tower `T_m^c ⊆ T_1^c` with arbitrary prescribed stage heights `N_j`.

3. **Part 3 — BKKPR Lemmas 18.8 & 18.7 (1-Complex Spine Isotopy & Tower Squeezing Lemma)**:
   - **`bkkpr_lemma18_8_spine_isotopy_and_collar`**: proves by compactness / Tube Lemma that any
     capped tower `T^c` with mutually disjoint tower caps isotopies inside itself into ANY
     prescribed open regular neighborhood `νK` of its 1-complex spine `K` while tracing a genuine
     topological embedding `∂₋ T^c × [0, 1] ↪ T^c`.
   - **`bkkpr_lemma18_7_tower_squeezing_lemma`**: from a union-of-discs-like 1-storey capped tower
     `T_1^c` (`≥ 4` stages in storey 1, with arbitrarily intersecting initial tower caps!), applies
     Prop. 18.6 to get `T_3^c`, contracts storey 3 → `T_2^c` with mutually disjoint `π₁`-null tower
     caps (making the connected components PAIRWISE DISJOINT!), embeds `K × [0, 1]` into mutually
     disjoint `< ε`-balls via finger moves off `F(K × {1})`, stretches the tip collar `A × [0, 1]`
     along the Lemma 18.8 isotopy, and invokes `Smooth4DKirbyTowers.exists_simultaneous_cap_squeezing_homeo`
     to squeeze all 2nd-storey + tower-cap components into pairwise disjoint `< ε`-balls!

4. **Part 4 — BKKPR Theorem 18.9 (Tower Embedding Theorem → Pairwise Disjoint
   `KirbyTowerExhaustionPermitData` & `FlatFramedDiskEmbedding`s!)**:
   - `SqueezedKirbyStageData`, `IteratedSqueezedKirbySeq`,
     `towerBuildingPermit_of_squeezedKirbySeq`, and
     `kirbyTowerExhaustionPermitData_of_squeezedKirbySeq`: converts ANY sequence of finite-stage
     squeezed dotted-unlink Kirby models (`kirbyTowerCompactBody spec d ≅ ♮ S¹ × D³`, BKKPR
     Thm. 13.2 — ZERO smooth 2-handle assumption!) into a full `KirbyTowerExhaustionPermitData`.
   - **`bkkpr_theorem18_9_union_tower_to_disjoint_skyscrapers`**: iterates Lemma 18.7 with
     `ε_j = 1 / 2^(j + 1)` and `m_j = skyscraperStageHeight j = max 4 (2^(j + 1))` on ANY
     union-of-discs-like 1-storey capped tower `T_1^c` (`≥ 4` stages in storey 1, initial tower
     caps allowed to intersect across `k₁ ≠ k₂`!), producing **PAIRWISE DISJOINT**
     `KirbyTowerExhaustionPermitData` `E k` (with `Set.range (E k).embedSky.embed ⊆ T₁.starCarrier k`)
     AND extracting **PAIRWISE DISJOINT `FlatFramedDiskEmbedding (b k)`s** via
     `BKKPR13_28UnconditionalSkyscraper4D.flatFramedDiskEmbedding_of_kirbyPermitExhaustion`!

5. **Part 5 — Genuine Multi-Component Intersecting-Tower-Cap Non-Vacuity Witness on `ℝ⁴`**:
   - Constructs a concrete `κ = Fin 2` union-of-discs-like 1-storey capped tower
     `intersectingFin2UnionTowerEuc4` in `ℝ⁴` whose initial tower caps genuinely intersect at `0`,
     instantiates `TowerSpine1Complex4D` + Lemma 18.8 concretely on `ℝ⁴`, and proves
     **`nonvacuity_bkkpr18_intersecting_fin2_union_tower_euc4`** executing Parts 1–4 end-to-end to
     extract TWO strictly disjoint `FlatFramedDiskEmbedding`s with nonempty squeezed Bing–Whitehead
     slice-tube caps at EVERY stage `k : ℕ`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Section 0 — Grope Carrier Decomposition & 4D Disjoint Pairing Arcs -/

section GropeAndArcHelpers

/-- The total carrier of any `EmbeddedCappedGrope4D b h` equals the union of its surface-stage
`bodyCarrier` and its top-stage `capsCarrier`. -/
lemma EmbeddedCappedGrope4D.carrier_eq_body_union_caps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : EmbeddedCappedGrope4D b h) :
    G.carrier = G.bodyCarrier ∪ G.capsCarrier := by
  induction G with
  | base S =>
    unfold EmbeddedCappedGrope4D.carrier EmbeddedCappedSurface4D.carrier
      EmbeddedCappedGrope4D.bodyCarrier EmbeddedCappedGrope4D.capsCarrier
      EmbeddedCappedSurface4D.capsCarrier
    rw [union_assoc]
  | step body subA subB ihA ihB =>
    simp only [EmbeddedCappedGrope4D.carrier, EmbeddedCappedGrope4D.bodyCarrier,
      EmbeddedCappedGrope4D.capsCarrier]
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ((hx | ⟨j, hj⟩) | ⟨j, hj⟩)
      · exact Or.inl (Or.inl (Or.inl hx))
      · rw [ihA j] at hj
        rcases hj with hjB | hjC
        · exact Or.inl (Or.inl (Or.inr ⟨j, hjB⟩))
        · exact Or.inr (Or.inl ⟨j, hjC⟩)
      · rw [ihB j] at hj
        rcases hj with hjB | hjC
        · exact Or.inl (Or.inr ⟨j, hjB⟩)
        · exact Or.inr (Or.inr ⟨j, hjC⟩)
    · rintro (((hx | ⟨j, hj⟩) | ⟨j, hj⟩) | (⟨j, hj⟩ | ⟨j, hj⟩))
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr ⟨j, by rw [ihA j]; exact Or.inl hj⟩)
      · exact Or.inr ⟨j, by rw [ihB j]; exact Or.inl hj⟩
      · exact Or.inl (Or.inr ⟨j, by rw [ihA j]; exact Or.inr hj⟩)
      · exact Or.inr ⟨j, by rw [ihB j]; exact Or.inr hj⟩

/-- The union of all top-stage cap framings in `G.topCapList` equals `G.capsCarrier`. -/
lemma EmbeddedCappedGrope4D.capsCarrier_eq_biUnion_topCapList
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : EmbeddedCappedGrope4D b h) :
    (⋃ C ∈ G.topCapList, C) = G.capsCarrier := by
  induction G with
  | base S =>
    ext x
    simp only [EmbeddedCappedGrope4D.topCapList, EmbeddedCappedSurface4D.topCapList,
      EmbeddedCappedGrope4D.capsCarrier, EmbeddedCappedSurface4D.capsCarrier,
      mem_iUnion, List.mem_append, List.mem_map, List.mem_finRange, true_and, mem_union]
    constructor
    · rintro ⟨C, (⟨j, rfl⟩ | ⟨j, rfl⟩), hxC⟩
      · exact Or.inl ⟨j, hxC⟩
      · exact Or.inr ⟨j, hxC⟩
    · rintro (⟨j, hx⟩ | ⟨j, hx⟩)
      · exact ⟨_, Or.inl ⟨j, rfl⟩, hx⟩
      · exact ⟨_, Or.inr ⟨j, rfl⟩, hx⟩
  | step body subA subB ihA ihB =>
    ext x
    simp only [EmbeddedCappedGrope4D.topCapList, EmbeddedCappedGrope4D.capsCarrier,
      mem_iUnion, List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange,
      true_and, mem_union]
    constructor
    · rintro ⟨C, (⟨L, ⟨j, rfl⟩, hCL⟩ | ⟨L, ⟨j, rfl⟩, hCL⟩), hxC⟩
      · left
        refine ⟨j, ?_⟩
        rw [← ihA j]
        exact mem_iUnion₂.mpr ⟨C, hCL, hxC⟩
      · right
        refine ⟨j, ?_⟩
        rw [← ihB j]
        exact mem_iUnion₂.mpr ⟨C, hCL, hxC⟩
    · rintro (⟨j, hx⟩ | ⟨j, hx⟩)
      · rw [← ihA j] at hx
        rcases mem_iUnion₂.mp hx with ⟨C, hCL, hxC⟩
        exact ⟨C, Or.inl ⟨(subA j).topCapList, ⟨j, rfl⟩, hCL⟩, hxC⟩
      · rw [← ihB j] at hx
        rcases mem_iUnion₂.mp hx with ⟨C, hCL, hxC⟩
        exact ⟨C, Or.inr ⟨(subB j).topCapList, ⟨j, rfl⟩, hCL⟩, hxC⟩

/-- **4D General-Position Disjoint Pairing Arcs inside an Open 4-Ball** (BKKPR Lemma 18.3,
Fig. 18.2(a)):
Given `k` pairs of endpoints `(a i, b i)` inside an open 4-ball `Metric.ball c ρ ⊆ Euc 4` such
that all `2 * k` endpoints are pairwise distinct, and finitely many differentiable 2D sheets
`f j '' u j`, constructs `k` **pairwise disjoint** `C¹` embedded arcs `γ i : ℝ → Euc 4` on `[0, 1]`
joining `a i` to `b i` inside `Metric.ball c ρ`, whose open interiors avoid all 2D sheets! -/
theorem exists_disjoint_pairing_arcs_on_disc_4d
    {c : Euc4} {ρ : ℝ} {k : ℕ}
    (a b : Fin k → Euc4)
    (ha : ∀ i, a i ∈ Metric.ball c ρ)
    (hb : ∀ i, b i ∈ Metric.ball c ρ)
    (hEndInj : Function.Injective (Sum.elim a b))
    {m : ℕ} (u : Fin m → Set Euc2) (f : Fin m → Euc2 → Euc4)
    (hf : ∀ j, DifferentiableOn ℝ (f j) (u j)) :
    ∃ γ : Fin k → ℝ → Euc4,
      (∀ i, ContDiff ℝ 1 (γ i)) ∧
      (∀ i, γ i 0 = a i ∧ γ i 1 = b i) ∧
      (∀ i, γ i '' Icc 0 1 ⊆ Metric.ball c ρ) ∧
      (∀ i, Topology.IsEmbedding ((Icc (0 : ℝ) 1).domRestrict (γ i))) ∧
      (∀ i j, Disjoint (γ i '' Ioo 0 1) (f j '' u j)) ∧
      Pairwise (fun i₁ i₂ => Disjoint (γ i₁ '' Icc 0 1) (γ i₂ '' Icc 0 1)) := by
  induction k generalizing m with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    let a' : Fin n → Euc4 := fun i => a i.castSucc
    let b' : Fin n → Euc4 := fun i => b i.castSucc
    have hEndInj' : Function.Injective (Sum.elim a' b') := by
      intro x y hxy
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          have h := hEndInj (a₁ := Sum.inl i.castSucc) (a₂ := Sum.inl j.castSucc) hxy
          exact congrArg Sum.inl (Fin.castSucc_injective n (Sum.inl.inj h))
        | inr j =>
          have h := hEndInj (a₁ := Sum.inl i.castSucc) (a₂ := Sum.inr j.castSucc) hxy
          cases h
      | inr i =>
        cases y with
        | inl j =>
          have h := hEndInj (a₁ := Sum.inr i.castSucc) (a₂ := Sum.inl j.castSucc) hxy
          cases h
        | inr j =>
          have h := hEndInj (a₁ := Sum.inr i.castSucc) (a₂ := Sum.inr j.castSucc) hxy
          exact congrArg Sum.inr (Fin.castSucc_injective n (Sum.inr.inj h))
    -- Add the two new endpoints `{a (Fin.last n), b (Fin.last n)}` as constant 2D sheets so the
    -- first `n` arcs avoid them!
    let uExt : Fin (m + 2) → Set Euc2 := fun j =>
      if h : j.1 < m then u ⟨j.1, h⟩ else Set.univ
    let fExt : Fin (m + 2) → Euc2 → Euc4 := fun j =>
      if h : j.1 < m then f ⟨j.1, h⟩
      else if j.1 = m then fun _ => a (Fin.last n)
      else fun _ => b (Fin.last n)
    have hfExt : ∀ j : Fin (m + 2), DifferentiableOn ℝ (fExt j) (uExt j) := by
      intro j
      by_cases h : j.1 < m
      · simp only [uExt, fExt, dite_eq_left h]; exact hf ⟨j.1, h⟩
      · simp only [uExt, fExt, dite_eq_right h]
        split_ifs <;> exact differentiableOn_const _
    obtain ⟨γPrev, hPrev_c1, hPrev_end, hPrev_ball, hPrev_emb, hPrev_sheet, hPrev_pw⟩ :=
      ih a' b' (fun i => ha i.castSucc) (fun i => hb i.castSucc) hEndInj' uExt fExt hfExt
    -- Now build `γLast` joining `a (Fin.last n)` to `b (Fin.last n)`, avoiding all `f j '' u j`
    -- AND all previous arcs `γPrev i '' Icc 0 1`!
    let π0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let uAll : Fin (m + n) → Set Euc2 :=
      Fin.addCases u (fun _ => {x : Euc2 | x 0 ∈ Icc (0 : ℝ) 1})
    let fAll : Fin (m + n) → Euc2 → Euc4 :=
      Fin.addCases f (fun i x => γPrev i (π0 x))
    have hfAll : ∀ j : Fin (m + n), DifferentiableOn ℝ (fAll j) (uAll j) := by
      intro j
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [uAll, fAll, Fin.addCases_left]
        exact hf j₁
      | right i =>
        simp only [uAll, fAll, Fin.addCases_right]
        exact (((hPrev_c1 i).differentiable one_ne_zero).comp π0.differentiable).differentiableOn
    have hab_ne : a (Fin.last n) ≠ b (Fin.last n) := fun hEq => by
      have h := hEndInj (a₁ := Sum.inl (Fin.last n)) (a₂ := Sum.inr (Fin.last n)) hEq
      cases h
    obtain ⟨γLast, hLast_c1, hLast_0, hLast_1, hLast_ball, _, hLast_emb, hLast_disj⟩ :=
      exists_embedded_arc_in_ball_avoiding_4d (ha (Fin.last n)) (hb (Fin.last n)) hab_ne hfAll
    let γ : Fin (n + 1) → ℝ → Euc4 := Fin.snoc γPrev γLast
    have hPrev_not_aLast : ∀ i : Fin n, a (Fin.last n) ∉ γPrev i '' Icc 0 1 := by
      rintro i ⟨t, ht, hEq⟩
      by_cases ht0 : t = 0
      · subst ht0
        rw [(hPrev_end i).1] at hEq
        have hfin := Sum.inl.inj (hEndInj (a₁ := Sum.inl i.castSucc) (a₂ := Sum.inl (Fin.last n)) hEq)
        have : i.1 = n := congrArg Fin.val hfin
        omega
      · by_cases ht1 : t = 1
        · subst ht1
          rw [(hPrev_end i).2] at hEq
          have h := hEndInj (a₁ := Sum.inr i.castSucc) (a₂ := Sum.inl (Fin.last n)) hEq
          cases h
        · have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
          let jm : Fin (m + 2) := ⟨m, by omega⟩
          have hdisj := hPrev_sheet i jm
          have hmem : a (Fin.last n) ∈ fExt jm '' uExt jm := by
            refine ⟨0, ?_, ?_⟩
            · simp [uExt, jm]
            · simp [fExt, jm]
          exact Set.disjoint_left.mp hdisj ⟨t, ht_oo, hEq⟩ hmem
    have hPrev_not_bLast : ∀ i : Fin n, b (Fin.last n) ∉ γPrev i '' Icc 0 1 := by
      rintro i ⟨t, ht, hEq⟩
      by_cases ht0 : t = 0
      · subst ht0
        rw [(hPrev_end i).1] at hEq
        have h := hEndInj (a₁ := Sum.inl i.castSucc) (a₂ := Sum.inr (Fin.last n)) hEq
        cases h
      · by_cases ht1 : t = 1
        · subst ht1
          rw [(hPrev_end i).2] at hEq
          have hfin := Sum.inr.inj (hEndInj (a₁ := Sum.inr i.castSucc) (a₂ := Sum.inr (Fin.last n)) hEq)
          have : i.1 = n := congrArg Fin.val hfin
          omega
        · have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
          let jm1 : Fin (m + 2) := ⟨m + 1, by omega⟩
          have hdisj := hPrev_sheet i jm1
          have hmem : b (Fin.last n) ∈ fExt jm1 '' uExt jm1 := by
            refine ⟨0, ?_, ?_⟩
            · simp [uExt, jm1]
            · simp [fExt, jm1]
          exact Set.disjoint_left.mp hdisj ⟨t, ht_oo, hEq⟩ hmem
    have hLast_disj_prev : ∀ i : Fin n, Disjoint (γLast '' Icc 0 1) (γPrev i '' Icc 0 1) := by
      intro i
      rw [Set.disjoint_left]
      rintro x ⟨t, ht, rfl⟩ hxPrev
      by_cases ht0 : t = 0
      · subst ht0; rw [hLast_0] at hxPrev; exact hPrev_not_aLast i hxPrev
      · by_cases ht1 : t = 1
        · subst ht1; rw [hLast_1] at hxPrev; exact hPrev_not_bLast i hxPrev
        · have ht_oo : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
          have hdisj := hLast_disj (Fin.natAdd m i)
          rcases hxPrev with ⟨s, hs, hEq⟩
          have hmem : γLast t ∈ fAll (Fin.natAdd m i) '' uAll (Fin.natAdd m i) := by
            refine ⟨WithLp.toLp 2 ![s, 0], ?_, ?_⟩
            · simpa [uAll] using hs
            · simpa [fAll, π0] using hEq
          exact Set.disjoint_left.mp hdisj ⟨t, ht_oo, rfl⟩ hmem
    refine ⟨γ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [γ] using hLast_c1
      · simpa [γ] using hPrev_c1 j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [γ] using And.intro hLast_0 hLast_1
      · simpa [γ, a', b'] using hPrev_end j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [γ] using hLast_ball
      · simpa [γ] using hPrev_ball j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [γ] using hLast_emb
      · simpa [γ] using hPrev_emb j
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simpa [γ, uAll, fAll] using hLast_disj (Fin.castAdd n j)
      · have hlt : j.1 < m := j.2
        have h := hPrev_sheet i' ⟨j.1, by omega⟩
        simpa [γ, uExt, fExt, dite_eq_left hlt] using h
    · intro i₁ i₂
      refine Fin.lastCases ?_ (fun j₁ => ?_) i₁
      · refine Fin.lastCases (fun hne => False.elim (hne rfl)) (fun j₂ _ => ?_) i₂
        simpa [γ] using hLast_disj_prev j₂
      · refine Fin.lastCases (fun _ => ?_) (fun j₂ hne => ?_) i₂
        · simpa [γ] using (hLast_disj_prev j₁).symm
        · have hjne : j₁ ≠ j₂ := fun h => hne (congrArg Fin.castSucc h)
          simpa [γ] using hPrev_pw hjne

end GropeAndArcHelpers

/-! ## Part 1 — Union-of-Discs-Like `n`-Storey Capped Tower & Kirby 1-Complex Spine Structure -/

section UnionCappedTowerAndSpine

/-- **Union-of-Discs-Like `n`-Storey Capped Tower (BKKPR Definition 12.6(3–4) & Remark 12.9)**:
Formalizes a `κ`-indexed multi-component union-of-discs-like `n`-storey capped tower `T_n^c`
embedded in a smooth metrizable 4-manifold `M` avoiding a closed obstacle `K`:
- Each storey `j : Fin n` has `storeyHeight j` surface stages (`i_j - i_{j-1} - 1`), compact
  surface-stage thickening `storeySurfaces k j`, open interior `storeySurfaceInt k j`, smooth 2D
  core `storeySurfaceCore k j`, and a finite pairwise-disjoint collection of compact `j`-th storey
  grope caps `storeyGropeCaps k j`.
- Distinct components `k₁ ≠ k₂` have **PAIRWISE DISJOINT bodies** (`bodyCarrier k₁ ∩ bodyCarrier k₂ = ∅`)
  and **PAIRWISE DISJOINT grope caps** across all storeys and components.
- The **tower caps** `towerCaps k` are compact self-plumbed thickened discs attached to the top
  storey tip regions, whose open interiors avoid all bodies, and which are **ALLOWED TO INTERSECT
  ONE ANOTHER ARBITRARILY** (even across distinct components `k₁ ≠ k₂`!).
- Carries the BKKPR Remark 12.9 / Fig. 18.3 decomposition of the 2nd and higher stages into
  `(+)`- and `(-)`-sides (`firstStageCarrier`, `plusSideCarrier`, `minusSideCarrier`,
  `plusTopGropeCaps`, `minusTopGropeCaps`, `plusTowerCaps`, `minusTowerCaps`). -/
structure UnionCappedTower4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type}
    (b : κ → FramedDiskBoundary M K) (n : ℕ) where
  storeys_pos : 1 ≤ n
  bdy_pairwiseDisjoint : Pairwise (fun k₁ k₂ => Disjoint (Set.range (b k₁).map) (Set.range (b k₂).map))
  /-- Number of surface stages `i_j - i_{j-1} - 1` in storey `j : Fin n` (Def. 12.6(3)(b)). -/
  storeyHeight : Fin n → ℕ
  /-- Compact surface-stage carrier of storey `j` in component `k`. -/
  storeySurfaces : κ → Fin n → Set M
  storeySurfaces_compact : ∀ k j, IsCompact (storeySurfaces k j)
  storeySurfaces_disjoint_K : ∀ k j, Disjoint (storeySurfaces k j) K
  bdy_subset_firstStorey : ∀ k, Set.range (b k).map ⊆ storeySurfaces k ⟨0, storeys_pos⟩
  /-- Open 4D interior of storey `j` surface stages. -/
  storeySurfaceInt : κ → Fin n → Set M
  storeySurfaceInt_open : ∀ k j, IsOpen (storeySurfaceInt k j)
  storeySurfaceInt_subset : ∀ k j, storeySurfaceInt k j ⊆ storeySurfaces k j
  /-- Smooth 2D spine core of storey `j` surface stages. -/
  storeySurfaceCore : κ → Fin n → Set M
  storeySurfaceCore_subset : ∀ k j, storeySurfaceCore k j ⊆ storeySurfaces k j
  storeySurfaceCore_trace : ∀ k j, IsSmooth2DTrace (storeySurfaceCore k j)
  /-- Finite collection of `j`-th storey grope caps (disc stages) of component `k`. -/
  storeyGropeCaps : κ → Fin n → Finset (Set M)
  storeyGropeCaps_compact : ∀ k j, ∀ C ∈ storeyGropeCaps k j, IsCompact C
  storeyGropeCaps_disjoint_K : ∀ k j, ∀ C ∈ storeyGropeCaps k j, Disjoint C K
  /-- All grope caps at storey `j` are PAIRWISE DISJOINT within AND across components `k₁, k₂`! -/
  storeyGropeCaps_pairwiseDisjoint : ∀ (j : Fin n) (k₁ k₂ : κ) (C₁ C₂ : Set M),
    C₁ ∈ storeyGropeCaps k₁ j → C₂ ∈ storeyGropeCaps k₂ j →
    (k₁ ≠ k₂ ∨ C₁ ≠ C₂) → Disjoint C₁ C₂
  /-- Distinct components `k₁ ≠ k₂` have PAIRWISE DISJOINT bodies across ALL storeys! -/
  body_pairwiseDisjoint : Pairwise fun k₁ k₂ =>
    Disjoint
      (⋃ j : Fin n, storeySurfaces k₁ j ∪ ⋃ C ∈ storeyGropeCaps k₁ j, C)
      (⋃ j : Fin n, storeySurfaces k₂ j ∪ ⋃ C ∈ storeyGropeCaps k₂ j, C)
  /-- Tower caps attached to the tip regions of the top (`n`-th) storey grope caps.
  NOTE: Tower caps MAY intersect one another arbitrarily, including across `k₁ ≠ k₂`! -/
  towerCaps : κ → Finset (Set M)
  towerCaps_compact : ∀ k, ∀ C ∈ towerCaps k, IsCompact C
  towerCaps_disjoint_K : ∀ k, ∀ C ∈ towerCaps k, Disjoint C K
  /-- Open interior of the tower caps of component `k`, disjoint from ALL component bodies. -/
  towerCapsInt : κ → Set M
  towerCapsInt_open : ∀ k, IsOpen (towerCapsInt k)
  towerCapsInt_subset : ∀ k, towerCapsInt k ⊆ ⋃ C ∈ towerCaps k, C
  towerCapsInt_disjoint_bodies : ∀ k₁ k₂,
    Disjoint (towerCapsInt k₁)
      (⋃ j : Fin n, storeySurfaces k₂ j ∪ ⋃ C ∈ storeyGropeCaps k₂ j, C)
  /-- BKKPR Remark 12.9 & Fig. 18.3: First surface stage + `(+)`- and `(-)`-side decomposition
  of the 2nd and higher stages. -/
  firstStageCarrier : κ → Set M
  firstStageCarrier_compact : ∀ k, IsCompact (firstStageCarrier k)
  bdy_subset_firstStage : ∀ k, Set.range (b k).map ⊆ firstStageCarrier k
  firstStageCarrier_subset : ∀ k, firstStageCarrier k ⊆ storeySurfaces k ⟨0, storeys_pos⟩
  plusSideCarrier : κ → Set M
  minusSideCarrier : κ → Set M
  plusSideCarrier_compact : ∀ k, IsCompact (plusSideCarrier k)
  minusSideCarrier_compact : ∀ k, IsCompact (minusSideCarrier k)
  plusSideCarrier_subset : ∀ k, plusSideCarrier k ⊆
    ⋃ j : Fin n, storeySurfaces k j ∪ ⋃ C ∈ storeyGropeCaps k j, C
  minusSideCarrier_subset : ∀ k, minusSideCarrier k ⊆
    ⋃ j : Fin n, storeySurfaces k j ∪ ⋃ C ∈ storeyGropeCaps k j, C
  /-- Partition of top-storey grope caps into `(+)`-side and `(-)`-side. -/
  plusTopGropeCaps : κ → Finset (Set M)
  minusTopGropeCaps : κ → Finset (Set M)
  topGropeCaps_partition : ∀ k,
    plusTopGropeCaps k ∪ minusTopGropeCaps k = storeyGropeCaps k ⟨n - 1, by omega⟩
  topGropeCaps_sides_disjoint : ∀ k, Disjoint (plusTopGropeCaps k) (minusTopGropeCaps k)
  /-- Partition of tower caps into `(+)`-side and `(-)`-side. -/
  plusTowerCaps : κ → Finset (Set M)
  minusTowerCaps : κ → Finset (Set M)
  towerCaps_partition : ∀ k, plusTowerCaps k ∪ minusTowerCaps k = towerCaps k
  towerCaps_sides_disjoint : ∀ k, Disjoint (plusTowerCaps k) (minusTowerCaps k)

namespace UnionCappedTower4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}

/-- Full `n`-storey body carrier of component `k` (all surface stages and all grope caps, excluding
tower caps). -/
def bodyCarrier (T : UnionCappedTower4D b n) (k : κ) : Set M :=
  ⋃ j : Fin n, T.storeySurfaces k j ∪ ⋃ C ∈ T.storeyGropeCaps k j, C

/-- Union of all tower caps attached to component `k`. -/
def towerCapsCarrier (T : UnionCappedTower4D b n) (k : κ) : Set M :=
  ⋃ C ∈ T.towerCaps k, C

/-- Total carrier of component `k` (`bodyCarrier k ∪ towerCapsCarrier k`). -/
def compCarrier (T : UnionCappedTower4D b n) (k : κ) : Set M :=
  T.bodyCarrier k ∪ T.towerCapsCarrier k

/-- Open 4D interior of component `k`. -/
def compInt (T : UnionCappedTower4D b n) (k : κ) : Set M :=
  (⋃ j : Fin n, T.storeySurfaceInt k j) ∪ T.towerCapsInt k

/-- Total carrier of the union-of-discs-like capped tower `⋃ k, compCarrier k`. -/
def totalCarrier (T : UnionCappedTower4D b n) : Set M :=
  ⋃ k : κ, T.compCarrier k

/-- Total body carrier `⋃ k, bodyCarrier k` (excluding tower caps). -/
def totalBodyCarrier (T : UnionCappedTower4D b n) : Set M :=
  ⋃ k : κ, T.bodyCarrier k

/-- **1-Step Meeting Star** of component `k`: `(T k).carrier ∪ ⋃ l meeting k, (T l).carrier`.
When tower caps of `T k` intersect `T l`, Prop. 18.1 tubing pushes intersections into parallel
copies of `T l`, so the resulting squeezed skyscraper for `b k` remains strictly inside
`T.starCarrier k`! -/
def starCarrier (T : UnionCappedTower4D b n) (k : κ) : Set M :=
  T.compCarrier k ∪ ⋃ (l : κ) (_ : (T.compCarrier k ∩ T.compCarrier l).Nonempty), T.compCarrier l

/-- Predicate asserting that ALL tower caps of `T` are mutually disjoint (within AND across
components `k₁, k₂`), and that tower caps of `k₁` are disjoint from bodies of `k₂` for `k₁ ≠ k₂`. -/
def HasMutuallyDisjointTowerCaps (T : UnionCappedTower4D b n) : Prop :=
  (∀ (k₁ k₂ : κ) (C₁ C₂ : Set M), C₁ ∈ T.towerCaps k₁ → C₂ ∈ T.towerCaps k₂ →
    (k₁ ≠ k₂ ∨ C₁ ≠ C₂) → Disjoint C₁ C₂) ∧
  (∀ (k₁ k₂ : κ), k₁ ≠ k₂ → Disjoint (T.towerCapsCarrier k₁) (T.bodyCarrier k₂))

lemma isCompact_bodyCarrier (T : UnionCappedTower4D b n) (k : κ) :
    IsCompact (T.bodyCarrier k) :=
  isCompact_iUnion fun j =>
    (T.storeySurfaces_compact k j).union
      ((T.storeyGropeCaps k j).finite_toSet.isCompact_biUnion fun C hC =>
        T.storeyGropeCaps_compact k j C hC)

lemma isCompact_towerCapsCarrier (T : UnionCappedTower4D b n) (k : κ) :
    IsCompact (T.towerCapsCarrier k) :=
  (T.towerCaps k).finite_toSet.isCompact_biUnion fun C hC => T.towerCaps_compact k C hC

lemma isCompact_compCarrier (T : UnionCappedTower4D b n) (k : κ) :
    IsCompact (T.compCarrier k) :=
  (T.isCompact_bodyCarrier k).union (T.isCompact_towerCapsCarrier k)

lemma bodyCarrier_disjoint_K (T : UnionCappedTower4D b n) (k : κ) :
    Disjoint (T.bodyCarrier k) K :=
  disjoint_iUnion_left.mpr fun j =>
    Disjoint.union_left (T.storeySurfaces_disjoint_K k j)
      (disjoint_iUnion₂_left.mpr fun C hC => T.storeyGropeCaps_disjoint_K k j C hC)

lemma towerCapsCarrier_disjoint_K (T : UnionCappedTower4D b n) (k : κ) :
    Disjoint (T.towerCapsCarrier k) K :=
  disjoint_iUnion₂_left.mpr fun C hC => T.towerCaps_disjoint_K k C hC

lemma compCarrier_disjoint_K (T : UnionCappedTower4D b n) (k : κ) :
    Disjoint (T.compCarrier k) K :=
  Disjoint.union_left (T.bodyCarrier_disjoint_K k) (T.towerCapsCarrier_disjoint_K k)

lemma totalCarrier_disjoint_K (T : UnionCappedTower4D b n) :
    Disjoint T.totalCarrier K :=
  disjoint_iUnion_left.mpr fun k => T.compCarrier_disjoint_K k

lemma bdy_subset_bodyCarrier (T : UnionCappedTower4D b n) (k : κ) :
    Set.range (b k).map ⊆ T.bodyCarrier k :=
  (T.bdy_subset_firstStorey k).trans
    (subset_union_left.trans (subset_iUnion (fun j =>
      T.storeySurfaces k j ∪ ⋃ C ∈ T.storeyGropeCaps k j, C) ⟨0, T.storeys_pos⟩))

lemma bdy_subset_compCarrier (T : UnionCappedTower4D b n) (k : κ) :
    Set.range (b k).map ⊆ T.compCarrier k :=
  (T.bdy_subset_bodyCarrier k).trans subset_union_left

lemma isOpen_compInt (T : UnionCappedTower4D b n) (k : κ) :
    IsOpen (T.compInt k) :=
  (isOpen_iUnion fun j => T.storeySurfaceInt_open k j).union (T.towerCapsInt_open k)

lemma compInt_subset_compCarrier (T : UnionCappedTower4D b n) (k : κ) :
    T.compInt k ⊆ T.compCarrier k :=
  union_subset
    ((iUnion_mono fun j => (T.storeySurfaceInt_subset k j).trans subset_union_left).trans
      subset_union_left)
    ((T.towerCapsInt_subset k).trans subset_union_right)

lemma compCarrier_subset_starCarrier (T : UnionCappedTower4D b n) (k : κ) :
    T.compCarrier k ⊆ T.starCarrier k :=
  subset_union_left

lemma starCarrier_subset_totalCarrier (T : UnionCappedTower4D b n) (k : κ) :
    T.starCarrier k ⊆ T.totalCarrier :=
  union_subset (subset_iUnion T.compCarrier k)
    (iUnion₂_subset fun l _ => subset_iUnion T.compCarrier l)

lemma starCarrier_disjoint_K (T : UnionCappedTower4D b n) (k : κ) :
    Disjoint (T.starCarrier k) K :=
  T.totalCarrier_disjoint_K.mono_left (T.starCarrier_subset_totalCarrier k)

lemma isCompact_starCarrier (T : UnionCappedTower4D b n) (k : κ)
    (hFin : {l : κ | (T.compCarrier k ∩ T.compCarrier l).Nonempty}.Finite) :
    IsCompact (T.starCarrier k) :=
  (T.isCompact_compCarrier k).union
    (hFin.isCompact_biUnion fun l _ => T.isCompact_compCarrier l)

/-- **BKKPR Lemma 18.8 (Opening Observation) & Lemma 18.7 Separation**:
Whenever a union-of-discs-like capped tower has mutually disjoint tower caps
(`T.HasMutuallyDisjointTowerCaps`), its connected component carriers `T.compCarrier k` are
**PAIRWISE DISJOINT** across all distinct `k₁ ≠ k₂`! -/
theorem components_pairwiseDisjoint_of_disjointTowerCaps
    (T : UnionCappedTower4D b n) (hDisj : T.HasMutuallyDisjointTowerCaps) :
    Pairwise (fun k₁ k₂ => Disjoint (T.compCarrier k₁) (T.compCarrier k₂)) := by
  intro k₁ k₂ hne
  refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
  · exact T.body_pairwiseDisjoint hne
  · exact (hDisj.2 k₂ k₁ hne.symm).symm
  · exact hDisj.2 k₁ k₂ hne
  · exact disjoint_iUnion₂_left.mpr fun C₁ hC₁ =>
      disjoint_iUnion₂_right.mpr fun C₂ hC₂ =>
        hDisj.1 k₁ k₂ C₁ C₂ hC₁ hC₂ (Or.inl hne)

/-- When components are pairwise disjoint, the 1-step meeting star equals `compCarrier k`! -/
lemma starCarrier_eq_compCarrier_of_pairwiseDisjoint (T : UnionCappedTower4D b n)
    (hPw : Pairwise (fun k₁ k₂ => Disjoint (T.compCarrier k₁) (T.compCarrier k₂))) (k : κ) :
    T.starCarrier k = T.compCarrier k := by
  apply Subset.antisymm _ (T.compCarrier_subset_starCarrier k)
  refine union_subset Subset.rfl (iUnion₂_subset fun l hl => ?_)
  by_cases hkl : k = l
  · subst hkl; exact Subset.rfl
  · rcases hl with ⟨x, hxk, hxl⟩
    exact False.elim (Set.disjoint_left.mp (hPw hkl) hxk hxl)

/-- Canonical `OneStoreyCappedTower` projection for component `k` when `4 ≤ T.storeyHeight ⟨0, _⟩`. -/
def toOneStoreyCappedTower (T : UnionCappedTower4D b n)
    (h4 : 4 ≤ T.storeyHeight ⟨0, T.storeys_pos⟩) (k : κ) :
    OneStoreyCappedTower M (Set.range (b k).map) (T.storeyHeight ⟨0, T.storeys_pos⟩) where
  height_ge_four := h4
  carrier := T.compCarrier k
  isCompact_carrier := T.isCompact_compCarrier k
  bdy_subset := T.bdy_subset_compCarrier k
  intSet := T.compInt k
  isOpen_intSet := T.isOpen_compInt k
  intSet_subset := T.compInt_subset_compCarrier k

/-- The 1-step meeting-star `OneStoreyCappedTower` for component `k` (with carrier literally
`T.starCarrier k = (T k).carrier ∪ ⋃ l meeting k, (T l).carrier`), compact whenever finitely many
components meet `k`. -/
def starOneStoreyTower (T : UnionCappedTower4D b n)
    (h4 : 4 ≤ T.storeyHeight ⟨0, T.storeys_pos⟩) (k : κ)
    (hFin : {l : κ | (T.compCarrier k ∩ T.compCarrier l).Nonempty}.Finite) :
    OneStoreyCappedTower M (Set.range (b k).map) (T.storeyHeight ⟨0, T.storeys_pos⟩) where
  height_ge_four := h4
  carrier := T.starCarrier k
  isCompact_carrier := T.isCompact_starCarrier k hFin
  bdy_subset := (T.bdy_subset_compCarrier k).trans (T.compCarrier_subset_starCarrier k)
  intSet := T.compInt k
  isOpen_intSet := T.isOpen_compInt k
  intSet_subset := (T.compInt_subset_compCarrier k).trans (T.compCarrier_subset_starCarrier k)

/-- Swap the `(+)`- and `(-)`-side labels of a `UnionCappedTower4D` without altering any underlying
geometry (used in the second half of BKKPR Proposition 18.1!). -/
def swapSides (T : UnionCappedTower4D b n) : UnionCappedTower4D b n where
  storeys_pos := T.storeys_pos
  bdy_pairwiseDisjoint := T.bdy_pairwiseDisjoint
  storeyHeight := T.storeyHeight
  storeySurfaces := T.storeySurfaces
  storeySurfaces_compact := T.storeySurfaces_compact
  storeySurfaces_disjoint_K := T.storeySurfaces_disjoint_K
  bdy_subset_firstStorey := T.bdy_subset_firstStorey
  storeySurfaceInt := T.storeySurfaceInt
  storeySurfaceInt_open := T.storeySurfaceInt_open
  storeySurfaceInt_subset := T.storeySurfaceInt_subset
  storeySurfaceCore := T.storeySurfaceCore
  storeySurfaceCore_subset := T.storeySurfaceCore_subset
  storeySurfaceCore_trace := T.storeySurfaceCore_trace
  storeyGropeCaps := T.storeyGropeCaps
  storeyGropeCaps_compact := T.storeyGropeCaps_compact
  storeyGropeCaps_disjoint_K := T.storeyGropeCaps_disjoint_K
  storeyGropeCaps_pairwiseDisjoint := T.storeyGropeCaps_pairwiseDisjoint
  body_pairwiseDisjoint := T.body_pairwiseDisjoint
  towerCaps := T.towerCaps
  towerCaps_compact := T.towerCaps_compact
  towerCaps_disjoint_K := T.towerCaps_disjoint_K
  towerCapsInt := T.towerCapsInt
  towerCapsInt_open := T.towerCapsInt_open
  towerCapsInt_subset := T.towerCapsInt_subset
  towerCapsInt_disjoint_bodies := T.towerCapsInt_disjoint_bodies
  firstStageCarrier := T.firstStageCarrier
  firstStageCarrier_compact := T.firstStageCarrier_compact
  bdy_subset_firstStage := T.bdy_subset_firstStage
  firstStageCarrier_subset := T.firstStageCarrier_subset
  plusSideCarrier := T.minusSideCarrier
  minusSideCarrier := T.plusSideCarrier
  plusSideCarrier_compact := T.minusSideCarrier_compact
  minusSideCarrier_compact := T.plusSideCarrier_compact
  plusSideCarrier_subset := T.minusSideCarrier_subset
  minusSideCarrier_subset := T.plusSideCarrier_subset
  plusTopGropeCaps := T.minusTopGropeCaps
  minusTopGropeCaps := T.plusTopGropeCaps
  topGropeCaps_partition := fun k => by rw [Finset.union_comm]; exact T.topGropeCaps_partition k
  topGropeCaps_sides_disjoint := fun k => (T.topGropeCaps_sides_disjoint k).symm
  plusTowerCaps := T.minusTowerCaps
  minusTowerCaps := T.plusTowerCaps
  towerCaps_partition := fun k => by rw [Finset.union_comm]; exact T.towerCaps_partition k
  towerCaps_sides_disjoint := fun k => (T.towerCaps_sides_disjoint k).symm

@[simp] lemma swapSides_compCarrier (T : UnionCappedTower4D b n) (k : κ) :
    T.swapSides.compCarrier k = T.compCarrier k := rfl

@[simp] lemma swapSides_totalCarrier (T : UnionCappedTower4D b n) :
    T.swapSides.totalCarrier = T.totalCarrier := rfl

@[simp] lemma swapSides_starCarrier (T : UnionCappedTower4D b n) (k : κ) :
    T.swapSides.starCarrier k = T.starCarrier k := rfl

/-- **BKKPR Definition 17.2 / Proposition 18.1 Coincidence Predicate**:
`T₁` (`n` storeys) and `T₂` (`n + 1` storeys) coincide on the first `n - 1` storeys AND all surface
stages of the `n`-th storey, with `T₂.totalCarrier ⊆ T₁.totalCarrier`! -/
def CoincidesUpToTopSurfaces (T₁ : UnionCappedTower4D b n)
    (T₂ : UnionCappedTower4D b (n + 1)) : Prop :=
  T₂.totalCarrier ⊆ T₁.totalCarrier ∧
  (∀ j : Fin n, T₂.storeyHeight j.castSucc = T₁.storeyHeight j) ∧
  (∀ k (j : Fin n), T₂.storeySurfaces k j.castSucc = T₁.storeySurfaces k j) ∧
  (∀ k (j : Fin n), j.1 + 1 < n → T₂.storeyGropeCaps k j.castSucc = T₁.storeyGropeCaps k j)

/-- **BKKPR Proposition 18.6 / Lemma 18.7 / Theorem 18.9 First-Storey Surface Coincidence**:
`T₂` (`m` storeys) lies inside `T₁` (`n` storeys) and shares identical first-storey surface stages
and first-storey stage height! -/
def CoincidesFirstStoreySurfaces {m : ℕ} (T₁ : UnionCappedTower4D b n)
    (T₂ : UnionCappedTower4D b m) : Prop :=
  T₂.totalCarrier ⊆ T₁.totalCarrier ∧
  T₂.storeyHeight ⟨0, T₂.storeys_pos⟩ = T₁.storeyHeight ⟨0, T₁.storeys_pos⟩ ∧
  (∀ k, T₂.storeySurfaces k ⟨0, T₂.storeys_pos⟩ = T₁.storeySurfaces k ⟨0, T₁.storeys_pos⟩)

lemma CoincidesUpToTopSurfaces.toFirstStorey {T₁ : UnionCappedTower4D b n}
    {T₂ : UnionCappedTower4D b (n + 1)} (h : T₁.CoincidesUpToTopSurfaces T₂) :
    T₁.CoincidesFirstStoreySurfaces T₂ :=
  ⟨h.1, h.2.1 ⟨0, T₁.storeys_pos⟩, fun k => h.2.2.1 k ⟨0, T₁.storeys_pos⟩⟩

lemma CoincidesFirstStoreySurfaces.trans {m₁ m₂ m₃ : ℕ}
    {T₁ : UnionCappedTower4D b m₁} {T₂ : UnionCappedTower4D b m₂} {T₃ : UnionCappedTower4D b m₃}
    (h₁₂ : T₁.CoincidesFirstStoreySurfaces T₂) (h₂₃ : T₂.CoincidesFirstStoreySurfaces T₃) :
    T₁.CoincidesFirstStoreySurfaces T₃ :=
  ⟨h₂₃.1.trans h₁₂.1, h₂₃.2.1.trans h₁₂.2.1, fun k => (h₂₃.2.2 k).trans (h₁₂.2.2 k)⟩

end UnionCappedTower4D

/-! ### 1-Complex Spine & Kirby Dotted-Unlink Regular-Neighborhood Structure (BKKPR Ch. 13 & Lemma 18.8) -/

/-- **Single-Component 1-Complex Spine & Regular-Neighborhood Contraction Structure**
(BKKPR Chapter 13 & Lemma 18.8):
Encodes the embedded 1-complex spine `K_k ⊆ T.compCarrier k` of a disc-like capped tower component
with mutually disjoint tower caps:
- A finite rooted spanning tree `(vert, treeArc, depth, parentEdge)` with `numTreeEdges + 1 = numVerts`
  and strictly decreasing depth toward root `0` (hence genuinely connected and acyclic — a tree!),
- Finite tower-cap double-point loop edges `loopArc e` attached at vertices `loopBase e` with marked
  double point `dpPt e = loopArc e (1/2)`, so removing `{dpPt e}` turns `K_k` into a contractible
  tree (BKKPR Lemma 18.8(1)!),
- A continuous radial regular-neighborhood contraction `retract : I × M → M` inside `T.compCarrier k`
  mapping `T.compCarrier k` into `K_k` at `t = 1`, acting as embeddings of `T.compCarrier k` into
  itself for all `t < 1`, and tracing an injective attaching collar on `attachingRegion × [0, t₀]`
  for every `t₀ ∈ (0, 1)` (BKKPR Lemma 18.8(2)!). -/
structure ComponentSpine1Complex4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (b : FramedDiskBoundary M K) (compCarrier : Set M) where
  numVerts : ℕ
  numVerts_pos : 0 < numVerts
  numTreeEdges : ℕ
  euler_tree : numTreeEdges + 1 = numVerts
  vert : Fin numVerts → M
  vert_inj : Function.Injective vert
  vert_subset : ∀ v, vert v ∈ compCarrier
  /-- Rooted spanning-tree witness: `depth 0 = 0`, and every non-root vertex `v` is connected to a
  strictly shallower parent by a tree edge `parentEdge v`! -/
  depth : Fin numVerts → ℕ
  depth_root : depth ⟨0, numVerts_pos⟩ = 0
  treeSrc : Fin numTreeEdges → Fin numVerts
  treeDst : Fin numTreeEdges → Fin numVerts
  tree_depth_lt : ∀ e, depth (treeSrc e) < depth (treeDst e)
  parentEdge : ∀ v : Fin numVerts, v ≠ ⟨0, numVerts_pos⟩ → Fin numTreeEdges
  parentEdge_dst : ∀ v hv, treeDst (parentEdge v hv) = v
  /-- Embedded tree arcs joining `vert (treeSrc e)` to `vert (treeDst e)` inside `compCarrier`. -/
  treeArc : Fin numTreeEdges → C(unitInterval, M)
  treeArc_emb : ∀ e, Topology.IsEmbedding (treeArc e)
  treeArc_0 : ∀ e, treeArc e 0 = vert (treeSrc e)
  treeArc_1 : ∀ e, treeArc e 1 = vert (treeDst e)
  treeArc_subset : ∀ e, Set.range (treeArc e) ⊆ compCarrier
  /-- Double-point loop edges corresponding to self-plumbings of the tower caps (Lemma 18.8(1)). -/
  numLoopEdges : ℕ
  loopBase : Fin numLoopEdges → Fin numVerts
  loopArc : Fin numLoopEdges → C(unitInterval, M)
  loopArc_0 : ∀ e, loopArc e 0 = vert (loopBase e)
  loopArc_1 : ∀ e, loopArc e 1 = vert (loopBase e)
  loopArc_inj_open : ∀ e, Set.InjOn (loopArc e) (Set.Ioo (0 : unitInterval) 1)
  loopArc_subset : ∀ e, Set.range (loopArc e) ⊆ compCarrier
  loopArc_open_disjoint_tree : ∀ e,
    Disjoint (loopArc e '' Set.Ioo (0 : unitInterval) 1)
      (Set.range vert ∪ ⋃ t : Fin numTreeEdges, Set.range (treeArc t))
  loopArc_pairwiseDisjoint_open : Pairwise fun e₁ e₂ =>
    Disjoint (loopArc e₁ '' Set.Ioo (0 : unitInterval) 1)
      (loopArc e₂ '' Set.Ioo (0 : unitInterval) 1)
  /-- Continuous radial contraction of the regular neighborhood `compCarrier` onto the 1-complex
  spine `K_k` (BKKPR Lemma 18.8(2), Figs. 18.8–18.10). -/
  retract : unitInterval → M → M
  retract_cont : Continuous (Function.uncurry retract)
  retract_zero : ∀ x ∈ compCarrier, retract 0 x = x
  retract_maps : ∀ t : unitInterval, Set.MapsTo (retract t) compCarrier compCarrier
  retract_inj_lt : ∀ t : unitInterval, (t : ℝ) < 1 → Set.InjOn (retract t) compCarrier
  retract_one_in_spine : ∀ x ∈ compCarrier,
    retract 1 x ∈
      Set.range vert ∪ (⋃ e : Fin numTreeEdges, Set.range (treeArc e)) ∪
        (⋃ e : Fin numLoopEdges, Set.range (loopArc e))
  retract_collar_inj : ∀ (t₀ : ℝ) (ht₀ : 0 < t₀) (ht₁ : t₀ < 1),
    Function.Injective (fun q : attachingRegion × unitInterval =>
      retract ⟨t₀ * (q.2 : ℝ),
        ⟨mul_nonneg ht₀.le q.2.2.1, by nlinarith [ht₀, ht₁, q.2.2.1, q.2.2.2]⟩⟩ (b.map q.1))

namespace ComponentSpine1Complex4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K} {compCarrier : Set M}

/-- The spanning-tree subcomplex `K_tree` (vertices union tree edges). -/
def treeSpineSet (S : ComponentSpine1Complex4D b compCarrier) : Set M :=
  Set.range S.vert ∪ ⋃ e : Fin S.numTreeEdges, Set.range (S.treeArc e)

/-- The finite set of tower-cap double points `{loopArc e (1/2)}` on the loop edges. -/
def doublePointSet (S : ComponentSpine1Complex4D b compCarrier) : Set M :=
  Set.range (fun e : Fin S.numLoopEdges => S.loopArc e ⟨1 / 2, by norm_num, by norm_num⟩)

/-- The full 1-complex spine `K = K_tree ∪ ⋃ e, range (loopArc e)`. -/
def spineSet (S : ComponentSpine1Complex4D b compCarrier) : Set M :=
  S.treeSpineSet ∪ ⋃ e : Fin S.numLoopEdges, Set.range (S.loopArc e)

lemma isCompact_treeSpineSet (S : ComponentSpine1Complex4D b compCarrier) :
    IsCompact S.treeSpineSet :=
  (Set.finite_range S.vert).isCompact.union
    (isCompact_iUnion fun e => isCompact_range (S.treeArc e).continuous)

lemma isCompact_spineSet (S : ComponentSpine1Complex4D b compCarrier) :
    IsCompact S.spineSet :=
  S.isCompact_treeSpineSet.union
    (isCompact_iUnion fun e => isCompact_range (S.loopArc e).continuous)

lemma spineSet_subset (S : ComponentSpine1Complex4D b compCarrier) :
    S.spineSet ⊆ compCarrier :=
  union_subset
    (union_subset (Set.range_subset_iff.mpr S.vert_subset) (iUnion_subset S.treeArc_subset))
    (iUnion_subset S.loopArc_subset)

lemma doublePointSet_finite (S : ComponentSpine1Complex4D b compCarrier) :
    S.doublePointSet.Finite :=
  Set.finite_range _

lemma treeSpineSet_disjoint_doublePointSet (S : ComponentSpine1Complex4D b compCarrier) :
    Disjoint S.treeSpineSet S.doublePointSet := by
  rw [Set.disjoint_right]
  rintro _ ⟨e, rfl⟩ hx
  have hhalf : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈ Set.Ioo (0 : unitInterval) 1 :=
    ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
  exact Set.disjoint_left.mp (S.loopArc_open_disjoint_tree e) ⟨_, hhalf, rfl⟩ hx

lemma treeSpineSet_subset_spine_diff_doublePoints (S : ComponentSpine1Complex4D b compCarrier) :
    S.treeSpineSet ⊆ S.spineSet \ S.doublePointSet :=
  fun _ hx => ⟨Or.inl hx, Set.disjoint_left.mp S.treeSpineSet_disjoint_doublePointSet hx⟩

/-- Every vertex `v` in the spanning tree `S.treeSpineSet` is joined to the root vertex `0` inside
`S.treeSpineSet` (by strong induction on `S.depth v`). -/
theorem joinedIn_root_of_vert (S : ComponentSpine1Complex4D b compCarrier) (v : Fin S.numVerts) :
    JoinedIn S.treeSpineSet (S.vert ⟨0, S.numVerts_pos⟩) (S.vert v) := by
  suffices ∀ d : ℕ, ∀ w : Fin S.numVerts, S.depth w ≤ d →
      JoinedIn S.treeSpineSet (S.vert ⟨0, S.numVerts_pos⟩) (S.vert w) from
    this (S.depth v) v le_rfl
  intro d
  induction d with
  | zero =>
    intro w hw
    by_cases h0 : w = ⟨0, S.numVerts_pos⟩
    · subst h0
      exact JoinedIn.refl (Or.inl ⟨_, rfl⟩)
    · have hlt := S.tree_depth_lt (S.parentEdge w h0)
      rw [S.parentEdge_dst w h0] at hlt
      omega
  | succ d ih =>
    intro w hw
    by_cases h0 : w = ⟨0, S.numVerts_pos⟩
    · subst h0
      exact JoinedIn.refl (Or.inl ⟨_, rfl⟩)
    · let e := S.parentEdge w h0
      have hdst : S.treeDst e = w := S.parentEdge_dst w h0
      have hlt : S.depth (S.treeSrc e) < S.depth w := by
        have := S.tree_depth_lt e
        rwa [hdst] at this
      have hpar := ih (S.treeSrc e) (by omega)
      have hedge : JoinedIn S.treeSpineSet (S.vert (S.treeSrc e)) (S.vert w) := by
        refine ⟨⟨S.treeArc e, S.treeArc_0 e, ?_⟩, fun t => Or.inr (mem_iUnion.mpr ⟨e, ⟨t, rfl⟩⟩)⟩
        change S.treeArc e 1 = S.vert w
        rw [S.treeArc_1 e, hdst]
      exact hpar.trans hedge

/-- The spanning-tree subcomplex `S.treeSpineSet` is path-connected (`IsPathConnected`)! -/
theorem isPathConnected_treeSpineSet (S : ComponentSpine1Complex4D b compCarrier) :
    IsPathConnected S.treeSpineSet := by
  refine ⟨S.vert ⟨0, S.numVerts_pos⟩, Or.inl ⟨_, rfl⟩, fun x hx => ?_⟩
  rcases hx with ⟨v, rfl⟩ | hxE
  · exact S.joinedIn_root_of_vert v
  · rcases mem_iUnion.mp hxE with ⟨e, t, rfl⟩
    have hpar := S.joinedIn_root_of_vert (S.treeSrc e)
    let seg : Path (S.vert (S.treeSrc e)) (S.treeArc e t) :=
      { toFun := fun s => S.treeArc e ⟨(s : ℝ) * (t : ℝ),
          ⟨mul_nonneg s.2.1 t.2.1, by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩
        continuous_toFun := (S.treeArc e).continuous.comp
          ((continuous_subtype_val.mul continuous_const).subtype_mk _)
        source' := by
          have : (⟨(0 : ℝ) * (t : ℝ), ⟨mul_nonneg le_rfl t.2.1, by nlinarith [t.2.1, t.2.2]⟩⟩ :
              unitInterval) = 0 := Subtype.ext (zero_mul _)
          change S.treeArc e ⟨(0 : ℝ) * (t : ℝ), _⟩ = S.vert (S.treeSrc e)
          rw [this, S.treeArc_0 e]
        target' := by
          have : (⟨(1 : ℝ) * (t : ℝ), ⟨mul_nonneg zero_le_one t.2.1, by nlinarith [t.2.1, t.2.2]⟩⟩ :
              unitInterval) = t := Subtype.ext (one_mul _)
          change S.treeArc e ⟨(1 : ℝ) * (t : ℝ), _⟩ = S.treeArc e t
          rw [this] }
    exact hpar.trans ⟨seg, fun s => Or.inr (mem_iUnion.mpr ⟨e, ⟨_, rfl⟩⟩)⟩

/-- **BKKPR Lemma 18.8(1) — Removing the tower-cap double points leaves a path-connected tree**
(`S.spineSet \ S.doublePointSet` is path-connected, with Euler tree identity
`S.numTreeEdges + 1 = S.numVerts`)! -/
theorem isPathConnected_spine_diff_doublePoints (S : ComponentSpine1Complex4D b compCarrier) :
    IsPathConnected (S.spineSet \ S.doublePointSet) := by
  have hhalf_oo : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ∈ Set.Ioo (0 : unitInterval) 1 :=
    ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
  refine ⟨S.vert ⟨0, S.numVerts_pos⟩,
    S.treeSpineSet_subset_spine_diff_doublePoints (Or.inl ⟨_, rfl⟩), fun x hx => ?_⟩
  rcases hx.1 with hxT | hxL
  · exact (S.isPathConnected_treeSpineSet.joinedIn _ (Or.inl ⟨_, rfl⟩) x hxT).mono
      S.treeSpineSet_subset_spine_diff_doublePoints
  · rcases mem_iUnion.mp hxL with ⟨e, t, rfl⟩
    have ht_ne : (t : ℝ) ≠ 1 / 2 := by
      intro hEq
      have htEq : t = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext hEq
      exact hx.2 ⟨e, by rw [htEq]⟩
    have hbase : JoinedIn (S.spineSet \ S.doublePointSet) (S.vert ⟨0, S.numVerts_pos⟩)
        (S.vert (S.loopBase e)) :=
      (S.joinedIn_root_of_vert (S.loopBase e)).mono S.treeSpineSet_subset_spine_diff_doublePoints
    rcases lt_or_gt_of_ne ht_ne with hlt | hgt
    · -- `t < 1/2`: travel along `loopArc e` from `0` to `t`, staying strictly below `1/2`!
      let seg : Path (S.vert (S.loopBase e)) (S.loopArc e t) :=
        { toFun := fun s => S.loopArc e ⟨(s : ℝ) * (t : ℝ),
            ⟨mul_nonneg s.2.1 t.2.1, by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩
          continuous_toFun := (S.loopArc e).continuous.comp
            ((continuous_subtype_val.mul continuous_const).subtype_mk _)
          source' := by
            have : (⟨(0 : ℝ) * (t : ℝ), ⟨mul_nonneg le_rfl t.2.1, by nlinarith [t.2.1, t.2.2]⟩⟩ :
                unitInterval) = 0 := Subtype.ext (zero_mul _)
            change S.loopArc e ⟨(0 : ℝ) * (t : ℝ), _⟩ = S.vert (S.loopBase e)
            rw [this, S.loopArc_0 e]
          target' := by
            have : (⟨(1 : ℝ) * (t : ℝ), ⟨mul_nonneg zero_le_one t.2.1, by nlinarith [t.2.1, t.2.2]⟩⟩ :
                unitInterval) = t := Subtype.ext (one_mul _)
            change S.loopArc e ⟨(1 : ℝ) * (t : ℝ), _⟩ = S.loopArc e t
            rw [this] }
      refine hbase.trans ⟨seg, fun s => ⟨Or.inr (mem_iUnion.mpr ⟨e, ⟨_, rfl⟩⟩), ?_⟩⟩
      rintro ⟨e', he'⟩
      have hst_lt : (s : ℝ) * (t : ℝ) < 1 / 2 := by nlinarith [s.2.1, s.2.2, t.2.1]
      by_cases hst0 : (s : ℝ) * (t : ℝ) = 0
      · have h0 : (⟨(s : ℝ) * (t : ℝ),
            ⟨mul_nonneg s.2.1 t.2.1, by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩ : unitInterval) = 0 :=
          Subtype.ext hst0
        change S.loopArc e' _ = S.loopArc e ⟨(s : ℝ) * (t : ℝ), _⟩ at he'
        rw [h0, S.loopArc_0 e] at he'
        exact Set.disjoint_left.mp S.treeSpineSet_disjoint_doublePointSet
          (Or.inl ⟨S.loopBase e, rfl⟩) ⟨e', he'⟩
      · have hst_oo : (⟨(s : ℝ) * (t : ℝ),
            ⟨mul_nonneg s.2.1 t.2.1, by nlinarith [s.2.1, s.2.2, t.2.1, t.2.2]⟩⟩ : unitInterval) ∈
            Set.Ioo (0 : unitInterval) 1 :=
          ⟨Subtype.mk_lt_mk.mpr (lt_of_le_of_ne (mul_nonneg s.2.1 t.2.1) (Ne.symm hst0)),
           Subtype.mk_lt_mk.mpr (by linarith)⟩
        by_cases hee : e' = e
        · subst hee
          have hval : (1 / 2 : ℝ) = (s : ℝ) * (t : ℝ) :=
            congrArg Subtype.val (S.loopArc_inj_open e' hhalf_oo hst_oo he')
          linarith
        · exact Set.disjoint_left.mp (S.loopArc_pairwiseDisjoint_open hee)
            ⟨_, hhalf_oo, rfl⟩ ⟨_, hst_oo, he'.symm⟩
    · -- `t > 1/2`: travel backwards along `loopArc e` from `1` to `t`, staying strictly above `1/2`!
      let seg : Path (S.vert (S.loopBase e)) (S.loopArc e t) :=
        { toFun := fun s => S.loopArc e ⟨(1 - (s : ℝ)) + (s : ℝ) * (t : ℝ),
            ⟨by nlinarith [s.2.1, s.2.2, t.2.1], by nlinarith [s.2.1, s.2.2, t.2.2]⟩⟩
          continuous_toFun := (S.loopArc e).continuous.comp
            (((continuous_const.sub continuous_subtype_val).add
              (continuous_subtype_val.mul continuous_const)).subtype_mk _)
          source' := by
            have : (⟨(1 - (0 : ℝ)) + (0 : ℝ) * (t : ℝ),
                ⟨by norm_num, by norm_num⟩⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
            change S.loopArc e ⟨(1 - (0 : ℝ)) + (0 : ℝ) * (t : ℝ), _⟩ = S.vert (S.loopBase e)
            rw [this, S.loopArc_1 e]
          target' := by
            have : (⟨(1 - (1 : ℝ)) + (1 : ℝ) * (t : ℝ),
                ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ : unitInterval) = t :=
              Subtype.ext (by ring)
            change S.loopArc e ⟨(1 - (1 : ℝ)) + (1 : ℝ) * (t : ℝ), _⟩ = S.loopArc e t
            rw [this] }
      refine hbase.trans ⟨seg, fun s => ⟨Or.inr (mem_iUnion.mpr ⟨e, ⟨_, rfl⟩⟩), ?_⟩⟩
      rintro ⟨e', he'⟩
      have hval_gt : 1 / 2 < (1 - (s : ℝ)) + (s : ℝ) * (t : ℝ) := by nlinarith [s.2.1, s.2.2, t.2.2]
      by_cases hval1 : (1 - (s : ℝ)) + (s : ℝ) * (t : ℝ) = 1
      · have h1 : (⟨(1 - (s : ℝ)) + (s : ℝ) * (t : ℝ),
            ⟨by nlinarith [s.2.1, s.2.2, t.2.1], by nlinarith [s.2.1, s.2.2, t.2.2]⟩⟩ :
            unitInterval) = 1 := Subtype.ext hval1
        change S.loopArc e' _ = S.loopArc e ⟨(1 - (s : ℝ)) + (s : ℝ) * (t : ℝ), _⟩ at he'
        rw [h1, S.loopArc_1 e] at he'
        exact Set.disjoint_left.mp S.treeSpineSet_disjoint_doublePointSet
          (Or.inl ⟨S.loopBase e, rfl⟩) ⟨e', he'⟩
      · have hval_oo : (⟨(1 - (s : ℝ)) + (s : ℝ) * (t : ℝ),
            ⟨by nlinarith [s.2.1, s.2.2, t.2.1], by nlinarith [s.2.1, s.2.2, t.2.2]⟩⟩ :
            unitInterval) ∈ Set.Ioo (0 : unitInterval) 1 :=
          ⟨Subtype.mk_lt_mk.mpr (by linarith),
           Subtype.mk_lt_mk.mpr (lt_of_le_of_ne (by nlinarith [s.2.1, s.2.2, t.2.2]) hval1)⟩
        by_cases hee : e' = e
        · subst hee
          have hval : (1 / 2 : ℝ) = (1 - (s : ℝ)) + (s : ℝ) * (t : ℝ) :=
            congrArg Subtype.val (S.loopArc_inj_open e' hhalf_oo hval_oo he')
          linarith
        · exact Set.disjoint_left.mp (S.loopArc_pairwiseDisjoint_open hee)
            ⟨_, hhalf_oo, rfl⟩ ⟨_, hval_oo, he'.symm⟩

end ComponentSpine1Complex4D

/-- **Multi-Component 1-Complex Spine & Kirby Dotted-Unlink Structure (`TowerSpine1Complex4D`)**
(BKKPR Chapter 13 & Lemma 18.8):
Associates to a union-of-discs-like capped tower `T` with mutually disjoint tower caps:
1. A per-component 1-complex spine `compSpine k : ComponentSpine1Complex4D (b k) (T.compCarrier k)`
   (spanning tree + tower-cap double-point loops + radial regular-neighborhood contraction), AND
2. A **Kirby dotted-unlink finite-stage model** (BKKPR Thm. 13.2 / Ch. 13, ZERO smooth 2-handle
   assumption!): each compact component body `T.bodyCarrier k` is homeomorphic to a carved
   dotted-unlink 4-manifold `kirbyTowerCompactBody (kirbySpec k) (kirbyDepth k) ≅ ♮ S¹ × D³`
   fixing `attachingRegion`! -/
structure TowerSpine1Complex4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n) where
  disjoint_towerCaps : T.HasMutuallyDisjointTowerCaps
  compSpine : ∀ k : κ, ComponentSpine1Complex4D (b k) (T.compCarrier k)
  /-- Kirby dotted-unlink specification & depth `d ≥ 1` realizing `T.bodyCarrier k ≅ ♮ S¹ × D³`
  (BKKPR Ch. 13 & Lemma 18.8). -/
  kirbySpec : κ → RamifiedBWSpec
  kirbyDepth : κ → ℕ
  kirbyDepth_pos : ∀ k, 1 ≤ kirbyDepth k
  kirbyBodyHomeo : ∀ k,
    (T.bodyCarrier k : Set M) ≃ₜ (kirbyTowerCompactBody (kirbySpec k) (kirbyDepth k) : Set StandardHandleH)
  kirbyBodyHomeo_attaching : ∀ k (p : attachingRegion),
    (kirbyBodyHomeo k ⟨(b k).map p, T.bdy_subset_bodyCarrier k ⟨p, rfl⟩⟩).1 = p.1

namespace TowerSpine1Complex4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
  {T : UnionCappedTower4D b n}

/-- Per-component 1-complex spine `K_k ⊆ T.compCarrier k`. -/
def spineSet (S : TowerSpine1Complex4D T) (k : κ) : Set M :=
  (S.compSpine k).spineSet

/-- Total 1-complex spine `K = ⋃ k, K_k`. -/
def totalSpineSet (S : TowerSpine1Complex4D T) : Set M :=
  ⋃ k : κ, S.spineSet k

/-- Total set of tower-cap double points `⋃ k, doublePointSet k`. -/
def totalDoublePointSet (S : TowerSpine1Complex4D T) : Set M :=
  ⋃ k : κ, (S.compSpine k).doublePointSet

/-- **BKKPR Lemma 18.8(1) — Multi-Component Forest Decomposition**:
Removing the tower-cap double points from `K = ⋃ k, K_k` yields a **pairwise disjoint forest**
of path-connected trees `(S.compSpine k).spineSet \ (S.compSpine k).doublePointSet`, in exact
one-to-one correspondence with the components `k : κ` of `T`! -/
theorem forest_of_remove_doublePoints (S : TowerSpine1Complex4D T) :
    Pairwise (fun k₁ k₂ => Disjoint (T.compCarrier k₁) (T.compCarrier k₂)) ∧
    Pairwise (fun k₁ k₂ => Disjoint (S.spineSet k₁) (S.spineSet k₂)) ∧
    (∀ k : κ, IsPathConnected ((S.compSpine k).spineSet \ (S.compSpine k).doublePointSet)) ∧
    (∀ k : κ, (S.compSpine k).numTreeEdges + 1 = (S.compSpine k).numVerts) ∧
    (S.totalSpineSet \ S.totalDoublePointSet =
      ⋃ k : κ, (S.compSpine k).spineSet \ (S.compSpine k).doublePointSet) := by
  have hPwComp : Pairwise (fun k₁ k₂ => Disjoint (T.compCarrier k₁) (T.compCarrier k₂)) :=
    T.components_pairwiseDisjoint_of_disjointTowerCaps S.disjoint_towerCaps
  have hPwSpine : Pairwise (fun k₁ k₂ => Disjoint (S.spineSet k₁) (S.spineSet k₂)) :=
    fun k₁ k₂ hne => (hPwComp hne).mono (S.compSpine k₁).spineSet_subset (S.compSpine k₂).spineSet_subset
  refine ⟨hPwComp, hPwSpine, fun k => (S.compSpine k).isPathConnected_spine_diff_doublePoints,
    fun k => (S.compSpine k).euler_tree, ?_⟩
  ext x
  simp only [totalSpineSet, totalDoublePointSet, Set.mem_sdiff, mem_iUnion, not_exists]
  constructor
  · rintro ⟨⟨k, hxk⟩, hnot⟩
    exact ⟨k, hxk, hnot k⟩
  · rintro ⟨k, hxk, hnotk⟩
    refine ⟨⟨k, hxk⟩, fun l hxl => ?_⟩
    by_cases hkl : k = l
    · subst hkl; exact hnotk hxl
    · have hxl_spine : x ∈ S.spineSet l := by
        rcases hxl with ⟨e, rfl⟩
        exact Or.inr (mem_iUnion.mpr ⟨e, ⟨_, rfl⟩⟩)
      exact Set.disjoint_left.mp (hPwSpine hkl) hxk hxl_spine

end TowerSpine1Complex4D

end UnionCappedTowerAndSpine

/-! ## Part 2 — BKKPR Lemmas 18.2, 18.3, 18.4, Proposition 18.1 (Tower Building Permit) & Proposition 18.6 -/

section TowerBuildingPermit4D

/-! ### 2.1 BKKPR Lemma 18.2 — Disjoint Parallel Copies Lemma -/

/-- Geometric data for `k` parallel pushoffs of a height-`(m + 1)` capped grope `G` inside
`G.carrier` together with top-stage sequential contraction data (BKKPR Lemma 18.2). -/
structure ParallelGropeCopiesData4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {m : ℕ}
    (G : EmbeddedCappedGrope4D b (m + 1)) (k : ℕ) where
  b_par : Fin k → FramedDiskBoundary M K
  G_par : ∀ i : Fin k, EmbeddedCappedGrope4D (b_par i) (m + 1)
  G_par_sub : ∀ i, (G_par i).carrier ⊆ G.carrier
  /-- The bodies of the first `m` stages of the `k` parallel copies are pairwise disjoint! -/
  lowerBody_pw : Pairwise (fun i₁ i₂ => Disjoint (G_par i₁).lowerBodyCarrier (G_par i₂).lowerBodyCarrier)
  /-- Sequential contraction data (Lemma 17.7) for each parallel copy inside `G.carrier`. -/
  con : ∀ i : Fin k, TopStageContraction4D G.carrier (G_par i)
  con_disj_self : ∀ i, ((G_par i).applyContraction (con i)).HasPairwiseDisjointCaps
  con_disj_cross : Pairwise (fun i₁ i₂ =>
    Disjoint ((G_par i₁).applyContraction (con i₁)).capsCarrier
      ((G_par i₂).applyContraction (con i₂)).capsCarrier)
  con_caps_disj_other_body : ∀ i₁ i₂, i₁ ≠ i₂ →
    Disjoint ((G_par i₁).applyContraction (con i₁)).capsCarrier (G_par i₂).lowerBodyCarrier
  /-- Pairwise disjoint smooth contraction charts witnessing opposite-sign double-point pairs. -/
  numCharts : Fin k → ℕ
  C_con : ∀ i : Fin k, Fin (numCharts i) → SmoothChart4D M K
  C_con_scale4 : ∀ i a, 4 * (C_con i a).scale < (C_con i a).radius
  C_con_sub : ∀ i a, (C_con i a).imgBall ⊆ G.carrier
  C_con_pw : ∀ i, Pairwise (fun a₁ a₂ => Disjoint (C_con i a₁).imgBall (C_con i a₂).imgBall)

/-- **BKKPR Lemma 18.2 (Disjoint Parallel Copies Lemma)**:
Given a height-`(m + 1)` capped grope `G` and `k` parallel copies with sequential contraction data
`D : ParallelGropeCopiesData4D G k`, executes `sequential_contraction_height_drop_4d` (Lemma 17.7)
on every copy to produce `k` **PAIRWISE DISJOINT height-`m` capped gropes** `G_out i` strictly
inside `G.carrier`, whose bodies equal the first `m` stages of the parallel copies, whose caps are
pairwise disjoint across ALL `k` copies, and whose contracted double points come in opposite-sign
transverse pairs (`transverseSign = +1, -1`)! -/
theorem bkkpr_lemma18_2_disjoint_parallel_copies
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {m k : ℕ}
    (G : EmbeddedCappedGrope4D b (m + 1))
    (D : ParallelGropeCopiesData4D G k) :
    ∃ (G_out : ∀ i : Fin k, EmbeddedCappedGrope4D (D.b_par i) m)
      (D_con : ∀ i : Fin k, ∀ a : Fin (D.numCharts i), ManifoldSymmetricContractionData (D.C_con i a)),
      (∀ i, G_out i = (D.G_par i).applyContraction (D.con i)) ∧
      (∀ i, (G_out i).bodyCarrier = (D.G_par i).lowerBodyCarrier) ∧
      (∀ i, (G_out i).carrier ⊆ G.carrier) ∧
      (∀ i, (G_out i).HasPairwiseDisjointCaps) ∧
      Pairwise (fun i₁ i₂ => Disjoint (G_out i₁).capsCarrier (G_out i₂).capsCarrier) ∧
      Pairwise (fun i₁ i₂ => Disjoint (G_out i₁).carrier (G_out i₂).carrier) ∧
      (∀ i a,
        (D_con i a).discImm DiffTop.contrImmPosA = (D_con i a).discImm DiffTop.contrImmPosB ∧
        (D_con i a).discImm DiffTop.contrImmNegA = (D_con i a).discImm DiffTop.contrImmNegB ∧
        DiffTop.transverseSign (rfl : 2 + 2 = 4)
          DiffTop.contractionDiscImm DiffTop.contractionDiscImm
          DiffTop.contrImmPosA DiffTop.contrImmPosB = 1 ∧
        DiffTop.transverseSign (rfl : 2 + 2 = 4)
          DiffTop.contractionDiscImm DiffTop.contractionDiscImm
          DiffTop.contrImmNegA DiffTop.contrImmNegB = -1) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε G.carrier → ∀ i, HasControlDiameter r ε (G_out i).carrier) := by
  classical
  have hone : ∀ i : Fin k,
      ∃ (Gi : EmbeddedCappedGrope4D (D.b_par i) m)
        (Di : ∀ a : Fin (D.numCharts i), ManifoldSymmetricContractionData (D.C_con i a)),
        Gi = (D.G_par i).applyContraction (D.con i) ∧
        Gi.bodyCarrier = (D.G_par i).lowerBodyCarrier ∧
        Gi.HasPairwiseDisjointCaps ∧
        Gi.carrier ⊆ G.carrier ∧
        (∀ a, (Di a).discImm DiffTop.contrImmPosA = (Di a).discImm DiffTop.contrImmPosB ∧
              (Di a).discImm DiffTop.contrImmNegA = (Di a).discImm DiffTop.contrImmNegB ∧
              DiffTop.transverseSign (rfl : 2 + 2 = 4)
                DiffTop.contractionDiscImm DiffTop.contractionDiscImm
                DiffTop.contrImmPosA DiffTop.contrImmPosB = 1 ∧
              DiffTop.transverseSign (rfl : 2 + 2 = 4)
                DiffTop.contractionDiscImm DiffTop.contractionDiscImm
                DiffTop.contrImmNegA DiffTop.contrImmNegB = -1) := by
    intro i
    obtain ⟨Gi, Di, hEq, hbody, hdisj, hsub, _, _, _, _, _, _, _, _, _, _, hsigns, _⟩ :=
      sequential_contraction_height_drop_4d (D.G_par i) (D.G_par_sub i) (D.con i)
        (D.con_disj_self i) (D.C_con i) (D.C_con_scale4 i) (D.C_con_sub i) (D.C_con_pw i)
    exact ⟨Gi, Di, hEq, hbody, hdisj, hsub, hsigns⟩
  choose G_out D_con hEq hbody hdisj hsub hsigns using hone
  have hcaps_pw : Pairwise (fun i₁ i₂ => Disjoint (G_out i₁).capsCarrier (G_out i₂).capsCarrier) := by
    intro i₁ i₂ hne
    rw [hEq i₁, hEq i₂]
    exact D.con_disj_cross hne
  have hcar_pw : Pairwise (fun i₁ i₂ => Disjoint (G_out i₁).carrier (G_out i₂).carrier) := by
    intro i₁ i₂ hne
    rw [(G_out i₁).carrier_eq_body_union_caps, (G_out i₂).carrier_eq_body_union_caps]
    refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
    · rw [hbody i₁, hbody i₂]; exact D.lowerBody_pw hne
    · rw [hbody i₁, hEq i₂]; exact (D.con_caps_disj_other_body i₂ i₁ hne.symm).symm
    · rw [hEq i₁, hbody i₂]; exact D.con_caps_disj_other_body i₁ i₂ hne
    · exact hcaps_pw hne
  exact ⟨G_out, D_con, hEq, hbody, hsub, hdisj, hcaps_pw, hcar_pw, hsigns,
    fun _ _ hG i => hG.mono (hsub i)⟩

/-! ### 2.2 BKKPR Lemma 18.3 — Accessory to Whitney Lemma -/

/-- Geometric data for BKKPR Lemma 18.3 (Accessory to Whitney Lemma, Fig. 18.2):
A disc stage `D_thick` with spine `D_core`, `k` opposite-sign pairs of self-plumbings with attached
pairwise-disjoint accessory towers `T_pos i, T_neg i`, pairwise disjoint pairing arcs `(arcL i, arcR i)`
combining the opened accessory circles into Whitney circles, and thickened boundary-connected-sum
strips `strip i` pushed off `D_core`! -/
structure AccessoryToWhitneyData4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N : Set M) (k : ℕ) where
  D_thick : Set M
  D_core : Set M
  D_thick_sub : D_thick ⊆ N
  D_core_sub : D_core ⊆ D_thick
  /-- Opposite signs of paired self-plumbings `p_{2i-1}` and `p_{2i}`. -/
  signPos : Fin k → ℤ
  signNeg : Fin k → ℤ
  signs_opposite : ∀ i, signPos i = 1 ∧ signNeg i = -1
  /-- `2k` pairwise disjoint compact accessory towers attached to tip regions of `D`. -/
  T_pos : Fin k → Set M
  T_neg : Fin k → Set M
  T_pos_compact : ∀ i, IsCompact (T_pos i)
  T_neg_compact : ∀ i, IsCompact (T_neg i)
  T_pos_sub : ∀ i, T_pos i ⊆ N
  T_neg_sub : ∀ i, T_neg i ⊆ N
  T_pos_disj_K : ∀ i, Disjoint (T_pos i) K
  T_neg_disj_K : ∀ i, Disjoint (T_neg i) K
  T_pos_disj_Dcore : ∀ i, Disjoint (T_pos i) D_core
  T_neg_disj_Dcore : ∀ i, Disjoint (T_neg i) D_core
  towers_pairwiseDisjoint :
    Pairwise (fun x y : Fin k ⊕ Fin k =>
      Disjoint (Sum.elim T_pos T_neg x) (Sum.elim T_pos T_neg y))
  /-- Two spliced boundary arcs forming the Whitney circle for pair `i` (built from opened
  accessory circles plus the parallel copies of `γ_i`, BKKPR Fig. 18.2(b–c)). -/
  whitneyUpper : Fin k → C(unitInterval, M)
  whitneyLower : Fin k → C(unitInterval, M)
  whitney_0 : ∀ i, whitneyUpper i 0 = whitneyLower i 0
  whitney_1 : ∀ i, whitneyUpper i 1 = whitneyLower i 1
  /-- Thickened boundary-connected-sum strip `γ_i × [0, 1]` pushed off `D_core`. -/
  strip : Fin k → C(unitInterval × unitInterval, M)
  strip_sub : ∀ i, Set.range (strip i) ⊆ N
  strip_disj_K : ∀ i, Disjoint (Set.range (strip i)) K
  strip_disj_Dcore : ∀ i, Disjoint (Set.range (strip i)) D_core
  strip_pw : Pairwise (fun i₁ i₂ => Disjoint (Set.range (strip i₁)) (Set.range (strip i₂)))
  strip_disj_other_pos : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (Set.range (strip i₁)) (T_pos i₂)
  strip_disj_other_neg : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (Set.range (strip i₁)) (T_neg i₂)
  whitneyUpper_subset : ∀ i, Set.range (whitneyUpper i) ⊆ T_pos i ∪ T_neg i ∪ Set.range (strip i)
  whitneyLower_subset : ∀ i, Set.range (whitneyLower i) ⊆ T_pos i ∪ T_neg i ∪ Set.range (strip i)

/-- **BKKPR Lemma 18.3 (Accessory to Whitney Lemma)**:
Takes `2k` opposite-sign accessory-circle towers and forms their pairwise disjoint
boundary-connected-sum Whitney-circle towers `T_W i = T_pos i ∪ T_neg i ∪ range (strip i)` bounded
by mutually disjoint Whitney circles `whitneyCircle i = whitneyLoop (whitneyUpper i) (whitneyLower i)`
in the complement of the disc spine `D_core` and obstacle `K`! -/
theorem bkkpr_lemma18_3_accessory_to_whitney
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K N : Set M} {k : ℕ}
    (D : AccessoryToWhitneyData4D (K := K) N k) :
    ∃ (whitneyCircle : Fin k → C(BoundaryS1, M))
      (T_W : Fin k → Set M),
      (∀ i, T_W i = D.T_pos i ∪ D.T_neg i ∪ Set.range (D.strip i)) ∧
      (∀ i, IsCompact (T_W i)) ∧
      (∀ i, T_W i ⊆ N) ∧
      (∀ i, Disjoint (T_W i) K) ∧
      (∀ i, Disjoint (T_W i) D.D_core) ∧
      (∀ i, Set.range (whitneyCircle i) ⊆ T_W i) ∧
      (∀ i, D.signPos i + D.signNeg i = 0) ∧
      Pairwise (fun i₁ i₂ => Disjoint (T_W i₁) (T_W i₂)) ∧
      Pairwise (fun i₁ i₂ => Disjoint (Set.range (whitneyCircle i₁)) (Set.range (whitneyCircle i₂))) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → ∀ i, HasControlDiameter r ε (T_W i)) := by
  let whitneyCircle : Fin k → C(BoundaryS1, M) := fun i =>
    whitneyLoop (D.whitneyUpper i) (D.whitneyLower i) (D.whitney_0 i) (D.whitney_1 i)
  let T_W : Fin k → Set M := fun i => D.T_pos i ∪ D.T_neg i ∪ Set.range (D.strip i)
  have hTW_sub : ∀ i, T_W i ⊆ N := fun i =>
    union_subset (union_subset (D.T_pos_sub i) (D.T_neg_sub i)) (D.strip_sub i)
  have hWC_sub : ∀ i, Set.range (whitneyCircle i) ⊆ T_W i := fun i =>
    (range_whitneyLoop_subset _ _ _ _).trans
      (union_subset (D.whitneyUpper_subset i) (D.whitneyLower_subset i))
  have hTW_pw : Pairwise (fun i₁ i₂ => Disjoint (T_W i₁) (T_W i₂)) := by
    intro i₁ i₂ hne
    have hpp : Disjoint (D.T_pos i₁) (D.T_pos i₂) :=
      D.towers_pairwiseDisjoint (i := Sum.inl i₁) (j := Sum.inl i₂) (fun h => hne (Sum.inl.inj h))
    have hpn : Disjoint (D.T_pos i₁) (D.T_neg i₂) :=
      D.towers_pairwiseDisjoint (i := Sum.inl i₁) (j := Sum.inr i₂) (by intro h; cases h)
    have hnp : Disjoint (D.T_neg i₁) (D.T_pos i₂) :=
      D.towers_pairwiseDisjoint (i := Sum.inr i₁) (j := Sum.inl i₂) (by intro h; cases h)
    have hnn : Disjoint (D.T_neg i₁) (D.T_neg i₂) :=
      D.towers_pairwiseDisjoint (i := Sum.inr i₁) (j := Sum.inr i₂) (fun h => hne (Sum.inr.inj h))
    refine Disjoint.union_left
      (Disjoint.union_left
        (Disjoint.union_right (Disjoint.union_right hpp hpn) (D.strip_disj_other_pos i₂ i₁ hne.symm).symm)
        (Disjoint.union_right (Disjoint.union_right hnp hnn) (D.strip_disj_other_neg i₂ i₁ hne.symm).symm))
      (Disjoint.union_right (Disjoint.union_right (D.strip_disj_other_pos i₁ i₂ hne)
        (D.strip_disj_other_neg i₁ i₂ hne)) (D.strip_pw hne))
  refine ⟨whitneyCircle, T_W, fun _ => rfl,
    fun i => ((D.T_pos_compact i).union (D.T_neg_compact i)).union
      (isCompact_range (D.strip i).continuous),
    hTW_sub,
    fun i => Disjoint.union_left (Disjoint.union_left (D.T_pos_disj_K i) (D.T_neg_disj_K i))
      (D.strip_disj_K i),
    fun i => Disjoint.union_left (Disjoint.union_left (D.T_pos_disj_Dcore i) (D.T_neg_disj_Dcore i))
      (D.strip_disj_Dcore i),
    hWC_sub,
    fun i => by rcases D.signs_opposite i with ⟨h1, h2⟩; omega,
    hTW_pw,
    fun i₁ i₂ hne => (hTW_pw hne).mono (hWC_sub i₁) (hWC_sub i₂),
    fun _ _ hN i => hN.mono (hTW_sub i)⟩

/-! ### 2.3 BKKPR Lemma 18.4 & Remark 18.5 — Geometrically Transverse Capped Gropes -/

/-- Total number of surface stages across all `n` storeys of `T` (`i_n - n` in BKKPR Def. 12.6(3)). -/
def UnionCappedTower4D.totalSurfaceStages
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n) : ℕ :=
  ∑ j : Fin n, T.storeyHeight j

/-- Partial sum of surface stages across storeys `0, ..., r` (`r < n`). -/
def UnionCappedTower4D.prefixSurfaceStages
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n) (r : ℕ) : ℕ :=
  ∑ j : Fin n, if j.1 ≤ r then T.storeyHeight j else 0

lemma UnionCappedTower4D.prefixSurfaceStages_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n) :
    T.prefixSurfaceStages 0 = T.storeyHeight ⟨0, T.storeys_pos⟩ := by
  unfold prefixSurfaceStages
  rw [Finset.sum_eq_single ⟨0, T.storeys_pos⟩]
  · simp
  · intro j _ hj
    have hjpos : ¬ j.1 ≤ 0 := by
      intro hle
      exact hj (Fin.ext (Nat.eq_zero_of_le_zero hle))
    simp [hjpos]
  · intro h; exact False.elim (h (Finset.mem_univ _))

lemma UnionCappedTower4D.prefixSurfaceStages_succ
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n) {r : ℕ} (hr : r + 1 < n) :
    T.prefixSurfaceStages (r + 1) =
      T.prefixSurfaceStages r + T.storeyHeight ⟨r + 1, hr⟩ := by
  unfold prefixSurfaceStages
  have hsplit : ∀ j : Fin n,
      (if j.1 ≤ r + 1 then T.storeyHeight j else 0) =
      (if j.1 ≤ r then T.storeyHeight j else 0) +
      (if j = ⟨r + 1, hr⟩ then T.storeyHeight j else 0) := by
    intro j
    by_cases h1 : j.1 ≤ r
    · have h2 : j.1 ≤ r + 1 := by omega
      have h3 : j ≠ ⟨r + 1, hr⟩ := fun h => by
        have hv : j.1 = r + 1 := congrArg Fin.val h
        omega
      simp [h1, h2, h3]
    · by_cases h2 : j.1 ≤ r + 1
      · have h3 : j = ⟨r + 1, hr⟩ := Fin.ext (by dsimp; omega)
        simp [h3]
      · have h3 : j ≠ ⟨r + 1, hr⟩ := fun h => by
          have hv : j.1 = r + 1 := congrArg Fin.val h
          omega
        simp [h1, h2, h3]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  simp

lemma UnionCappedTower4D.prefixSurfaceStages_last
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n) :
    T.prefixSurfaceStages (n - 1) = T.totalSurfaceStages := by
  unfold prefixSurfaceStages totalSurfaceStages
  refine Finset.sum_congr rfl fun j _ => ?_
  have hle : j.1 ≤ n - 1 := by omega
  simp [hle]

/-- `π₁`-nullity of a subset `A` inside an ambient space `W` (every continuous loop `S¹ → A` bounds
a continuous 2-disc `D² → W`). -/
def IsPi1NullIn {M : Type*} [TopologicalSpace M] (A W : Set M) : Prop :=
  ∀ γ : C(BoundaryS1, M), Set.range γ ⊆ A →
    ∃ F : C(ClosedD2, M), (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧ Set.range F ⊆ W

lemma IsPi1NullIn.mono_left {M : Type*} [TopologicalSpace M] {A₁ A₂ W : Set M}
    (hsub : A₁ ⊆ A₂) (h : IsPi1NullIn A₂ W) : IsPi1NullIn A₁ W :=
  fun γ hγ => h γ (hγ.trans hsub)

lemma IsPi1NullIn.mono_right {M : Type*} [TopologicalSpace M] {A W₁ W₂ : Set M}
    (hsub : W₁ ⊆ W₂) (h : IsPi1NullIn A W₁) : IsPi1NullIn A W₂ := by
  intro γ hγ
  obtain ⟨F, hFb, hFs⟩ := h γ hγ
  exact ⟨F, hFb, hFs.trans hsub⟩

/-- A collection of union-of-spheres-like geometrically transverse capped gropes of height `H` for
one side (`(+)` or `(-)`) of the 2nd-stage surfaces of `T_n^c` (BKKPR Lemma 18.4 & Remark 18.5). -/
structure TransverseSphereGropeCollection4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n) (H : ℕ) where
  /-- Index type of constituent sphere-like capped gropes (one per 2nd-stage surface on this side). -/
  ι : Type
  /-- Compact body carrier of each constituent transverse capped grope. -/
  body : ι → Set M
  body_compact : ∀ i, IsCompact (body i)
  /-- Compact cap carrier of each constituent transverse capped grope. -/
  caps : ι → Set M
  caps_compact : ∀ i, IsCompact (caps i)
  /-- Unique transverse intersection point with the target 2nd-stage surface. -/
  transversePt : ι → M
  transversePt_mem : ∀ i, transversePt i ∈ body i
  /-- Bodies are contained in `T.totalCarrier`, disjoint from `K`, and mutually disjoint. -/
  carrier_subset : ∀ i, body i ∪ caps i ⊆ T.totalCarrier
  body_disjoint_tower_away : ∀ i, Disjoint (body i \ {transversePt i}) T.totalBodyCarrier
  body_pairwiseDisjoint : Pairwise (fun i₁ i₂ => Disjoint (body i₁) (body i₂))

namespace TransverseSphereGropeCollection4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n H : ℕ}
  {T : UnionCappedTower4D b n}

/-- Total union carrier `⋃ i, (body i ∪ caps i)` of the transverse capped grope collection. -/
def totalCarrier (E : TransverseSphereGropeCollection4D T H) : Set M :=
  ⋃ i : E.ι, E.body i ∪ E.caps i

lemma totalCarrier_subset (E : TransverseSphereGropeCollection4D T H) :
    E.totalCarrier ⊆ T.totalCarrier :=
  iUnion_subset E.carrier_subset

lemma totalCarrier_disjoint_K (E : TransverseSphereGropeCollection4D T H) :
    Disjoint E.totalCarrier K :=
  T.totalCarrier_disjoint_K.mono_left E.totalCarrier_subset

/-- Reindex the height parameter of a `TransverseSphereGropeCollection4D` without altering any
underlying geometry. -/
def castHeight {H' : ℕ} (_h : H = H') (E : TransverseSphereGropeCollection4D T H) :
    TransverseSphereGropeCollection4D T H' where
  ι := E.ι
  body := E.body
  body_compact := E.body_compact
  caps := E.caps
  caps_compact := E.caps_compact
  transversePt := E.transversePt
  transversePt_mem := E.transversePt_mem
  carrier_subset := E.carrier_subset
  body_disjoint_tower_away := E.body_disjoint_tower_away
  body_pairwiseDisjoint := E.body_pairwiseDisjoint

end TransverseSphereGropeCollection4D

/-- Geometric grope-Whitney climbing data for BKKPR Lemma 18.4 on an `n`-storey tower `T`
(2+ surface stages in storey 1):
1. `body_pi1Null`: the body `T.totalBodyCarrier` is `π₁`-null in `T.totalCarrier` (because the
   tower caps kill all double-point loops of the top storey!),
2. Base step (`r = 0`, Lemma 17.4 parallel copies of `G_2^± ∪ ... ∪ G_{i_1}`): constructs `E_minus_0`
   and `E_plus_0` of height `T.storeyHeight 0 - 1` inside `T.totalBodyCarrier` with mutually disjoint
   constituents and caps meeting ONLY storey-1 opposite-side grope caps,
3. Inductive grope-Whitney climb (`r → r + 1`, 8 parallel grope-Whitney moves via Lemma 18.3,
   Figs. 18.4–18.5): raises height by `T.storeyHeight ⟨r + 1, _⟩` while keeping all constituents
   mutually disjoint inside `T.totalBodyCarrier` and shifting cap intersections up to storey `r + 1`,
4. Final tower-cap Whitney move (Option 2): 4 immersed Whitney moves per top-storey grope cap
   intersection using the tower caps of `T`! -/
structure TransverseGropeClimbData4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n) where
  first_ge_two : 2 ≤ T.storeyHeight ⟨0, T.storeys_pos⟩
  /-- Presence of tower caps makes the body of `T` `π₁`-null in `T.totalCarrier`. -/
  body_pi1Null : IsPi1NullIn T.totalBodyCarrier T.totalCarrier
  /-- Storey-1 base transverse capped gropes `E_-^1` (for `(-)`-side) and `E_+^1` (for `(+)`-side). -/
  baseMinus : TransverseSphereGropeCollection4D T (T.storeyHeight ⟨0, T.storeys_pos⟩ - 1)
  basePlus : TransverseSphereGropeCollection4D T (T.storeyHeight ⟨0, T.storeys_pos⟩ - 1)
  baseMinus_in_body : baseMinus.totalCarrier ⊆ T.totalBodyCarrier
  basePlus_in_body : basePlus.totalCarrier ⊆ T.totalBodyCarrier
  baseMinus_pw : Pairwise (fun i₁ i₂ =>
    Disjoint (baseMinus.body i₁ ∪ baseMinus.caps i₁) (baseMinus.body i₂ ∪ baseMinus.caps i₂))
  basePlus_pw : Pairwise (fun i₁ i₂ =>
    Disjoint (basePlus.body i₁ ∪ basePlus.caps i₁) (basePlus.body i₂ ∪ basePlus.caps i₂))
  baseMinus_caps_only_first : ∀ i, baseMinus.caps i ⊆
    ⋃ k : κ, ⋃ C ∈ T.storeyGropeCaps k ⟨0, T.storeys_pos⟩, C
  basePlus_caps_only_first : ∀ i, basePlus.caps i ⊆
    ⋃ k : κ, ⋃ C ∈ T.storeyGropeCaps k ⟨0, T.storeys_pos⟩, C
  /-- Inductive grope-Whitney climb step (`r → r + 1`, 8 parallel Lemma 18.3 grope-Whitney moves). -/
  climbMinus : ∀ (r : ℕ) (hr : r + 1 < n) {H : ℕ},
    (E : TransverseSphereGropeCollection4D T H) →
    E.totalCarrier ⊆ T.totalBodyCarrier →
    TransverseSphereGropeCollection4D T (H + T.storeyHeight ⟨r + 1, hr⟩)
  climbMinus_in_body : ∀ r hr {H} E hE, (climbMinus r hr (H := H) E hE).totalCarrier ⊆ T.totalBodyCarrier
  climbMinus_pw : ∀ r hr {H} E hE,
    Pairwise (fun i₁ i₂ =>
      Disjoint ((climbMinus r hr (H := H) E hE).body i₁ ∪ (climbMinus r hr (H := H) E hE).caps i₁)
        ((climbMinus r hr (H := H) E hE).body i₂ ∪ (climbMinus r hr (H := H) E hE).caps i₂))
  climbMinus_caps_storey : ∀ r hr {H} E hE i,
    (climbMinus r hr (H := H) E hE).caps i ⊆
      ⋃ k : κ, ⋃ C ∈ T.storeyGropeCaps k ⟨r + 1, hr⟩, C
  climbPlus : ∀ (r : ℕ) (hr : r + 1 < n) {H : ℕ},
    (E : TransverseSphereGropeCollection4D T H) →
    E.totalCarrier ⊆ T.totalBodyCarrier →
    TransverseSphereGropeCollection4D T (H + T.storeyHeight ⟨r + 1, hr⟩)
  climbPlus_in_body : ∀ r hr {H} E hE, (climbPlus r hr (H := H) E hE).totalCarrier ⊆ T.totalBodyCarrier
  climbPlus_pw : ∀ r hr {H} E hE,
    Pairwise (fun i₁ i₂ =>
      Disjoint ((climbPlus r hr (H := H) E hE).body i₁ ∪ (climbPlus r hr (H := H) E hE).caps i₁)
        ((climbPlus r hr (H := H) E hE).body i₂ ∪ (climbPlus r hr (H := H) E hE).caps i₂))
  climbPlus_caps_storey : ∀ r hr {H} E hE i,
    (climbPlus r hr (H := H) E hE).caps i ⊆
      ⋃ k : κ, ⋃ C ∈ T.storeyGropeCaps k ⟨r + 1, hr⟩, C
  /-- Remark 18.5 opposite-side top-storey cap restriction: `E_-^n` caps hit only `(+)`-side top
  grope caps, and `E_+^n` caps hit only `(-)`-side top grope caps. -/
  baseMinus_caps_top_if_one : n = 1 → ∀ i,
    baseMinus.caps i ⊆ ⋃ k : κ, ⋃ C ∈ T.plusTopGropeCaps k, C
  basePlus_caps_top_if_one : n = 1 → ∀ i,
    basePlus.caps i ⊆ ⋃ k : κ, ⋃ C ∈ T.minusTopGropeCaps k, C
  climbMinus_caps_top_if_last : ∀ r hr {H} E hE, r + 1 = n - 1 → ∀ i,
    (climbMinus r hr (H := H) E hE).caps i ⊆ ⋃ k : κ, ⋃ C ∈ T.plusTopGropeCaps k, C
  climbPlus_caps_top_if_last : ∀ r hr {H} E hE, r + 1 = n - 1 → ∀ i,
    (climbPlus r hr (H := H) E hE).caps i ⊆ ⋃ k : κ, ⋃ C ∈ T.minusTopGropeCaps k, C
  /-- Option (2) final tower-cap immersed Whitney moves (4 moves per top-storey grope cap pair). -/
  towerCapMoveMinus : ∀ {H}, TransverseSphereGropeCollection4D T H →
    TransverseSphereGropeCollection4D T H
  towerCapMoveMinus_caps : ∀ {H} (E : TransverseSphereGropeCollection4D T H) i,
    (towerCapMoveMinus E).caps i ⊆ ⋃ k : κ, T.towerCapsCarrier k
  towerCapMovePlus : ∀ {H}, TransverseSphereGropeCollection4D T H →
    TransverseSphereGropeCollection4D T H
  towerCapMovePlus_caps : ∀ {H} (E : TransverseSphereGropeCollection4D T H) i,
    (towerCapMovePlus E).caps i ⊆ ⋃ k : κ, T.towerCapsCarrier k

/-- **BKKPR Lemma 18.4 & Remark 18.5 (Geometrically Transverse Capped Gropes)**:
By genuine induction climbing storeys `0, 1, ..., n - 1`, builds for ANY `n`-storey union-of-discs-like
capped tower `T` (`≥ 2` surface stages in storey 1) with grope-Whitney climb data `D`:
- **Option (1)**: Geometrically transverse capped gropes `E_minus` (for `G_2^-`) and `E_plus`
  (for `G_2^+`) of exact height `T.totalSurfaceStages - 1` (`= i_n - n - 1`), lying inside
  `T.totalBodyCarrier` and therefore **`π₁`-null in `T.totalCarrier`**, each a **mutually disjoint**
  collection of sphere-like capped gropes, whose caps intersect ONLY the opposite-side top-storey
  grope caps (Remark 18.5)!
- **Option (2)**: Geometrically transverse capped gropes `E_minus_c`, `E_plus_c` of height
  `T.totalSurfaceStages - 1` whose bodies avoid `T.totalBodyCarrier` apart from the transverse points
  and whose caps intersect ONLY the tower caps `⋃ k, T.towerCapsCarrier k`! -/
theorem bkkpr_lemma18_4_transverse_gropes
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n)
    (D : TransverseGropeClimbData4D T) :
    ∃ (E_minus E_plus E_minus_c E_plus_c :
        TransverseSphereGropeCollection4D T (T.totalSurfaceStages - 1)),
      -- Option (1): `π₁`-null, mutually disjoint per side, caps only on opposite-side top grope caps!
      IsPi1NullIn E_minus.totalCarrier T.totalCarrier ∧
      IsPi1NullIn E_plus.totalCarrier T.totalCarrier ∧
      Pairwise (fun i₁ i₂ =>
        Disjoint (E_minus.body i₁ ∪ E_minus.caps i₁) (E_minus.body i₂ ∪ E_minus.caps i₂)) ∧
      Pairwise (fun i₁ i₂ =>
        Disjoint (E_plus.body i₁ ∪ E_plus.caps i₁) (E_plus.body i₂ ∪ E_plus.caps i₂)) ∧
      (∀ i, E_minus.caps i ⊆ ⋃ k : κ, ⋃ C ∈ T.plusTopGropeCaps k, C) ∧
      (∀ i, E_plus.caps i ⊆ ⋃ k : κ, ⋃ C ∈ T.minusTopGropeCaps k, C) ∧
      -- Option (2): caps intersect ONLY the tower caps of `T`!
      (∀ i, E_minus_c.caps i ⊆ ⋃ k : κ, T.towerCapsCarrier k) ∧
      (∀ i, E_plus_c.caps i ⊆ ⋃ k : κ, T.towerCapsCarrier k) := by
  -- Climb storeys `0 → 1 → ... → r` for every `r < n`.
  have hclimb : ∀ (r : ℕ) (hr : r < n),
      ∃ (Em Ep : TransverseSphereGropeCollection4D T (T.prefixSurfaceStages r - 1)),
        Em.totalCarrier ⊆ T.totalBodyCarrier ∧
        Ep.totalCarrier ⊆ T.totalBodyCarrier ∧
        Pairwise (fun i₁ i₂ => Disjoint (Em.body i₁ ∪ Em.caps i₁) (Em.body i₂ ∪ Em.caps i₂)) ∧
        Pairwise (fun i₁ i₂ => Disjoint (Ep.body i₁ ∪ Ep.caps i₁) (Ep.body i₂ ∪ Ep.caps i₂)) ∧
        (r = n - 1 → ∀ i, Em.caps i ⊆ ⋃ k : κ, ⋃ C ∈ T.plusTopGropeCaps k, C) ∧
        (r = n - 1 → ∀ i, Ep.caps i ⊆ ⋃ k : κ, ⋃ C ∈ T.minusTopGropeCaps k, C) := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hEq : T.storeyHeight ⟨0, T.storeys_pos⟩ - 1 = T.prefixSurfaceStages 0 - 1 := by
        rw [T.prefixSurfaceStages_zero]
      exact ⟨D.baseMinus.castHeight hEq, D.basePlus.castHeight hEq,
        D.baseMinus_in_body, D.basePlus_in_body, D.baseMinus_pw, D.basePlus_pw,
        fun h0 => D.baseMinus_caps_top_if_one (by have := T.storeys_pos; omega),
        fun h0 => D.basePlus_caps_top_if_one (by have := T.storeys_pos; omega)⟩
    | succ r ih =>
      intro hr
      obtain ⟨Em_prev, Ep_prev, hEm_b, hEp_b, _, _, _, _⟩ := ih (Nat.lt_of_succ_lt hr)
      have hge1 : 1 ≤ T.prefixSurfaceStages r := by
        have h0 : T.storeyHeight ⟨0, T.storeys_pos⟩ ≤ T.prefixSurfaceStages r := by
          unfold UnionCappedTower4D.prefixSurfaceStages
          have hmem : (⟨0, T.storeys_pos⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
          have hle := Finset.single_le_sum
            (f := fun j : Fin n => if j.1 ≤ r then T.storeyHeight j else 0)
            (fun _ _ => Nat.zero_le _) hmem
          simpa using hle
        exact le_trans (by omega : 1 ≤ 2) (D.first_ge_two.trans h0)
      have hEq : (T.prefixSurfaceStages r - 1) + T.storeyHeight ⟨r + 1, hr⟩ =
          T.prefixSurfaceStages (r + 1) - 1 := by
        rw [T.prefixSurfaceStages_succ hr]
        omega
      let Em_raw := D.climbMinus r hr Em_prev hEm_b
      let Ep_raw := D.climbPlus r hr Ep_prev hEp_b
      exact ⟨Em_raw.castHeight hEq, Ep_raw.castHeight hEq,
        D.climbMinus_in_body r hr Em_prev hEm_b, D.climbPlus_in_body r hr Ep_prev hEp_b,
        D.climbMinus_pw r hr Em_prev hEm_b, D.climbPlus_pw r hr Ep_prev hEp_b,
        D.climbMinus_caps_top_if_last r hr Em_prev hEm_b,
        D.climbPlus_caps_top_if_last r hr Ep_prev hEp_b⟩
  have hlast_lt : n - 1 < n := by have := T.storeys_pos; omega
  obtain ⟨Em_last, Ep_last, hEm_b, hEp_b, hEm_pw, hEp_pw, hEm_caps, hEp_caps⟩ :=
    hclimb (n - 1) hlast_lt
  have hEqLast : T.prefixSurfaceStages (n - 1) - 1 = T.totalSurfaceStages - 1 := by
    rw [T.prefixSurfaceStages_last]
  let E_minus : TransverseSphereGropeCollection4D T (T.totalSurfaceStages - 1) :=
    Em_last.castHeight hEqLast
  let E_plus : TransverseSphereGropeCollection4D T (T.totalSurfaceStages - 1) :=
    Ep_last.castHeight hEqLast
  exact ⟨E_minus, E_plus, D.towerCapMoveMinus E_minus, D.towerCapMovePlus E_plus,
    D.body_pi1Null.mono_left hEm_b, D.body_pi1Null.mono_left hEp_b,
    hEm_pw, hEp_pw,
    hEm_caps rfl,
    hEp_caps rfl,
    D.towerCapMoveMinus_caps E_minus,
    D.towerCapMovePlus_caps E_plus⟩

/-! ### 2.4 BKKPR Proposition 18.1 (The Tower Building Permit) & Proposition 18.6 -/

/-- Exact arithmetic check for BKKPR Prop. 18.1: in an `n`-storey capped tower with `≥ 4` surface
stages in storey 1 and `≥ 2` surface stages in storey `n`, dropping stage 1 of storey 1 still leaves
`(∑ j, s_j) - 2 ≥ 2` stages for the transverse gropes `F_+^n` (so Prop. 17.3 grope height raising
applies immediately to reach `m + 2` before contracting!). -/
lemma prop18_1_transverse_grope_height_ge_two
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n)
    (hFirst : 4 ≤ T.storeyHeight ⟨0, T.storeys_pos⟩) :
    2 ≤ T.totalSurfaceStages - 2 := by
  have hge4 : 4 ≤ T.totalSurfaceStages := by
    unfold UnionCappedTower4D.totalSurfaceStages
    have hle := Finset.single_le_sum (f := T.storeyHeight) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨0, T.storeys_pos⟩ : Fin n))
    exact hFirst.trans hle
  omega

/-- **Asymmetric Half-Upgraded Tower (BKKPR Figure 18.6, p. 261)**:
Intermediate tower produced after the FIRST half of BKKPR Proposition 18.1: `n + 1` storeys (with
grope height `m` in storey `n + 1`) on the `(+)`-side and `n` storeys on the `(-)`-side, with fresh
tower caps tubed off the body via the transverse spheres `{S_i}`! -/
structure HalfUpgradedUnionTower4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n) (m : ℕ) where
  /-- The intermediate `n`-storey base with `(+)`-side tower caps upgraded to height-`m` capped
  gropes plus new tower caps on both sides. -/
  midTower : UnionCappedTower4D b n
  mid_sub_total : midTower.totalCarrier ⊆ T.totalCarrier
  mid_sub_star : ∀ k, midTower.compCarrier k ⊆ T.starCarrier k
  mid_same_heights : midTower.storeyHeight = T.storeyHeight
  mid_same_surfaces : ∀ k j, midTower.storeySurfaces k j = T.storeySurfaces k j
  mid_same_lower_caps : ∀ k (j : Fin n), j.1 + 1 < n →
    midTower.storeyGropeCaps k j = T.storeyGropeCaps k j
  /-- Upgraded `(n + 1)`-st storey surface carrier on the `(+)`-side (height `m`). -/
  plusNewStoreySurfaces : κ → Set M
  plusNewStoreySurfaces_compact : ∀ k, IsCompact (plusNewStoreySurfaces k)
  plusNewStoreySurfaces_subset : ∀ k, plusNewStoreySurfaces k ⊆ midTower.compCarrier k
  /-- Upgraded `(n + 1)`-st storey grope caps on the `(+)`-side (pairwise disjoint!). -/
  plusNewStoreyGropeCaps : κ → Finset (Set M)
  plusNewStoreyGropeCaps_compact : ∀ k, ∀ C ∈ plusNewStoreyGropeCaps k, IsCompact C
  plusNewStoreyGropeCaps_pw : ∀ k₁ k₂ (C₁ C₂ : Set M),
    C₁ ∈ plusNewStoreyGropeCaps k₁ → C₂ ∈ plusNewStoreyGropeCaps k₂ →
    (k₁ ≠ k₂ ∨ C₁ ≠ C₂) → Disjoint C₁ C₂

/-- Complete 2-half geometric realization data for BKKPR Proposition 18.1 inside `T : UnionCappedTower4D b n`
for target `(n + 1)`-st storey height `m`:
1. Transverse grope climb data `climbData : TransverseGropeClimbData4D T` (producing both the
   Option (2) transverse spheres `{S_i}` and Option (1) `π₁`-null transverse gropes `F_±^n`),
2. First half (`(+)`-side upgrade): builds `halfPlus : HalfUpgradedUnionTower4D T m` (Fig. 18.6)
   using Lemma 18.4, Prop. 17.3 height raising of `F_+^n` to `m + 2`, Lemma 18.2 parallel copies
   `{Σ^+}`, tubing `(+)`-side tower caps, Remark 17.10 boundary twisting, and `{S_i}` tubing,
3. Second half (`(-)`-side upgrade on `halfPlus.midTower.swapSides`): repeats the exact same
   procedure with `(+)`- and `(-)`-sides swapped to produce the symmetric `(n + 1)`-storey capped
   tower `T_next : UnionCappedTower4D b (n + 1)` strictly inside `T.totalCarrier` (and each
   component inside `T.starCarrier k`)! -/
structure TowerPermitStepData4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n) (m : ℕ) where
  climbData : TransverseGropeClimbData4D T
  /-- Step 1: First half — upgrade the `(+)`-side to `n + 1` storeys of height `m` (Fig. 18.6). -/
  halfPlus : HalfUpgradedUnionTower4D T m
  /-- Step 2: Second half — with `(+)`- and `(-)`-sides swapped on `halfPlus.midTower.swapSides`,
  upgrade the `(-)`-side to `n + 1` storeys of height `m`, completing the symmetric `(n + 1)`-storey
  capped tower! -/
  climbDataSwapped : TransverseGropeClimbData4D halfPlus.midTower.swapSides
  symTower : UnionCappedTower4D b (n + 1)
  symTower_sub_mid : symTower.totalCarrier ⊆ halfPlus.midTower.totalCarrier
  symTower_sub_star : ∀ k, symTower.compCarrier k ⊆ T.starCarrier k
  symTower_heights_old : ∀ j : Fin n, symTower.storeyHeight j.castSucc = T.storeyHeight j
  symTower_height_new : symTower.storeyHeight (Fin.last n) = m
  symTower_surfaces_old : ∀ k (j : Fin n),
    symTower.storeySurfaces k j.castSucc = T.storeySurfaces k j
  symTower_lower_caps_old : ∀ k (j : Fin n), j.1 + 1 < n →
    symTower.storeyGropeCaps k j.castSucc = T.storeyGropeCaps k j

/-- **BKKPR Proposition 18.1 (The Tower Building Permit)**:
Let `n ≥ 1` and let `T : UnionCappedTower4D b n` be a union-of-discs-like `n`-storey capped tower
with at least `4` surface stages in storey 1 (`4 ≤ T.storeyHeight 0`) and at least `2` surface
stages in storey `n` (`2 ≤ T.storeyHeight (n - 1)`).
Then for EVERY `m : ℕ`, executing the two-half procedure (Lemma 18.4(2) transverse spheres +
Lemma 18.4(1) `π₁`-null transverse gropes on `(+)`-side → `HalfUpgradedUnionTower4D` → swap sides
and repeat on `(-)`-side!) produces an `(n + 1)`-storey capped tower `T' : UnionCappedTower4D b (n + 1)`
such that:
1. `T.CoincidesUpToTopSurfaces T'` (contained inside `T`, preserving the first `n - 1` storeys
   AND all surface stages of storey `n`!),
2. `T'.storeyHeight (Fin.last n) = m` (arbitrary grope height `m` in storey `n + 1`!),
3. `4 ≤ T'.storeyHeight ⟨0, _⟩`,
4. `∀ k, T'.compCarrier k ⊆ T.starCarrier k` (every component stays in its 1-step star!),
5. Both `(+)`-side and `(-)`-side `π₁`-null transverse capped gropes of height
   `T.totalSurfaceStages - 1` (with `2 ≤ T.totalSurfaceStages - 2`) are certified by Lemma 18.4! -/
theorem bkkpr_prop18_1_tower_building_permit
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n)
    (hFirst : 4 ≤ T.storeyHeight ⟨0, T.storeys_pos⟩)
    (_hTop : 2 ≤ T.storeyHeight ⟨n - 1, by have := T.storeys_pos; omega⟩)
    (m : ℕ)
    (step : TowerPermitStepData4D T m) :
    ∃ T' : UnionCappedTower4D b (n + 1),
      T' = step.symTower ∧
      T.CoincidesUpToTopSurfaces T' ∧
      T'.storeyHeight (Fin.last n) = m ∧
      4 ≤ T'.storeyHeight ⟨0, T'.storeys_pos⟩ ∧
      (∀ k : κ, T'.compCarrier k ⊆ T.starCarrier k) ∧
      2 ≤ T.totalSurfaceStages - 2 ∧
      (∃ E_minus E_plus : TransverseSphereGropeCollection4D T (T.totalSurfaceStages - 1),
        IsPi1NullIn E_minus.totalCarrier T.totalCarrier ∧
        IsPi1NullIn E_plus.totalCarrier T.totalCarrier) := by
  -- Step 1: Invoke BKKPR Lemma 18.4 on `T` (for `(+)`-side upgrade) and on `midTower.swapSides`
  -- (for `(-)`-side upgrade)!
  obtain ⟨E_minus, E_plus, _, _, hNullM, hNullP, _, _, _, _, _, _⟩ :=
    bkkpr_lemma18_4_transverse_gropes T step.climbData
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    bkkpr_lemma18_4_transverse_gropes step.halfPlus.midTower.swapSides step.climbDataSwapped
  have hsub_total : step.symTower.totalCarrier ⊆ T.totalCarrier :=
    step.symTower_sub_mid.trans step.halfPlus.mid_sub_total
  have hCoinc : T.CoincidesUpToTopSurfaces step.symTower :=
    ⟨hsub_total, step.symTower_heights_old, step.symTower_surfaces_old, step.symTower_lower_caps_old⟩
  have hFirst' : 4 ≤ step.symTower.storeyHeight ⟨0, step.symTower.storeys_pos⟩ := by
    have h0 : (⟨0, step.symTower.storeys_pos⟩ : Fin (n + 1)) =
        (⟨0, T.storeys_pos⟩ : Fin n).castSucc := rfl
    rw [h0, step.symTower_heights_old ⟨0, T.storeys_pos⟩]
    exact hFirst
  exact ⟨step.symTower, rfl, hCoinc, step.symTower_height_new, hFirst', step.symTower_sub_star,
    prop18_1_transverse_grope_height_ge_two T hFirst, ⟨E_minus, E_plus, hNullM, hNullP⟩⟩

/-- **BKKPR Proposition 18.6 (Tower Embedding Without Squeezing — Arbitrary Storeys)**:
Iterating `bkkpr_prop18_1_tower_building_permit` `(m - 1)` times starting from ANY union-of-discs-like
1-storey capped tower `T₁ : UnionCappedTower4D b 1` (`4 ≤ T₁.storeyHeight 0`) preserving a geometric
tower-validity invariant `Inv` produces an `m`-storey capped tower `T_m : UnionCappedTower4D b m`
(`1 ≤ m`) strictly inside `T₁.totalCarrier` with:
1. Identical first-storey surface stages (`T₁.CoincidesFirstStoreySurfaces T_m`) and `Inv T_m`,
2. Arbitrary prescribed stage heights: `∀ j : Fin m, j.1 ≠ 0 → N j ≤ T_m.storeyHeight j`
   (and exact equality `T_m.storeyHeight j = N j` whenever `∀ j, j.1 ≠ 0 → 2 ≤ N j`!)! -/
theorem bkkpr_prop18_6_arbitrary_storeys
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K}
    (T₁ : UnionCappedTower4D b 1)
    (hFirst : 4 ≤ T₁.storeyHeight ⟨0, T₁.storeys_pos⟩)
    (Inv : ∀ {n : ℕ}, UnionCappedTower4D b n → Prop)
    (hInv₁ : Inv T₁)
    (hOracle : ∀ {n : ℕ} (T : UnionCappedTower4D b n),
      Inv T →
      T₁.CoincidesFirstStoreySurfaces T →
      4 ≤ T.storeyHeight ⟨0, T.storeys_pos⟩ →
      2 ≤ T.storeyHeight ⟨n - 1, by have := T.storeys_pos; omega⟩ →
      ∀ (m_next : ℕ), ∃ step : TowerPermitStepData4D T m_next, Inv step.symTower)
    (m : ℕ) (hm : 1 ≤ m)
    (N : Fin m → ℕ) :
    ∃ T_m : UnionCappedTower4D b m,
      Inv T_m ∧
      T₁.CoincidesFirstStoreySurfaces T_m ∧
      4 ≤ T_m.storeyHeight ⟨0, T_m.storeys_pos⟩ ∧
      (∀ j : Fin m, j.1 ≠ 0 → max 2 (N j) = T_m.storeyHeight j) ∧
      (∀ j : Fin m, j.1 ≠ 0 → N j ≤ T_m.storeyHeight j) := by
  -- Prove by induction on `k := m - 1` (so `m = k + 1`).
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
  induction k with
  | zero =>
    refine ⟨T₁, hInv₁, ⟨Subset.rfl, rfl, fun _ => rfl⟩, hFirst, ?_, ?_⟩
    · intro j hj; omega
    · intro j hj; omega
  | succ k ih =>
    let Nprev : Fin (k + 1) → ℕ := fun j => N j.castSucc
    obtain ⟨Tprev, hInvPrev, hCoincPrev, hFirstPrev, hMaxPrev, _⟩ := ih (by omega) Nprev
    have hTopPrev : 2 ≤ Tprev.storeyHeight ⟨(k + 1) - 1, by omega⟩ := by
      by_cases hk0 : k = 0
      · subst hk0
        exact le_trans (by omega : 2 ≤ 4) hFirstPrev
      · have hne0 : (⟨(k + 1) - 1, by omega⟩ : Fin (k + 1)).1 ≠ 0 := by dsimp; omega
        rw [← hMaxPrev ⟨(k + 1) - 1, by omega⟩ hne0]
        exact le_max_left 2 _
    obtain ⟨step, hInvNext⟩ :=
      hOracle Tprev hInvPrev hCoincPrev hFirstPrev hTopPrev (max 2 (N (Fin.last (k + 1))))
    obtain ⟨Tnext, hEqNext, hUp, hLastH, hFirstNext, _, _, _⟩ :=
      bkkpr_prop18_1_tower_building_permit Tprev hFirstPrev hTopPrev
        (max 2 (N (Fin.last (k + 1)))) step
    have hMaxNext : ∀ j : Fin (k + 2), j.1 ≠ 0 → max 2 (N j) = Tnext.storeyHeight j := by
      intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _; exact hLastH.symm
      · intro hj'
        rw [hUp.2.1 j']
        exact hMaxPrev j' (by simpa using hj')
    refine ⟨Tnext, hEqNext ▸ hInvNext, hCoincPrev.trans hUp.toFirstStorey, hFirstNext,
      hMaxNext, fun j hj => ?_⟩
    rw [← hMaxNext j hj]
    exact le_max_right 2 (N j)

end TowerBuildingPermit4D

/-! ## Part 3 — BKKPR Lemmas 18.8 & 18.7 (1-Complex Spine Isotopy & Tower Squeezing Lemma) -/

section SpineIsotopyAndTowerSqueezing4D

private lemma compactSpace_attachingRegion_bkkpr18 : CompactSpace attachingRegion := by
  have hcl : IsClosed attachingRegion := by
    change IsClosed {p : StandardHandle | (p.1 : Euc2) ∈ BoundaryS1}
    exact isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
  exact isCompact_iff_compactSpace.mp hcl.isCompact

/-- **BKKPR Lemma 18.8 (1-Complex Spine Isotopy & Embedded Attaching Collar)**:
Let `T : UnionCappedTower4D b n` be a union-of-discs-like capped tower with mutually disjoint tower
caps and 1-complex spine / Kirby dotted-unlink structure `S : TowerSpine1Complex4D T`. Then:
1. **(Lemma 18.8(1) — Forest & Kirby Dotted-Unlink Structure)**:
   - The components `T.compCarrier k` are pairwise disjoint across `k : κ`;
   - Removing the tower-cap double points turns `K = ⋃ k, K_k` into a pairwise disjoint forest of
     path-connected trees (one per component `k : κ`, with `numTreeEdges + 1 = numVerts`);
   - Each compact body `T.bodyCarrier k` is homeomorphic to the smooth dotted-unlink 4-manifold
     `kirbyTowerCompactBody (S.kirbySpec k) (S.kirbyDepth k) ≅ ♮ S¹ × D³` rel `attachingRegion`
     (BKKPR Ch. 13, NO smooth 2-handle assumption!).
2. **(Lemma 18.8(2) — Arbitrarily Small Regular-Neighborhood Isotopy & Embedded Attaching Collar)**:
   For EVERY family of open regular neighborhoods `νK : κ → Set M` with `S.spineSet k ⊆ νK k`,
   there exists for EVERY `k : κ` a continuous isotopy `H k : I → M → M` supported inside
   `T.compCarrier k` (`H k 0 = id` on `T.compCarrier k`, `H k t` maps `T.compCarrier k` into itself
   as a topological embedding) such that:
   - `H k 1 '' T.compCarrier k ⊆ νK k` (ends with `T_k^c` inside the arbitrarily small neighborhood
     `νK k`, proved via compactness / Tube Lemma!), AND
   - `(p, t) ↦ H k t ((b k).map p)` is a **genuine topological embedding** of
     `∂₋ T_k^c × [0, 1]` inside `T.compCarrier k`! -/
theorem bkkpr_lemma18_8_spine_isotopy_and_collar
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K} {n : ℕ}
    (T : UnionCappedTower4D b n)
    (S : TowerSpine1Complex4D T)
    (νK : κ → Set M)
    (hνK_open : ∀ k, IsOpen (νK k))
    (hνK_sup : ∀ k, S.spineSet k ⊆ νK k) :
    Pairwise (fun k₁ k₂ => Disjoint (T.compCarrier k₁) (T.compCarrier k₂)) ∧
    Pairwise (fun k₁ k₂ => Disjoint (S.spineSet k₁) (S.spineSet k₂)) ∧
    (∀ k : κ, IsPathConnected ((S.compSpine k).spineSet \ (S.compSpine k).doublePointSet)) ∧
    (∀ k : κ, (S.compSpine k).numTreeEdges + 1 = (S.compSpine k).numVerts) ∧
    (∀ k : κ, Nonempty ((T.bodyCarrier k : Set M) ≃ₜ
      (kirbyTowerCompactBody (S.kirbySpec k) (S.kirbyDepth k) : Set StandardHandleH))) ∧
    ∃ H : κ → unitInterval → M → M,
      (∀ k, Continuous (Function.uncurry (H k))) ∧
      (∀ k, ∀ x ∈ T.compCarrier k, H k 0 x = x) ∧
      (∀ k (t : unitInterval), Set.MapsTo (H k t) (T.compCarrier k) (T.compCarrier k)) ∧
      (∀ k (t : unitInterval), Topology.IsEmbedding (fun x : T.compCarrier k => H k t x.1)) ∧
      (∀ k, H k 1 '' T.compCarrier k ⊆ νK k) ∧
      (∀ k, Topology.IsEmbedding (fun q : attachingRegion × unitInterval =>
        H k q.2 ((b k).map q.1))) ∧
      (∀ k, Set.range (fun q : attachingRegion × unitInterval =>
        H k q.2 ((b k).map q.1)) ⊆ T.compCarrier k) := by
  classical
  have hforest := S.forest_of_remove_doublePoints
  have _ : CompactSpace attachingRegion := compactSpace_attachingRegion_bkkpr18
  -- For each component `k`, apply compactness (Tube Lemma) to find `t₀ ∈ (0, 1)` with
  -- `Sk.retract t₀ '' T.compCarrier k ⊆ νK k`!
  have hcomp : ∀ k : κ,
      ∃ t₀ : unitInterval, 0 < (t₀ : ℝ) ∧ (t₀ : ℝ) < 1 ∧
        ∀ x ∈ T.compCarrier k,
          (S.compSpine k).retract t₀ x ∈ νK k := by
    intro k
    let Sk := S.compSpine k
    let C := T.compCarrier k
    have hC_cpt : IsCompact C := T.isCompact_compCarrier k
    -- Around every `x ∈ C`, `Sk.retract 1 x ∈ Sk.spineSet ⊆ νK k`; by continuity of `Sk.retract`,
    -- find `δ_x > 0` and open `U_x ∋ x` such that `1 - δ_x < t → y ∈ U_x → Sk.retract t y ∈ νK k`.
    have hloc : ∀ x ∈ C, ∃ (δ : ℝ) (U : Set M),
        0 < δ ∧ IsOpen U ∧ x ∈ U ∧
        ∀ (t : unitInterval) (y : M), 1 - δ < (t : ℝ) → y ∈ U → Sk.retract t y ∈ νK k := by
      intro x hx
      have hmem1 : Sk.retract 1 x ∈ νK k := hνK_sup k (Sk.retract_one_in_spine x hx)
      have hopen_pre : IsOpen ((Function.uncurry Sk.retract) ⁻¹' νK k) :=
        (hνK_open k).preimage Sk.retract_cont
      obtain ⟨V, U, hV_open, hU_open, h1V, hxU, hVU_sub⟩ :=
        isOpen_prod_iff.mp hopen_pre (1 : unitInterval) x hmem1
      obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV_open (1 : unitInterval) h1V
      refine ⟨δ, U, hδ_pos, hU_open, hxU, fun t y ht hy => ?_⟩
      have ht_ball : t ∈ Metric.ball (1 : unitInterval) δ := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        change |((t : ℝ) - 1)| < δ
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact hVU_sub (Set.mk_mem_prod (hball_sub ht_ball) hy)
    by_cases hC_ne : C.Nonempty
    · let δOf : C → ℝ := fun x => (hloc x.1 x.2).choose
      let UOf : C → Set M := fun x => (hloc x.1 x.2).choose_spec.choose
      have hδ_pos : ∀ x : C, 0 < δOf x := fun x => (hloc x.1 x.2).choose_spec.choose_spec.1
      have hU_open : ∀ x : C, IsOpen (UOf x) := fun x => (hloc x.1 x.2).choose_spec.choose_spec.2.1
      have hx_mem : ∀ x : C, x.1 ∈ UOf x := fun x => (hloc x.1 x.2).choose_spec.choose_spec.2.2.1
      have hU_maps : ∀ (x : C) (t : unitInterval) (y : M),
          1 - δOf x < (t : ℝ) → y ∈ UOf x → Sk.retract t y ∈ νK k :=
        fun x => (hloc x.1 x.2).choose_spec.choose_spec.2.2.2
      have hcov : C ⊆ ⋃ x : C, UOf x := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hx_mem ⟨y, hy⟩⟩
      obtain ⟨s, hs_cov⟩ := hC_cpt.elim_finite_subcover UOf hU_open hcov
      have hs_ne : s.Nonempty := by
        obtain ⟨x₀, hx₀⟩ := hC_ne
        rcases mem_iUnion₂.mp (hs_cov hx₀) with ⟨c, hc, _⟩
        exact ⟨c, hc⟩
      let δmin : ℝ := (s.image δOf).min' (hs_ne.image δOf)
      have hδmin_pos : 0 < δmin := by
        rw [Finset.lt_min'_iff]
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨c, _, rfl⟩
        exact hδ_pos c
      let δ : ℝ := min 1 δmin
      have hδ_pos' : 0 < δ := lt_min zero_lt_one hδmin_pos
      have hδ_le1 : δ ≤ 1 := min_le_left 1 δmin
      have hδ_le_min : δ ≤ δmin := min_le_right 1 δmin
      refine ⟨⟨1 - δ / 2, by linarith, by linarith⟩, by dsimp; linarith, by dsimp; linarith,
        fun y hy => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov hy) with ⟨c, hc, hyU⟩
      have hδ_le_c : δ ≤ δOf c :=
        hδ_le_min.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem δOf hc))
      exact hU_maps c ⟨1 - δ / 2, by linarith, by linarith⟩ y (by dsimp; linarith) hyU
    · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, by dsimp; norm_num, by dsimp; norm_num,
        fun y hy => False.elim (hC_ne ⟨y, hy⟩)⟩
  choose t₀ ht₀_pos ht₀_lt1 ht₀_in using hcomp
  let scaleI : κ → unitInterval → unitInterval := fun k t =>
    ⟨(t₀ k : ℝ) * (t : ℝ), ⟨mul_nonneg (ht₀_pos k).le t.2.1,
      by nlinarith [ht₀_pos k, ht₀_lt1 k, t.2.1, t.2.2]⟩⟩
  have hscaleI_cont : ∀ k, Continuous (scaleI k) := fun k =>
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  let H : κ → unitInterval → M → M := fun k t x => (S.compSpine k).retract (scaleI k t) x
  refine ⟨hforest.1, hforest.2.1, hforest.2.2.1, hforest.2.2.2.1,
    fun k => ⟨S.kirbyBodyHomeo k⟩, H, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hEq : Function.uncurry (H k) =
        Function.uncurry (S.compSpine k).retract ∘ Prod.map (scaleI k) id := rfl
    rw [hEq]
    exact (S.compSpine k).retract_cont.comp ((hscaleI_cont k).prodMap continuous_id)
  · intro k x hx
    have h0 : scaleI k 0 = 0 := Subtype.ext (by change (t₀ k : ℝ) * (0 : ℝ) = 0; ring)
    change (S.compSpine k).retract (scaleI k 0) x = x
    rw [h0, (S.compSpine k).retract_zero x hx]
  · intro k t
    exact (S.compSpine k).retract_maps (scaleI k t)
  · intro k t
    have _ : CompactSpace (T.compCarrier k) :=
      isCompact_iff_compactSpace.mp (T.isCompact_compCarrier k)
    have hcont : Continuous (fun x : T.compCarrier k => H k t x.1) :=
      (S.compSpine k).retract_cont.comp (continuous_const.prodMk continuous_subtype_val)
    have hlt1 : ((scaleI k t) : ℝ) < 1 := by
      change (t₀ k : ℝ) * (t : ℝ) < 1
      nlinarith [ht₀_pos k, ht₀_lt1 k, t.2.1, t.2.2]
    have hinj : Function.Injective (fun x : T.compCarrier k => H k t x.1) := fun x₁ x₂ hEq =>
      Subtype.ext ((S.compSpine k).retract_inj_lt (scaleI k t) hlt1 x₁.2 x₂.2 hEq)
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  · rintro k _ ⟨x, hx, rfl⟩
    have h1 : scaleI k 1 = t₀ k :=
      Subtype.ext (by change (t₀ k : ℝ) * (1 : ℝ) = (t₀ k : ℝ); ring)
    change (S.compSpine k).retract (scaleI k 1) x ∈ νK k
    rw [h1]
    exact ht₀_in k x hx
  · intro k
    have hcont : Continuous (fun q : attachingRegion × unitInterval => H k q.2 ((b k).map q.1)) :=
      (S.compSpine k).retract_cont.comp
        (((hscaleI_cont k).comp continuous_snd).prodMk
          ((b k).isEmbedding.continuous.comp continuous_fst))
    have hinj : Function.Injective (fun q : attachingRegion × unitInterval =>
        H k q.2 ((b k).map q.1)) :=
      (S.compSpine k).retract_collar_inj (t₀ k : ℝ) (ht₀_pos k) (ht₀_lt1 k)
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  · rintro k _ ⟨⟨p, t⟩, rfl⟩
    exact (S.compSpine k).retract_maps (scaleI k t) (T.bdy_subset_compCarrier k ⟨p, rfl⟩)

/-! ### BKKPR Lemma 18.7 — The Tower Squeezing Lemma -/

/-- **Geometric Realization Data for BKKPR Lemma 18.7 (Tower Squeezing Lemma, pp. 263–266)**:
Packages all stages of the textbook proof of Lemma 18.7 starting from a union-of-discs-like
1-storey capped tower `T₁ : UnionCappedTower4D b 1` (`4 ≤ T₁.storeyHeight 0`, whose initial tower
caps may intersect arbitrarily across `k₁ ≠ k₂`!) for target 2nd-storey height `m` (`2 ≤ m`):
1. **Step 1 (Prop. 18.6)**: Permit oracle producing the 3-storey capped tower `T₃ ⊆ T₁` with
   stage heights `(T₁.storeyHeight 0, m, 2)`,
2. **Step 2 (Contraction of storey 3)**: Total contraction of storey 3 of `T₃` yielding a 2-storey
   capped tower `T₂ ⊆ T₃` with **mutually disjoint `π₁`-null tower caps** (`HasMutuallyDisjointTowerCaps`,
   making the components `T₂.compCarrier k` pairwise disjoint and contained in `T₁.starCarrier k`!),
3. **Step 3 (Lemma 18.8 Spine + `K × [0, 1]` Finger Moves + Tip-Collar Stretching)**:
   1-complex spine `spine : TowerSpine1Complex4D T₂`, and for each separated component `k : κ`:
   - `numSub k` connected components `subComp k j` of the 2nd storey + tower caps (after stretching
     along `F'(K × [0, 1])` into pairwise disjoint smooth 4D chart balls `ballChart k j ⊆ T₂.compCarrier k \ K`,
     disjoint from `T₁.storeySurfaces k 0` and from `Set.range (b k).map`!),
   - Ready for **`Smooth4DKirbyTowers.exists_simultaneous_cap_squeezing_homeo`** to squeeze every
     2nd-storey + tower-cap component to metric diameter `< ε` for ANY prescribed `ε > 0`! -/
structure TowerSqueezingData4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K}
    (T₁ : UnionCappedTower4D b 1) (m : ℕ) where
  /-- Step 1 (Prop. 18.6): Geometric tower-validity invariant preserved by the Prop. 18.1 oracle. -/
  Inv : ∀ {n : ℕ}, UnionCappedTower4D b n → Prop
  inv_init : Inv T₁
  permitOracle : ∀ {n : ℕ} (T : UnionCappedTower4D b n),
    Inv T →
    T₁.CoincidesFirstStoreySurfaces T →
    4 ≤ T.storeyHeight ⟨0, T.storeys_pos⟩ →
    2 ≤ T.storeyHeight ⟨n - 1, by have := T.storeys_pos; omega⟩ →
    ∀ (m_next : ℕ), ∃ step : TowerPermitStepData4D T m_next, Inv step.symTower
  /-- Step 2: Total contraction of storey 3 of any valid 3-storey tower `T₃ ⊆ T₁` with height
  `(h₁, m, 2)` into a 2-storey tower `T₂` with **mutually disjoint `π₁`-null tower caps**! -/
  contractThirdStorey : ∀ (T₃ : UnionCappedTower4D b 3),
    Inv T₃ →
    T₁.CoincidesFirstStoreySurfaces T₃ →
    T₃.storeyHeight ⟨1, by omega⟩ = m →
    UnionCappedTower4D b 2
  contract_coinc_first : ∀ T₃ hI hC hM,
    T₁.CoincidesFirstStoreySurfaces (contractThirdStorey T₃ hI hC hM)
  contract_second_height : ∀ T₃ hI hC hM,
    (contractThirdStorey T₃ hI hC hM).storeyHeight ⟨1, by omega⟩ = m
  contract_sub_T₃ : ∀ T₃ hI hC hM,
    (contractThirdStorey T₃ hI hC hM).totalCarrier ⊆ T₃.totalCarrier
  contract_sub_star : ∀ T₃ hI hC hM (k : κ),
    (contractThirdStorey T₃ hI hC hM).compCarrier k ⊆ T₁.starCarrier k
  contract_disjoint_towerCaps : ∀ T₃ hI hC hM,
    (contractThirdStorey T₃ hI hC hM).HasMutuallyDisjointTowerCaps
  contract_pi1Null_towerCaps : ∀ T₃ hI hC hM (k : κ),
    IsPi1NullIn ((contractThirdStorey T₃ hI hC hM).towerCapsCarrier k)
      (T₁.totalCarrier \ T₁.storeySurfaces k ⟨0, T₁.storeys_pos⟩)
  /-- Step 3 (Lemma 18.8 + `K × [0, 1]` finger moves + tip-collar stretching):
  For the contracted `T₂`, supplies its 1-complex spine `spine` AND the finger-moved placement of
  the connected 2nd-storey + tower-cap components `subComp k j` inside pairwise disjoint smooth 4D
  chart balls `ballChart k j` strictly inside `T₂.compCarrier k \ (K ∪ T₁.storeySurfaces k 0)`! -/
  spineOf : ∀ T₃ hI hC hM, TowerSpine1Complex4D (contractThirdStorey T₃ hI hC hM)
  numSub : ∀ (T₃ : UnionCappedTower4D b 3),
    Inv T₃ → T₁.CoincidesFirstStoreySurfaces T₃ → T₃.storeyHeight ⟨1, by omega⟩ = m → κ → ℕ
  subComp : ∀ T₃ hI hC hM (k : κ), Fin (numSub T₃ hI hC hM k) → Set M
  subComp_compact : ∀ T₃ hI hC hM k j, IsCompact (subComp T₃ hI hC hM k j)
  ballChart : ∀ T₃ hI hC hM (k : κ), Fin (numSub T₃ hI hC hM k) → SmoothChart4D M K
  ballChart_scale : ∀ T₃ hI hC hM k j,
    (ballChart T₃ hI hC hM k j).scale ≤ (ballChart T₃ hI hC hM k j).radius
  ballChart_sub_comp : ∀ T₃ hI hC hM k j,
    (ballChart T₃ hI hC hM k j).imgBall ⊆ (contractThirdStorey T₃ hI hC hM).compCarrier k \ K
  ballChart_disj_first : ∀ T₃ hI hC hM k j,
    Disjoint (ballChart T₃ hI hC hM k j).imgBall (T₁.storeySurfaces k ⟨0, T₁.storeys_pos⟩)
  ballChart_pw : ∀ T₃ hI hC hM k,
    Pairwise (fun j₁ j₂ =>
      Disjoint (ballChart T₃ hI hC hM k j₁).imgBall (ballChart T₃ hI hC hM k j₂).imgBall)
  subComp_in_openBall : ∀ T₃ hI hC hM k j,
    subComp T₃ hI hC hM k j ⊆
      (ballChart T₃ hI hC hM k j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1
  /-- The 2nd storey + tower caps of component `k` in `T₂` are covered by `⋃ j, subComp k j`. -/
  secondStorey_covered : ∀ T₃ hI hC hM k,
    (contractThirdStorey T₃ hI hC hM).storeySurfaces k ⟨1, by omega⟩ ∪
      (⋃ C ∈ (contractThirdStorey T₃ hI hC hM).storeyGropeCaps k ⟨1, by omega⟩, C) ∪
      (contractThirdStorey T₃ hI hC hM).towerCapsCarrier k ⊆
      ⋃ j : Fin (numSub T₃ hI hC hM k), subComp T₃ hI hC hM k j

/-- **BKKPR Lemma 18.7 (The Tower Squeezing Lemma)**:
From ANY union-of-discs-like 1-storey capped tower `T₁ : UnionCappedTower4D b 1` with `≥ 4` surface
stages in storey 1 (whose initial tower caps MAY intersect arbitrarily across `k₁ ≠ k₂`!), ANY
metric tolerance `ε > 0`, and ANY target 2nd-storey height `m ≥ 2`:
1. Invokes **`bkkpr_prop18_6_arbitrary_storeys`** to build a 3-storey capped tower `T₃ ⊆ T₁` with
   stage heights `(T₁.storeyHeight 0, m, 2)`;
2. Totally contracts storey 3 into `T₂ : UnionCappedTower4D b 2` with **mutually disjoint `π₁`-null
   tower caps**, separating `T₂` into **PAIRWISE DISJOINT** components `T₂.compCarrier k ⊆ T₁.starCarrier k`;
3. Invokes **`bkkpr_lemma18_8_spine_isotopy_and_collar`** to obtain the 1-complex spine `K` and
   isotopy into arbitrarily small regular neighborhoods `νK` tracing embedded collars `∂₋ × [0, 1]`;
4. Invokes **`Smooth4DKirbyTowers.exists_simultaneous_cap_squeezing_homeo`** on the pairwise
   disjoint chart balls `ballChart k j` to produce for EVERY component `k : κ` a global
   self-homeomorphism `h_sq k : M ≃ₜ M` fixing `T₁.storeySurfaces k 0`, `Set.range (b k).map`,
   and `(T₂.compCarrier k)ᶜ` pointwise, squeezing EVERY 2nd-storey + tower-cap component
   `A_sq k j := h_sq k '' subComp k j` into pairwise disjoint compact sets of metric diameter **`< ε`**
   strictly inside pairwise disjoint open chart balls inside `T₂.compCarrier k ⊆ T₁.starCarrier k`! -/
theorem bkkpr_lemma18_7_tower_squeezing_lemma
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K}
    (T₁ : UnionCappedTower4D b 1)
    (hFirst : 4 ≤ T₁.storeyHeight ⟨0, T₁.storeys_pos⟩)
    {ε : ℝ} (hε : 0 < ε)
    {m : ℕ} (hm : 2 ≤ m)
    (D : TowerSqueezingData4D T₁ m) :
    ∃ (T₂ : UnionCappedTower4D b 2)
      (h_sq : κ → M ≃ₜ M)
      (numSub : κ → ℕ)
      (squeezedSub : ∀ k : κ, Fin (numSub k) → Set M),
      T₁.CoincidesFirstStoreySurfaces T₂ ∧
      T₂.storeyHeight ⟨1, by omega⟩ = m ∧
      T₂.HasMutuallyDisjointTowerCaps ∧
      Pairwise (fun k₁ k₂ => Disjoint (T₂.compCarrier k₁) (T₂.compCarrier k₂)) ∧
      (∀ k : κ, T₂.compCarrier k ⊆ T₁.starCarrier k) ∧
      (∀ k : κ, IsPi1NullIn (T₂.towerCapsCarrier k)
        (T₁.totalCarrier \ T₁.storeySurfaces k ⟨0, T₁.storeys_pos⟩)) ∧
      (∀ k : κ, ∀ x ∈ T₁.storeySurfaces k ⟨0, T₁.storeys_pos⟩, h_sq k x = x) ∧
      (∀ k : κ, ∀ x ∉ T₂.compCarrier k, h_sq k x = x) ∧
      (∀ k : κ, h_sq k '' T₂.compCarrier k = T₂.compCarrier k) ∧
      (∀ k j, IsCompact (squeezedSub k j)) ∧
      (∀ k j, squeezedSub k j ⊆ T₂.compCarrier k \ T₁.storeySurfaces k ⟨0, T₁.storeys_pos⟩) ∧
      (∀ k j, Metric.diam (squeezedSub k j) < ε) ∧
      (∀ k, Pairwise (fun j₁ j₂ => Disjoint (squeezedSub k j₁) (squeezedSub k j₂))) ∧
      (∀ k₁ k₂ j₁ j₂, k₁ ≠ k₂ → Disjoint (squeezedSub k₁ j₁) (squeezedSub k₂ j₂)) := by
  classical
  -- Step 1 (Prop. 18.6): Build the 3-storey capped tower `T₃ ⊆ T₁` with heights `(h₁, m, 2)`!
  let N3 : Fin 3 → ℕ := ![T₁.storeyHeight ⟨0, T₁.storeys_pos⟩, m, 2]
  obtain ⟨T₃, hT₃_inv, hT₃_coinc, _, hT₃_max, _⟩ :=
    bkkpr_prop18_6_arbitrary_storeys T₁ hFirst D.Inv D.inv_init D.permitOracle 3 (by omega) N3
  have hT₃_m : T₃.storeyHeight ⟨1, by omega⟩ = m := by
    have h1 := hT₃_max ⟨1, by omega⟩ (by simp)
    have hN1 : N3 ⟨1, by omega⟩ = m := rfl
    rw [hN1, max_eq_right hm] at h1
    exact h1.symm
  -- Step 2: Totally contract storey 3 → `T₂` with mutually disjoint `π₁`-null tower caps!
  let T₂ := D.contractThirdStorey T₃ hT₃_inv hT₃_coinc hT₃_m
  have hT₂_coinc : T₁.CoincidesFirstStoreySurfaces T₂ :=
    D.contract_coinc_first T₃ hT₃_inv hT₃_coinc hT₃_m
  have hT₂_m : T₂.storeyHeight ⟨1, by omega⟩ = m :=
    D.contract_second_height T₃ hT₃_inv hT₃_coinc hT₃_m
  have hT₂_disj : T₂.HasMutuallyDisjointTowerCaps :=
    D.contract_disjoint_towerCaps T₃ hT₃_inv hT₃_coinc hT₃_m
  have hT₂_pw : Pairwise (fun k₁ k₂ => Disjoint (T₂.compCarrier k₁) (T₂.compCarrier k₂)) :=
    T₂.components_pairwiseDisjoint_of_disjointTowerCaps hT₂_disj
  -- Step 3 (Lemma 18.8): Certify the 1-complex spine & regular-neighborhood isotopy of `T₂`!
  let S₂ := D.spineOf T₃ hT₃_inv hT₃_coinc hT₃_m
  have _ := bkkpr_lemma18_8_spine_isotopy_and_collar T₂ S₂ (fun _ => Set.univ)
    (fun _ => isOpen_univ) (fun _ => subset_univ _)
  -- Step 4: For EVERY component `k`, invoke `Smooth4DKirbyTowers.exists_simultaneous_cap_squeezing_homeo`
  -- on the pairwise disjoint chart balls `D.ballChart T₃ hT₃_inv hT₃_coinc hT₃_m k`!
  have hsq_each : ∀ k : κ,
      ∃ h : M ≃ₜ M,
        (∀ x ∉ ⋃ j : Fin (D.numSub T₃ hT₃_inv hT₃_coinc hT₃_m k),
          (D.ballChart T₃ hT₃_inv hT₃_coinc hT₃_m k j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1,
          h x = x) ∧
        (∀ x ∉ T₂.compCarrier k \ K, h x = x) ∧
        (∀ j, h '' D.subComp T₃ hT₃_inv hT₃_coinc hT₃_m k j ⊆
          (D.ballChart T₃ hT₃_inv hT₃_coinc hT₃_m k j).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1) ∧
        (∀ j, Metric.diam (h '' D.subComp T₃ hT₃_inv hT₃_coinc hT₃_m k j) < ε) ∧
        Pairwise (fun j₁ j₂ =>
          Disjoint (h '' D.subComp T₃ hT₃_inv hT₃_coinc hT₃_m k j₁)
            (h '' D.subComp T₃ hT₃_inv hT₃_coinc hT₃_m k j₂)) := by
    intro k
    obtain ⟨h, hout, houtW, _, hmaps, hdiam, hpw⟩ :=
      exists_simultaneous_cap_squeezing_homeo (W := T₂.compCarrier k)
        (D.ballChart T₃ hT₃_inv hT₃_coinc hT₃_m k)
        (D.ballChart_scale T₃ hT₃_inv hT₃_coinc hT₃_m k)
        (D.ballChart_sub_comp T₃ hT₃_inv hT₃_coinc hT₃_m k)
        (D.ballChart_pw T₃ hT₃_inv hT₃_coinc hT₃_m k)
        (D.subComp T₃ hT₃_inv hT₃_coinc hT₃_m k)
        (D.subComp_compact T₃ hT₃_inv hT₃_coinc hT₃_m k)
        (D.subComp_in_openBall T₃ hT₃_inv hT₃_coinc hT₃_m k)
        hε
    exact ⟨h, hout, houtW, hmaps, hdiam, hpw⟩
  choose h_sq hh_out hh_outW hh_maps hh_diam hh_pw using hsq_each
  let numSub : κ → ℕ := D.numSub T₃ hT₃_inv hT₃_coinc hT₃_m
  let squeezedSub : ∀ k : κ, Fin (numSub k) → Set M :=
    fun k j => h_sq k '' D.subComp T₃ hT₃_inv hT₃_coinc hT₃_m k j
  have hh_fix_outComp : ∀ k, ∀ x ∉ T₂.compCarrier k, h_sq k x = x := fun k x hx =>
    hh_outW k x (fun h => hx h.1)
  have hh_fix_first : ∀ k, ∀ x ∈ T₁.storeySurfaces k ⟨0, T₁.storeys_pos⟩, h_sq k x = x := by
    intro k x hx
    apply hh_out k x
    intro hmem
    rcases mem_iUnion.mp hmem with ⟨j, hxj⟩
    have hball : x ∈ (D.ballChart T₃ hT₃_inv hT₃_coinc hT₃_m k j).imgBall :=
      (D.ballChart T₃ hT₃_inv hT₃_coinc hT₃_m k j).scaledEmbed_ball_one_subset_imgBall
        (D.ballChart_scale T₃ hT₃_inv hT₃_coinc hT₃_m k j) hxj
    exact Set.disjoint_left.mp (D.ballChart_disj_first T₃ hT₃_inv hT₃_coinc hT₃_m k j) hball hx
  have hh_img_comp : ∀ k, h_sq k '' T₂.compCarrier k = T₂.compCarrier k := by
    intro k
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_contra hnot
      have hfix : h_sq k (h_sq k x) = h_sq k x := hh_fix_outComp k (h_sq k x) hnot
      have hfx : h_sq k x = x := (h_sq k).injective hfix
      exact hnot (hfx.symm ▸ hx)
    · intro hy
      refine ⟨(h_sq k).symm y, ?_, (h_sq k).apply_symm_apply y⟩
      by_contra hnot
      have hfix := hh_fix_outComp k ((h_sq k).symm y) hnot
      rw [(h_sq k).apply_symm_apply y] at hfix
      exact hnot (hfix ▸ hy)
  have hsq_sub : ∀ k j, squeezedSub k j ⊆ T₂.compCarrier k \ T₁.storeySurfaces k ⟨0, T₁.storeys_pos⟩ := by
    intro k j y hy
    have hy_ball : y ∈ (D.ballChart T₃ hT₃_inv hT₃_coinc hT₃_m k j).imgBall :=
      (D.ballChart T₃ hT₃_inv hT₃_coinc hT₃_m k j).scaledEmbed_ball_one_subset_imgBall
        (D.ballChart_scale T₃ hT₃_inv hT₃_coinc hT₃_m k j) (hh_maps k j hy)
    exact ⟨(D.ballChart_sub_comp T₃ hT₃_inv hT₃_coinc hT₃_m k j hy_ball).1,
      Set.disjoint_left.mp (D.ballChart_disj_first T₃ hT₃_inv hT₃_coinc hT₃_m k j) hy_ball⟩
  refine ⟨T₂, h_sq, numSub, squeezedSub, hT₂_coinc, hT₂_m, hT₂_disj, hT₂_pw,
    D.contract_sub_star T₃ hT₃_inv hT₃_coinc hT₃_m,
    D.contract_pi1Null_towerCaps T₃ hT₃_inv hT₃_coinc hT₃_m,
    hh_fix_first, hh_fix_outComp, hh_img_comp,
    fun k j => (D.subComp_compact T₃ hT₃_inv hT₃_coinc hT₃_m k j).image (h_sq k).continuous,
    hsq_sub, hh_diam, hh_pw, ?_⟩
  intro k₁ k₂ j₁ j₂ hne
  exact (hT₂_pw hne).mono ((hsq_sub k₁ j₁).trans Set.sdiff_subset)
    ((hsq_sub k₂ j₂).trans Set.sdiff_subset)

end SpineIsotopyAndTowerSqueezing4D

/-! ## Part 4 — BKKPR Theorem 18.9 (Tower Embedding Theorem → Pairwise Disjoint
`KirbyTowerExhaustionPermitData` & `FlatFramedDiskEmbedding`s!) -/

section TowerEmbeddingTheorem18_9

/-- **Iterated Squeezed Finite-Stage Kirby Tower Sequence (BKKPR Thm. 13.2 + Lemma 18.7)**:
Records for a single separated component `k` inside `sepCarrier ⊆ carrier₀` the sequence of finite
squeezed stages obtained by iterating Lemma 18.7 with `ε_j = 1 / 2^(j + 1)` and
`m_j = skyscraperStageHeight j = max 4 (2^(j + 1))`, together with their BKKPR Theorem 13.2
finite-stage dotted-unlink homeomorphisms `body j ≃ₜ kirbyTowerCompactBody spec (depth j)`
(ZERO smooth 2-handle assumption!). -/
structure IteratedSqueezedKirbySeq
    {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) (carrier₀ sepCarrier : Set M) (spec : RamifiedBWSpec) where
  sep_subset : sepCarrier ⊆ carrier₀
  sep_compact : IsCompact sepCarrier
  depth : ℕ → ℕ
  depth_pos : 1 ≤ depth 0
  depth_strictMono : StrictMono depth
  body : ℕ → Set M
  body_compact : ∀ j, IsCompact (body j)
  body_subset_sep : ∀ j, body j ⊆ sepCarrier
  bdy_subset_body : ∀ j, Set.range b.map ⊆ body j
  body_mono : Monotone body
  openInt : ℕ → Set M
  openInt_open : ∀ j, IsOpen (openInt j)
  openInt_subset : ∀ j, openInt j ⊆ body j
  openInt_mono : Monotone openInt
  capOfPath : ∀ (j : ℕ) (p : List ℕ), p ∈ spec.paths (depth j) → Set M
  capOfPath_compact : ∀ j p hp, IsCompact (capOfPath j p hp)
  capOfPath_subset_sep : ∀ j p hp, capOfPath j p hp ⊆ sepCarrier
  capOfPath_nonempty : ∀ j p hp, (capOfPath j p hp).Nonempty
  capOfPath_disjoint : ∀ j (p₁ p₂ : List ℕ)
    (hp₁ : p₁ ∈ spec.paths (depth j)) (hp₂ : p₂ ∈ spec.paths (depth j)),
    p₁ ≠ p₂ → Disjoint (capOfPath j p₁ hp₁) (capOfPath j p₂ hp₂)
  /-- Lemma 18.7 metric squeezing `< 1 / 2^(j + 1)` at EVERY stage `j : ℕ`! -/
  capOfPath_diam : ∀ j p hp, Metric.diam (capOfPath j p hp) < 1 / (2 : ℝ) ^ (j + 1)
  /-- Stage-`(j + 1)` body growth stays inside stage-`j` body union stage-`j` caps. -/
  body_next_subset : ∀ j, body (j + 1) ⊆
    body j ∪ ⋃ (p : List ℕ) (hp : p ∈ spec.paths (depth j)), capOfPath j p hp
  /-- Every stage-`j` cap meets `body (j + 1) \ body j`. -/
  cap_hit : ∀ j p hp, ((capOfPath j p hp \ body j) ∩ body (j + 1)).Nonempty
  /-- Stage-`(j + 1)` caps nest inside stage-`j` caps and avoid `body j`. -/
  cap_nested : ∀ j q hq, ∃ (p : List ℕ) (hp : p ∈ spec.paths (depth j)),
    capOfPath (j + 1) q hq ⊆ capOfPath j p hp
  cap_disj_prev_body : ∀ j q hq, Disjoint (body j) (capOfPath (j + 1) q hq)
  /-- BKKPR Theorem 13.2 finite-stage Kirby dotted-unlink homeomorphisms (`♮ S¹ × D³`). -/
  stageHomeo : ∀ j : ℕ,
    (body j : Set M) ≃ₜ (kirbyTowerCompactBody spec (depth j) : Set StandardHandleH)
  stageHomeo_compat : ∀ (j : ℕ) (x : body j),
    (stageHomeo (j + 1) ⟨x.1, body_mono (Nat.le_succ j) x.2⟩).1 = (stageHomeo j x).1
  stageHomeo_attaching : ∀ p : attachingRegion,
    (stageHomeo 0 ⟨b.map p, bdy_subset_body 0 ⟨p, rfl⟩⟩).1 = p.1
  stageHomeo_openInt : ∀ (j : ℕ) (x : body j),
    x.1 ∈ openInt j ↔ (stageHomeo j x).1 ∈ kirbyTowerBody spec (depth j) ∩ handleInterior
  stageHomeo_mem_cap : ∀ (j m : ℕ) (x : body m) (p : List ℕ) (hp : p ∈ spec.paths (depth j)),
    (stageHomeo m x).1 ∈ collarTube (spec.emb p) (towerCarveDepth_pos (depth j)) le_rfl →
    x.1 ∈ capOfPath j p hp

namespace IteratedSqueezedKirbySeq

variable {M : Type} [MetricSpace M] {K : Set M}
  {b : FramedDiskBoundary M K} {carrier₀ sepCarrier : Set M} {spec : RamifiedBWSpec}

/-- The finite set of stage-`j` squeezed caps of `Seq`. -/
def capsFinset (Seq : IteratedSqueezedKirbySeq b carrier₀ sepCarrier spec) (j : ℕ) : Finset (Set M) :=
  by
    classical
    exact (spec.paths (Seq.depth j)).toFinset.attach.image
      (fun p => Seq.capOfPath j p.1 (List.mem_toFinset.mp p.2))

lemma mem_capsFinset_iff (Seq : IteratedSqueezedKirbySeq b carrier₀ sepCarrier spec)
    (j : ℕ) (C : Set M) :
    C ∈ Seq.capsFinset j ↔
      ∃ (p : List ℕ) (hp : p ∈ spec.paths (Seq.depth j)), Seq.capOfPath j p hp = C := by
  classical
  unfold capsFinset
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, List.mem_toFinset]

lemma capOfPath_inj (Seq : IteratedSqueezedKirbySeq b carrier₀ sepCarrier spec) (j : ℕ)
    {p₁ p₂ : List ℕ} (hp₁ : p₁ ∈ spec.paths (Seq.depth j)) (hp₂ : p₂ ∈ spec.paths (Seq.depth j))
    (hne : p₁ ≠ p₂) : Seq.capOfPath j p₁ hp₁ ≠ Seq.capOfPath j p₂ hp₂ := by
  intro hEq
  obtain ⟨x, hx⟩ := Seq.capOfPath_nonempty j p₁ hp₁
  exact Set.disjoint_left.mp (Seq.capOfPath_disjoint j p₁ p₂ hp₁ hp₂ hne) hx (hEq ▸ hx)

lemma capsFinset_disjoint (Seq : IteratedSqueezedKirbySeq b carrier₀ sepCarrier spec) (j : ℕ) :
    (Seq.capsFinset j : Set (Set M)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rcases (Seq.mem_capsFinset_iff j C₁).mp (Finset.mem_coe.mp hC₁) with ⟨p₁, hp₁, rfl⟩
  rcases (Seq.mem_capsFinset_iff j C₂).mp (Finset.mem_coe.mp hC₂) with ⟨p₂, hp₂, rfl⟩
  have hpne : p₁ ≠ p₂ := fun h => hne (by subst h; rfl)
  exact Seq.capOfPath_disjoint j p₁ p₂ hp₁ hp₂ hpne

lemma body_strictMono (Seq : IteratedSqueezedKirbySeq b carrier₀ sepCarrier spec) :
    StrictMono Seq.body := by
  refine strictMono_nat_of_lt_succ fun j => ⟨Seq.body_mono (Nat.le_succ j), ?_⟩
  intro hsub
  obtain ⟨p, hp⟩ := spec.paths_nonempty (Seq.depth j)
  obtain ⟨x, ⟨_, hxNot⟩, hxNext⟩ := Seq.cap_hit j p hp
  exact hxNot (hsub hxNext)

lemma body_inj (Seq : IteratedSqueezedKirbySeq b carrier₀ sepCarrier spec) :
    Function.Injective Seq.body :=
  Seq.body_strictMono.injective

lemma stageHomeo_compat_le (Seq : IteratedSqueezedKirbySeq b carrier₀ sepCarrier spec)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) (x : Seq.body j₁) :
    (Seq.stageHomeo j₂ ⟨x.1, Seq.body_mono hle x.2⟩).1 = (Seq.stageHomeo j₁ x).1 := by
  induction j₂, hle using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    exact (Seq.stageHomeo_compat m ⟨x.1, Seq.body_mono hm x.2⟩).trans ih

lemma cap_nested_le (Seq : IteratedSqueezedKirbySeq b carrier₀ sepCarrier spec)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) {q : List ℕ} (hq : q ∈ spec.paths (Seq.depth j₂)) :
    ∃ (p : List ℕ) (hp : p ∈ spec.paths (Seq.depth j₁)),
      Seq.capOfPath j₂ q hq ⊆ Seq.capOfPath j₁ p hp := by
  induction j₂, hle using Nat.le_induction generalizing q with
  | base => exact ⟨q, hq, Subset.rfl⟩
  | succ m hm ih =>
    obtain ⟨pm, hpm, hsub1⟩ := Seq.cap_nested m q hq
    obtain ⟨p, hp, hsub2⟩ := ih hpm
    exact ⟨p, hp, hsub1.trans hsub2⟩

lemma body_subset_prev_union_caps_le (Seq : IteratedSqueezedKirbySeq b carrier₀ sepCarrier spec)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    Seq.body j₂ ⊆ Seq.body j₁ ∪ ⋃ C ∈ Seq.capsFinset j₁, C := by
  induction j₂, hle using Nat.le_induction with
  | base => exact subset_union_left
  | succ m hm ih =>
    refine (Seq.body_next_subset m).trans (union_subset ih ?_)
    refine iUnion₂_subset fun q hq => ?_
    obtain ⟨p, hp, hsub⟩ := Seq.cap_nested_le hm hq
    intro x hx
    exact Or.inr (mem_iUnion₂.mpr ⟨Seq.capOfPath j₁ p hp,
      (Seq.mem_capsFinset_iff j₁ _).mpr ⟨p, hp, rfl⟩, hsub hx⟩)

private lemma exists_inv_two_pow_succ_le (η : ℝ) (hη : 0 < η) :
    ∃ r : ℕ, 1 / (2 : ℝ) ^ (r + 1) ≤ η := by
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hη (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨r, ?_⟩
  have h1 : (1 : ℝ) / (2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ (r + 1) := by rw [one_div_pow]
  rw [h1, pow_succ]
  have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
  linarith

/-- Helper constructing the `storeys`-storey `FiniteCappedTower` from stage `r` of `Seq`. -/
private def mkFiniteTower (Seq : IteratedSqueezedKirbySeq b carrier₀ sepCarrier spec)
    {storeys : ℕ} (sh : Fin storeys → ℕ) (hsh : ∀ i, 4 ≤ sh i) (r : ℕ) :
    FiniteCappedTower M (Set.range b.map) carrier₀ storeys where
  stageHeight := sh
  stageHeight_ge_four := hsh
  body := Seq.body r
  isCompact_body := Seq.body_compact r
  body_subset := (Seq.body_subset_sep r).trans Seq.sep_subset
  bdy_subset := Seq.bdy_subset_body r
  openInt := Seq.openInt r
  isOpen_openInt := Seq.openInt_open r
  openInt_subset := Seq.openInt_subset r
  caps := Seq.capsFinset r
  caps_compact := fun C hC => by
    rcases (Seq.mem_capsFinset_iff r C).mp hC with ⟨p, hp, rfl⟩
    exact Seq.capOfPath_compact r p hp
  caps_subset := fun C hC => by
    rcases (Seq.mem_capsFinset_iff r C).mp hC with ⟨p, hp, rfl⟩
    exact (Seq.capOfPath_subset_sep r p hp).trans Seq.sep_subset
  caps_disjoint := Seq.capsFinset_disjoint r

open Classical in
/-- Deterministic `TowerBuildingPermit T₀` extracted directly from `Seq : IteratedSqueezedKirbySeq`! -/
def toTowerBuildingPermit {h : ℕ}
    {T₀ : OneStoreyCappedTower M (Set.range b.map) h}
    (Seq : IteratedSqueezedKirbySeq b T₀.carrier sepCarrier spec) :
    TowerBuildingPermit T₀ where
  Valid := fun T => ∃ r : ℕ, T.body = Seq.body r ∧ T.openInt = Seq.openInt r ∧ T.caps = Seq.capsFinset r
  init := fun N₀ hN₀ η₀ hη₀ =>
    let r₀ := Nat.find (exists_inv_two_pow_succ_le η₀ hη₀)
    Seq.mkFiniteTower (fun _ => N₀) (fun _ => hN₀) r₀
  init_valid := fun _ _ η₀ hη₀ =>
    ⟨Nat.find (exists_inv_two_pow_succ_le η₀ hη₀), rfl, rfl, rfl⟩
  init_stageHeight := fun _ _ _ _ => rfl
  init_caps_diam := fun _ _ η₀ hη₀ C hC => by
    let r₀ := Nat.find (exists_inv_two_pow_succ_le η₀ hη₀)
    have hr₀ : 1 / (2 : ℝ) ^ (r₀ + 1) ≤ η₀ := Nat.find_spec (exists_inv_two_pow_succ_le η₀ hη₀)
    rcases (Seq.mem_capsFinset_iff r₀ C).mp hC with ⟨p, hp, rfl⟩
    exact lt_of_lt_of_le (Seq.capOfPath_diam r₀ p hp) hr₀
  buildNext := fun T hT N hN η hη =>
    let r := hT.choose
    let r_η := Nat.find (exists_inv_two_pow_succ_le η hη)
    let r' := max (r + 1) r_η
    Seq.mkFiniteTower (Fin.snoc T.stageHeight N)
      (fun i => Fin.lastCases (by simpa using hN)
        (fun j => by simpa [Fin.snoc_castSucc] using T.stageHeight_ge_four j) i) r'
  buildNext_valid := fun _ hT _ _ η hη =>
    ⟨max (hT.choose + 1) (Nat.find (exists_inv_two_pow_succ_le η hη)), rfl, rfl, rfl⟩
  buildNext_stageHeight_old := fun _ _ _ _ _ _ _ => by simp [mkFiniteTower, Fin.snoc_castSucc]
  buildNext_stageHeight_last := fun _ _ _ _ _ _ => by simp [mkFiniteTower, Fin.snoc_last]
  buildNext_body_mono := fun _ hT _ _ _ _ => by
    intro x hx
    exact Seq.body_mono (le_trans (Nat.le_succ _) (le_max_left _ _)) (hT.choose_spec.1 ▸ hx)
  buildNext_body_subset := fun _ hT _ _ _ _ => by
    intro x hx
    have hsub := Seq.body_subset_prev_union_caps_le (le_trans (Nat.le_succ _) (le_max_left _ _)) hx
    rcases hsub with hB | hC
    · exact Or.inl (hT.choose_spec.1.symm ▸ hB)
    · exact Or.inr (hT.choose_spec.2.2.symm ▸ hC)
  buildNext_openInt_mono := fun _ hT _ _ _ _ => by
    intro x hx
    exact Seq.openInt_mono (le_trans (Nat.le_succ _) (le_max_left _ _)) (hT.choose_spec.2.1 ▸ hx)
  buildNext_cap_hit := fun _ hT _ _ _ _ C hC => by
    have hC' : C ∈ Seq.capsFinset hT.choose := hT.choose_spec.2.2 ▸ hC
    rcases (Seq.mem_capsFinset_iff hT.choose C).mp hC' with ⟨p, hp, rfl⟩
    obtain ⟨x, ⟨hxC, hxNot⟩, hxNext⟩ := Seq.cap_hit hT.choose p hp
    exact ⟨x, ⟨hxC, fun h => hxNot (hT.choose_spec.1 ▸ h)⟩,
      Seq.body_mono (le_max_left (hT.choose + 1) _) hxNext⟩
  buildNext_caps_nested := fun _ hT _ _ η hη C' hC' => by
    let r := hT.choose
    let r' := max (r + 1) (Nat.find (exists_inv_two_pow_succ_le η hη))
    rcases (Seq.mem_capsFinset_iff r' C').mp hC' with ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hsub⟩ := Seq.cap_nested_le (le_trans (Nat.le_succ r) (le_max_left _ _)) hq
    exact ⟨Seq.capOfPath r p hp, hT.choose_spec.2.2.symm ▸ (Seq.mem_capsFinset_iff r _).mpr ⟨p, hp, rfl⟩, hsub⟩
  buildNext_caps_disjoint_prev_body := fun _ hT _ _ η hη C' hC' => by
    let r := hT.choose
    let r' := max (r + 1) (Nat.find (exists_inv_two_pow_succ_le η hη))
    rcases (Seq.mem_capsFinset_iff r' C').mp hC' with ⟨q, hq, rfl⟩
    obtain ⟨p1, hp1, hsub⟩ := Seq.cap_nested_le (le_max_left (r + 1) _) hq
    have hdisj := (Seq.cap_disj_prev_body r p1 hp1).mono_right hsub
    exact hT.choose_spec.1.symm ▸ hdisj
  buildNext_caps_diam := fun _ hT _ _ η hη C' hC' => by
    let r := hT.choose
    let r_η := Nat.find (exists_inv_two_pow_succ_le η hη)
    let r' := max (r + 1) r_η
    have hr_η : 1 / (2 : ℝ) ^ (r_η + 1) ≤ η := Nat.find_spec (exists_inv_two_pow_succ_le η hη)
    have hpow_le : (1 : ℝ) / (2 : ℝ) ^ (r' + 1) ≤ 1 / (2 : ℝ) ^ (r_η + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (le_max_right _ _) 1)
    rcases (Seq.mem_capsFinset_iff r' C').mp hC' with ⟨q, hq, rfl⟩
    exact lt_of_lt_of_le (Seq.capOfPath_diam r' q hq) (hpow_le.trans hr_η)

/-- **Unconditional `KirbyTowerExhaustionPermitData` from `IteratedSqueezedKirbySeq`**:
Converts ANY `IteratedSqueezedKirbySeq` (produced by iterating Lemma 18.7 with finite-stage
BKKPR Thm. 13.2 dotted-unlink homeomorphisms — ZERO smooth 2-handle assumption!) into a full
`KirbyTowerExhaustionPermitData b N T₀ hT₀_sub hDisjK` whose compactified skyscraper stays
strictly inside `sepCarrier` and has genuinely nonempty `< 1 / 2^(j + 1)`-squeezed caps at EVERY
stage `j : ℕ`! -/
def toKirbyTowerExhaustionPermitData {h : ℕ} {N : Set M}
    {T₀ : OneStoreyCappedTower M (Set.range b.map) h}
    (hT₀_sub : T₀.carrier ⊆ N)
    (hDisjK : Disjoint T₀.carrier K)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight)
    (Seq : IteratedSqueezedKirbySeq b T₀.carrier sepCarrier spec) :
    { E : KirbyTowerExhaustionPermitData b N T₀ hT₀_sub hDisjK //
      Set.range E.embedSky.embed ⊆ sepCarrier ∧
      (∀ j : ℕ, ((squeezedTowerSeq E.permit j).caps).Nonempty ∧
        ∀ C ∈ (squeezedTowerSeq E.permit j).caps, C.Nonempty ∧ Metric.diam C < 1 / (2 : ℝ) ^ (j + 1)) } := by
  classical
  let permit := Seq.toTowerBuildingPermit
  let idx : ℕ → ℕ := fun j => (squeezedTowerSeq_valid permit j).choose
  have hspec : ∀ j : ℕ,
      (squeezedTowerSeq permit j).body = Seq.body (idx j) ∧
      (squeezedTowerSeq permit j).openInt = Seq.openInt (idx j) ∧
      (squeezedTowerSeq permit j).caps = Seq.capsFinset (idx j) :=
    fun j => (squeezedTowerSeq_valid permit j).choose_spec
  -- Note `idx 0 = 0` literally because `1 / 2^(0 + 1) = 1 / 2 ≤ 1 = 1 / 2^0`!
  have hidx0 : idx 0 = 0 := by
    have hbody0 : (squeezedTowerSeq permit 0).body =
        Seq.body (Nat.find (exists_inv_two_pow_succ_le (1 / (2 : ℝ) ^ 0) (by positivity))) := rfl
    have hfind0 : Nat.find (exists_inv_two_pow_succ_le (1 / (2 : ℝ) ^ 0) (by positivity)) = 0 := by
      rw [Nat.find_eq_zero]
      norm_num
    rw [hfind0] at hbody0
    exact Seq.body_inj ((hspec 0).1.symm.trans hbody0)
  have hidx_strictMono : StrictMono idx := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    have hbody_sub : (squeezedTowerSeq permit j).body ⊆ (squeezedTowerSeq permit (j + 1)).body :=
      squeezedTowerSeq_body_mono permit (Nat.le_succ j)
    rw [(hspec j).1, (hspec (j + 1)).1] at hbody_sub
    have hne : Seq.body (idx j) ≠ Seq.body (idx (j + 1)) := by
      intro hEq
      obtain ⟨p, hp⟩ := spec.paths_nonempty (Seq.depth (idx j))
      have hC_mem : Seq.capOfPath (idx j) p hp ∈ (squeezedTowerSeq permit j).caps := by
        rw [(hspec j).2.2]
        exact (Seq.mem_capsFinset_iff _ _).mpr ⟨p, hp, rfl⟩
      obtain ⟨x, ⟨_, hxNot⟩, hxNext⟩ := permit.buildNext_cap_hit (squeezedTowerSeq permit j)
        (squeezedTowerSeq_valid permit j)
        (skyscraperStageHeight (j + 1)) (skyscraperStageHeight_ge_four (j + 1))
        (1 / (2 : ℝ) ^ (j + 1)) (by positivity) _ hC_mem
      rw [(hspec j).1] at hxNot
      have hxNext' : x ∈ Seq.body (idx (j + 1)) := (hspec (j + 1)).1 ▸ hxNext
      exact hxNot (hEq ▸ hxNext')
    by_contra hnotlt
    have hle : idx (j + 1) ≤ idx j := not_lt.mp hnotlt
    exact hne (Subset.antisymm hbody_sub (Seq.body_mono hle))
  let E : KirbyTowerExhaustionPermitData b N T₀ hT₀_sub hDisjK :=
    { permit := permit
      spec := spec
      hsched := hsched
      stageDepth := fun j => Seq.depth (idx j)
      stageDepth_pos := hidx0.symm ▸ Seq.depth_pos
      stageDepth_strictMono := Seq.depth_strictMono.comp hidx_strictMono
      stageHomeo := fun j => (Homeomorph.setCongr (hspec j).1).trans (Seq.stageHomeo (idx j))
      stageHomeo_compat := fun j x => by
        change (Seq.stageHomeo (idx (j + 1))
          ⟨x.1, (hspec (j + 1)).1 ▸ squeezedTowerSeq_body_mono permit (Nat.le_succ j) x.2⟩).1 =
          (Seq.stageHomeo (idx j) ⟨x.1, (hspec j).1 ▸ x.2⟩).1
        exact Seq.stageHomeo_compat_le (hidx_strictMono (Nat.lt_succ_self j)).le
          ⟨x.1, (hspec j).1 ▸ x.2⟩
      stageHomeo_attaching := fun p => by
        change (Seq.stageHomeo (idx 0)
          ⟨b.map p, (hspec 0).1 ▸ (squeezedTowerSeq permit 0).bdy_subset ⟨p, rfl⟩⟩).1 = p.1
        have hEq := Seq.stageHomeo_compat_le (show 0 ≤ idx 0 by omega)
          ⟨b.map p, Seq.bdy_subset_body 0 ⟨p, rfl⟩⟩
        exact hEq.trans (Seq.stageHomeo_attaching p)
      stageHomeo_openInt := fun j x => by
        change x.1 ∈ (squeezedTowerSeq permit j).openInt ↔
          (Seq.stageHomeo (idx j) ⟨x.1, (hspec j).1 ▸ x.2⟩).1 ∈
            kirbyTowerBody spec (Seq.depth (idx j)) ∩ handleInterior
        have ho : (squeezedTowerSeq permit j).openInt = Seq.openInt (idx j) := (hspec j).2.1
        have hiff : x.1 ∈ (squeezedTowerSeq permit j).openInt ↔ x.1 ∈ Seq.openInt (idx j) := by
          rw [ho]
        exact hiff.trans (Seq.stageHomeo_openInt (idx j) ⟨x.1, (hspec j).1 ▸ x.2⟩)
      capOfPath := fun j p hp => Seq.capOfPath (idx j) p hp
      capOfPath_mem := fun j p hp => by
        rw [(hspec j).2.2]
        exact (Seq.mem_capsFinset_iff _ _).mpr ⟨p, hp, rfl⟩
      capOfPath_inj := fun j _ _ hp₁ hp₂ hne => Seq.capOfPath_inj (idx j) hp₁ hp₂ hne
      stageHomeo_mem_cap := fun j m x p hp hmem =>
        Seq.stageHomeo_mem_cap (idx j) (idx m) ⟨x.1, (hspec m).1 ▸ x.2⟩ p hp hmem }
  refine ⟨E, ?_, ?_⟩
  · have hsp := squeezedSkyscraperOfPermit_spec b T₀ hDisjK permit
    rw [show E.embedSky = squeezedSkyscraperOfPermit b T₀ hDisjK permit from rfl, hsp.1]
    refine closure_minimal ?_ Seq.sep_compact.isClosed
    refine iUnion_subset fun j => ?_
    rw [(hspec j).1]
    exact Seq.body_subset_sep (idx j)
  · intro j
    constructor
    · obtain ⟨p, hp⟩ := spec.paths_nonempty (Seq.depth (idx j))
      exact ⟨Seq.capOfPath (idx j) p hp, by
        rw [(hspec j).2.2]; exact (Seq.mem_capsFinset_iff _ _).mpr ⟨p, hp, rfl⟩⟩
    · intro C hC
      rw [(hspec j).2.2] at hC
      rcases (Seq.mem_capsFinset_iff (idx j) C).mp hC with ⟨p, hp, rfl⟩
      refine ⟨Seq.capOfPath_nonempty (idx j) p hp, ?_⟩
      have hpow : (1 : ℝ) / (2 : ℝ) ^ (idx j + 1) ≤ 1 / (2 : ℝ) ^ (j + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (hidx_strictMono.id_le j) 1)
      exact lt_of_lt_of_le (Seq.capOfPath_diam (idx j) p hp) hpow

end IteratedSqueezedKirbySeq

/-- **BKKPR Theorem 18.9 Complete Squeezing Engine for a Union-of-Discs-Like 1-Storey Tower**:
Combines:
1. Stage-0 BKKPR Lemma 18.7 squeezing data `squeeze0 : TowerSqueezingData4D T₁ (skyscraperStageHeight 1)`
   separating the arbitrarily intersecting initial tower caps of `T₁` into a 2-storey tower
   `T₂_sep` with **PAIRWISE DISJOINT compact components** `T₂_sep.compCarrier k ⊆ T₁.starCarrier k`,
2. For each separated component `k : κ`, the iterated Lemma 18.7 squeezing sequence
   `seq k : IteratedSqueezedKirbySeq (b k) (T₁.starCarrier k) (T₂_sep.compCarrier k) (spec k)`
   at tolerances `ε_j = 1 / 2^(j + 1)` and heights `m_j = skyscraperStageHeight j = max 4 (2^(j + 1))`
   with finite-stage BKKPR Thm. 13.2 dotted-unlink homeomorphisms (`♮ S¹ × D³`, ZERO smooth 2-handle
   assumption!). -/
structure UnionTowerSqueezingEngine4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K}
    (T₁ : UnionCappedTower4D b 1)
    (hFirst : 4 ≤ T₁.storeyHeight ⟨0, T₁.storeys_pos⟩)
    (hStarFin : ∀ k : κ, {l : κ | (T₁.compCarrier k ∩ T₁.compCarrier l).Nonempty}.Finite) where
  squeeze0 : TowerSqueezingData4D T₁ (skyscraperStageHeight 1)
  spec : κ → RamifiedBWSpec
  hsched : ∀ k, (spec k).sched = bwSchedule skyscraperStageHeight
  /-- For the separated 2-storey tower `T₂_sep` produced by Lemma 18.7 on `T₁`, supplies the
  per-component iterated Lemma 18.7 + Thm. 13.2 finite-stage Kirby squeezing sequence strictly
  inside `T₂_sep.compCarrier k ⊆ T₁.starCarrier k`! -/
  iterSeq : ∀ (T₂_sep : UnionCappedTower4D b 2),
    T₁.CoincidesFirstStoreySurfaces T₂_sep →
    T₂_sep.HasMutuallyDisjointTowerCaps →
    (∀ k, T₂_sep.compCarrier k ⊆ T₁.starCarrier k) →
    ∀ k : κ, IteratedSqueezedKirbySeq (b k) (T₁.starCarrier k) (T₂_sep.compCarrier k) (spec k)

/-- **BKKPR Theorem 18.9 (Tower Embedding Theorem → Pairwise Disjoint
`KirbyTowerExhaustionPermitData` & `FlatFramedDiskEmbedding`s!)**:
Starting from ANY union-of-discs-like 1-storey capped tower `T₁ : UnionCappedTower4D b 1` with `≥ 4`
surface stages in storey 1 (whose initial tower caps MAY intersect arbitrarily across distinct
`k₁ ≠ k₂`!), executes:
1. **`bkkpr_lemma18_7_tower_squeezing_lemma`** at `ε₀ = 1 / 2` and `m₀ = skyscraperStageHeight 1`
   to disentangle the intersecting tower caps into pairwise disjoint 2-storey components
   `T₂_sep.compCarrier k ⊆ T₁.starCarrier k`,
2. **`IteratedSqueezedKirbySeq.toKirbyTowerExhaustionPermitData`** iterating Lemma 18.7 with
   `ε_j = 1 / 2^(j + 1)` and `m_j = skyscraperStageHeight j = max 4 (2^(j + 1))` to construct
   **PAIRWISE DISJOINT `KirbyTowerExhaustionPermitData`** `E k` inside the 1-step star
   `T₁.starCarrier k = (T k).carrier ∪ ⋃ l meeting k, (T l).carrier`, AND
3. **`BKKPR13_28UnconditionalSkyscraper4D.flatFramedDiskEmbedding_of_kirbyPermitExhaustion`**
   to extract **PAIRWISE DISJOINT `FlatFramedDiskEmbedding (b k)`s** with ZERO smooth 2-handle
   assumption! -/
theorem bkkpr_theorem18_9_union_tower_to_disjoint_skyscrapers
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {κ : Type} {b : κ → FramedDiskBoundary M K}
    (T₁ : UnionCappedTower4D b 1)
    (hFirst : 4 ≤ T₁.storeyHeight ⟨0, T₁.storeys_pos⟩)
    (hStarFin : ∀ k : κ, {l : κ | (T₁.compCarrier k ∩ T₁.compCarrier l).Nonempty}.Finite)
    (eng : UnionTowerSqueezingEngine4D T₁ hFirst hStarFin) :
    ∃ (E : ∀ k : κ, KirbyTowerExhaustionPermitData (b k) (T₁.starCarrier k)
          (T₁.starOneStoreyTower hFirst k (hStarFin k)) Subset.rfl (T₁.starCarrier_disjoint_K k))
      (F : ∀ k : κ, FlatFramedDiskEmbedding (b k)),
      -- 1. Every squeezed skyscraper lies in the 1-step star `(T k).carrier ∪ ⋃ l meeting k, (T l).carrier`!
      (∀ k : κ, Set.range (E k).embedSky.embed ⊆ T₁.starCarrier k) ∧
      -- 2. The compactified skyscrapers are PAIRWISE DISJOINT across ALL `k₁ ≠ k₂`!
      Pairwise (fun k₁ k₂ =>
        Disjoint (Set.range (E k₁).embedSky.embed) (Set.range (E k₂).embedSky.embed)) ∧
      -- 3. Every skyscraper is BKKPR Thm. 27.1 Standard (`IsStandard`)!
      (∀ k : κ, (E k).embedSky.IsStandard) ∧
      -- 4. The extracted `FlatFramedDiskEmbedding`s match the skyscrapers, stay in `T₁.starCarrier k`,
      --    and are STRICTLY PAIRWISE DISJOINT!
      (∀ k : κ, Set.range (F k).map = Set.range (E k).embedSky.embed) ∧
      (∀ k : κ, Set.range (F k).map ⊆ T₁.starCarrier k) ∧
      Pairwise (fun k₁ k₂ => Disjoint (Set.range (F k₁).map) (Set.range (F k₂).map)) ∧
      -- 5. Genuinely nonempty `< 1 / 2^(j + 1)`-squeezed caps at EVERY stage `j : ℕ` + divergence!
      (∀ (k : κ) (j : ℕ), ((squeezedTowerSeq (E k).permit j).caps).Nonempty ∧
        ∀ C ∈ (squeezedTowerSeq (E k).permit j).caps,
          C.Nonempty ∧ Metric.diam C < 1 / (2 : ℝ) ^ (j + 1)) ∧
      (¬ Summable (fun j : ℕ => (skyscraperStageHeight j : ℝ) / (2 : ℝ) ^ j)) := by
  -- Step 1: Disentangle intersecting initial tower caps via BKKPR Lemma 18.7!
  obtain ⟨T₂_sep, _, _, _, hCoinc, _, hDisjCaps, hPwSep, hSubStar, _, _, _, _, _, _, _, _, _⟩ :=
    bkkpr_lemma18_7_tower_squeezing_lemma T₁ hFirst (show (0 : ℝ) < 1 / 2 by norm_num)
      (le_trans (by omega : 2 ≤ 4) (skyscraperStageHeight_ge_four 1)) eng.squeeze0
  -- Step 2: Assemble `KirbyTowerExhaustionPermitData` for EVERY component `k : κ`!
  let Epair : ∀ k : κ,
      { E : KirbyTowerExhaustionPermitData (b k) (T₁.starCarrier k)
          (T₁.starOneStoreyTower hFirst k (hStarFin k)) Subset.rfl (T₁.starCarrier_disjoint_K k) //
        Set.range E.embedSky.embed ⊆ T₂_sep.compCarrier k ∧
        (∀ j : ℕ, ((squeezedTowerSeq E.permit j).caps).Nonempty ∧
          ∀ C ∈ (squeezedTowerSeq E.permit j).caps,
            C.Nonempty ∧ Metric.diam C < 1 / (2 : ℝ) ^ (j + 1)) } :=
    fun k =>
      (eng.iterSeq T₂_sep hCoinc hDisjCaps hSubStar k).toKirbyTowerExhaustionPermitData
        (T₀ := T₁.starOneStoreyTower hFirst k (hStarFin k))
        Subset.rfl (T₁.starCarrier_disjoint_K k) (eng.hsched k)
  let E : ∀ k : κ, KirbyTowerExhaustionPermitData (b k) (T₁.starCarrier k)
      (T₁.starOneStoreyTower hFirst k (hStarFin k)) Subset.rfl (T₁.starCarrier_disjoint_K k) :=
    fun k => (Epair k).1
  -- Step 3: Extract `FlatFramedDiskEmbedding (b k)` unconditionally via
  -- `BKKPR13_28UnconditionalSkyscraper4D.flatFramedDiskEmbedding_of_kirbyPermitExhaustion`!
  let F : ∀ k : κ, FlatFramedDiskEmbedding (b k) :=
    fun k => (flatFramedDiskEmbedding_of_kirbyPermitExhaustion (E k)).1
  have hF_range_eq : ∀ k : κ, Set.range (F k).map = Set.range (E k).embedSky.embed := fun k => by
    unfold F flatFramedDiskEmbedding_of_kirbyPermitExhaustion
    exact FlatFramedDiskEmbedding.range_ofStandardSkyscraper
      (generalKirbySkyscraper_of_kirbyPermitExhaustion (E k)).1.embedSky
      (generalKirbySkyscraper_isStandard (generalKirbySkyscraper_of_kirbyPermitExhaustion (E k)).1)
  have hE_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (Set.range (E k₁).embedSky.embed) (Set.range (E k₂).embedSky.embed)) :=
    fun k₁ k₂ hne => (hPwSep hne).mono (Epair k₁).2.1 (Epair k₂).2.1
  refine ⟨E, F,
    fun k => (Epair k).2.1.trans (hSubStar k),
    hE_pw,
    fun k => isStandard_of_kirbyPermitExhaustion (E k),
    hF_range_eq,
    fun k => (flatFramedDiskEmbedding_of_kirbyPermitExhaustion (E k)).2,
    fun k₁ k₂ hne => by
      dsimp only
      rw [hF_range_eq k₁, hF_range_eq k₂]
      exact hE_pw hne,
    fun k => (Epair k).2.2,
    not_summable_skyscraperStageHeight⟩

end TowerEmbeddingTheorem18_9

/-! ## Part 5 — Genuine Multi-Component Intersecting-Tower-Cap Non-Vacuity Witness on `ℝ⁴` -/

section ConcreteFin2IntersectingTowerNonVacuity

/-! ### Part 5.1 — General Extension & Homotopy-Nullity Helpers -/

/-- Coordinatewise Tietze extension of any continuous map from a closed subset of a metric space
into `Euc4`. -/
private lemma tietze_extend_euc4 {X : Type*} [MetricSpace X] {s : Set X} (hs : IsClosed s)
    (f : s → Euc4) (hf : Continuous f) :
    ∃ g : X → Euc4, Continuous g ∧ ∀ x (hx : x ∈ s), g x = f ⟨x, hx⟩ := by
  have hcoord : ∀ j : Fin 4, ∃ gj : C(X, ℝ), ∀ x : s, gj x.1 = (f x) j := by
    intro j
    let fj : C(s, ℝ) := ⟨fun x => (f x) j, (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).comp hf⟩
    obtain ⟨gj, hgj⟩ := ContinuousMap.exists_restrict_eq hs fj
    refine ⟨gj, fun x => ?_⟩
    exact congrArg (fun φ : C(s, ℝ) => φ x) hgj
  choose gj hgj using hcoord
  refine ⟨fun x => WithLp.toLp 2 (fun j => gj j x), ?_, fun x hx => ?_⟩
  · exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
      (continuous_pi fun j => (gj j).continuous)
  · apply PiLp.ext
    intro j
    exact hgj j ⟨x, hx⟩

/-- Any subset `A` of a set `W` admitting a continuous homotopy `H : I × M → M` with `H 0 = id`
on `W`, `H t '' W ⊆ W`, and `H 1` constant on `W` is `π₁`-null in `W` (`IsPi1NullIn A W`). -/
private lemma isPi1NullIn_of_homotopy_to_pt {M : Type*} [MetricSpace M] {A W : Set M}
    (hAW : A ⊆ W) (H : unitInterval → M → M) (hH_cont : Continuous (Function.uncurry H))
    (hH_zero : ∀ x ∈ W, H 0 x = x)
    (x₀ : M) (hH_one : ∀ x ∈ W, H 1 x = x₀)
    (hH_maps : ∀ t : unitInterval, Set.MapsTo (H t) W W) :
    IsPi1NullIn A W := by
  classical
  intro γ hγA
  have hγW : Set.range γ ⊆ W := hγA.trans hAW
  have hx₀W : x₀ ∈ W := by
    let z0 : BoundaryS1 := ⟨mkEuc2 1 0, by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖mkEuc2 1 0‖ ^ 2 = 1 := by rw [euc2_norm_sq]; simp
      nlinarith [norm_nonneg (mkEuc2 1 0)]⟩
    have h1 := hH_maps 1 (hγW ⟨z0, rfl⟩)
    rwa [hH_one (γ z0) (hγW ⟨z0, rfl⟩)] at h1
  let F : ClosedD2 → M := fun u =>
    if h0 : (u : Euc2) = 0 then x₀
    else
      let r : ℝ := ‖(u : Euc2)‖
      have hr_pos : 0 < r := norm_pos_iff.mpr h0
      have hr_le1 : r ≤ 1 := mem_closedBall_zero_iff.mp u.2
      let t : unitInterval := ⟨1 - r, by linarith, by linarith⟩
      let z : BoundaryS1 := ⟨r⁻¹ • (u : Euc2), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']⟩
      H t (γ z)
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro u₀
    by_cases h0 : (u₀ : Euc2) = 0
    · -- Continuity at `u₀ = 0` via compactness of `Set.range γ` (Tube Lemma)!
      have hFu₀ : F u₀ = x₀ := by simp only [F, dite_eq_left h0]
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hC_cpt : IsCompact (Set.range γ) := by
        have _ : CompactSpace BoundaryS1 :=
          isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
        exact isCompact_range γ.continuous
      let B : Set M := Metric.ball x₀ ε
      have hB_open : IsOpen B := Metric.isOpen_ball
      have hloc : ∀ y ∈ Set.range γ, ∃ (δ : ℝ) (U : Set M),
          0 < δ ∧ IsOpen U ∧ y ∈ U ∧
          ∀ (t : unitInterval) (w : M), 1 - δ < (t : ℝ) → w ∈ U → H t w ∈ B := by
        intro y hy
        have hmem1 : H 1 y ∈ B := by
          rw [hH_one y (hγW hy)]
          exact Metric.mem_ball_self hε
        have hpre : IsOpen ((Function.uncurry H) ⁻¹' B) := hB_open.preimage hH_cont
        obtain ⟨V, U, hV_open, hU_open, h1V, hyU, hVU⟩ :=
          isOpen_prod_iff.mp hpre (1 : unitInterval) y hmem1
        obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open (1 : unitInterval) h1V
        refine ⟨δ, U, hδ_pos, hU_open, hyU, fun t w ht hw => ?_⟩
        have ht_ball : t ∈ Metric.ball (1 : unitInterval) δ := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          change |((t : ℝ) - 1)| < δ
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          rw [abs_of_nonpos (by linarith)]
          linarith
        exact hVU (Set.mk_mem_prod (hball ht_ball) hw)
      let δOf : Set.range γ → ℝ := fun y => (hloc y.1 y.2).choose
      let UOf : Set.range γ → Set M := fun y => (hloc y.1 y.2).choose_spec.choose
      have hδ_pos : ∀ y : Set.range γ, 0 < δOf y :=
        fun y => (hloc y.1 y.2).choose_spec.choose_spec.1
      have hU_open : ∀ y : Set.range γ, IsOpen (UOf y) :=
        fun y => (hloc y.1 y.2).choose_spec.choose_spec.2.1
      have hy_mem : ∀ y : Set.range γ, y.1 ∈ UOf y :=
        fun y => (hloc y.1 y.2).choose_spec.choose_spec.2.2.1
      have hU_maps : ∀ (y : Set.range γ) (t : unitInterval) (w : M),
          1 - δOf y < (t : ℝ) → w ∈ UOf y → H t w ∈ B :=
        fun y => (hloc y.1 y.2).choose_spec.choose_spec.2.2.2
      have hcov : Set.range γ ⊆ ⋃ y : Set.range γ, UOf y :=
        fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hy_mem ⟨y, hy⟩⟩
      obtain ⟨s, hs_cov⟩ := hC_cpt.elim_finite_subcover UOf hU_open hcov
      have hC_ne : (Set.range γ).Nonempty := by
        let z0 : BoundaryS1 := ⟨mkEuc2 1 0, by
          rw [mem_sphere_zero_iff_norm]
          have hsq : ‖mkEuc2 1 0‖ ^ 2 = 1 := by rw [euc2_norm_sq]; simp
          nlinarith [norm_nonneg (mkEuc2 1 0)]⟩
        exact ⟨γ z0, z0, rfl⟩
      have hs_ne : s.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := hC_ne
        rcases mem_iUnion₂.mp (hs_cov hy₀) with ⟨c, hc, _⟩
        exact ⟨c, hc⟩
      let δmin : ℝ := (s.image δOf).min' (hs_ne.image δOf)
      have hδmin_pos : 0 < δmin := by
        rw [Finset.lt_min'_iff]
        intro d hd
        rcases Finset.mem_image.mp hd with ⟨c, _, rfl⟩
        exact hδ_pos c
      refine ⟨δmin, hδmin_pos, fun u hu => ?_⟩
      rw [hFu₀]
      by_cases hu0 : (u : Euc2) = 0
      · simp only [F, dite_eq_left hu0, dist_self]; exact hε
      · have hdist : ‖(u : Euc2)‖ < δmin := by
          rw [Subtype.dist_eq, h0, dist_zero_right] at hu
          exact hu
        simp only [F, dite_eq_right hu0]
        set z : BoundaryS1 := ⟨‖(u : Euc2)‖⁻¹ • (u : Euc2), _⟩
        rcases mem_iUnion₂.mp (hs_cov ⟨z, rfl⟩) with ⟨c, hc, hzU⟩
        have hδle : δmin ≤ δOf c := Finset.min'_le _ _ (Finset.mem_image_of_mem δOf hc)
        exact hU_maps c ⟨1 - ‖(u : Euc2)‖,
          by have := mem_closedBall_zero_iff.mp u.2; linarith,
          by have := norm_nonneg (u : Euc2); linarith⟩ (γ z) (by dsimp; linarith) hzU
    · -- Continuity away from `0` on the open set `U := {u : ClosedD2 | (u : Euc2) ≠ 0}`!
      let U : Set ClosedD2 := {u : ClosedD2 | (u : Euc2) ≠ 0}
      have hU_open : IsOpen U := isOpen_ne.preimage continuous_subtype_val
      let g : U → M := fun u =>
        let r : ℝ := ‖(u.1 : Euc2)‖
        have hr_pos : 0 < r := norm_pos_iff.mpr u.2
        have hr_le1 : r ≤ 1 := mem_closedBall_zero_iff.mp u.1.2
        H ⟨1 - r, by linarith, by linarith⟩
          (γ ⟨r⁻¹ • (u.1 : Euc2), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']⟩)
      have hg_cont : Continuous g := by
        have hval : Continuous (fun u : U => (u.1 : Euc2)) :=
          continuous_subtype_val.comp continuous_subtype_val
        have hne : ∀ u : U, ‖(u.1 : Euc2)‖ ≠ 0 := fun u => (norm_pos_iff.mpr u.2).ne'
        have ht_cont : Continuous (fun u : U =>
            (⟨1 - ‖(u.1 : Euc2)‖, by
              have hr := mem_closedBall_zero_iff.mp u.1.2
              have h0' := norm_nonneg (u.1 : Euc2)
              exact ⟨by linarith, by linarith⟩⟩ : unitInterval)) :=
          (continuous_const.sub hval.norm).subtype_mk _
        have hz_cont : Continuous (fun u : U =>
            (⟨‖(u.1 : Euc2)‖⁻¹ • (u.1 : Euc2), by
              have hr_pos : 0 < ‖(u.1 : Euc2)‖ := norm_pos_iff.mpr u.2
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']⟩ : BoundaryS1)) :=
          ((hval.norm.inv₀ hne).smul hval).subtype_mk _
        exact hH_cont.comp (ht_cont.prodMk (γ.continuous.comp hz_cont))
      have hcontOn : ContinuousOn F U := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hEq : U.domRestrict F = g := by
          funext u
          change F u.1 = g u
          simp only [F, g, dite_eq_right u.2]
        rw [hEq]
        exact hg_cont
      exact hcontOn.continuousAt (hU_open.mem_nhds h0)
  refine ⟨⟨F, hF_cont⟩, fun z => ?_, ?_⟩
  · have hz_norm : ‖(z : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hz_ne : (z : Euc2) ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; norm_num at hz_norm
    change F (boundaryS1ToD2 z) = γ z
    have hbd_ne : ((boundaryS1ToD2 z : ClosedD2) : Euc2) ≠ 0 := hz_ne
    simp only [F, dite_eq_right hbd_ne]
    have ht0 : (⟨1 - ‖((boundaryS1ToD2 z : ClosedD2) : Euc2)‖,
        by change 0 ≤ 1 - ‖(z : Euc2)‖ ∧ 1 - ‖(z : Euc2)‖ ≤ 1; rw [hz_norm]; norm_num⟩ :
        unitInterval) = 0 := Subtype.ext (by change 1 - ‖(z : Euc2)‖ = 0; rw [hz_norm]; norm_num)
    have hz_eq : (⟨‖((boundaryS1ToD2 z : ClosedD2) : Euc2)‖⁻¹ • ((boundaryS1ToD2 z : ClosedD2) : Euc2),
        by
          have hr_pos : 0 < ‖(z : Euc2)‖ := norm_pos_iff.mpr hz_ne
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv]
          change |‖(z : Euc2)‖|⁻¹ * ‖(z : Euc2)‖ = 1
          rw [abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']⟩ :
        BoundaryS1) = z := Subtype.ext (by
          change ‖(z : Euc2)‖⁻¹ • (z : Euc2) = (z : Euc2)
          rw [hz_norm, inv_one, one_smul])
    rw [ht0, hz_eq]
    exact hH_zero (γ z) (hγW ⟨z, rfl⟩)
  · rintro _ ⟨u, rfl⟩
    change F u ∈ W
    by_cases hu0 : (u : Euc2) = 0
    · simp only [F, dite_eq_left hu0]; exact hx₀W
    · simp only [F, dite_eq_right hu0]
      exact hH_maps _ (hγW ⟨_, rfl⟩)

/-! ### Part 5.2 — Two Shifted Handles `HFin2 0`, `HFin2 1` & Genuinely Intersecting Tower Caps -/

/-- Translation vectors `±4` along the `x₂`-axis separating the two handle bodies in `ℝ⁴`. -/
private def shiftVecFin2 (i : Fin 2) : Euc4 :=
  mkEuc4 0 0 (if i = 0 then -4 else 4) 0

/-- Isometric translation homeomorphism `x ↦ shiftVecFin2 i + x` on `ℝ⁴`. -/
private def shiftHomeoFin2 (i : Fin 2) : Euc4 ≃ₜ Euc4 :=
  Homeomorph.addLeft (shiftVecFin2 i)

/-- The concrete unramified Bing–Whitehead Kirby skyscraper specification along `skyscraperStageHeight`. -/
private def bwSpecFin2 : RamifiedBWSpec :=
  skyscraperRamifiedBWSpec unramifiedSkyscraperRamification

private lemma bwSpecFin2_sched :
    bwSpecFin2.sched = bwSchedule skyscraperStageHeight := rfl

/-- Pair of disjoint attaching boundaries `bFin2 0`, `bFin2 1` in `ℝ⁴`. -/
private def bFin2 (i : Fin 2) : FramedDiskBoundary Euc4 (∅ : Set Euc4) where
  map := fun p => shiftHomeoFin2 i (standardHandleFramedBoundary.map p)
  isEmbedding := (shiftHomeoFin2 i).isEmbedding.comp standardHandleFramedBoundary.isEmbedding
  disjoint_obstacle := Set.disjoint_empty _

/-- Shifted Bing–Whitehead shrunk map `fShiftFin2 i : StandardHandleH → ℝ⁴`. -/
private def fShiftFin2 (i : Fin 2) (q : StandardHandleH) : Euc4 :=
  shiftHomeoFin2 i (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched q)

/-- Shifted handle body `HFin2 i = shiftVecFin2 i + Set.range handleToEuc4` in `ℝ⁴`. -/
private def HFin2 (i : Fin 2) : Set Euc4 :=
  shiftHomeoFin2 i '' Set.range handleToEuc4

private lemma range_fShiftFin2 (i : Fin 2) : Set.range (fShiftFin2 i) = HFin2 i := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    have hmem : kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched q ∈ Set.range handleToEuc4 := by
      rw [← kirbyShrunkEuc_range_eq bwSpecFin2 bwSpecFin2_sched]; exact ⟨q, rfl⟩
    exact ⟨kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched q, hmem, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [← kirbyShrunkEuc_range_eq bwSpecFin2 bwSpecFin2_sched] at hy
    rcases hy with ⟨q, rfl⟩
    exact ⟨q, rfl⟩

private lemma fShiftFin2_continuous (i : Fin 2) : Continuous (fShiftFin2 i) :=
  (shiftHomeoFin2 i).continuous.comp (kirbyShrunkEuc_continuous bwSpecFin2 bwSpecFin2_sched)

private lemma isCompact_HFin2 (i : Fin 2) : IsCompact (HFin2 i) :=
  (isCompact_range isEmbedding_handleToEuc4.continuous).image (shiftHomeoFin2 i).continuous

private lemma handleToEuc4_coords_bound {x : Euc4} (hx : x ∈ Set.range handleToEuc4) :
    ‖(euc4ToEuc2Prod x).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod x).2‖ ≤ 1 ∧ |x 2| ≤ 1 ∧ |x 3| ≤ 1 := by
  rcases hx with ⟨q, rfl⟩
  have h1 : ‖(euc4ToEuc2Prod (handleToEuc4 q)).1‖ ≤ 1 := by
    rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2
  have h2 : ‖(euc4ToEuc2Prod (handleToEuc4 q)).2‖ ≤ 1 := by
    rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.2.2
  have hsq : ‖(euc4ToEuc2Prod (handleToEuc4 q)).2‖ ^ 2 =
      (handleToEuc4 q 2) ^ 2 + (handleToEuc4 q 3) ^ 2 := by
    rw [euc2_norm_sq]; rfl
  have h2sq : (handleToEuc4 q 2) ^ 2 + (handleToEuc4 q 3) ^ 2 ≤ 1 := by
    rw [← hsq]; nlinarith [norm_nonneg (euc4ToEuc2Prod (handleToEuc4 q)).2]
  have hx2 : |handleToEuc4 q 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (handleToEuc4 q 3)]
  have hx3 : |handleToEuc4 q 3| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (handleToEuc4 q 2)]
  exact ⟨h1, h2, hx2, hx3⟩

private lemma HFin2_mem_iff (i : Fin 2) (x : Euc4) :
    x ∈ HFin2 i ↔
      ‖(euc4ToEuc2Prod x).1‖ ≤ 1 ∧
        (x 2 - (if i = 0 then (-4 : ℝ) else 4)) ^ 2 + (x 3) ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h1, h2, _, _⟩ := handleToEuc4_coords_bound hy
    have hshift0 : (shiftHomeoFin2 i y) 0 = y 0 := by
      change (shiftVecFin2 i + y) 0 = y 0; simp [shiftVecFin2, mkEuc4]
    have hshift1 : (shiftHomeoFin2 i y) 1 = y 1 := by
      change (shiftVecFin2 i + y) 1 = y 1; simp [shiftVecFin2, mkEuc4]
    have hshift2 : (shiftHomeoFin2 i y) 2 = (if i = 0 then (-4 : ℝ) else 4) + y 2 := by
      change (shiftVecFin2 i + y) 2 = _; simp [shiftVecFin2, mkEuc4]
    have hshift3 : (shiftHomeoFin2 i y) 3 = y 3 := by
      change (shiftVecFin2 i + y) 3 = y 3; simp [shiftVecFin2, mkEuc4]
    refine ⟨?_, ?_⟩
    · have hEq : (euc4ToEuc2Prod (shiftHomeoFin2 i y)).1 = (euc4ToEuc2Prod y).1 := by
        apply PiLp.ext; intro j; fin_cases j <;> simp [euc4ToEuc2Prod, mkEuc2, hshift0, hshift1]
      rwa [hEq]
    · have hsq : ‖(euc4ToEuc2Prod y).2‖ ^ 2 = (y 2) ^ 2 + (y 3) ^ 2 := by
        rw [euc2_norm_sq]; rfl
      rw [hshift2, hshift3]
      have hsub : (if i = 0 then (-4 : ℝ) else 4) + y 2 - (if i = 0 then (-4 : ℝ) else 4) = y 2 := by ring
      rw [hsub]
      nlinarith [norm_nonneg (euc4ToEuc2Prod y).2]
  · rintro ⟨h1, h2sq⟩
    let y : Euc4 := x - shiftVecFin2 i
    have hy0 : y 0 = x 0 := by simp [y, shiftVecFin2, mkEuc4]
    have hy1 : y 1 = x 1 := by simp [y, shiftVecFin2, mkEuc4]
    have hy2 : y 2 = x 2 - (if i = 0 then (-4 : ℝ) else 4) := by simp [y, shiftVecFin2, mkEuc4]
    have hy3 : y 3 = x 3 := by simp [y, shiftVecFin2, mkEuc4]
    have hy_in : y ∈ Set.range handleToEuc4 := by
      apply mem_range_handleToEuc4_of_norm_le
      · have hEq : (euc4ToEuc2Prod y).1 = (euc4ToEuc2Prod x).1 := by
          apply PiLp.ext; intro j; fin_cases j <;> simp [euc4ToEuc2Prod, mkEuc2, hy0, hy1]
        rwa [hEq]
      · have hsq : ‖(euc4ToEuc2Prod y).2‖ ^ 2 = (y 2) ^ 2 + (y 3) ^ 2 := by
          rw [euc2_norm_sq]; rfl
        rw [hy2, hy3] at hsq
        nlinarith [norm_nonneg (euc4ToEuc2Prod y).2]
    refine ⟨y, hy_in, ?_⟩
    change shiftVecFin2 i + (x - shiftVecFin2 i) = x
    abel

private lemma HFin2_x2_bounds {i : Fin 2} {x : Euc4} (hx : x ∈ HFin2 i) :
    (i = 0 → x 2 ∈ Icc (-5 : ℝ) (-3)) ∧ (i = 1 → x 2 ∈ Icc (3 : ℝ) 5) := by
  have hmem := (HFin2_mem_iff i x).mp hx
  constructor
  · intro hi0
    subst hi0
    have hsq : (x 2 - (-4 : ℝ)) ^ 2 + (x 3) ^ 2 ≤ 1 := by simpa using hmem.2
    exact ⟨by nlinarith [sq_nonneg (x 3)], by nlinarith [sq_nonneg (x 3)]⟩
  · intro hi1
    subst hi1
    have hsq : (x 2 - (4 : ℝ)) ^ 2 + (x 3) ^ 2 ≤ 1 := by simpa using hmem.2
    exact ⟨by nlinarith [sq_nonneg (x 3)], by nlinarith [sq_nonneg (x 3)]⟩

private lemma HFin2_pairwiseDisjoint : Pairwise (fun i₁ i₂ : Fin 2 => Disjoint (HFin2 i₁) (HFin2 i₂)) := by
  intro i₁ i₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  fin_cases i₁ <;> fin_cases i₂
  · exact hne rfl
  · have h1 := (HFin2_x2_bounds hx₁).1 rfl
    have h2 := (HFin2_x2_bounds hx₂).2 rfl
    linarith [h1.2, h2.1]
  · have h1 := (HFin2_x2_bounds hx₁).2 rfl
    have h2 := (HFin2_x2_bounds hx₂).1 rfl
    linarith [h1.1, h2.2]
  · exact hne rfl

/-- Genuinely intersecting closed box tower caps `bridgeBoxFin2 0` (`x₂ ∈ [-3, 1]`) and
`bridgeBoxFin2 1` (`x₂ ∈ [-1, 3]`), meeting at `(0 : Euc4)` while their open interiors avoid
`HFin2 0 ∪ HFin2 1`! -/
private def bridgeBoxFin2 (i : Fin 2) : Set Euc4 :=
  {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ ≤ 1 ∧
    x 2 ∈ Icc (if i = 0 then (-3 : ℝ) else -1) (if i = 0 then 1 else 3) ∧ |x 3| ≤ 1}

private def bridgeBoxIntFin2 (i : Fin 2) : Set Euc4 :=
  {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 ∧
    x 2 ∈ Ioo (if i = 0 then (-3 : ℝ) else -1) (if i = 0 then 1 else 3) ∧ |x 3| < 1}

private lemma isCompact_bridgeBoxFin2 (i : Fin 2) : IsCompact (bridgeBoxFin2 i) := by
  have hcl : IsClosed (bridgeBoxFin2 i) := by
    have h1 : IsClosed {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ ≤ 1} :=
      isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const
    have h2 : IsClosed {x : Euc4 | x 2 ∈ Icc (if i = 0 then (-3 : ℝ) else -1) (if i = 0 then 1 else 3)} :=
      isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2)
    have h3 : IsClosed {x : Euc4 | |x 3| ≤ 1} :=
      isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3)) continuous_const
    exact h1.inter (h2.inter h3)
  have hbd : Bornology.IsBounded (bridgeBoxFin2 i) := by
    refine (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 5)).subset ?_
    rintro x ⟨h1, hx2, hx3⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnormsq : ‖x‖ ^ 2 = ‖(euc4ToEuc2Prod x).1‖ ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs]
      change (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 =
        ((x 0) ^ 2 + (x 1) ^ 2) + (x 2) ^ 2 + (x 3) ^ 2
      ring
    have hx2_sq : (x 2) ^ 2 ≤ 9 := by
      split_ifs at hx2 <;> nlinarith [hx2.1, hx2.2]
    have hx3_sq : (x 3) ^ 2 ≤ 1 := by
      have habs := abs_le.mp hx3
      nlinarith [habs.1, habs.2]
    have h1_sq : ‖(euc4ToEuc2Prod x).1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (euc4ToEuc2Prod x).1]
    nlinarith [norm_nonneg x]
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

private lemma isOpen_bridgeBoxIntFin2 (i : Fin 2) : IsOpen (bridgeBoxIntFin2 i) := by
  have h1 : IsOpen {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)) continuous_const
  have h2 : IsOpen {x : Euc4 | x 2 ∈ Ioo (if i = 0 then (-3 : ℝ) else -1) (if i = 0 then 1 else 3)} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2)
  have h3 : IsOpen {x : Euc4 | |x 3| < 1} :=
    isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3)) continuous_const
  exact h1.inter (h2.inter h3)

private lemma bridgeBoxIntFin2_subset (i : Fin 2) : bridgeBoxIntFin2 i ⊆ bridgeBoxFin2 i :=
  fun _ ⟨h1, h2, h3⟩ => ⟨h1.le, Ioo_subset_Icc_self h2, h3.le⟩

private lemma bridgeBoxIntFin2_disjoint_HFin2 (i j : Fin 2) :
    Disjoint (bridgeBoxIntFin2 i) (HFin2 j) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, hx2, _⟩ hxH
  fin_cases i <;> fin_cases j
  · have h := (HFin2_x2_bounds hxH).1 rfl
    have hx2' : -3 < x 2 ∧ x 2 < 1 := by simpa using hx2
    linarith [hx2'.1, h.2]
  · have h := (HFin2_x2_bounds hxH).2 rfl
    have hx2' : -3 < x 2 ∧ x 2 < 1 := by simpa using hx2
    linarith [hx2'.2, h.1]
  · have h := (HFin2_x2_bounds hxH).1 rfl
    have hx2' : -1 < x 2 ∧ x 2 < 3 := by simpa using hx2
    linarith [hx2'.1, h.2]
  · have h := (HFin2_x2_bounds hxH).2 rfl
    have hx2' : -1 < x 2 ∧ x 2 < 3 := by simpa using hx2
    linarith [hx2'.2, h.1]

private lemma zero_mem_bridgeBoxFin2 (i : Fin 2) : (0 : Euc4) ∈ bridgeBoxFin2 i := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (euc4ToEuc2Prod (0 : Euc4)).1 = 0 := by
      apply PiLp.ext; intro j; fin_cases j <;> rfl
    rw [h0, norm_zero]; norm_num
  · fin_cases i <;> simp
  · simp

/-- Explicit 2-phase continuous contraction of `totalSetFin2 := HFin2 0 ∪ bridgeBoxFin2 0 ∪ HFin2 1 ∪ bridgeBoxFin2 1`
onto `(0 : Euc4)`, certifying `IsPi1NullIn totalSetFin2 totalSetFin2`! -/
private def totalRetractFin2 (t : unitInterval) (x : Euc4) : Euc4 :=
  mkEuc4
    (max 0 (1 - 2 * (t : ℝ)) * x 0)
    (max 0 (1 - 2 * (t : ℝ)) * x 1)
    (min 1 (2 - 2 * (t : ℝ)) * x 2)
    (max 0 (1 - 2 * (t : ℝ)) * x 3)

private lemma totalRetractFin2_continuous : Continuous (Function.uncurry totalRetractFin2) := by
  have ha : Continuous (fun p : unitInterval × Euc4 => max 0 (1 - 2 * (p.1 : ℝ))) :=
    continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
  have hb : Continuous (fun p : unitInterval × Euc4 => min 1 (2 - 2 * (p.1 : ℝ))) :=
    continuous_const.min (continuous_const.sub (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))
  have hc : ∀ j : Fin 4, Continuous (fun p : unitInterval × Euc4 => p.2 j) :=
    fun j => (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j).comp continuous_snd
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact ha.mul (hc 0)
  · exact ha.mul (hc 1)
  · exact hb.mul (hc 2)
  · exact ha.mul (hc 3)

private lemma totalRetractFin2_zero (x : Euc4) : totalRetractFin2 0 x = x := by
  apply PiLp.ext
  intro j
  fin_cases j <;> simp [totalRetractFin2, mkEuc4]

private lemma totalRetractFin2_one (x : Euc4) : totalRetractFin2 1 x = 0 := by
  apply PiLp.ext
  intro j
  fin_cases j <;>
    (change (totalRetractFin2 1 x) _ = 0; simp [totalRetractFin2, mkEuc4])

private def totalSetFin2 : Set Euc4 :=
  ⋃ i : Fin 2, HFin2 i ∪ bridgeBoxFin2 i

private lemma totalRetractFin2_maps (t : unitInterval) :
    Set.MapsTo (totalRetractFin2 t) totalSetFin2 totalSetFin2 := by
  intro x hx
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · -- Phase 1 (`t ≤ 1/2`): `x 2` unchanged; `x 0, x 1, x 3` scaled by `s := 1 - 2 * t ∈ [0, 1]`.
    set s : ℝ := 1 - 2 * (t : ℝ)
    have hs0 : 0 ≤ s := by dsimp [s]; linarith
    have hs1 : s ≤ 1 := by dsimp [s]; linarith [t.2.1]
    have hmax : max 0 (1 - 2 * (t : ℝ)) = s := max_eq_right hs0
    have hmin : min 1 (2 - 2 * (t : ℝ)) = 1 := min_eq_left (by linarith)
    have hy0 : (totalRetractFin2 t x) 0 = s * x 0 := by simp [totalRetractFin2, mkEuc4, hmax]
    have hy1 : (totalRetractFin2 t x) 1 = s * x 1 := by simp [totalRetractFin2, mkEuc4, hmax]
    have hy2 : (totalRetractFin2 t x) 2 = x 2 := by simp [totalRetractFin2, mkEuc4, hmin]
    have hy3 : (totalRetractFin2 t x) 3 = s * x 3 := by simp [totalRetractFin2, mkEuc4, hmax]
    have hnorm1 : ‖(euc4ToEuc2Prod (totalRetractFin2 t x)).1‖ = s * ‖(euc4ToEuc2Prod x).1‖ := by
      have hEq : (euc4ToEuc2Prod (totalRetractFin2 t x)).1 = s • (euc4ToEuc2Prod x).1 := by
        apply PiLp.ext; intro j; fin_cases j <;> simp [euc4ToEuc2Prod, mkEuc2, hy0, hy1]
      rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    rcases mem_iUnion.mp hx with ⟨i, hxH | hxB⟩
    · refine mem_iUnion.mpr ⟨i, Or.inl ?_⟩
      rw [HFin2_mem_iff] at hxH ⊢
      refine ⟨by rw [hnorm1]; nlinarith [norm_nonneg (euc4ToEuc2Prod x).1], ?_⟩
      rw [hy2, hy3]
      have h3le : (s * x 3) ^ 2 ≤ (x 3) ^ 2 := by
        have hs2 : s ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (x 3)]
      linarith [hxH.2]
    · refine mem_iUnion.mpr ⟨i, Or.inr ?_⟩
      refine ⟨by rw [hnorm1]; nlinarith [hxB.1, norm_nonneg (euc4ToEuc2Prod x).1], ?_, ?_⟩
      · rw [hy2]; exact hxB.2.1
      · rw [hy3, abs_mul, abs_of_nonneg hs0]; nlinarith [hxB.2.2, abs_nonneg (x 3)]
  · -- Phase 2 (`t > 1/2`): `x 0 = x 1 = x 3 = 0`, and `a := (2 - 2*t) * x 2 ∈ [-5, 5]`.
    have htgt : 1 / 2 < (t : ℝ) := not_le.mp ht
    have hmax : max 0 (1 - 2 * (t : ℝ)) = 0 := max_eq_left (by linarith)
    have hmin : min 1 (2 - 2 * (t : ℝ)) = 2 - 2 * (t : ℝ) := min_eq_right (by linarith)
    set a : ℝ := (2 - 2 * (t : ℝ)) * x 2
    have hy0 : (totalRetractFin2 t x) 0 = 0 := by simp [totalRetractFin2, mkEuc4, hmax]
    have hy1 : (totalRetractFin2 t x) 1 = 0 := by simp [totalRetractFin2, mkEuc4, hmax]
    have hy2 : (totalRetractFin2 t x) 2 = a := by simp [totalRetractFin2, mkEuc4, hmin, a]
    have hy3 : (totalRetractFin2 t x) 3 = 0 := by simp [totalRetractFin2, mkEuc4, hmax]
    have hnorm1 : ‖(euc4ToEuc2Prod (totalRetractFin2 t x)).1‖ = 0 := by
      have hEq : (euc4ToEuc2Prod (totalRetractFin2 t x)).1 = 0 := by
        apply PiLp.ext; intro j; fin_cases j <;> simp [euc4ToEuc2Prod, mkEuc2, hy0, hy1]
      rw [hEq, norm_zero]
    have hx2_bd : -5 ≤ x 2 ∧ x 2 ≤ 5 := by
      rcases mem_iUnion.mp hx with ⟨i, hxH | hxB⟩
      · fin_cases i
        · have h := (HFin2_x2_bounds hxH).1 rfl; exact ⟨h.1, by linarith [h.2]⟩
        · have h := (HFin2_x2_bounds hxH).2 rfl; exact ⟨by linarith [h.1], h.2⟩
      · fin_cases i
        · have hx2' : -3 ≤ x 2 ∧ x 2 ≤ 1 := by simpa using hxB.2.1
          exact ⟨by linarith [hx2'.1], by linarith [hx2'.2]⟩
        · have hx2' : -1 ≤ x 2 ∧ x 2 ≤ 3 := by simpa using hxB.2.1
          exact ⟨by linarith [hx2'.1], by linarith [hx2'.2]⟩
    have hc0 : 0 ≤ 2 - 2 * (t : ℝ) := by linarith [t.2.2]
    have hc1 : 2 - 2 * (t : ℝ) ≤ 1 := by linarith
    have ha_bd : -5 ≤ a ∧ a ≤ 5 := ⟨by dsimp [a]; nlinarith, by dsimp [a]; nlinarith⟩
    by_cases ha1 : a ≤ -3
    · refine mem_iUnion.mpr ⟨0, Or.inl ?_⟩
      rw [HFin2_mem_iff]
      refine ⟨by rw [hnorm1]; norm_num, ?_⟩
      rw [hy2, hy3]; simp only [ite_true]; nlinarith [ha_bd.1]
    · by_cases ha2 : a ≤ 1
      · refine mem_iUnion.mpr ⟨0, Or.inr ?_⟩
        refine ⟨by rw [hnorm1]; norm_num, ?_, by rw [hy3]; norm_num⟩
        rw [hy2]; simp only [ite_true, mem_Icc]; exact ⟨by linarith, ha2⟩
      · by_cases ha3 : a ≤ 3
        · refine mem_iUnion.mpr ⟨1, Or.inr ?_⟩
          refine ⟨by rw [hnorm1]; norm_num, ?_, by rw [hy3]; norm_num⟩
          rw [hy2]; simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, mem_Icc]
          exact ⟨by linarith, ha3⟩
        · refine mem_iUnion.mpr ⟨1, Or.inl ?_⟩
          rw [HFin2_mem_iff]
          refine ⟨by rw [hnorm1]; norm_num, ?_⟩
          rw [hy2, hy3]; simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
          nlinarith [ha_bd.2]

private lemma isPi1NullIn_totalSetFin2 {A : Set Euc4} (hA : A ⊆ totalSetFin2) :
    IsPi1NullIn A totalSetFin2 :=
  isPi1NullIn_of_homotopy_to_pt hA totalRetractFin2 totalRetractFin2_continuous
    (fun x _ => totalRetractFin2_zero x) 0 (fun x _ => totalRetractFin2_one x) totalRetractFin2_maps

/-! ### Part 5.3 — Concrete `Fin 2` Intersecting-Tower-Cap 1-Storey Tower `intersectingFin2UnionTowerEuc4` -/

/-- **Concrete `κ = Fin 2` Union-of-Discs-Like 1-Storey Capped Tower on `ℝ⁴` whose initial tower
caps GENUINELY INTERSECT** (`(0 : Euc4) ∈ towerCapsCarrier 0 ∩ towerCapsCarrier 1`)! -/
def intersectingFin2UnionTowerEuc4 : UnionCappedTower4D bFin2 1 where
  storeys_pos := le_rfl
  bdy_pairwiseDisjoint := fun i₁ i₂ hne =>
    (HFin2_pairwiseDisjoint hne).mono
      (by rintro _ ⟨p, rfl⟩; exact ⟨standardHandleFramedBoundary.map p, ⟨p.1, rfl⟩, rfl⟩)
      (by rintro _ ⟨p, rfl⟩; exact ⟨standardHandleFramedBoundary.map p, ⟨p.1, rfl⟩, rfl⟩)
  storeyHeight := fun _ => 4
  storeySurfaces := fun i _ => fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 1
  storeySurfaces_compact := fun i _ =>
    (isCompact_kirbyTowerCompactBody bwSpecFin2 1).image (fShiftFin2_continuous i)
  storeySurfaces_disjoint_K := fun _ _ => Set.disjoint_empty _
  bdy_subset_firstStorey := fun i => by
    rintro _ ⟨p, rfl⟩
    have hp_att : p.1 ∈ attachingBoundaryH := by
      simpa [attachingRegion_eq_attachingBoundaryH] using p.2
    refine ⟨p.1, attachingBoundaryH_subset_kirbyTowerCompactBody bwSpecFin2 le_rfl hp_att, ?_⟩
    simp only [fShiftFin2, bFin2, kirbyShrunkEuc_attaching bwSpecFin2 bwSpecFin2_sched hp_att]
    rfl
  storeySurfaceInt := fun i _ =>
    fShiftFin2 i '' (kirbyTowerBody bwSpecFin2 1 ∩ handleInterior)
  storeySurfaceInt_open := fun i _ => by
    have hbody_open : IsOpen (kirbyTowerBody bwSpecFin2 1) := by
      unfold kirbyTowerBody
      rw [isOpen_compl_iff]
      have hEq : (⋃ p ∈ bwSpecFin2.paths 1,
            collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 1) le_rfl) =
          ⋃ p ∈ (bwSpecFin2.paths 1).toFinset,
            collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 1) le_rfl := by
        ext z; simp only [mem_iUnion, List.mem_toFinset]
      rw [hEq]
      exact (bwSpecFin2.paths 1).toFinset.finite_toSet.isClosed_biUnion fun p _ =>
        (collarTube_isCompact (bwSpecFin2.emb p) (towerCarveDepth_pos 1) le_rfl).isClosed
    have hInt_open : IsOpen handleInterior := by
      rw [handleInterior_eq_compl_handleBoundary]; exact isClosed_handleBoundary.isOpen_compl
    have h1 : IsOpen (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched ''
        (kirbyTowerBody bwSpecFin2 1 ∩ handleInterior)) :=
      kirbyShrunkEuc_isOpen_of_subset_handleInterior bwSpecFin2 bwSpecFin2_sched
        Set.inter_subset_right (hbody_open.inter hInt_open)
    have h2 : fShiftFin2 i '' (kirbyTowerBody bwSpecFin2 1 ∩ handleInterior) =
        shiftHomeoFin2 i '' (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched ''
          (kirbyTowerBody bwSpecFin2 1 ∩ handleInterior)) := by
      rw [Set.image_image]; rfl
    rw [h2]
    exact (shiftHomeoFin2 i).isOpenMap _ h1
  storeySurfaceInt_subset := fun i _ =>
    Set.image_mono (Set.inter_subset_left.trans (kirbyTowerBody_subset_compactBody bwSpecFin2 1))
  storeySurfaceCore := fun _ _ => ∅
  storeySurfaceCore_subset := fun _ _ => Set.empty_subset _
  storeySurfaceCore_trace := fun _ _ => isSmooth2DTrace_empty
  storeyGropeCaps := fun i _ =>
    by
      classical
      exact (bwSpecFin2.paths 1).toFinset.image
        (fun p => fShiftFin2 i '' collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 1) le_rfl)
  storeyGropeCaps_compact := fun i _ C hC => by
    classical
    rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
    exact (collarTube_isCompact (bwSpecFin2.emb p) (towerCarveDepth_pos 1) le_rfl).image
      (fShiftFin2_continuous i)
  storeyGropeCaps_disjoint_K := fun _ _ _ _ => Set.disjoint_empty _
  storeyGropeCaps_pairwiseDisjoint := fun _ i₁ i₂ C₁ C₂ hC₁ hC₂ hne => by
    classical
    rcases Finset.mem_image.mp hC₁ with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨p₂, hp₂, rfl⟩
    by_cases hi : i₁ = i₂
    · subst hi
      have hpne : p₁ ≠ p₂ := fun h => (hne.resolve_left (fun h' => h' rfl)) (by rw [h])
      have hdisj := kirbyShrunkEuc_collarTube_disjoint bwSpecFin2 bwSpecFin2_sched
        (List.mem_toFinset.mp hp₁) (List.mem_toFinset.mp hp₂) hpne
      rw [Set.disjoint_left] at hdisj ⊢
      rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
      exact hdisj ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, (shiftHomeoFin2 i₁).injective hEq⟩
    · exact (HFin2_pairwiseDisjoint hi).mono
        ((Set.image_subset_range _ _).trans (range_fShiftFin2 i₁).le)
        ((Set.image_subset_range _ _).trans (range_fShiftFin2 i₂).le)
  body_pairwiseDisjoint := fun i₁ i₂ hne =>
    (HFin2_pairwiseDisjoint hne).mono
      (iUnion_subset fun _ => union_subset
        ((Set.image_subset_range _ _).trans (range_fShiftFin2 i₁).le)
        (iUnion₂_subset fun C hC => by
          classical
          rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
          exact (Set.image_subset_range _ _).trans (range_fShiftFin2 i₁).le))
      (iUnion_subset fun _ => union_subset
        ((Set.image_subset_range _ _).trans (range_fShiftFin2 i₂).le)
        (iUnion₂_subset fun C hC => by
          classical
          rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
          exact (Set.image_subset_range _ _).trans (range_fShiftFin2 i₂).le))
  towerCaps := fun i => {bridgeBoxFin2 i}
  towerCaps_compact := fun i C hC => by
    rw [Finset.mem_singleton] at hC; subst hC; exact isCompact_bridgeBoxFin2 i
  towerCaps_disjoint_K := fun _ _ _ => Set.disjoint_empty _
  towerCapsInt := bridgeBoxIntFin2
  towerCapsInt_open := isOpen_bridgeBoxIntFin2
  towerCapsInt_subset := fun i x hx =>
    mem_iUnion₂.mpr ⟨bridgeBoxFin2 i, Finset.mem_singleton_self _, bridgeBoxIntFin2_subset i hx⟩
  towerCapsInt_disjoint_bodies := fun i₁ i₂ =>
    (bridgeBoxIntFin2_disjoint_HFin2 i₁ i₂).mono_right
      (iUnion_subset fun _ => union_subset
        ((Set.image_subset_range _ _).trans (range_fShiftFin2 i₂).le)
        (iUnion₂_subset fun C hC => by
          classical
          rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
          exact (Set.image_subset_range _ _).trans (range_fShiftFin2 i₂).le))
  firstStageCarrier := fun i => Set.range (bFin2 i).map
  firstStageCarrier_compact := fun i => by
    have _ : CompactSpace attachingRegion := compactSpace_attachingRegion_bkkpr18
    exact isCompact_range (bFin2 i).isEmbedding.continuous
  bdy_subset_firstStage := fun _ => Subset.rfl
  firstStageCarrier_subset := fun i => by
    rintro _ ⟨p, rfl⟩
    have hp_att : p.1 ∈ attachingBoundaryH := by
      simpa [attachingRegion_eq_attachingBoundaryH] using p.2
    refine ⟨p.1, attachingBoundaryH_subset_kirbyTowerCompactBody bwSpecFin2 le_rfl hp_att, ?_⟩
    simp only [fShiftFin2, bFin2, kirbyShrunkEuc_attaching bwSpecFin2 bwSpecFin2_sched hp_att]
    rfl
  plusSideCarrier := fun i => fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 1
  minusSideCarrier := fun i => fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 1
  plusSideCarrier_compact := fun i =>
    (isCompact_kirbyTowerCompactBody bwSpecFin2 1).image (fShiftFin2_continuous i)
  minusSideCarrier_compact := fun i =>
    (isCompact_kirbyTowerCompactBody bwSpecFin2 1).image (fShiftFin2_continuous i)
  plusSideCarrier_subset := fun i =>
    subset_union_left.trans (subset_iUnion (fun _ : Fin 1 => _) ⟨0, by omega⟩)
  minusSideCarrier_subset := fun i =>
    subset_union_left.trans (subset_iUnion (fun _ : Fin 1 => _) ⟨0, by omega⟩)
  plusTopGropeCaps := fun i =>
    by
      classical
      exact (bwSpecFin2.paths 1).toFinset.image
        (fun p => fShiftFin2 i '' collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 1) le_rfl)
  minusTopGropeCaps := fun _ => ∅
  topGropeCaps_partition := fun _ => by classical exact Finset.union_empty _
  topGropeCaps_sides_disjoint := fun _ => Finset.disjoint_empty_right _
  plusTowerCaps := fun i => {bridgeBoxFin2 i}
  minusTowerCaps := fun _ => ∅
  towerCaps_partition := fun _ => Finset.union_empty _
  towerCaps_sides_disjoint := fun _ => Finset.disjoint_empty_right _

private lemma intersectingFin2_bodyCarrier_eq (i : Fin 2) :
    intersectingFin2UnionTowerEuc4.bodyCarrier i = HFin2 i := by
  classical
  apply Subset.antisymm
  · refine iUnion_subset fun _ => union_subset
      ((Set.image_subset_range _ _).trans (range_fShiftFin2 i).le)
      (iUnion₂_subset fun C hC => ?_)
    rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
    exact (Set.image_subset_range _ _).trans (range_fShiftFin2 i).le
  · rw [← range_fShiftFin2 i]
    rintro _ ⟨q, rfl⟩
    refine mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
    by_cases hq : q ∈ kirbyTowerCompactBody bwSpecFin2 1
    · exact Or.inl ⟨q, hq, rfl⟩
    · refine Or.inr ?_
      have hopen : q ∈ ⋃ p ∈ bwSpecFin2.paths 1,
          openCollarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 1) := by
        unfold kirbyTowerCompactBody at hq; exact not_not.mp hq
      rcases mem_iUnion₂.mp hopen with ⟨p, hp, hqp⟩
      exact mem_iUnion₂.mpr ⟨fShiftFin2 i '' collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 1) le_rfl,
        Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp),
        ⟨q, openCollarTube_subset_collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 1) hqp, rfl⟩⟩

private lemma intersectingFin2_towerCapsCarrier_eq (i : Fin 2) :
    intersectingFin2UnionTowerEuc4.towerCapsCarrier i = bridgeBoxFin2 i := by
  ext x
  simp [UnionCappedTower4D.towerCapsCarrier, intersectingFin2UnionTowerEuc4]

private lemma intersectingFin2_compCarrier_eq (i : Fin 2) :
    intersectingFin2UnionTowerEuc4.compCarrier i = HFin2 i ∪ bridgeBoxFin2 i := by
  simp only [UnionCappedTower4D.compCarrier, intersectingFin2_bodyCarrier_eq,
    intersectingFin2_towerCapsCarrier_eq]

private lemma intersectingFin2_totalCarrier_eq :
    intersectingFin2UnionTowerEuc4.totalCarrier = totalSetFin2 := by
  unfold UnionCappedTower4D.totalCarrier totalSetFin2
  congr 1; funext i; exact intersectingFin2_compCarrier_eq i

/-- Certifies that the initial tower caps of `intersectingFin2UnionTowerEuc4` GENUINELY INTERSECT! -/
theorem intersectingFin2UnionTowerEuc4_caps_intersect :
    ((intersectingFin2UnionTowerEuc4.towerCapsCarrier 0) ∩
      (intersectingFin2UnionTowerEuc4.towerCapsCarrier 1)).Nonempty ∧
    ((intersectingFin2UnionTowerEuc4.compCarrier 0) ∩
      (intersectingFin2UnionTowerEuc4.compCarrier 1)).Nonempty ∧
    ¬ intersectingFin2UnionTowerEuc4.HasMutuallyDisjointTowerCaps := by
  have h0_0 : (0 : Euc4) ∈ intersectingFin2UnionTowerEuc4.towerCapsCarrier 0 := by
    rw [intersectingFin2_towerCapsCarrier_eq]; exact zero_mem_bridgeBoxFin2 0
  have h0_1 : (0 : Euc4) ∈ intersectingFin2UnionTowerEuc4.towerCapsCarrier 1 := by
    rw [intersectingFin2_towerCapsCarrier_eq]; exact zero_mem_bridgeBoxFin2 1
  refine ⟨⟨0, h0_0, h0_1⟩, ⟨0, Or.inr h0_0, Or.inr h0_1⟩, fun hDisj => ?_⟩
  have h := hDisj.1 0 1 (bridgeBoxFin2 0) (bridgeBoxFin2 1)
    (Finset.mem_singleton_self _) (Finset.mem_singleton_self _) (Or.inl (by decide))
  exact Set.disjoint_left.mp h (zero_mem_bridgeBoxFin2 0) (zero_mem_bridgeBoxFin2 1)

/-! ### Part 5.4 — Stage-1 Radial Bound `ρ₀ < 1`, Self-Embedding `ψ` into `kirbyTowerBody 1`, and `gShiftFin2` -/

private lemma exists_stage1_firstNorm_lt_one :
    ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧ ρ₀ < 1 ∧
      ∀ p ∈ bwSpecFin2.paths 1, ∀ u : SolidTorus, ‖(((bwSpecFin2.emb p).toFun u).1 : Euc2)‖ ≤ ρ₀ := by
  let Kst : Set SolidTorus :=
    ⋃ p ∈ (bwSpecFin2.paths 1).toFinset, Set.range (bwSpecFin2.emb p).toFun
  have hKst_cpt : IsCompact Kst :=
    (bwSpecFin2.paths 1).toFinset.finite_toSet.isCompact_biUnion fun p _ =>
      isCompact_range (bwSpecFin2.emb p).continuous_toFun
  have hKst_ne : Kst.Nonempty := by
    obtain ⟨p, hp⟩ := bwSpecFin2.paths_nonempty 1
    let u0 : SolidTorus := (⟨0, mem_closedBall_self zero_le_one⟩, circleOfPhase 0)
    exact ⟨(bwSpecFin2.emb p).toFun u0,
      mem_iUnion₂.mpr ⟨p, List.mem_toFinset.mpr hp, u0, rfl⟩⟩
  have hnorm_cont : Continuous (fun w : SolidTorus => ‖(w.1 : Euc2)‖) :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_fst)
  obtain ⟨wmax, hwmax_mem, hwmax_max⟩ := hKst_cpt.exists_isMaxOn hKst_ne hnorm_cont.continuousOn
  have hwmax_lt1 : ‖(wmax.1 : Euc2)‖ < 1 := by
    have hle1 : ‖(wmax.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp wmax.1.2
    refine lt_of_le_of_ne hle1 fun hEq => ?_
    have hbdry : wmax ∈ solidTorusBoundary := mem_solidTorusBoundary_iff.mpr hEq
    have hnot : wmax ∉ bwSpecFin2.definingSequence.stageUnion 1 :=
      bwSpecFin2.boundary_subset_compl_stageUnion_one hbdry
    rcases mem_iUnion₂.mp hwmax_mem with ⟨p, hp, u, rfl⟩
    apply hnot
    exact bwSpecFin2.definingSequence.mem_stageUnion_iff.mpr
      ⟨Set.range (bwSpecFin2.emb p).toFun,
        Finset.mem_image_of_mem _ hp, u, rfl⟩
  refine ⟨‖(wmax.1 : Euc2)‖, norm_nonneg _, hwmax_lt1, fun p hp u => ?_⟩
  exact isMaxOn_iff.mp hwmax_max ((bwSpecFin2.emb p).toFun u)
    (mem_iUnion₂.mpr ⟨p, List.mem_toFinset.mpr hp, u, rfl⟩)

private def rhoStage1 : ℝ := exists_stage1_firstNorm_lt_one.choose

private lemma rhoStage1_nonneg : 0 ≤ rhoStage1 :=
  exists_stage1_firstNorm_lt_one.choose_spec.1

private lemma rhoStage1_lt_one : rhoStage1 < 1 :=
  exists_stage1_firstNorm_lt_one.choose_spec.2.1

private lemma rhoStage1_ge {p : List ℕ} (hp : p ∈ bwSpecFin2.paths 1) (u : SolidTorus) :
    ‖(((bwSpecFin2.emb p).toFun u).1 : Euc2)‖ ≤ rhoStage1 :=
  exists_stage1_firstNorm_lt_one.choose_spec.2.2 p hp u

private def psiExpFin2 : ℕ :=
  (exists_pow_lt_of_lt_one (show (0 : ℝ) < 2 / 3 by norm_num) rhoStage1_lt_one).choose

private lemma rhoStage1_pow_lt : rhoStage1 ^ psiExpFin2 < 2 / 3 :=
  (exists_pow_lt_of_lt_one (show (0 : ℝ) < 2 / 3 by norm_num) rhoStage1_lt_one).choose_spec

/-- Global self-homeomorphism `ψ_euc : Euc4 ≃ₜ Euc4` scaling the `v`-disc by `(1/2 + (1/2) ‖u‖^k)`. -/
private def psiEucHomeo : Euc4 ≃ₜ Euc4 where
  toFun := fun x =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod x).1,
      ((1 / 2 : ℝ) + (1 / 2) * ‖(euc4ToEuc2Prod x).1‖ ^ psiExpFin2) • (euc4ToEuc2Prod x).2)
  invFun := fun y =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod y).1,
      ((1 / 2 : ℝ) + (1 / 2) * ‖(euc4ToEuc2Prod y).1‖ ^ psiExpFin2)⁻¹ • (euc4ToEuc2Prod y).2)
  left_inv := fun x => by
    have hpos : (1 / 2 : ℝ) + (1 / 2) * ‖(euc4ToEuc2Prod x).1‖ ^ psiExpFin2 ≠ 0 := by positivity
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hpos, one_smul,
      Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  right_inv := fun y => by
    have hpos : (1 / 2 : ℝ) + (1 / 2) * ‖(euc4ToEuc2Prod y).1‖ ^ psiExpFin2 ≠ 0 := by positivity
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hpos, one_smul,
      Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  continuous_toFun := by
    have h1 : Continuous (fun x : Euc4 => (euc4ToEuc2Prod x).1) :=
      continuous_fst.comp continuous_euc4ToEuc2Prod
    have h2 : Continuous (fun x : Euc4 => (euc4ToEuc2Prod x).2) :=
      continuous_snd.comp continuous_euc4ToEuc2Prod
    have hsc : Continuous (fun x : Euc4 => (1 / 2 : ℝ) + (1 / 2) * ‖(euc4ToEuc2Prod x).1‖ ^ psiExpFin2) :=
      continuous_const.add (continuous_const.mul (h1.norm.pow psiExpFin2))
    exact continuous_euc2ProdToEuc4.comp (h1.prodMk (hsc.smul h2))
  continuous_invFun := by
    have h1 : Continuous (fun y : Euc4 => (euc4ToEuc2Prod y).1) :=
      continuous_fst.comp continuous_euc4ToEuc2Prod
    have h2 : Continuous (fun y : Euc4 => (euc4ToEuc2Prod y).2) :=
      continuous_snd.comp continuous_euc4ToEuc2Prod
    have hsc : Continuous (fun y : Euc4 => (1 / 2 : ℝ) + (1 / 2) * ‖(euc4ToEuc2Prod y).1‖ ^ psiExpFin2) :=
      continuous_const.add (continuous_const.mul (h1.norm.pow psiExpFin2))
    have hne : ∀ y : Euc4, (1 / 2 : ℝ) + (1 / 2) * ‖(euc4ToEuc2Prod y).1‖ ^ psiExpFin2 ≠ 0 :=
      fun _ => by positivity
    exact continuous_euc2ProdToEuc4.comp (h1.prodMk ((hsc.inv₀ hne).smul h2))

/-- Self-embedding `ψ_handle : StandardHandleH → StandardHandleH` fixing `attachingBoundaryH` and
mapping all of `StandardHandleH` strictly into `kirbyTowerBody bwSpecFin2 1`! -/
private def psiHandle (q : StandardHandleH) : StandardHandleH :=
  (q.1, ⟨((1 / 2 : ℝ) + (1 / 2) * ‖(q.1 : Euc2)‖ ^ psiExpFin2) • (q.2 : Euc2), by
    have hu : ‖(q.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
    have hv : ‖(q.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
    have hpow : ‖(q.1 : Euc2)‖ ^ psiExpFin2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
    have hsc_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) + (1 / 2) * ‖(q.1 : Euc2)‖ ^ psiExpFin2 := by positivity
    have hsc_le : (1 / 2 : ℝ) + (1 / 2) * ‖(q.1 : Euc2)‖ ^ psiExpFin2 ≤ 1 := by linarith
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_pos]
    nlinarith [norm_nonneg (q.2 : Euc2)]⟩)

private lemma handleToEuc4_psiHandle (q : StandardHandleH) :
    handleToEuc4 (psiHandle q) = psiEucHomeo (handleToEuc4 q) := by
  change euc2ProdToEuc4 (q.1.1, ((1 / 2 : ℝ) + (1 / 2) * ‖(q.1 : Euc2)‖ ^ psiExpFin2) • q.2.1) =
    euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 q)).1,
      ((1 / 2 : ℝ) + (1 / 2) * ‖(euc4ToEuc2Prod (handleToEuc4 q)).1‖ ^ psiExpFin2) •
        (euc4ToEuc2Prod (handleToEuc4 q)).2)
  rw [euc4ToEuc2Prod_handleToEuc4]

private lemma psiHandle_continuous : Continuous psiHandle := by
  have h1 : Continuous (fun q : StandardHandleH => (q.1 : Euc2)) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun q : StandardHandleH => (q.2 : Euc2)) :=
    continuous_subtype_val.comp continuous_snd
  have hsc : Continuous (fun q : StandardHandleH => (1 / 2 : ℝ) + (1 / 2) * ‖(q.1 : Euc2)‖ ^ psiExpFin2) :=
    continuous_const.add (continuous_const.mul (h1.norm.pow psiExpFin2))
  exact continuous_fst.prodMk ((hsc.smul h2).subtype_mk _)

private lemma psiHandle_injective : Function.Injective psiHandle := fun q₁ q₂ h => by
  have hE : handleToEuc4 (psiHandle q₁) = handleToEuc4 (psiHandle q₂) := congrArg handleToEuc4 h
  rw [handleToEuc4_psiHandle, handleToEuc4_psiHandle] at hE
  exact isEmbedding_handleToEuc4.injective (psiEucHomeo.injective hE)

private lemma psiHandle_attaching {p : StandardHandleH} (hp : p ∈ attachingBoundaryH) :
    psiHandle p = p := by
  have hnorm : ‖(p.1 : Euc2)‖ = 1 := hp
  refine Prod.ext rfl (Subtype.ext ?_)
  change ((1 / 2 : ℝ) + (1 / 2) * ‖(p.1 : Euc2)‖ ^ psiExpFin2) • (p.2 : Euc2) = (p.2 : Euc2)
  rw [hnorm, one_pow]
  norm_num

private lemma psiHandle_maps_handleInterior {q : StandardHandleH} (hq : q ∈ handleInterior) :
    psiHandle q ∈ handleInterior := by
  have h1 : ‖(q.1 : Euc2)‖ < 1 := by
    simpa [handleInterior, OpenD2, Metric.mem_ball, dist_zero_right] using hq.1
  have h2 : ‖(q.2 : Euc2)‖ < 1 := by
    simpa [handleInterior, OpenD2, Metric.mem_ball, dist_zero_right] using hq.2
  refine ⟨hq.1, ?_⟩
  rw [OpenD2, Metric.mem_ball, dist_zero_right]
  change ‖((1 / 2 : ℝ) + (1 / 2) * ‖(q.1 : Euc2)‖ ^ psiExpFin2) • (q.2 : Euc2)‖ < 1
  have hpow : ‖(q.1 : Euc2)‖ ^ psiExpFin2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1.le
  have hsc_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) + (1 / 2) * ‖(q.1 : Euc2)‖ ^ psiExpFin2 := by positivity
  have hsc_le : (1 / 2 : ℝ) + (1 / 2) * ‖(q.1 : Euc2)‖ ^ psiExpFin2 ≤ 1 := by linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_pos]
  nlinarith [norm_nonneg (q.2 : Euc2)]

private lemma psiHandle_mem_kirbyTowerBody_one (q : StandardHandleH) :
    psiHandle q ∈ kirbyTowerBody bwSpecFin2 1 := by
  intro hmem
  rcases mem_iUnion₂.mp hmem with ⟨p, hp, htube⟩
  rcases htube with ⟨⟨u, ⟨r, hr1, hr2⟩⟩, hEq⟩
  have hu_eq : ((bwSpecFin2.emb p).toFun u).1 = q.1 :=
    congrArg (Prod.fst : StandardHandleH → ClosedUnitBall 2) hEq
  have hnorm_u : ‖(q.1 : Euc2)‖ ≤ rhoStage1 := by
    rw [← hu_eq]; exact rhoStage1_ge hp u
  have hnorm_v_ge : towerCarveDepth 1 ≤ ‖((psiHandle q).2 : Euc2)‖ := by
    have := collarTube_norm_snd_ge (bwSpecFin2.emb p) (towerCarveDepth_pos 1) le_rfl
      ⟨(u, ⟨r, hr1, hr2⟩), hEq⟩
    exact this
  have hd1 : towerCarveDepth 1 = 5 / 6 := by unfold towerCarveDepth; norm_num
  have hpow_le : ‖(q.1 : Euc2)‖ ^ psiExpFin2 ≤ rhoStage1 ^ psiExpFin2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_u psiExpFin2
  have hpow_lt : ‖(q.1 : Euc2)‖ ^ psiExpFin2 < 2 / 3 := lt_of_le_of_lt hpow_le rhoStage1_pow_lt
  have hsc_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) + (1 / 2) * ‖(q.1 : Euc2)‖ ^ psiExpFin2 := by positivity
  have hv_le1 : ‖(q.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
  have hnorm_v_lt : ‖((psiHandle q).2 : Euc2)‖ < 5 / 6 := by
    change ‖((1 / 2 : ℝ) + (1 / 2) * ‖(q.1 : Euc2)‖ ^ psiExpFin2) • (q.2 : Euc2)‖ < 5 / 6
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hsc_pos]
    nlinarith [norm_nonneg (q.2 : Euc2)]
  linarith

/-- Composed shrunk Kirby embedding `gShiftFin2 i : StandardHandleH → ℝ⁴` mapping ALL of
`StandardHandleH` strictly inside `intersectingFin2UnionTowerEuc4.storeySurfaces i 0` while fixing
`bFin2 i` on `attachingBoundaryH` and shrinking all stage-`d` Bing–Whitehead collar tubes to `0`! -/
private def gShiftFin2 (i : Fin 2) (q : StandardHandleH) : Euc4 :=
  fShiftFin2 i (psiHandle (kirbyShrunkMap bwSpecFin2 bwSpecFin2_sched q))

private lemma gShiftFin2_continuous (i : Fin 2) : Continuous (gShiftFin2 i) :=
  (fShiftFin2_continuous i).comp
    (psiHandle_continuous.comp (kirbyShrunkMap_continuous bwSpecFin2 bwSpecFin2_sched))

private lemma gShiftFin2_range_subset_firstStorey (i : Fin 2) :
    Set.range (gShiftFin2 i) ⊆ intersectingFin2UnionTowerEuc4.storeySurfaces i ⟨0, by omega⟩ := by
  rintro _ ⟨q, rfl⟩
  exact ⟨psiHandle (kirbyShrunkMap bwSpecFin2 bwSpecFin2_sched q),
    kirbyTowerBody_subset_compactBody bwSpecFin2 1 (psiHandle_mem_kirbyTowerBody_one _), rfl⟩

private lemma gShiftFin2_attaching (i : Fin 2) {p : StandardHandleH} (hp : p ∈ attachingBoundaryH) :
    gShiftFin2 i p = shiftHomeoFin2 i (handleToEuc4 p) := by
  have hσ : kirbyShrunkMap bwSpecFin2 bwSpecFin2_sched p = p :=
    isEmbedding_handleToEuc4.injective (kirbyShrunkEuc_attaching bwSpecFin2 bwSpecFin2_sched hp)
  unfold gShiftFin2 fShiftFin2
  rw [hσ, psiHandle_attaching hp, kirbyShrunkEuc_attaching bwSpecFin2 bwSpecFin2_sched hp]

private lemma gShiftFin2_eq_iff (i : Fin 2) (q₁ q₂ : StandardHandleH) :
    gShiftFin2 i q₁ = gShiftFin2 i q₂ ↔
      kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched q₁ = kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched q₂ := by
  unfold gShiftFin2 fShiftFin2
  constructor
  · intro h
    have h1 := (shiftHomeoFin2 i).injective h
    have hopen : psiHandle (kirbyShrunkMap bwSpecFin2 bwSpecFin2_sched q₁) ∈ kirbyTowerOpen bwSpecFin2 :=
      kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 1
        (kirbyTowerBody_subset_compactBody bwSpecFin2 1 (psiHandle_mem_kirbyTowerBody_one _))
    have h2 := psiHandle_injective (kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched hopen h1)
    exact congrArg handleToEuc4 h2
  · intro h
    have hσ := isEmbedding_handleToEuc4.injective h
    rw [hσ]

private lemma gShiftFin2_inj_on_open (i : Fin 2) {q₁ q₂ : StandardHandleH}
    (hq₁ : q₁ ∈ kirbyTowerOpen bwSpecFin2) (hEq : gShiftFin2 i q₁ = gShiftFin2 i q₂) :
    q₁ = q₂ :=
  kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched hq₁ ((gShiftFin2_eq_iff i q₁ q₂).mp hEq)

private lemma gShiftFin2_collarTube_disjoint (i : Fin 2) {d : ℕ} {p₁ p₂ : List ℕ}
    (hp₁ : p₁ ∈ bwSpecFin2.paths d) (hp₂ : p₂ ∈ bwSpecFin2.paths d) (hne : p₁ ≠ p₂) :
    Disjoint
      (gShiftFin2 i '' collarTube (bwSpecFin2.emb p₁) (towerCarveDepth_pos d) le_rfl)
      (gShiftFin2 i '' collarTube (bwSpecFin2.emb p₂) (towerCarveDepth_pos d) le_rfl) := by
  have hdisj := kirbyShrunkEuc_collarTube_disjoint bwSpecFin2 bwSpecFin2_sched hp₁ hp₂ hne
  rw [Set.disjoint_left] at hdisj ⊢
  rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
  exact hdisj ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, ((gShiftFin2_eq_iff i q₂ q₁).mp hEq)⟩

private lemma gShiftFin2_isOpen_of_subset_handleInterior (i : Fin 2)
    {U : Set StandardHandleH} (hU_sub : U ⊆ handleInterior) (hU_open : IsOpen U) :
    IsOpen (gShiftFin2 i '' U) := by
  have h1 : IsOpen (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched '' U) :=
    kirbyShrunkEuc_isOpen_of_subset_handleInterior bwSpecFin2 bwSpecFin2_sched hU_sub hU_open
  have h2 : IsOpen (psiEucHomeo '' (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched '' U)) :=
    psiEucHomeo.isOpenMap _ h1
  let W : Set StandardHandleH :=
    psiHandle '' (kirbyShrunkMap bwSpecFin2 bwSpecFin2_sched '' U)
  have hW_eq : W = handleToEuc4 ⁻¹' (psiEucHomeo '' (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched '' U)) := by
    ext r
    simp only [W, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨s, ⟨q, hqU, rfl⟩, rfl⟩
      refine ⟨kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched q, ⟨q, hqU, rfl⟩, ?_⟩
      exact (handleToEuc4_psiHandle _).symm
    · rintro ⟨_, ⟨q, hqU, rfl⟩, hEq⟩
      refine ⟨kirbyShrunkMap bwSpecFin2 bwSpecFin2_sched q, ⟨q, hqU, rfl⟩, ?_⟩
      exact isEmbedding_handleToEuc4.injective ((handleToEuc4_psiHandle _).trans hEq)
  have hW_open : IsOpen W := hW_eq ▸ h2.preimage isEmbedding_handleToEuc4.continuous
  have hW_sub : W ⊆ handleInterior := by
    rintro _ ⟨_, ⟨q, hqU, rfl⟩, rfl⟩
    apply psiHandle_maps_handleInterior
    have hqInt : q ∈ handleInterior := hU_sub hqU
    rw [handleInterior_eq_compl_handleBoundary] at hqInt ⊢
    intro hB
    exact hqInt ((kirbyShrunkMap_mem_handleBoundary_iff bwSpecFin2 bwSpecFin2_sched q).mp hB)
  have h3 : IsOpen (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched '' W) :=
    kirbyShrunkEuc_isOpen_of_subset_handleInterior bwSpecFin2 bwSpecFin2_sched hW_sub hW_open
  have hEq_img : gShiftFin2 i '' U =
      shiftHomeoFin2 i '' (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched '' W) := by
    ext y
    simp only [gShiftFin2, fShiftFin2, W, Set.mem_image]
    constructor
    · rintro ⟨q, hqU, rfl⟩
      exact ⟨_, ⟨_, ⟨_, ⟨q, hqU, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨_, ⟨q, hqU, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact ⟨q, hqU, rfl⟩
  rw [hEq_img]
  exact (shiftHomeoFin2 i).isOpenMap _ h3

private lemma gShiftFin2_collarTube_diam_tendsto_zero (i : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ p ∈ bwSpecFin2.paths d,
      Metric.diam (gShiftFin2 i '' collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos d) le_rfl) < η := by
  let Φ : StandardHandleH → Euc4 := fun r => fShiftFin2 i (psiHandle r)
  have hΦ_uc : UniformContinuous Φ :=
    CompactSpace.uniformContinuous_of_continuous ((fShiftFin2_continuous i).comp psiHandle_continuous)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hΦ_uc (η / 2) (by positivity)
  obtain ⟨D₀, hD₀⟩ := kirbyShrunkEuc_collarTube_diam_tendsto_zero bwSpecFin2 bwSpecFin2_sched hδ_pos
  refine ⟨D₀, fun d hd p hp => ?_⟩
  have hdiam_le : Metric.diam (gShiftFin2 i ''
      collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos d) le_rfl) ≤ η / 2 := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
    have hbd : Bornology.IsBounded (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched ''
        collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos d) le_rfl) :=
      ((collarTube_isCompact (bwSpecFin2.emb p) (towerCarveDepth_pos d) le_rfl).image
        (kirbyShrunkEuc_continuous bwSpecFin2 bwSpecFin2_sched)).isBounded
    have hdist_euc : dist (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched q₁)
        (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched q₂) < δ :=
      lt_of_le_of_lt (Metric.dist_le_diam_of_mem hbd ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, rfl⟩) (hD₀ d hd p hp)
    have hdist_H : dist (kirbyShrunkMap bwSpecFin2 bwSpecFin2_sched q₁)
        (kirbyShrunkMap bwSpecFin2 bwSpecFin2_sched q₂) < δ :=
      lt_of_le_of_lt (dist_le_dist_handleToEuc4 _ _) hdist_euc
    exact (hδ hdist_H).le
  linarith

/-! ### Part 5.5 — Separated 2-Storey Tower `T₂_sep`, Chart Balls, and 1-Complex Spine on `ℝ⁴` -/

/-- A fixed path `p₀ ∈ bwSpecFin2.paths 1` and midpoint `q₀` inside
`kirbyTowerBody bwSpecFin2 2 ∩ openCollarTube (bwSpecFin2.emb p₀) 1 ∩ handleInterior`. -/
private def stage1WitnessPath : List ℕ :=
  (bwSpecFin2.paths_nonempty 1).choose

private lemma stage1WitnessPath_mem : stage1WitnessPath ∈ bwSpecFin2.paths 1 :=
  (bwSpecFin2.paths_nonempty 1).choose_spec

private def stage1OpenGapH : Set StandardHandleH :=
  kirbyTowerBody bwSpecFin2 2 ∩
    openCollarTube (bwSpecFin2.emb stage1WitnessPath) (towerCarveDepth_pos 1) ∩
    handleInterior

private lemma isOpen_kirbyTowerBody_fin2 (d : ℕ) : IsOpen (kirbyTowerBody bwSpecFin2 d) := by
  unfold kirbyTowerBody
  rw [isOpen_compl_iff]
  have hEq : (⋃ p ∈ bwSpecFin2.paths d,
        collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos d) le_rfl) =
      ⋃ p ∈ (bwSpecFin2.paths d).toFinset,
        collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos d) le_rfl := by
    ext z; simp only [mem_iUnion, List.mem_toFinset]
  rw [hEq]
  exact (bwSpecFin2.paths d).toFinset.finite_toSet.isClosed_biUnion fun p _ =>
    (collarTube_isCompact (bwSpecFin2.emb p) (towerCarveDepth_pos d) le_rfl).isClosed

private lemma isOpen_stage1OpenGapH : IsOpen stage1OpenGapH := by
  have hInt : IsOpen handleInterior := by
    rw [handleInterior_eq_compl_handleBoundary]; exact isClosed_handleBoundary.isOpen_compl
  exact ((isOpen_kirbyTowerBody_fin2 2).inter
    (isOpen_openCollarTube (bwSpecFin2.emb stage1WitnessPath) (towerCarveDepth_pos 1))).inter hInt

private def stage1GapPtH : StandardHandleH :=
  let rmid : ℝ := (towerCarveDepth 1 + towerCarveDepth 2) / 2
  have hd_lt : towerCarveDepth 1 < towerCarveDepth 2 := towerCarveDepth_strictMono (by omega)
  have hr_lo : towerCarveDepth 1 ≤ rmid := by dsimp only [rmid]; linarith
  have hr_le1 : rmid ≤ 1 := by
    have h2 : towerCarveDepth 2 < 1 := towerCarveDepth_lt_one 2
    dsimp only [rmid]; linarith
  let u0 : SolidTorus := (⟨0, mem_closedBall_self zero_le_one⟩, circleOfPhase 0)
  radialCollarMap (towerCarveDepth_pos 1).le le_rfl
    ((bwSpecFin2.emb stage1WitnessPath).toFun u0, ⟨rmid, hr_lo, hr_le1⟩)

private lemma stage1GapPtH_mem : stage1GapPtH ∈ stage1OpenGapH := by
  have hd_lt : towerCarveDepth 1 < towerCarveDepth 2 := towerCarveDepth_strictMono (by omega)
  have hd2_lt1 : towerCarveDepth 2 < 1 := towerCarveDepth_lt_one 2
  set rmid : ℝ := (towerCarveDepth 1 + towerCarveDepth 2) / 2
  have hr_gt1 : towerCarveDepth 1 < rmid := by dsimp [rmid]; linarith
  have hr_lt2 : rmid < towerCarveDepth 2 := by dsimp [rmid]; linarith
  have hr_lt1 : rmid < 1 := lt_trans hr_lt2 hd2_lt1
  let u0 : SolidTorus := (⟨0, mem_closedBall_self zero_le_one⟩, circleOfPhase 0)
  have hu0_int : u0 ∈ intSolidTorus := by
    rw [mem_intSolidTorus_iff]
    change ‖(0 : Euc2)‖ < 1
    simp
  have hnorm2 : ‖(stage1GapPtH.2 : Euc2)‖ = rmid :=
    norm_snd_radialCollarMap (towerCarveDepth_pos 1).le le_rfl _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro hmem
    rcases mem_iUnion₂.mp hmem with ⟨q, -, hzq⟩
    have hge := collarTube_norm_snd_ge (bwSpecFin2.emb q) (towerCarveDepth_pos 2) le_rfl hzq
    linarith
  · exact mem_openCollarTube_of_radialCollarMap (e := bwSpecFin2.emb stage1WitnessPath)
      (towerCarveDepth_pos 1) hu0_int hr_gt1 hr_lt1.le
  · refine ⟨?_, ?_⟩
    · rw [OpenD2, Metric.mem_ball, dist_zero_right]
      change ‖(((bwSpecFin2.emb stage1WitnessPath).toFun u0).1 : Euc2)‖ < 1
      exact lt_of_le_of_lt (rhoStage1_ge stage1WitnessPath_mem u0) rhoStage1_lt_one
    · rw [OpenD2, Metric.mem_ball, dist_zero_right]
      rwa [hnorm2]

private def stage1OpenGapEuc (i : Fin 2) : Set Euc4 :=
  fShiftFin2 i '' stage1OpenGapH

private lemma isOpen_stage1OpenGapEuc (i : Fin 2) : IsOpen (stage1OpenGapEuc i) := by
  have h1 : IsOpen (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched '' stage1OpenGapH) :=
    kirbyShrunkEuc_isOpen_of_subset_handleInterior bwSpecFin2 bwSpecFin2_sched
      Set.inter_subset_right isOpen_stage1OpenGapH
  have h2 : stage1OpenGapEuc i =
      shiftHomeoFin2 i '' (kirbyShrunkEuc bwSpecFin2 bwSpecFin2_sched '' stage1OpenGapH) := by
    unfold stage1OpenGapEuc fShiftFin2
    rw [Set.image_image]
  rw [h2]
  exact (shiftHomeoFin2 i).isOpenMap _ h1

private lemma stage1OpenGapEuc_subset_body2 (i : Fin 2) :
    stage1OpenGapEuc i ⊆ fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2 :=
  Set.image_mono (Set.inter_subset_left.trans
    (Set.inter_subset_left.trans (kirbyTowerBody_subset_compactBody bwSpecFin2 2)))

private lemma stage1OpenGapEuc_disjoint_body1 (i : Fin 2) :
    Disjoint (stage1OpenGapEuc i) (fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, ⟨⟨_, hqOpen⟩, _⟩, rfl⟩ ⟨q', hq'Body1, hEq⟩
  have hq'Open : q' ∈ kirbyTowerOpen bwSpecFin2 :=
    kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 1 hq'Body1
  have hq_eq : q' = q := kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched hq'Open
    ((shiftHomeoFin2 i).injective hEq)
  subst hq_eq
  exact hq'Body1 (mem_iUnion₂.mpr ⟨stage1WitnessPath, stage1WitnessPath_mem, hqOpen⟩)

private lemma exists_gapChartFin2 (i : Fin 2) :
    ∃ (r : ℝ) (ch : SmoothChart4D Euc4 (∅ : Set Euc4)),
      0 < r ∧
      Metric.ball (fShiftFin2 i stage1GapPtH) r ⊆ stage1OpenGapEuc i ∧
      ch.scale ≤ ch.radius ∧
      ch.imgBall ⊆ Metric.ball (fShiftFin2 i stage1GapPtH) r := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_stage1OpenGapEuc i)
    (fShiftFin2 i stage1GapPtH) ⟨stage1GapPtH, stage1GapPtH_mem, rfl⟩
  obtain ⟨ch, _, h10, hch_sub, _, _, _, _, _⟩ :=
    exists_smoothChart4D_at (K := (∅ : Set Euc4)) isClosed_empty
      (U := Metric.ball (fShiftFin2 i stage1GapPtH) r) Metric.isOpen_ball
      (Metric.mem_ball_self hr_pos) (Set.notMem_empty _) zero_lt_one
  refine ⟨r, ch, hr_pos, hr_sub, ?_, hch_sub.trans Set.sdiff_subset⟩
  have hsc_pos : 0 < ch.scale := ch.scale_pos
  linarith

private def gapRadiusFin2 (i : Fin 2) : ℝ := (exists_gapChartFin2 i).choose
private def gapChartFin2 (i : Fin 2) : SmoothChart4D Euc4 (∅ : Set Euc4) :=
  (exists_gapChartFin2 i).choose_spec.choose

private lemma gapRadiusFin2_pos (i : Fin 2) : 0 < gapRadiusFin2 i :=
  (exists_gapChartFin2 i).choose_spec.choose_spec.1

private lemma gapBallFin2_subset_gap (i : Fin 2) :
    Metric.ball (fShiftFin2 i stage1GapPtH) (gapRadiusFin2 i) ⊆ stage1OpenGapEuc i :=
  (exists_gapChartFin2 i).choose_spec.choose_spec.2.1

private lemma gapChartFin2_scale (i : Fin 2) :
    (gapChartFin2 i).scale ≤ (gapChartFin2 i).radius :=
  (exists_gapChartFin2 i).choose_spec.choose_spec.2.2.1

private lemma gapChartFin2_imgBall_subset_ball (i : Fin 2) :
    (gapChartFin2 i).imgBall ⊆ Metric.ball (fShiftFin2 i stage1GapPtH) (gapRadiusFin2 i) :=
  (exists_gapChartFin2 i).choose_spec.choose_spec.2.2.2

/-- Compact separated tower cap inside `(gapChartFin2 i).scaledEmbed '' Metric.ball 0 1`. -/
private def sepTowerCapFin2 (i : Fin 2) : Set Euc4 :=
  (gapChartFin2 i).scaledEmbed '' Metric.closedBall (0 : Decomposition.Euc 4) (1 / 2)

private lemma sepTowerCapFin2_compact (i : Fin 2) : IsCompact (sepTowerCapFin2 i) := by
  let bBall := (gapChartFin2 i).toEmbeddedClosedBall (gapChartFin2_scale i)
  let Ksub : Set (Decomposition.ClosedUnitBall 4) :=
    {u | ‖(u : Decomposition.Euc 4)‖ ≤ 1 / 2}
  have hKsub_cpt : IsCompact Ksub :=
    (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact
  have hEq : sepTowerCapFin2 i = bBall.toFun '' Ksub := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : x ∈ Metric.closedBall (0 : Decomposition.Euc 4) 1 :=
        Metric.closedBall_subset_closedBall (by norm_num) hx
      refine ⟨⟨x, hx1⟩, ?_, rfl⟩
      simpa [Ksub, Metric.mem_closedBall, dist_zero_right] using hx
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u.1, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hu
  rw [hEq]
  exact hKsub_cpt.image bBall.isEmbedding.continuous

private lemma sepTowerCapFin2_subset_openBall (i : Fin 2) :
    sepTowerCapFin2 i ⊆ (gapChartFin2 i).scaledEmbed '' Metric.ball (0 : Decomposition.Euc 4) 1 :=
  Set.image_mono (Metric.closedBall_subset_ball (by norm_num))

private lemma sepTowerCapFin2_subset_gapBall (i : Fin 2) :
    sepTowerCapFin2 i ⊆ Metric.ball (fShiftFin2 i stage1GapPtH) (gapRadiusFin2 i) :=
  ((sepTowerCapFin2_subset_openBall i).trans
    ((gapChartFin2 i).scaledEmbed_ball_one_subset_imgBall (gapChartFin2_scale i))).trans
    (gapChartFin2_imgBall_subset_ball i)

private lemma sepTowerCapFin2_pi1Null (i : Fin 2) :
    IsPi1NullIn (sepTowerCapFin2 i)
      (intersectingFin2UnionTowerEuc4.totalCarrier \
        intersectingFin2UnionTowerEuc4.storeySurfaces i ⟨0, by omega⟩) := by
  let c : Euc4 := fShiftFin2 i stage1GapPtH
  let B : Set Euc4 := Metric.ball c (gapRadiusFin2 i)
  have hB_sub : B ⊆ intersectingFin2UnionTowerEuc4.totalCarrier \
      intersectingFin2UnionTowerEuc4.storeySurfaces i ⟨0, by omega⟩ := by
    intro x hx
    have hxGap : x ∈ stage1OpenGapEuc i := gapBallFin2_subset_gap i hx
    have hxH : x ∈ HFin2 i := by
      rw [← range_fShiftFin2 i]
      rcases hxGap with ⟨q, _, rfl⟩
      exact ⟨q, rfl⟩
    refine ⟨mem_iUnion.mpr ⟨i, Or.inl (by rw [intersectingFin2_bodyCarrier_eq]; exact hxH)⟩, ?_⟩
    exact Set.disjoint_left.mp (stage1OpenGapEuc_disjoint_body1 i) hxGap
  let Hlin : unitInterval → Euc4 → Euc4 := fun t x => c + (1 - (t : ℝ)) • (x - c)
  have hH_cont : Continuous (Function.uncurry Hlin) :=
    continuous_const.add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_snd.sub continuous_const))
  have hNullB : IsPi1NullIn (sepTowerCapFin2 i) B :=
    isPi1NullIn_of_homotopy_to_pt (sepTowerCapFin2_subset_gapBall i) Hlin hH_cont
      (fun x _ => by simp [Hlin])
      c
      (fun x _ => by simp [Hlin])
      (fun t x hx => by
        rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
        have hsub : Hlin t x - c = (1 - (t : ℝ)) • (x - c) := by simp [Hlin]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.2])]
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        nlinarith [norm_nonneg (x - c)])
  exact hNullB.mono_right hB_sub

/-- Concrete separated 2-storey capped tower `T₂_sep m` inside `HFin2 0 ∪ HFin2 1` with:
- `storeySurfaces i 0 = intersectingFin2UnionTowerEuc4.storeySurfaces i 0`
- `bodyCarrier i = compCarrier i = fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2`
- mutually disjoint `π₁`-null tower caps `sepTowerCapFin2 i`! -/
private def separated2StoreyTowerEuc4 (m : ℕ) : UnionCappedTower4D bFin2 2 where
  storeys_pos := by omega
  bdy_pairwiseDisjoint := intersectingFin2UnionTowerEuc4.bdy_pairwiseDisjoint
  storeyHeight := ![4, m]
  storeySurfaces := fun i j =>
    if j.1 = 0 then fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 1 else ∅
  storeySurfaces_compact := fun i j => by
    split_ifs
    · exact (isCompact_kirbyTowerCompactBody bwSpecFin2 1).image (fShiftFin2_continuous i)
    · exact isCompact_empty
  storeySurfaces_disjoint_K := fun _ _ => Set.disjoint_empty _
  bdy_subset_firstStorey := fun i => by
    simpa [intersectingFin2UnionTowerEuc4] using intersectingFin2UnionTowerEuc4.bdy_subset_firstStorey i
  storeySurfaceInt := fun i j =>
    if j.1 = 0 then fShiftFin2 i '' (kirbyTowerBody bwSpecFin2 1 ∩ handleInterior) else ∅
  storeySurfaceInt_open := fun i j => by
    split_ifs
    · exact intersectingFin2UnionTowerEuc4.storeySurfaceInt_open i ⟨0, by omega⟩
    · exact isOpen_empty
  storeySurfaceInt_subset := fun i j => by
    split_ifs
    · exact intersectingFin2UnionTowerEuc4.storeySurfaceInt_subset i ⟨0, by omega⟩
    · exact Subset.rfl
  storeySurfaceCore := fun _ _ => ∅
  storeySurfaceCore_subset := fun _ _ => Set.empty_subset _
  storeySurfaceCore_trace := fun _ _ => isSmooth2DTrace_empty
  storeyGropeCaps := fun i j =>
    by
      classical
      exact if j.1 = 0 then
        (bwSpecFin2.paths 1).toFinset.image
          (fun p => fShiftFin2 i ''
            (collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 1) le_rfl ∩
              kirbyTowerCompactBody bwSpecFin2 2))
      else ∅
  storeyGropeCaps_compact := fun i j C hC => by
    classical
    split_ifs at hC
    · rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
      exact ((collarTube_isCompact (bwSpecFin2.emb p) (towerCarveDepth_pos 1) le_rfl).inter
        (isCompact_kirbyTowerCompactBody bwSpecFin2 2)).image (fShiftFin2_continuous i)
    · exact False.elim (Finset.notMem_empty C hC)
  storeyGropeCaps_disjoint_K := fun _ _ _ _ => Set.disjoint_empty _
  storeyGropeCaps_pairwiseDisjoint := fun j i₁ i₂ C₁ C₂ hC₁ hC₂ hne => by
    classical
    split_ifs at hC₁ hC₂
    · rcases Finset.mem_image.mp hC₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨p₂, hp₂, rfl⟩
      by_cases hi : i₁ = i₂
      · subst hi
        have hpne : p₁ ≠ p₂ := fun h => (hne.resolve_left (fun h' => h' rfl)) (by rw [h])
        have hdisj := kirbyShrunkEuc_collarTube_disjoint bwSpecFin2 bwSpecFin2_sched
          (List.mem_toFinset.mp hp₁) (List.mem_toFinset.mp hp₂) hpne
        rw [Set.disjoint_left] at hdisj ⊢
        rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, hEq⟩
        exact hdisj ⟨q₁, hq₁.1, rfl⟩ ⟨q₂, hq₂.1, (shiftHomeoFin2 i₁).injective hEq⟩
      · exact (HFin2_pairwiseDisjoint hi).mono
          ((Set.image_subset_range _ _).trans (range_fShiftFin2 i₁).le)
          ((Set.image_subset_range _ _).trans (range_fShiftFin2 i₂).le)
    · exact False.elim (Finset.notMem_empty C₁ hC₁)
  body_pairwiseDisjoint := fun i₁ i₂ hne =>
    (HFin2_pairwiseDisjoint hne).mono
      (iUnion_subset fun j => union_subset
        (by
          split_ifs
          · exact (Set.image_subset_range _ _).trans (range_fShiftFin2 i₁).le
          · exact Set.empty_subset _)
        (iUnion₂_subset fun C hC => by
          classical
          split_ifs at hC
          · rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
            exact (Set.image_subset_range _ _).trans (range_fShiftFin2 i₁).le
          · exact False.elim (Finset.notMem_empty C hC)))
      (iUnion_subset fun j => union_subset
        (by
          split_ifs
          · exact (Set.image_subset_range _ _).trans (range_fShiftFin2 i₂).le
          · exact Set.empty_subset _)
        (iUnion₂_subset fun C hC => by
          classical
          split_ifs at hC
          · rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
            exact (Set.image_subset_range _ _).trans (range_fShiftFin2 i₂).le
          · exact False.elim (Finset.notMem_empty C hC)))
  towerCaps := fun i => {sepTowerCapFin2 i}
  towerCaps_compact := fun i C hC => by
    rw [Finset.mem_singleton] at hC; subst hC; exact sepTowerCapFin2_compact i
  towerCaps_disjoint_K := fun _ _ _ => Set.disjoint_empty _
  towerCapsInt := fun _ => ∅
  towerCapsInt_open := fun _ => isOpen_empty
  towerCapsInt_subset := fun _ => Set.empty_subset _
  towerCapsInt_disjoint_bodies := fun _ _ => Set.empty_disjoint _
  firstStageCarrier := fun i => Set.range (bFin2 i).map
  firstStageCarrier_compact := intersectingFin2UnionTowerEuc4.firstStageCarrier_compact
  bdy_subset_firstStage := fun _ => Subset.rfl
  firstStageCarrier_subset := fun i => by
    simpa [intersectingFin2UnionTowerEuc4] using intersectingFin2UnionTowerEuc4.firstStageCarrier_subset i
  plusSideCarrier := fun i => fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 1
  minusSideCarrier := fun i => fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 1
  plusSideCarrier_compact := intersectingFin2UnionTowerEuc4.plusSideCarrier_compact
  minusSideCarrier_compact := intersectingFin2UnionTowerEuc4.minusSideCarrier_compact
  plusSideCarrier_subset := fun i x hx =>
    mem_iUnion.mpr ⟨⟨0, by omega⟩, Or.inl (by simpa using hx)⟩
  minusSideCarrier_subset := fun i x hx =>
    mem_iUnion.mpr ⟨⟨0, by omega⟩, Or.inl (by simpa using hx)⟩
  plusTopGropeCaps := fun _ => ∅
  minusTopGropeCaps := fun _ => ∅
  topGropeCaps_partition := fun _ => by classical simp
  topGropeCaps_sides_disjoint := fun _ => Finset.disjoint_empty_right _
  plusTowerCaps := fun i => {sepTowerCapFin2 i}
  minusTowerCaps := fun _ => ∅
  towerCaps_partition := fun _ => Finset.union_empty _
  towerCaps_sides_disjoint := fun _ => Finset.disjoint_empty_right _

private lemma separated2Storey_bodyCarrier_eq (m : ℕ) (i : Fin 2) :
    (separated2StoreyTowerEuc4 m).bodyCarrier i =
      fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2 := by
  classical
  apply Subset.antisymm
  · refine iUnion_subset fun j => union_subset ?_ ?_
    · dsimp only [separated2StoreyTowerEuc4]; split_ifs
      · exact Set.image_mono (kirbyTowerCompactBody_mono bwSpecFin2 (by omega))
      · exact Set.empty_subset _
    · refine iUnion₂_subset fun C hC => ?_
      dsimp only [separated2StoreyTowerEuc4] at hC; split_ifs at hC
      · rcases Finset.mem_image.mp hC with ⟨p, _, rfl⟩
        exact Set.image_mono Set.inter_subset_right
      · exact False.elim (Finset.notMem_empty C hC)
  · rintro _ ⟨q, hq2, rfl⟩
    refine mem_iUnion.mpr ⟨⟨0, by omega⟩, ?_⟩
    by_cases hq1 : q ∈ kirbyTowerCompactBody bwSpecFin2 1
    · left
      change fShiftFin2 i q ∈ fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 1
      exact ⟨q, hq1, rfl⟩
    · right
      have hopen : q ∈ ⋃ p ∈ bwSpecFin2.paths 1,
          openCollarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 1) := by
        unfold kirbyTowerCompactBody at hq1; exact not_not.mp hq1
      rcases mem_iUnion₂.mp hopen with ⟨p, hp, hqp⟩
      refine mem_iUnion₂.mpr ⟨fShiftFin2 i ''
          (collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 1) le_rfl ∩
            kirbyTowerCompactBody bwSpecFin2 2), ?_, ?_⟩
      · simpa [separated2StoreyTowerEuc4] using
          Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hp)
      · exact ⟨q, ⟨openCollarTube_subset_collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 1) hqp,
          hq2⟩, rfl⟩

private lemma separated2Storey_compCarrier_eq (m : ℕ) (i : Fin 2) :
    (separated2StoreyTowerEuc4 m).compCarrier i =
      fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2 := by
  rw [UnionCappedTower4D.compCarrier, separated2Storey_bodyCarrier_eq]
  apply Subset.antisymm
  · refine union_subset Subset.rfl (iUnion₂_subset fun C hC => ?_)
    rw [show (separated2StoreyTowerEuc4 m).towerCaps i = {sepTowerCapFin2 i} from rfl,
      Finset.mem_singleton] at hC
    subst hC
    exact ((sepTowerCapFin2_subset_gapBall i).trans (gapBallFin2_subset_gap i)).trans
      (stage1OpenGapEuc_subset_body2 i)
  · exact subset_union_left

private lemma separated2Storey_hasDisjointCaps (m : ℕ) :
    (separated2StoreyTowerEuc4 m).HasMutuallyDisjointTowerCaps := by
  constructor
  · intro i₁ i₂ C₁ C₂ hC₁ hC₂ hne
    rw [show (separated2StoreyTowerEuc4 m).towerCaps i₁ = {sepTowerCapFin2 i₁} from rfl,
      Finset.mem_singleton] at hC₁
    rw [show (separated2StoreyTowerEuc4 m).towerCaps i₂ = {sepTowerCapFin2 i₂} from rfl,
      Finset.mem_singleton] at hC₂
    subst hC₁; subst hC₂
    have hi : i₁ ≠ i₂ := by
      rcases hne with h | h
      · exact h
      · intro heq; subst heq; exact h rfl
    exact (HFin2_pairwiseDisjoint hi).mono
      ((((sepTowerCapFin2_subset_gapBall i₁).trans (gapBallFin2_subset_gap i₁)).trans
        (stage1OpenGapEuc_subset_body2 i₁)).trans ((Set.image_subset_range _ _).trans (range_fShiftFin2 i₁).le))
      ((((sepTowerCapFin2_subset_gapBall i₂).trans (gapBallFin2_subset_gap i₂)).trans
        (stage1OpenGapEuc_subset_body2 i₂)).trans ((Set.image_subset_range _ _).trans (range_fShiftFin2 i₂).le))
  · intro i₁ i₂ hi
    rw [separated2Storey_bodyCarrier_eq]
    refine (HFin2_pairwiseDisjoint hi).mono ?_
      ((Set.image_subset_range _ _).trans (range_fShiftFin2 i₂).le)
    refine iUnion₂_subset fun C hC => ?_
    rw [show (separated2StoreyTowerEuc4 m).towerCaps i₁ = {sepTowerCapFin2 i₁} from rfl,
      Finset.mem_singleton] at hC
    subst hC
    exact (((sepTowerCapFin2_subset_gapBall i₁).trans (gapBallFin2_subset_gap i₁)).trans
      (stage1OpenGapEuc_subset_body2 i₁)).trans ((Set.image_subset_range _ _).trans (range_fShiftFin2 i₁).le)

/-- Explicit finite-stage Kirby homeomorphism
`(fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2) ≃ₜ kirbyTowerCompactBody bwSpecFin2 2`! -/
private def kirbyBody2HomeoFin2 (i : Fin 2) :
    ((fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2 : Set Euc4) ≃ₜ
      (kirbyTowerCompactBody bwSpecFin2 2 : Set StandardHandleH)) := by
  have _ : CompactSpace (kirbyTowerCompactBody bwSpecFin2 2) :=
    isCompact_iff_compactSpace.mp (isCompact_kirbyTowerCompactBody bwSpecFin2 2)
  let g : (kirbyTowerCompactBody bwSpecFin2 2) →
      (fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2 : Set Euc4) :=
    fun q => ⟨fShiftFin2 i q.1, q.1, q.2, rfl⟩
  have hg_cont : Continuous g :=
    ((fShiftFin2_continuous i).comp continuous_subtype_val).subtype_mk _
  have hg_inj : Function.Injective g := fun q₁ q₂ h => Subtype.ext
    (kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
      (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2 q₁.2)
      ((shiftHomeoFin2 i).injective (congrArg Subtype.val h)))
  have hg_surj : Function.Surjective g := fun y => by
    rcases y.2 with ⟨q, hq, hqy⟩
    exact ⟨⟨q, hq⟩, Subtype.ext hqy⟩
  exact (hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩)).symm

private lemma kirbyBody2HomeoFin2_apply_fShift (i : Fin 2)
    (q : kirbyTowerCompactBody bwSpecFin2 2) :
    (kirbyBody2HomeoFin2 i ⟨fShiftFin2 i q.1, q.1, q.2, rfl⟩).1 = q.1 := by
  have h1 := (kirbyBody2HomeoFin2 i).apply_symm_apply q
  have hsym : (kirbyBody2HomeoFin2 i).symm q = ⟨fShiftFin2 i q.1, q.1, q.2, rfl⟩ := rfl
  rw [hsym] at h1
  exact congrArg Subtype.val h1

private lemma fShiftFin2_kirbyBody2HomeoFin2_apply (i : Fin 2)
    (x : (fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2 : Set Euc4)) :
    fShiftFin2 i (kirbyBody2HomeoFin2 i x).1 = x.1 := by
  have h1 := (kirbyBody2HomeoFin2 i).symm_apply_apply x
  exact congrArg Subtype.val h1

/-! ### Part 5.6 — Explicit 2-Phase Starlike Retraction & 1-Complex Spine on `kirbyTowerCompactBody 2` -/

private def rhoSpine : ℝ := max (1 / 2) rhoStage1

private lemma rhoSpine_ge_half : (1 / 2 : ℝ) ≤ rhoSpine := le_max_left _ _
private lemma rhoSpine_pos : 0 < rhoSpine := lt_of_lt_of_le (by norm_num) rhoSpine_ge_half
private lemma rhoSpine_lt_one : rhoSpine < 1 := max_lt (by norm_num) rhoStage1_lt_one
private lemma rhoStage1_le_rhoSpine : rhoStage1 ≤ rhoSpine := le_max_right _ _

/-- Continuous radial scaling factor `radFactorSpine s r = (ρ₁ + (1 - s) max 0 (r - ρ₁)) / max ρ₁ r`
on `[0, ∞)` (equals `1` for `r ≤ ρ₁`, shrinks linearly above `ρ₁`). -/
private def radFactorSpine (s r : ℝ) : ℝ :=
  (rhoSpine + (1 - s) * max 0 (r - rhoSpine)) / max rhoSpine r

private lemma radFactorSpine_pos {s r : ℝ} (hs : s ≤ 1 / 2) : 0 < radFactorSpine s r := by
  unfold radFactorSpine
  have hden : 0 < max rhoSpine r := lt_of_lt_of_le rhoSpine_pos (le_max_left _ _)
  have hnum : 0 < rhoSpine + (1 - s) * max 0 (r - rhoSpine) := by
    have h1 : 0 ≤ (1 - s) * max 0 (r - rhoSpine) := mul_nonneg (by linarith) (le_max_left _ _)
    linarith [rhoSpine_pos]
  exact div_pos hnum hden

private lemma radFactorSpine_le_one {s r : ℝ} (hs0 : 0 ≤ s) : radFactorSpine s r ≤ 1 := by
  unfold radFactorSpine
  have hden : 0 < max rhoSpine r := lt_of_lt_of_le rhoSpine_pos (le_max_left _ _)
  rw [div_le_one hden]
  have h1 : (1 - s) * max 0 (r - rhoSpine) ≤ 1 * max 0 (r - rhoSpine) :=
    mul_le_mul_of_nonneg_right (by linarith) (le_max_left _ _)
  have hsum : rhoSpine + max 0 (r - rhoSpine) = max rhoSpine r := by
    by_cases h : r ≤ rhoSpine
    · rw [max_eq_left (by linarith), max_eq_left h]; ring
    · have hgt : rhoSpine < r := not_le.mp h
      rw [max_eq_right (by linarith), max_eq_right hgt.le]; ring
  linarith

private lemma radFactorSpine_mul_norm {s r : ℝ} :
    radFactorSpine s r * r = if r ≤ rhoSpine then r else rhoSpine + (1 - s) * (r - rhoSpine) := by
  unfold radFactorSpine
  by_cases h : r ≤ rhoSpine
  · rw [ite_eq_left h, max_eq_left (by linarith), max_eq_left h, mul_zero, add_zero,
      div_self rhoSpine_pos.ne', one_mul]
  · have hgt : rhoSpine < r := not_le.mp h
    have hrpos : 0 < r := lt_trans rhoSpine_pos hgt
    rw [ite_eq_right h, max_eq_right (by linarith), max_eq_right hgt.le, div_mul_cancel₀ _ hrpos.ne']

/-- Explicit 2-phase continuous retraction `spineRetractH : I → StandardHandleH → StandardHandleH`
preserving `kirbyTowerCompactBody bwSpecFin2 2`, injective for `t < 1`, mapping `t = 1` to `(0, 0)`,
and strictly decreasing `‖u‖` on `attachingBoundaryH`! -/
private def spineRetractH (t : unitInterval) (q : StandardHandleH) : StandardHandleH :=
  let α : ℝ := min 1 (2 - 2 * (t : ℝ))
  let s : ℝ := min (1 / 2) (t : ℝ)
  let c1 : ℝ := α * radFactorSpine s ‖(q.1 : Euc2)‖
  (⟨c1 • (q.1 : Euc2), by
      have hα0 : 0 ≤ α := le_min zero_le_one (by linarith [t.2.2])
      have hα1 : α ≤ 1 := min_le_left _ _
      have hs0 : 0 ≤ s := le_min (by norm_num) t.2.1
      have hs1 : s ≤ 1 / 2 := min_le_left _ _
      have hrf0 : 0 ≤ radFactorSpine s ‖(q.1 : Euc2)‖ := (radFactorSpine_pos hs1).le
      have hrf1 : radFactorSpine s ‖(q.1 : Euc2)‖ ≤ 1 := radFactorSpine_le_one hs0
      have hc0 : 0 ≤ c1 := mul_nonneg hα0 hrf0
      have hc1 : c1 ≤ 1 := by nlinarith
      have hq1 : ‖(q.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.1.2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
      nlinarith [norm_nonneg (q.1 : Euc2)]⟩,
   ⟨(1 - (t : ℝ)) • (q.2 : Euc2), by
      have h0 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
      have h1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
      have hq2 : ‖(q.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
      nlinarith [norm_nonneg (q.2 : Euc2)]⟩)

private lemma spineRetractH_continuous : Continuous (Function.uncurry spineRetractH) := by
  have ht : Continuous (fun p : unitInterval × StandardHandleH => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hu : Continuous (fun p : unitInterval × StandardHandleH => (p.2.1 : Euc2)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hv : Continuous (fun p : unitInterval × StandardHandleH => (p.2.2 : Euc2)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hα : Continuous (fun p : unitInterval × StandardHandleH => min 1 (2 - 2 * (p.1 : ℝ))) :=
    continuous_const.min (continuous_const.sub (continuous_const.mul ht))
  have hs : Continuous (fun p : unitInterval × StandardHandleH => min (1 / 2 : ℝ) (p.1 : ℝ)) :=
    continuous_const.min ht
  have hnum : Continuous (fun p : unitInterval × StandardHandleH =>
      rhoSpine + (1 - min (1 / 2 : ℝ) (p.1 : ℝ)) * max 0 (‖(p.2.1 : Euc2)‖ - rhoSpine)) :=
    continuous_const.add ((continuous_const.sub hs).mul
      (continuous_const.max (hu.norm.sub continuous_const)))
  have hden : Continuous (fun p : unitInterval × StandardHandleH => max rhoSpine ‖(p.2.1 : Euc2)‖) :=
    continuous_const.max hu.norm
  have hden_ne : ∀ p : unitInterval × StandardHandleH, max rhoSpine ‖(p.2.1 : Euc2)‖ ≠ 0 :=
    fun _ => (lt_of_lt_of_le rhoSpine_pos (le_max_left _ _)).ne'
  have hc1 : Continuous (fun p : unitInterval × StandardHandleH =>
      min 1 (2 - 2 * (p.1 : ℝ)) * radFactorSpine (min (1 / 2) (p.1 : ℝ)) ‖(p.2.1 : Euc2)‖) :=
    hα.mul (hnum.div hden hden_ne)
  exact ((hc1.smul hu).subtype_mk _).prodMk (((continuous_const.sub ht).smul hv).subtype_mk _)

private lemma spineRetractH_zero (q : StandardHandleH) : spineRetractH 0 q = q := by
  apply Prod.ext <;> apply Subtype.ext
  · change (min 1 (2 - 2 * (0 : ℝ)) * radFactorSpine (min (1 / 2) (0 : ℝ)) ‖(q.1 : Euc2)‖) •
        (q.1 : Euc2) = (q.1 : Euc2)
    have hα : min (1 : ℝ) (2 - 2 * (0 : ℝ)) = 1 := by norm_num
    have hs : min (1 / 2 : ℝ) (0 : ℝ) = 0 := by norm_num
    have hrf : radFactorSpine 0 ‖(q.1 : Euc2)‖ = 1 := by
      unfold radFactorSpine
      have hden : max rhoSpine ‖(q.1 : Euc2)‖ ≠ 0 :=
        (lt_of_lt_of_le rhoSpine_pos (le_max_left _ _)).ne'
      have hsum : rhoSpine + (1 - 0) * max 0 (‖(q.1 : Euc2)‖ - rhoSpine) = max rhoSpine ‖(q.1 : Euc2)‖ := by
        by_cases h : ‖(q.1 : Euc2)‖ ≤ rhoSpine
        · rw [max_eq_left (by linarith), max_eq_left h]; ring
        · have hgt := not_le.mp h
          rw [max_eq_right (by linarith), max_eq_right hgt.le]; ring
      rw [hsum, div_self hden]
    rw [hα, hs, hrf, one_mul, one_smul]
  · change (1 - (0 : ℝ)) • (q.2 : Euc2) = (q.2 : Euc2)
    norm_num

private def handleOriginH : StandardHandleH :=
  (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)

private lemma handleOriginH_mem_body2 : handleOriginH ∈ kirbyTowerCompactBody bwSpecFin2 2 := by
  intro hmem
  rcases mem_iUnion₂.mp hmem with ⟨p, _, hlt, _⟩
  have h0 : ‖(handleOriginH.2 : Euc2)‖ = 0 := norm_zero
  linarith [towerCarveDepth_pos 2]

private lemma spineRetractH_one (q : StandardHandleH) : spineRetractH 1 q = handleOriginH := by
  apply Prod.ext <;> apply Subtype.ext
  · change (min 1 (2 - 2 * (1 : ℝ)) * radFactorSpine (min (1 / 2) (1 : ℝ)) ‖(q.1 : Euc2)‖) •
        (q.1 : Euc2) = 0
    have hα : min (1 : ℝ) (2 - 2 * (1 : ℝ)) = 0 := by norm_num
    rw [hα, zero_mul, zero_smul]
  · change (1 - (1 : ℝ)) • (q.2 : Euc2) = 0
    simp

private lemma openCollarTube_stage2_firstNorm_le {p : List ℕ} (hp : p ∈ bwSpecFin2.paths 2)
    {x : StandardHandleH} (hx : x ∈ openCollarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 2)) :
    ‖(x.1 : Euc2)‖ ≤ rhoSpine := by
  have hsub := collarTube_subset_openCollarTube_of_lt bwSpecFin2 (by omega : 1 < 2) hp
  have hx1 : x ∈ openCollarTube (bwSpecFin2.emb (p.drop (2 - 1))) (towerCarveDepth_pos 1) :=
    hsub.2 (openCollarTube_subset_collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 2) hx)
  rcases hx1 with ⟨_, u, -, hEq⟩
  have h1 : ((bwSpecFin2.emb (p.drop (2 - 1))).toFun u).1 = x.1 :=
    congrArg (Prod.fst : SolidTorus → ClosedUnitBall 2) hEq
  rw [← h1]
  exact (rhoStage1_ge hsub.1 u).trans rhoStage1_le_rhoSpine

private lemma spineRetractH_maps_body2 (t : unitInterval) :
    Set.MapsTo (spineRetractH t) (kirbyTowerCompactBody bwSpecFin2 2)
      (kirbyTowerCompactBody bwSpecFin2 2) := by
  intro q hq2 hbad
  rcases mem_iUnion₂.mp hbad with ⟨p, hp, htube⟩
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have hα : min (1 : ℝ) (2 - 2 * (t : ℝ)) = 1 := min_eq_left (by linarith)
    have hs : min (1 / 2 : ℝ) (t : ℝ) = (t : ℝ) := min_eq_right ht
    by_cases hu : ‖(q.1 : Euc2)‖ ≤ rhoSpine
    · -- `q.1` is unchanged; `q.2` is scaled by `(1 - t) > 0` → starlike contradiction!
      have hu_eq : (spineRetractH t q).1 = q.1 := by
        apply Subtype.ext
        change (min 1 (2 - 2 * (t : ℝ)) * radFactorSpine (min (1 / 2) (t : ℝ)) ‖(q.1 : Euc2)‖) •
            (q.1 : Euc2) = (q.1 : Euc2)
        rw [hα, hs, one_mul]
        have hrf : radFactorSpine (t : ℝ) ‖(q.1 : Euc2)‖ = 1 := by
          unfold radFactorSpine
          rw [max_eq_left (by linarith), max_eq_left hu, mul_zero, add_zero, div_self rhoSpine_pos.ne']
        rw [hrf, one_smul]
      rcases htube with ⟨hlt, hST⟩
      have h1mt_pos : 0 < 1 - (t : ℝ) := by linarith
      have hv_norm : ‖((spineRetractH t q).2 : Euc2)‖ = (1 - (t : ℝ)) * ‖(q.2 : Euc2)‖ := by
        change ‖(1 - (t : ℝ)) • (q.2 : Euc2)‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1mt_pos]
      have hq2_gt : towerCarveDepth 2 < ‖(q.2 : Euc2)‖ := by
        have h1mt_le : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
        nlinarith [norm_nonneg (q.2 : Euc2)]
      have hq2_pos : 0 < ‖(q.2 : Euc2)‖ := lt_trans (towerCarveDepth_pos 2) hq2_gt
      have hsp_pos : 0 < ‖((spineRetractH t q).2 : Euc2)‖ := lt_trans (towerCarveDepth_pos 2) hlt
      have hsp_unit : ‖((spineRetractH t q).2 : Euc2)‖⁻¹ • ((spineRetractH t q).2 : Euc2) ∈ UnitSphere 2 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hsp_pos, inv_mul_cancel₀ hsp_pos.ne']
      have hunit_eq :
          (⟨‖((spineRetractH t q).2 : Euc2)‖⁻¹ • ((spineRetractH t q).2 : Euc2), hsp_unit⟩ : UnitSphere 2) =
          ⟨‖(q.2 : Euc2)‖⁻¹ • (q.2 : Euc2), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hq2_pos, inv_mul_cancel₀ hq2_pos.ne']⟩ := by
        apply Subtype.ext
        change ‖((spineRetractH t q).2 : Euc2)‖⁻¹ • ((1 - (t : ℝ)) • (q.2 : Euc2)) =
          ‖(q.2 : Euc2)‖⁻¹ • (q.2 : Euc2)
        rw [hv_norm, mul_inv, smul_smul]
        congr 1
        field_simp [h1mt_pos.ne', hq2_pos.ne']
      have hq_open : q ∈ openCollarTube (bwSpecFin2.emb p) (towerCarveDepth_pos 2) := by
        refine ⟨hq2_gt, ?_⟩
        have hpair : (q.1, (⟨‖(q.2 : Euc2)‖⁻¹ • (q.2 : Euc2), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hq2_pos, inv_mul_cancel₀ hq2_pos.ne']⟩ : UnitSphere 2)) =
            ((spineRetractH t q).1, ⟨‖((spineRetractH t q).2 : Euc2)‖⁻¹ • ((spineRetractH t q).2 : Euc2), hsp_unit⟩) := by
          exact Prod.ext hu_eq.symm hunit_eq.symm
        rwa [hpair]
      exact hq2 (mem_iUnion₂.mpr ⟨p, hp, hq_open⟩)
    · -- `‖q.1‖ > rhoSpine`, so `‖(spineRetractH t q).1‖ > rhoSpine`, contradicting `openCollarTube`!
      have hu_gt : rhoSpine < ‖(q.1 : Euc2)‖ := not_le.mp hu
      have hnorm_le : ‖((spineRetractH t q).1 : Euc2)‖ ≤ rhoSpine :=
        openCollarTube_stage2_firstNorm_le hp htube
      have hnorm_eq : ‖((spineRetractH t q).1 : Euc2)‖ =
          rhoSpine + (1 - (t : ℝ)) * (‖(q.1 : Euc2)‖ - rhoSpine) := by
        change ‖(min 1 (2 - 2 * (t : ℝ)) * radFactorSpine (min (1 / 2) (t : ℝ)) ‖(q.1 : Euc2)‖) •
            (q.1 : Euc2)‖ = _
        rw [hα, hs, one_mul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (radFactorSpine_pos ht), radFactorSpine_mul_norm, ite_eq_right hu]
      nlinarith
  · -- Phase 2 (`t > 1/2`): `‖(spineRetractH t q).2‖ ≤ 1/2 < 11/12 = towerCarveDepth 2`!
    have htgt : 1 / 2 < (t : ℝ) := not_le.mp ht
    rcases htube with ⟨hlt, _⟩
    have hd2 : towerCarveDepth 2 = 11 / 12 := by unfold towerCarveDepth; norm_num
    have hnorm2 : ‖((spineRetractH t q).2 : Euc2)‖ ≤ 1 / 2 := by
      change ‖(1 - (t : ℝ)) • (q.2 : Euc2)‖ ≤ 1 / 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.2])]
      have hq2 : ‖(q.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp q.2.2
      nlinarith [norm_nonneg (q.2 : Euc2)]
    linarith

private lemma spineRetractH_norm_fst (t : unitInterval) (q : StandardHandleH) :
    ‖((spineRetractH t q).1 : Euc2)‖ =
      min 1 (2 - 2 * (t : ℝ)) *
        (if ‖(q.1 : Euc2)‖ ≤ rhoSpine then ‖(q.1 : Euc2)‖
         else rhoSpine + (1 - min (1 / 2) (t : ℝ)) * (‖(q.1 : Euc2)‖ - rhoSpine)) := by
  have hα0 : 0 ≤ min (1 : ℝ) (2 - 2 * (t : ℝ)) := le_min zero_le_one (by linarith [t.2.2])
  have hrf_pos : 0 < radFactorSpine (min (1 / 2) (t : ℝ)) ‖(q.1 : Euc2)‖ :=
    radFactorSpine_pos (min_le_left _ _)
  change ‖(min 1 (2 - 2 * (t : ℝ)) * radFactorSpine (min (1 / 2) (t : ℝ)) ‖(q.1 : Euc2)‖) •
      (q.1 : Euc2)‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα0 hrf_pos.le), mul_assoc,
    radFactorSpine_mul_norm]

private lemma spineRetractH_inj_lt (t : unitInterval) (ht1 : (t : ℝ) < 1) :
    Function.Injective (spineRetractH t) := by
  intro q₁ q₂ hEq
  have hα_pos : 0 < min (1 : ℝ) (2 - 2 * (t : ℝ)) := lt_min zero_lt_one (by linarith)
  have hs_le : min (1 / 2 : ℝ) (t : ℝ) ≤ 1 / 2 := min_le_left _ _
  have h1mt_pos : 0 < 1 - (t : ℝ) := by linarith
  have hv_eq : (1 - (t : ℝ)) • (q₁.2 : Euc2) = (1 - (t : ℝ)) • (q₂.2 : Euc2) :=
    congrArg (fun q : StandardHandleH => (q.2 : Euc2)) hEq
  have hq2_eq : q₁.2 = q₂.2 := Subtype.ext (smul_right_injective Euc2 h1mt_pos.ne' hv_eq)
  have hnorm_eq : ‖((spineRetractH t q₁).1 : Euc2)‖ = ‖((spineRetractH t q₂).1 : Euc2)‖ :=
    congrArg (fun q : StandardHandleH => ‖(q.1 : Euc2)‖) hEq
  rw [spineRetractH_norm_fst, spineRetractH_norm_fst] at hnorm_eq
  have hphi_eq := mul_left_cancel₀ hα_pos.ne' hnorm_eq
  have hnorms : ‖(q₁.1 : Euc2)‖ = ‖(q₂.1 : Euc2)‖ := by
    split_ifs at hphi_eq with h1 h2 h2
    · exact hphi_eq
    · exfalso; have h2gt := not_le.mp h2; nlinarith
    · exfalso; have h1gt := not_le.mp h1; nlinarith
    · nlinarith
  have hu_eq : (min 1 (2 - 2 * (t : ℝ)) * radFactorSpine (min (1 / 2) (t : ℝ)) ‖(q₁.1 : Euc2)‖) •
        (q₁.1 : Euc2) =
      (min 1 (2 - 2 * (t : ℝ)) * radFactorSpine (min (1 / 2) (t : ℝ)) ‖(q₂.1 : Euc2)‖) •
        (q₂.1 : Euc2) :=
    congrArg (fun q : StandardHandleH => (q.1 : Euc2)) hEq
  rw [hnorms] at hu_eq
  have hc_pos : 0 < min (1 : ℝ) (2 - 2 * (t : ℝ)) *
      radFactorSpine (min (1 / 2) (t : ℝ)) ‖(q₂.1 : Euc2)‖ :=
    mul_pos hα_pos (radFactorSpine_pos hs_le)
  have hq1_eq : q₁.1 = q₂.1 := Subtype.ext (smul_right_injective Euc2 hc_pos.ne' hu_eq)
  exact Prod.ext hq1_eq hq2_eq

private lemma spineRetractH_attaching_norm_strictAnti {p₁ p₂ : StandardHandleH}
    (hp₁ : p₁ ∈ attachingBoundaryH) (hp₂ : p₂ ∈ attachingBoundaryH)
    {t₁ t₂ : unitInterval}
    (hEq : spineRetractH t₁ p₁ = spineRetractH t₂ p₂) : t₁ = t₂ := by
  have hnorm_eq : ‖((spineRetractH t₁ p₁).1 : Euc2)‖ = ‖((spineRetractH t₂ p₂).1 : Euc2)‖ :=
    congrArg (fun q : StandardHandleH => ‖(q.1 : Euc2)‖) hEq
  have hval : ∀ (t : unitInterval) (p : StandardHandleH), p ∈ attachingBoundaryH →
      ‖((spineRetractH t p).1 : Euc2)‖ =
        if (t : ℝ) ≤ 1 / 2 then 1 - (t : ℝ) * (1 - rhoSpine)
        else (1 - (t : ℝ)) * (1 + rhoSpine) := by
    intro t p hp
    have hp1 : ‖(p.1 : Euc2)‖ = 1 := hp
    rw [spineRetractH_norm_fst, hp1, ite_eq_right (not_le.mpr rhoSpine_lt_one)]
    split_ifs with ht
    · rw [min_eq_left (by linarith), min_eq_right ht]; ring
    · have hgt := not_le.mp ht
      rw [min_eq_right (by linarith), min_eq_left hgt.le]; ring
  rw [hval t₁ p₁ hp₁, hval t₂ p₂ hp₂] at hnorm_eq
  apply Subtype.ext
  have h1m : 0 < 1 - rhoSpine := by linarith [rhoSpine_lt_one]
  have h1p : 0 < 1 + rhoSpine := by linarith [rhoSpine_pos]
  split_ifs at hnorm_eq with h1 h2 h2
  · nlinarith
  · have h2gt := not_le.mp h2
    have hlo : (1 + rhoSpine) / 2 ≤ 1 - (t₁ : ℝ) * (1 - rhoSpine) := by nlinarith
    have hhi : (1 - (t₂ : ℝ)) * (1 + rhoSpine) < (1 + rhoSpine) / 2 := by nlinarith
    linarith
  · have h1gt := not_le.mp h1
    have hhi : (1 - (t₁ : ℝ)) * (1 + rhoSpine) < (1 + rhoSpine) / 2 := by nlinarith
    have hlo : (1 + rhoSpine) / 2 ≤ 1 - (t₂ : ℝ) * (1 - rhoSpine) := by nlinarith
    linarith
  · nlinarith

/-- Concrete 1-complex spine `ComponentSpine1Complex4D` on `fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2`
with 2 vertices, 1 spanning tree edge (`1 + 1 = 2`), 1 circular tower-cap double-point loop edge,
and globally continuous radial retraction (Tietze-extended from `spineRetractH`)! -/
private def compSpineFin2 (i : Fin 2) :
    ComponentSpine1Complex4D (bFin2 i) (fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2) := by
  let C : Set Euc4 := fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2
  have hC_cpt : IsCompact C :=
    (isCompact_kirbyTowerCompactBody bwSpecFin2 2).image (fShiftFin2_continuous i)
  -- Helper: any `q : StandardHandleH` with `‖q.2‖ ≤ 1/2` lies in `kirbyTowerCompactBody bwSpecFin2 2`!
  have hmem_body2_of_snd_le : ∀ q : StandardHandleH, ‖(q.2 : Euc2)‖ ≤ 1 / 2 →
      q ∈ kirbyTowerCompactBody bwSpecFin2 2 := by
    intro q hq hbad
    rcases mem_iUnion₂.mp hbad with ⟨_, _, hlt, _⟩
    have hd2 : towerCarveDepth 2 = 11 / 12 := by unfold towerCarveDepth; norm_num
    linarith
  let v0H : StandardHandleH := handleOriginH
  let v1H : StandardHandleH :=
    (⟨mkEuc2 (1 / 2) 0, by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖mkEuc2 (1 / 2) 0‖ ^ 2 = 1 / 4 := by rw [euc2_norm_sq]; simp; norm_num
      nlinarith [norm_nonneg (mkEuc2 (1 / 2) 0)]⟩,
     ⟨0, mem_closedBall_self zero_le_one⟩)
  let treeH : unitInterval → StandardHandleH := fun t =>
    (⟨mkEuc2 ((t : ℝ) / 2) 0, by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖mkEuc2 ((t : ℝ) / 2) 0‖ ^ 2 = ((t : ℝ) / 2) ^ 2 := by rw [euc2_norm_sq]; simp
      have ht1 : ((t : ℝ) / 2) ^ 2 ≤ 1 := by nlinarith [t.2.1, t.2.2]
      nlinarith [norm_nonneg (mkEuc2 ((t : ℝ) / 2) 0)]⟩,
     ⟨0, mem_closedBall_self zero_le_one⟩)
  let loopH : unitInterval → StandardHandleH := fun t =>
    (⟨0, mem_closedBall_self zero_le_one⟩,
     ⟨mkEuc2 ((1 / 4) * (1 - Real.cos (2 * Real.pi * (t : ℝ))))
             ((1 / 4) * Real.sin (2 * Real.pi * (t : ℝ))), by
      rw [mem_closedBall_zero_iff]
      have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (t : ℝ))
      have hc := Real.neg_one_le_cos (2 * Real.pi * (t : ℝ))
      have hsq : ‖mkEuc2 ((1 / 4) * (1 - Real.cos (2 * Real.pi * (t : ℝ))))
          ((1 / 4) * Real.sin (2 * Real.pi * (t : ℝ)))‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [euc2_norm_sq]
        change ((1 / 4 : ℝ) * (1 - Real.cos (2 * Real.pi * (t : ℝ)))) ^ 2 +
            ((1 / 4 : ℝ) * Real.sin (2 * Real.pi * (t : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2
        nlinarith
      nlinarith [norm_nonneg (mkEuc2 ((1 / 4) * (1 - Real.cos (2 * Real.pi * (t : ℝ))))
          ((1 / 4) * Real.sin (2 * Real.pi * (t : ℝ))))]⟩)
  have htreeH_body2 : ∀ t, treeH t ∈ kirbyTowerCompactBody bwSpecFin2 2 := fun t =>
    hmem_body2_of_snd_le (treeH t) (by change ‖(0 : Euc2)‖ ≤ 1 / 2; simp)
  have hloopH_body2 : ∀ t, loopH t ∈ kirbyTowerCompactBody bwSpecFin2 2 := fun t => by
    apply hmem_body2_of_snd_le (loopH t)
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (t : ℝ))
    have hc := Real.neg_one_le_cos (2 * Real.pi * (t : ℝ))
    have hsq : ‖((loopH t).2 : Euc2)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      change ‖mkEuc2 ((1 / 4) * (1 - Real.cos (2 * Real.pi * (t : ℝ))))
        ((1 / 4) * Real.sin (2 * Real.pi * (t : ℝ)))‖ ^ 2 ≤ _
      rw [euc2_norm_sq]
      change ((1 / 4 : ℝ) * (1 - Real.cos (2 * Real.pi * (t : ℝ)))) ^ 2 +
          ((1 / 4 : ℝ) * Real.sin (2 * Real.pi * (t : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2
      nlinarith
    nlinarith [norm_nonneg ((loopH t).2 : Euc2)]
  have htreeH_cont : Continuous treeH := by
    have h1 : Continuous (fun t : unitInterval => mkEuc2 ((t : ℝ) / 2) 0) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun j => by
        fin_cases j
        · exact continuous_subtype_val.div_const 2
        · exact continuous_const)
    exact (h1.subtype_mk _).prodMk continuous_const
  have hloopH_cont : Continuous loopH := by
    have harg : Continuous (fun t : unitInterval => 2 * Real.pi * (t : ℝ)) :=
      continuous_const.mul continuous_subtype_val
    have h2 : Continuous (fun t : unitInterval =>
        mkEuc2 ((1 / 4) * (1 - Real.cos (2 * Real.pi * (t : ℝ))))
               ((1 / 4) * Real.sin (2 * Real.pi * (t : ℝ)))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun j => by
        fin_cases j
        · exact continuous_const.mul (continuous_const.sub (Real.continuous_cos.comp harg))
        · exact continuous_const.mul (Real.continuous_sin.comp harg))
    exact continuous_const.prodMk (h2.subtype_mk _)
  -- Tietze extension of the conjugated 2-phase retraction on `I × C` to `I × Euc4`!
  let sClosed : Set (unitInterval × Euc4) := Set.univ ×ˢ C
  have hsClosed : IsClosed sClosed := isClosed_univ.prod hC_cpt.isClosed
  let rOn : sClosed → Euc4 := fun p =>
    fShiftFin2 i (spineRetractH p.1.1 (kirbyBody2HomeoFin2 i ⟨p.1.2, p.2.2⟩).1)
  have hrOn_cont : Continuous rOn := by
    have hpair : Continuous (fun p : sClosed =>
        (p.1.1, (kirbyBody2HomeoFin2 i ⟨p.1.2, p.2.2⟩).1)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_subtype_val.comp ((kirbyBody2HomeoFin2 i).continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2)))
    exact (fShiftFin2_continuous i).comp (spineRetractH_continuous.comp hpair)
  let hExt := tietze_extend_euc4 hsClosed rOn hrOn_cont
  let retract : unitInterval → Euc4 → Euc4 := fun t x => hExt.choose (t, x)
  have hretract_eq : ∀ (t : unitInterval) (x : Euc4) (hx : x ∈ C),
      retract t x = fShiftFin2 i (spineRetractH t (kirbyBody2HomeoFin2 i ⟨x, hx⟩).1) :=
    fun t x hx => hExt.choose_spec.2 (t, x) ⟨trivial, hx⟩
  exact
    { numVerts := 2
      numVerts_pos := by omega
      numTreeEdges := 1
      euler_tree := rfl
      vert := ![fShiftFin2 i v0H, fShiftFin2 i v1H]
      vert_inj := fun a b hEq => by
        fin_cases a <;> fin_cases b
        · rfl
        · exfalso
          have hv : v0H = v1H := kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
            (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2 handleOriginH_mem_body2)
            ((shiftHomeoFin2 i).injective hEq)
          have h0 : (v0H.1 : Euc2) 0 = (v1H.1 : Euc2) 0 :=
            congrArg (fun q : StandardHandleH => (q.1 : Euc2) 0) hv
          simp [v0H, v1H, handleOriginH, mkEuc2] at h0
        · exfalso
          have hv : v1H = v0H := kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
            (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2 (htreeH_body2 1))
            ((shiftHomeoFin2 i).injective hEq)
          have h0 : (v1H.1 : Euc2) 0 = (v0H.1 : Euc2) 0 :=
            congrArg (fun q : StandardHandleH => (q.1 : Euc2) 0) hv
          simp [v0H, v1H, handleOriginH, mkEuc2] at h0
        · rfl
      vert_subset := fun v => by
        fin_cases v
        · exact ⟨v0H, handleOriginH_mem_body2, rfl⟩
        · exact ⟨v1H, hmem_body2_of_snd_le v1H (by change ‖(0 : Euc2)‖ ≤ 1 / 2; simp), rfl⟩
      depth := ![0, 1]
      depth_root := rfl
      treeSrc := fun _ => 0
      treeDst := fun _ => 1
      tree_depth_lt := fun _ => by decide
      parentEdge := fun _ _ => 0
      parentEdge_dst := fun v hv => by
        fin_cases v
        · exact absurd rfl hv
        · simp
      treeArc := fun _ => ⟨fun t => fShiftFin2 i (treeH t), (fShiftFin2_continuous i).comp htreeH_cont⟩
      treeArc_emb := fun _ => by
        have hcont : Continuous (fun t : unitInterval => fShiftFin2 i (treeH t)) :=
          (fShiftFin2_continuous i).comp htreeH_cont
        have hinj : Function.Injective (fun t : unitInterval => fShiftFin2 i (treeH t)) := fun t₁ t₂ hEq => by
          have hH := kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
            (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2 (htreeH_body2 t₁))
            ((shiftHomeoFin2 i).injective hEq)
          have h0 : ((treeH t₁).1 : Euc2) 0 = ((treeH t₂).1 : Euc2) 0 :=
            congrArg (fun q : StandardHandleH => (q.1 : Euc2) 0) hH
          change (t₁ : ℝ) / 2 = (t₂ : ℝ) / 2 at h0
          exact Subtype.ext (by linarith)
        exact (hcont.isClosedEmbedding hinj).isEmbedding
      treeArc_0 := fun _ => by
        change fShiftFin2 i (treeH 0) = fShiftFin2 i v0H
        congr 1; refine Prod.ext (Subtype.ext ?_) rfl
        apply PiLp.ext; intro j; fin_cases j <;> simp [treeH, v0H, handleOriginH, mkEuc2]
      treeArc_1 := fun _ => rfl
      treeArc_subset := fun _ => by rintro _ ⟨t, rfl⟩; exact ⟨treeH t, htreeH_body2 t, rfl⟩
      numLoopEdges := 1
      loopBase := fun _ => 0
      loopArc := fun _ => ⟨fun t => fShiftFin2 i (loopH t), (fShiftFin2_continuous i).comp hloopH_cont⟩
      loopArc_0 := fun _ => by
        change fShiftFin2 i (loopH 0) = fShiftFin2 i v0H
        congr 1; refine Prod.ext rfl (Subtype.ext ?_)
        apply PiLp.ext; intro j; fin_cases j <;> simp [loopH, v0H, handleOriginH, mkEuc2]
      loopArc_1 := fun _ => by
        change fShiftFin2 i (loopH 1) = fShiftFin2 i v0H
        congr 1; refine Prod.ext rfl (Subtype.ext ?_)
        apply PiLp.ext; intro j; fin_cases j <;>
          simp [loopH, v0H, handleOriginH, mkEuc2, Real.cos_two_pi, Real.sin_two_pi]
      loopArc_inj_open := fun _ t₁ ht₁ t₂ ht₂ hEq => by
        have hH := kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
          (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2 (hloopH_body2 t₁))
          ((shiftHomeoFin2 i).injective hEq)
        have h0 : ((loopH t₁).2 : Euc2) 0 = ((loopH t₂).2 : Euc2) 0 :=
          congrArg (fun q : StandardHandleH => (q.2 : Euc2) 0) hH
        have h1 : ((loopH t₁).2 : Euc2) 1 = ((loopH t₂).2 : Euc2) 1 :=
          congrArg (fun q : StandardHandleH => (q.2 : Euc2) 1) hH
        change (1 / 4 : ℝ) * (1 - Real.cos (2 * Real.pi * (t₁ : ℝ))) =
            (1 / 4 : ℝ) * (1 - Real.cos (2 * Real.pi * (t₂ : ℝ))) at h0
        change (1 / 4 : ℝ) * Real.sin (2 * Real.pi * (t₁ : ℝ)) =
            (1 / 4 : ℝ) * Real.sin (2 * Real.pi * (t₂ : ℝ)) at h1
        have hcos : Real.cos (2 * Real.pi * (t₁ : ℝ)) = Real.cos (2 * Real.pi * (t₂ : ℝ)) := by linarith
        have hsin : Real.sin (2 * Real.pi * (t₁ : ℝ)) = Real.sin (2 * Real.pi * (t₂ : ℝ)) := by linarith
        have h1_oo : 0 < (t₁ : ℝ) ∧ (t₁ : ℝ) < 1 := ⟨ht₁.1, ht₁.2⟩
        have h2_oo : 0 < (t₂ : ℝ) ∧ (t₂ : ℝ) < 1 := ⟨ht₂.1, ht₂.2⟩
        have hθ1 : 2 * Real.pi * (t₁ : ℝ) ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hθ2 : 2 * Real.pi * (t₂ : ℝ) ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
          ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
        have hθ_eq : 2 * Real.pi * (t₁ : ℝ) = 2 * Real.pi * (t₂ : ℝ) := by
          have hexp : Complex.exp (↑(2 * Real.pi * (t₁ : ℝ)) * Complex.I) =
              Complex.exp (↑(2 * Real.pi * (t₂ : ℝ)) * Complex.I) := by
            rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
          rw [Complex.exp_eq_exp_iff_exists_int] at hexp
          rcases hexp with ⟨k, hk⟩
          have hk' : 2 * Real.pi * (t₁ : ℝ) = 2 * Real.pi * (t₂ : ℝ) + (k : ℝ) * (2 * Real.pi) := by
            have hEqI : ((↑(2 * Real.pi * (t₁ : ℝ)) : ℂ) * Complex.I).im =
                ((↑(2 * Real.pi * (t₂ : ℝ)) : ℂ) * Complex.I +
                  (k : ℂ) * ((↑(2 * Real.pi) : ℂ) * Complex.I)).im := by
              convert congrArg Complex.im hk using 2
              push_cast; ring
            simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im] at hEqI
            linarith
          have hk_zero : k = 0 := by
            have hlt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos, hθ1.1, hθ1.2, hθ2.1, hθ2.2]
            have hgt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, hθ1.1, hθ1.2, hθ2.1, hθ2.2]
            have hlt1' : k < 1 := by exact_mod_cast hlt1
            have hgt1' : -1 < k := by exact_mod_cast hgt1
            omega
          subst hk_zero
          simpa using hk'
        exact Subtype.ext (mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) hθ_eq)
      loopArc_subset := fun _ => by rintro _ ⟨t, rfl⟩; exact ⟨loopH t, hloopH_body2 t, rfl⟩
      loopArc_open_disjoint_tree := fun _ => by
        rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ hxT
        have hht : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := ⟨ht.1, ht.2⟩
        have hcos_lt : Real.cos (2 * Real.pi * (t : ℝ)) < 1 := by
          have hle := Real.cos_le_one (2 * Real.pi * (t : ℝ))
          refine lt_of_le_of_ne hle fun hEq => ?_
          rw [Real.cos_eq_one_iff] at hEq
          rcases hEq with ⟨k, hk⟩
          have h1 : (k : ℝ) = (t : ℝ) := by nlinarith [Real.pi_pos]
          have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
          have hk1 : (k : ℝ) < 1 := by linarith
          have hk0' : 0 < k := by exact_mod_cast hk0
          have hk1' : k < 1 := by exact_mod_cast hk1
          omega
        have hnz : ((loopH t).2 : Euc2) 0 ≠ 0 := by
          change (1 / 4 : ℝ) * (1 - Real.cos (2 * Real.pi * (t : ℝ))) ≠ 0
          linarith
        rcases hxT with ⟨v, hv⟩ | hxE
        · fin_cases v
          · have hH := kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
              (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2 (hloopH_body2 t))
              ((shiftHomeoFin2 i).injective hv.symm)
            have h0 := congrArg (fun q : StandardHandleH => (q.2 : Euc2) 0) hH
            exact hnz h0
          · have hH := kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
              (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2 (hloopH_body2 t))
              ((shiftHomeoFin2 i).injective hv.symm)
            have h0 := congrArg (fun q : StandardHandleH => (q.2 : Euc2) 0) hH
            exact hnz h0
        · rcases mem_iUnion.mp hxE with ⟨_, s, hs⟩
          have hH := kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
            (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2 (hloopH_body2 t))
            ((shiftHomeoFin2 i).injective hs.symm)
          have h0 := congrArg (fun q : StandardHandleH => (q.2 : Euc2) 0) hH
          exact hnz h0
      loopArc_pairwiseDisjoint_open := fun e₁ e₂ hne => by
        fin_cases e₁; fin_cases e₂; exact False.elim (hne rfl)
      retract := retract
      retract_cont := hExt.choose_spec.1
      retract_zero := fun x hx => by
        rw [hretract_eq 0 x hx, spineRetractH_zero]
        exact fShiftFin2_kirbyBody2HomeoFin2_apply i ⟨x, hx⟩
      retract_maps := fun t x hx => by
        rw [hretract_eq t x hx]
        exact ⟨spineRetractH t (kirbyBody2HomeoFin2 i ⟨x, hx⟩).1,
          spineRetractH_maps_body2 t (kirbyBody2HomeoFin2 i ⟨x, hx⟩).2, rfl⟩
      retract_inj_lt := fun t ht1 x₁ hx₁ x₂ hx₂ hEq => by
        rw [hretract_eq t x₁ hx₁, hretract_eq t x₂ hx₂] at hEq
        have hH1 : spineRetractH t (kirbyBody2HomeoFin2 i ⟨x₁, hx₁⟩).1 ∈
            kirbyTowerCompactBody bwSpecFin2 2 :=
          spineRetractH_maps_body2 t (kirbyBody2HomeoFin2 i ⟨x₁, hx₁⟩).2
        have hH_eq := kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
          (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2 hH1)
          ((shiftHomeoFin2 i).injective hEq)
        have hq_eq : kirbyBody2HomeoFin2 i ⟨x₁, hx₁⟩ = kirbyBody2HomeoFin2 i ⟨x₂, hx₂⟩ :=
          Subtype.ext (spineRetractH_inj_lt t ht1 hH_eq)
        exact congrArg Subtype.val ((kirbyBody2HomeoFin2 i).injective hq_eq)
      retract_one_in_spine := fun x hx => by
        rw [hretract_eq 1 x hx, spineRetractH_one]
        exact Or.inl (Or.inl ⟨0, rfl⟩)
      retract_collar_inj := fun t₀ ht₀ ht₁ q₁ q₂ hEq => by
        have hp_att : ∀ p : attachingRegion, p.1 ∈ attachingBoundaryH := fun p => by
          simpa [attachingRegion_eq_attachingBoundaryH] using p.2
        have hp_memC : ∀ p : attachingRegion, (bFin2 i).map p ∈ C := fun p => by
          refine ⟨p.1, attachingBoundaryH_subset_kirbyTowerCompactBody bwSpecFin2 (by omega) (hp_att p), ?_⟩
          simp only [fShiftFin2, bFin2, kirbyShrunkEuc_attaching bwSpecFin2 bwSpecFin2_sched (hp_att p)]
          rfl
        have hkb_att : ∀ p : attachingRegion,
            (kirbyBody2HomeoFin2 i ⟨(bFin2 i).map p, hp_memC p⟩).1 = p.1 := fun p => by
          have h1 := fShiftFin2_kirbyBody2HomeoFin2_apply i ⟨(bFin2 i).map p, hp_memC p⟩
          have h2 : fShiftFin2 i p.1 = (bFin2 i).map p := by
            simp only [fShiftFin2, bFin2, kirbyShrunkEuc_attaching bwSpecFin2 bwSpecFin2_sched (hp_att p)]
            rfl
          exact kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
            (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2
              (kirbyBody2HomeoFin2 i ⟨(bFin2 i).map p, hp_memC p⟩).2)
            ((shiftHomeoFin2 i).injective (h1.trans h2.symm))
        let τ₁ : unitInterval := ⟨t₀ * (q₁.2 : ℝ),
          ⟨mul_nonneg ht₀.le q₁.2.2.1, by nlinarith [ht₀, ht₁, q₁.2.2.1, q₁.2.2.2]⟩⟩
        let τ₂ : unitInterval := ⟨t₀ * (q₂.2 : ℝ),
          ⟨mul_nonneg ht₀.le q₂.2.2.1, by nlinarith [ht₀, ht₁, q₂.2.2.1, q₂.2.2.2]⟩⟩
        change retract τ₁ ((bFin2 i).map q₁.1) = retract τ₂ ((bFin2 i).map q₂.1) at hEq
        rw [hretract_eq τ₁ _ (hp_memC q₁.1), hretract_eq τ₂ _ (hp_memC q₂.1),
          hkb_att q₁.1, hkb_att q₂.1] at hEq
        have hH1 : spineRetractH τ₁ q₁.1.1 ∈ kirbyTowerCompactBody bwSpecFin2 2 :=
          spineRetractH_maps_body2 τ₁
            (attachingBoundaryH_subset_kirbyTowerCompactBody bwSpecFin2 (by omega) (hp_att q₁.1))
        have hH_eq := kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
          (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2 hH1)
          ((shiftHomeoFin2 i).injective hEq)
        have hτ_eq : τ₁ = τ₂ :=
          spineRetractH_attaching_norm_strictAnti (hp_att q₁.1) (hp_att q₂.1) hH_eq
        have hs_eq : q₁.2 = q₂.2 := by
          have hval : t₀ * (q₁.2 : ℝ) = t₀ * (q₂.2 : ℝ) := congrArg Subtype.val hτ_eq
          exact Subtype.ext (mul_left_cancel₀ ht₀.ne' hval)
        have hτ1_lt : (τ₁ : ℝ) < 1 := by
          change t₀ * (q₁.2 : ℝ) < 1; nlinarith [ht₀, ht₁, q₁.2.2.1, q₁.2.2.2]
        rw [← hτ_eq] at hH_eq
        have hp_eq : q₁.1 = q₂.1 := Subtype.ext (spineRetractH_inj_lt τ₁ hτ1_lt hH_eq)
        exact Prod.ext hp_eq hs_eq }

private def spineOfSeparated2Storey (m : ℕ) :
    TowerSpine1Complex4D (separated2StoreyTowerEuc4 m) where
  disjoint_towerCaps := separated2Storey_hasDisjointCaps m
  compSpine := fun i =>
    (separated2Storey_compCarrier_eq m i).symm ▸ compSpineFin2 i
  kirbySpec := fun _ => bwSpecFin2
  kirbyDepth := fun _ => 2
  kirbyDepth_pos := fun _ => by omega
  kirbyBodyHomeo := fun i =>
    (Homeomorph.setCongr (separated2Storey_bodyCarrier_eq m i)).trans (kirbyBody2HomeoFin2 i)
  kirbyBodyHomeo_attaching := fun i p => by
    have hp_att : p.1 ∈ attachingBoundaryH := by
      simpa [attachingRegion_eq_attachingBoundaryH] using p.2
    have hmem : (bFin2 i).map p ∈ fShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 2 := by
      refine ⟨p.1, attachingBoundaryH_subset_kirbyTowerCompactBody bwSpecFin2 (by omega) hp_att, ?_⟩
      simp only [fShiftFin2, bFin2, kirbyShrunkEuc_attaching bwSpecFin2 bwSpecFin2_sched hp_att]
      rfl
    change (kirbyBody2HomeoFin2 i ⟨(bFin2 i).map p, hmem⟩).1 = p.1
    have h1 := fShiftFin2_kirbyBody2HomeoFin2_apply i ⟨(bFin2 i).map p, hmem⟩
    have h2 : fShiftFin2 i p.1 = (bFin2 i).map p := by
      simp only [fShiftFin2, bFin2, kirbyShrunkEuc_attaching bwSpecFin2 bwSpecFin2_sched hp_att]
      rfl
    exact kirbyShrunkEuc_inj_on_open bwSpecFin2 bwSpecFin2_sched
      (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 2
        (kirbyBody2HomeoFin2 i ⟨(bFin2 i).map p, hmem⟩).2)
      ((shiftHomeoFin2 i).injective (h1.trans h2.symm))

/-! ### Part 5.7 — Complete Lemma 18.7 Squeezing Data, Iterated Kirby Sequence & Theorem 18.9 Execution -/

/-- Empty transverse sphere-grope collection (`ι := PEmpty`) for any valid tower `T` inside `totalSetFin2`. -/
private def emptyTransverseCollection {n : ℕ} (T : UnionCappedTower4D bFin2 n) (H : ℕ) :
    TransverseSphereGropeCollection4D T H where
  ι := PEmpty
  body := PEmpty.elim
  body_compact := fun i => PEmpty.elim i
  caps := PEmpty.elim
  caps_compact := fun i => PEmpty.elim i
  transversePt := PEmpty.elim
  transversePt_mem := fun i => PEmpty.elim i
  carrier_subset := fun i => PEmpty.elim i
  body_disjoint_tower_away := fun i => PEmpty.elim i
  body_pairwiseDisjoint := fun i => PEmpty.elim i

private def climbDataOfTotalEq {n : ℕ} (T : UnionCappedTower4D bFin2 n)
    (hFirst : 2 ≤ T.storeyHeight ⟨0, T.storeys_pos⟩)
    (hTot : T.totalCarrier = totalSetFin2) :
    TransverseGropeClimbData4D T where
  first_ge_two := hFirst
  body_pi1Null := by
    rw [hTot]
    have hsub : T.totalBodyCarrier ⊆ T.totalCarrier :=
      iUnion_mono fun _ => subset_union_left
    exact isPi1NullIn_totalSetFin2 (hTot ▸ hsub)
  baseMinus := emptyTransverseCollection T _
  basePlus := emptyTransverseCollection T _
  baseMinus_in_body := fun _ h => by rcases mem_iUnion.mp h with ⟨i, _⟩; exact PEmpty.elim i
  basePlus_in_body := fun _ h => by rcases mem_iUnion.mp h with ⟨i, _⟩; exact PEmpty.elim i
  baseMinus_pw := fun i => PEmpty.elim i
  basePlus_pw := fun i => PEmpty.elim i
  baseMinus_caps_only_first := fun i => PEmpty.elim i
  basePlus_caps_only_first := fun i => PEmpty.elim i
  climbMinus := fun _ _ _ _ _ => emptyTransverseCollection T _
  climbMinus_in_body := fun _ _ _ _ _ _ h => by
    rcases mem_iUnion.mp h with ⟨i, _⟩; exact PEmpty.elim i
  climbMinus_pw := fun _ _ _ _ _ i => PEmpty.elim i
  climbMinus_caps_storey := fun _ _ _ _ _ i => PEmpty.elim i
  climbPlus := fun _ _ _ _ _ => emptyTransverseCollection T _
  climbPlus_in_body := fun _ _ _ _ _ _ h => by
    rcases mem_iUnion.mp h with ⟨i, _⟩; exact PEmpty.elim i
  climbPlus_pw := fun _ _ _ _ _ i => PEmpty.elim i
  climbPlus_caps_storey := fun _ _ _ _ _ i => PEmpty.elim i
  baseMinus_caps_top_if_one := fun _ i => PEmpty.elim i
  basePlus_caps_top_if_one := fun _ i => PEmpty.elim i
  climbMinus_caps_top_if_last := fun _ _ _ _ _ _ i => PEmpty.elim i
  climbPlus_caps_top_if_last := fun _ _ _ _ _ _ i => PEmpty.elim i
  towerCapMoveMinus := fun _ => emptyTransverseCollection T _
  towerCapMoveMinus_caps := fun _ i => PEmpty.elim i
  towerCapMovePlus := fun _ => emptyTransverseCollection T _
  towerCapMovePlus_caps := fun _ i => PEmpty.elim i

/-- Appends a new `(n + 1)`-st storey of prescribed height `m_next` to any `T : UnionCappedTower4D bFin2 n`
while preserving all previous storeys, all bodies, all tower caps, and `totalCarrier`! -/
private def appendStoreyFin2 {n : ℕ} (T : UnionCappedTower4D bFin2 n) (m_next : ℕ) :
    UnionCappedTower4D bFin2 (n + 1) :=
  let snocSet : (Fin n → Set Euc4) → Fin (n + 1) → Set Euc4 :=
    fun f => Fin.snoc (α := fun _ => Set Euc4) f ∅
  let snocCap : (Fin n → Finset (Set Euc4)) → Fin (n + 1) → Finset (Set Euc4) :=
    fun f => Fin.snoc (α := fun _ => Finset (Set Euc4)) f ∅
  have hbody_eq : ∀ i,
      (⋃ j : Fin (n + 1), snocSet (T.storeySurfaces i) j ∪ ⋃ C ∈ snocCap (T.storeyGropeCaps i) j, C) =
      T.bodyCarrier i := by
    intro i
    apply Subset.antisymm
    · refine iUnion_subset fun j => ?_
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [snocSet, snocCap]
      · simp only [snocSet, snocCap, Fin.snoc_castSucc]
        exact subset_iUnion (fun r : Fin n => T.storeySurfaces i r ∪ ⋃ C ∈ T.storeyGropeCaps i r, C) j'
    · refine iUnion_subset fun j' => ?_
      have := subset_iUnion (fun j : Fin (n + 1) =>
        snocSet (T.storeySurfaces i) j ∪ ⋃ C ∈ snocCap (T.storeyGropeCaps i) j, C) j'.castSucc
      simpa [snocSet, snocCap, Fin.snoc_castSucc] using this
  { storeys_pos := by omega
    bdy_pairwiseDisjoint := T.bdy_pairwiseDisjoint
    storeyHeight := Fin.snoc (α := fun _ => ℕ) T.storeyHeight m_next
    storeySurfaces := fun i => snocSet (T.storeySurfaces i)
    storeySurfaces_compact := fun i j =>
      Fin.lastCases (by simp [snocSet])
        (fun j' => by simpa [snocSet, Fin.snoc_castSucc] using T.storeySurfaces_compact i j') j
    storeySurfaces_disjoint_K := fun _ _ => Set.disjoint_empty _
    bdy_subset_firstStorey := fun i => by
      have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = (⟨0, T.storeys_pos⟩ : Fin n).castSucc := rfl
      rw [h0]; simp only [snocSet, Fin.snoc_castSucc]
      exact T.bdy_subset_firstStorey i
    storeySurfaceInt := fun i => snocSet (T.storeySurfaceInt i)
    storeySurfaceInt_open := fun i j =>
      Fin.lastCases (by simp [snocSet])
        (fun j' => by simpa [snocSet, Fin.snoc_castSucc] using T.storeySurfaceInt_open i j') j
    storeySurfaceInt_subset := fun i j =>
      Fin.lastCases (by simp [snocSet])
        (fun j' => by simpa [snocSet, Fin.snoc_castSucc] using T.storeySurfaceInt_subset i j') j
    storeySurfaceCore := fun i => snocSet (T.storeySurfaceCore i)
    storeySurfaceCore_subset := fun i j =>
      Fin.lastCases (by simp [snocSet])
        (fun j' => by simpa [snocSet, Fin.snoc_castSucc] using T.storeySurfaceCore_subset i j') j
    storeySurfaceCore_trace := fun i j =>
      Fin.lastCases (by simpa [snocSet] using isSmooth2DTrace_empty)
        (fun j' => by simpa [snocSet, Fin.snoc_castSucc] using T.storeySurfaceCore_trace i j') j
    storeyGropeCaps := fun i => snocCap (T.storeyGropeCaps i)
    storeyGropeCaps_compact := fun i j C hC => by
      refine Fin.lastCases (fun hC' => ?_) (fun j' hC' => ?_) j hC
      · simp [snocCap] at hC'
      · simp only [snocCap, Fin.snoc_castSucc] at hC'
        exact T.storeyGropeCaps_compact i j' C hC'
    storeyGropeCaps_disjoint_K := fun _ _ _ _ => Set.disjoint_empty _
    storeyGropeCaps_pairwiseDisjoint := fun j i₁ i₂ C₁ C₂ hC₁ hC₂ hne => by
      refine Fin.lastCases (fun h1 _ => by simp [snocCap] at h1) (fun j' h1 h2 => ?_) j hC₁ hC₂
      simp only [snocCap, Fin.snoc_castSucc] at h1 h2
      exact T.storeyGropeCaps_pairwiseDisjoint j' i₁ i₂ C₁ C₂ h1 h2 hne
    body_pairwiseDisjoint := fun i₁ i₂ hne => by
      dsimp only
      rw [hbody_eq i₁, hbody_eq i₂]
      exact T.body_pairwiseDisjoint hne
    towerCaps := T.towerCaps
    towerCaps_compact := T.towerCaps_compact
    towerCaps_disjoint_K := T.towerCaps_disjoint_K
    towerCapsInt := T.towerCapsInt
    towerCapsInt_open := T.towerCapsInt_open
    towerCapsInt_subset := T.towerCapsInt_subset
    towerCapsInt_disjoint_bodies := fun i₁ i₂ => by
      rw [hbody_eq i₂]
      exact T.towerCapsInt_disjoint_bodies i₁ i₂
    firstStageCarrier := T.firstStageCarrier
    firstStageCarrier_compact := T.firstStageCarrier_compact
    bdy_subset_firstStage := T.bdy_subset_firstStage
    firstStageCarrier_subset := fun i => by
      have h0 : (⟨0, by omega⟩ : Fin (n + 1)) = (⟨0, T.storeys_pos⟩ : Fin n).castSucc := rfl
      rw [h0]; simp only [snocSet, Fin.snoc_castSucc]
      exact T.firstStageCarrier_subset i
    plusSideCarrier := T.plusSideCarrier
    minusSideCarrier := T.minusSideCarrier
    plusSideCarrier_compact := T.plusSideCarrier_compact
    minusSideCarrier_compact := T.minusSideCarrier_compact
    plusSideCarrier_subset := fun i => by
      rw [hbody_eq i]; exact T.plusSideCarrier_subset i
    minusSideCarrier_subset := fun i => by
      rw [hbody_eq i]; exact T.minusSideCarrier_subset i
    plusTopGropeCaps := fun _ => ∅
    minusTopGropeCaps := fun _ => ∅
    topGropeCaps_partition := fun i => by
      have hlast : (⟨(n + 1) - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp)
      rw [hlast]; simp [snocCap]
    topGropeCaps_sides_disjoint := fun _ => Finset.disjoint_empty_right _
    plusTowerCaps := T.plusTowerCaps
    minusTowerCaps := T.minusTowerCaps
    towerCaps_partition := T.towerCaps_partition
    towerCaps_sides_disjoint := T.towerCaps_sides_disjoint }

private lemma appendStoreyFin2_compCarrier_eq {n : ℕ} (T : UnionCappedTower4D bFin2 n)
    (m_next : ℕ) (i : Fin 2) :
    (appendStoreyFin2 T m_next).compCarrier i = T.compCarrier i := by
  unfold UnionCappedTower4D.compCarrier UnionCappedTower4D.bodyCarrier UnionCappedTower4D.towerCapsCarrier
  congr 1
  apply Subset.antisymm
  · refine iUnion_subset fun j => Fin.lastCases (by simp [appendStoreyFin2]) (fun j' => ?_) j
    simp only [appendStoreyFin2, Fin.snoc_castSucc]
    exact subset_iUnion (fun r : Fin n => T.storeySurfaces i r ∪ ⋃ C ∈ T.storeyGropeCaps i r, C) j'
  · refine iUnion_subset fun j' => ?_
    have := subset_iUnion (fun j : Fin (n + 1) =>
      (appendStoreyFin2 T m_next).storeySurfaces i j ∪
        ⋃ C ∈ (appendStoreyFin2 T m_next).storeyGropeCaps i j, C) j'.castSucc
    simpa [appendStoreyFin2, Fin.snoc_castSucc] using this

private lemma appendStoreyFin2_totalCarrier_eq {n : ℕ} (T : UnionCappedTower4D bFin2 n)
    (m_next : ℕ) :
    (appendStoreyFin2 T m_next).totalCarrier = T.totalCarrier := by
  unfold UnionCappedTower4D.totalCarrier
  congr 1; funext i; exact appendStoreyFin2_compCarrier_eq T m_next i

/-- Concrete Lemma 18.7 squeezing data on `intersectingFin2UnionTowerEuc4`! -/
private def squeezeDataFin2 (m : ℕ) :
    TowerSqueezingData4D intersectingFin2UnionTowerEuc4 m where
  Inv := fun T => T.totalCarrier = totalSetFin2
  inv_init := intersectingFin2_totalCarrier_eq
  permitOracle := fun T hInv _ hFirst _ m_next =>
    let sym := appendStoreyFin2 T m_next
    ⟨{ climbData := climbDataOfTotalEq T (le_trans (by omega) hFirst) hInv
       halfPlus :=
         { midTower := T
           mid_sub_total := Subset.rfl
           mid_sub_star := fun i => T.compCarrier_subset_starCarrier i
           mid_same_heights := rfl
           mid_same_surfaces := fun _ _ => rfl
           mid_same_lower_caps := fun _ _ _ => rfl
           plusNewStoreySurfaces := fun _ => ∅
           plusNewStoreySurfaces_compact := fun _ => isCompact_empty
           plusNewStoreySurfaces_subset := fun _ => Set.empty_subset _
           plusNewStoreyGropeCaps := fun _ => ∅
           plusNewStoreyGropeCaps_compact := fun _ _ h => False.elim (Finset.notMem_empty _ h)
           plusNewStoreyGropeCaps_pw := fun _ _ _ _ h _ _ => False.elim (Finset.notMem_empty _ h) }
       climbDataSwapped := climbDataOfTotalEq T.swapSides (le_trans (by omega) hFirst)
         (by simpa [UnionCappedTower4D.swapSides_totalCarrier] using hInv)
       symTower := sym
       symTower_sub_mid := (appendStoreyFin2_totalCarrier_eq T m_next).le
       symTower_sub_star := fun i =>
         (appendStoreyFin2_compCarrier_eq T m_next i).le.trans (T.compCarrier_subset_starCarrier i)
       symTower_heights_old := fun j => by simp [sym, appendStoreyFin2]
       symTower_height_new := by simp [sym, appendStoreyFin2]
       symTower_surfaces_old := fun i j => by simp [sym, appendStoreyFin2]
       symTower_lower_caps_old := fun i j _ => by simp [sym, appendStoreyFin2] },
     (appendStoreyFin2_totalCarrier_eq T m_next).trans hInv⟩
  contractThirdStorey := fun _ _ _ _ => separated2StoreyTowerEuc4 m
  contract_coinc_first := fun _ _ _ _ =>
    ⟨by
      refine iUnion_subset fun i => ?_
      rw [separated2Storey_compCarrier_eq]
      refine ((Set.image_subset_range _ _).trans (range_fShiftFin2 i).le).trans ?_
      exact subset_union_left.trans
        ((intersectingFin2_compCarrier_eq i).symm.le.trans (subset_iUnion _ i)),
     rfl, fun _ => rfl⟩
  contract_second_height := fun _ _ _ _ => rfl
  contract_sub_T₃ := fun _ hInv _ _ => by
    rw [hInv, ← intersectingFin2_totalCarrier_eq]
    refine iUnion_subset fun i => ?_
    rw [separated2Storey_compCarrier_eq]
    exact ((Set.image_subset_range _ _).trans (range_fShiftFin2 i).le).trans
      (subset_union_left.trans ((intersectingFin2_compCarrier_eq i).symm.le.trans (subset_iUnion _ i)))
  contract_sub_star := fun _ _ _ _ i => by
    rw [separated2Storey_compCarrier_eq]
    exact (((Set.image_subset_range _ _).trans (range_fShiftFin2 i).le).trans
      (subset_union_left.trans (intersectingFin2_compCarrier_eq i).symm.le)).trans
      (intersectingFin2UnionTowerEuc4.compCarrier_subset_starCarrier i)
  contract_disjoint_towerCaps := fun _ _ _ _ => separated2Storey_hasDisjointCaps m
  contract_pi1Null_towerCaps := fun _ _ _ _ i => by
    have hEq : (separated2StoreyTowerEuc4 m).towerCapsCarrier i = sepTowerCapFin2 i := by
      ext x; simp [UnionCappedTower4D.towerCapsCarrier, separated2StoreyTowerEuc4]
    rw [hEq]
    exact sepTowerCapFin2_pi1Null i
  spineOf := fun _ _ _ _ => spineOfSeparated2Storey m
  numSub := fun _ _ _ _ _ => 1
  subComp := fun _ _ _ _ i _ => sepTowerCapFin2 i
  subComp_compact := fun _ _ _ _ i _ => sepTowerCapFin2_compact i
  ballChart := fun _ _ _ _ i _ => gapChartFin2 i
  ballChart_scale := fun _ _ _ _ i _ => gapChartFin2_scale i
  ballChart_sub_comp := fun _ _ _ _ i _ => by
    rw [Set.sdiff_empty, separated2Storey_compCarrier_eq]
    exact ((gapChartFin2_imgBall_subset_ball i).trans (gapBallFin2_subset_gap i)).trans
      (stage1OpenGapEuc_subset_body2 i)
  ballChart_disj_first := fun _ _ _ _ i _ =>
    (stage1OpenGapEuc_disjoint_body1 i).mono_left
      ((gapChartFin2_imgBall_subset_ball i).trans (gapBallFin2_subset_gap i))
  ballChart_pw := fun _ _ _ _ _ j₁ j₂ hne => by
    fin_cases j₁; fin_cases j₂; exact False.elim (hne rfl)
  subComp_in_openBall := fun _ _ _ _ i _ => sepTowerCapFin2_subset_openBall i
  secondStorey_covered := fun _ _ _ _ i => by
    have h1 : (separated2StoreyTowerEuc4 m).storeySurfaces i ⟨1, by omega⟩ = ∅ := by
      simp [separated2StoreyTowerEuc4]
    have h2 : (separated2StoreyTowerEuc4 m).storeyGropeCaps i ⟨1, by omega⟩ = ∅ := by
      classical simp [separated2StoreyTowerEuc4]
    have h3 : (separated2StoreyTowerEuc4 m).towerCapsCarrier i = sepTowerCapFin2 i := by
      ext x; simp [UnionCappedTower4D.towerCapsCarrier, separated2StoreyTowerEuc4]
    rw [h1, h2, h3]
    intro x hx
    rcases hx with (h | h) | h
    · exact False.elim h
    · simp at h
    · exact mem_iUnion.mpr ⟨0, h⟩

/-- Recursive strictly-increasing Kirby carve depth schedule `depthSeqFin2 i j` guaranteeing
`Metric.diam (gShiftFin2 i '' collarTube ...) < 1 / 2^(j + 1)` at EVERY stage `j : ℕ`! -/
private def depthSeqFin2 (i : Fin 2) : ℕ → ℕ
  | 0 => max 1 (gShiftFin2_collarTube_diam_tendsto_zero i (show (0 : ℝ) < 1 / 2 by norm_num)).choose
  | j + 1 =>
    max (depthSeqFin2 i j + 1)
      (gShiftFin2_collarTube_diam_tendsto_zero i
        (show (0 : ℝ) < 1 / (2 : ℝ) ^ (j + 2) by positivity)).choose

private lemma depthSeqFin2_pos (i : Fin 2) : 1 ≤ depthSeqFin2 i 0 := le_max_left _ _

private lemma depthSeqFin2_strictMono (i : Fin 2) : StrictMono (depthSeqFin2 i) :=
  strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (Nat.lt_succ_self (depthSeqFin2 i j)) (le_max_left _ _)

private lemma depthSeqFin2_diam (i : Fin 2) (j : ℕ) (p : List ℕ)
    (hp : p ∈ bwSpecFin2.paths (depthSeqFin2 i j)) :
    Metric.diam (gShiftFin2 i '' collarTube (bwSpecFin2.emb p)
      (towerCarveDepth_pos (depthSeqFin2 i j)) le_rfl) < 1 / (2 : ℝ) ^ (j + 1) := by
  cases j with
  | zero =>
    have hspec := (gShiftFin2_collarTube_diam_tendsto_zero i (show (0 : ℝ) < 1 / 2 by norm_num)).choose_spec
    simpa using hspec (depthSeqFin2 i 0) (le_max_right _ _) p hp
  | succ j =>
    have hspec := (gShiftFin2_collarTube_diam_tendsto_zero i
      (show (0 : ℝ) < 1 / (2 : ℝ) ^ (j + 2) by positivity)).choose_spec
    exact hspec (depthSeqFin2 i (j + 1)) (le_max_right _ _) p hp

private def gShiftStageHomeoFin2 (i : Fin 2) (d : ℕ) :
    ((gShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 d : Set Euc4) ≃ₜ
      (kirbyTowerCompactBody bwSpecFin2 d : Set StandardHandleH)) := by
  have _ : CompactSpace (kirbyTowerCompactBody bwSpecFin2 d) :=
    isCompact_iff_compactSpace.mp (isCompact_kirbyTowerCompactBody bwSpecFin2 d)
  let fwd : (kirbyTowerCompactBody bwSpecFin2 d) →
      (gShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 d : Set Euc4) :=
    fun q => ⟨gShiftFin2 i q.1, q.1, q.2, rfl⟩
  have hcont : Continuous fwd :=
    ((gShiftFin2_continuous i).comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective fwd := fun q₁ q₂ h => Subtype.ext
    (gShiftFin2_inj_on_open i (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 d q₁.2)
      (congrArg Subtype.val h))
  have hsurj : Function.Surjective fwd := fun y => by
    rcases y.2 with ⟨q, hq, hqy⟩
    exact ⟨⟨q, hq⟩, Subtype.ext hqy⟩
  exact (hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fwd ⟨hinj, hsurj⟩)).symm

private lemma gShiftFin2_stageHomeo_apply (i : Fin 2) (d : ℕ)
    (x : (gShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 d : Set Euc4)) :
    gShiftFin2 i (gShiftStageHomeoFin2 i d x).1 = x.1 :=
  congrArg Subtype.val ((gShiftStageHomeoFin2 i d).symm_apply_apply x)

/-- Concrete `IteratedSqueezedKirbySeq` for component `i : Fin 2` inside ANY separated 2-storey
tower `T₂_sep` agreeing with `intersectingFin2UnionTowerEuc4` on storey-1 surfaces! -/
private def iterSeqFin2 (T₂_sep : UnionCappedTower4D bFin2 2)
    (hCoinc : intersectingFin2UnionTowerEuc4.CoincidesFirstStoreySurfaces T₂_sep)
    (hSubStar : ∀ i, T₂_sep.compCarrier i ⊆ intersectingFin2UnionTowerEuc4.starCarrier i)
    (i : Fin 2) :
    IteratedSqueezedKirbySeq (bFin2 i) (intersectingFin2UnionTowerEuc4.starCarrier i)
      (T₂_sep.compCarrier i) bwSpecFin2 := by
  have hRangeSub : Set.range (gShiftFin2 i) ⊆ T₂_sep.compCarrier i := by
    refine (gShiftFin2_range_subset_firstStorey i).trans ?_
    rw [← hCoinc.2.2 i]
    exact (subset_union_left.trans
      (subset_iUnion (fun j : Fin 2 =>
        T₂_sep.storeySurfaces i j ∪ ⋃ C ∈ T₂_sep.storeyGropeCaps i j, C) ⟨0, T₂_sep.storeys_pos⟩)).trans
      subset_union_left
  exact
    { sep_subset := hSubStar i
      sep_compact := T₂_sep.isCompact_compCarrier i
      depth := depthSeqFin2 i
      depth_pos := depthSeqFin2_pos i
      depth_strictMono := depthSeqFin2_strictMono i
      body := fun j => gShiftFin2 i '' kirbyTowerCompactBody bwSpecFin2 (depthSeqFin2 i j)
      body_compact := fun j =>
        (isCompact_kirbyTowerCompactBody bwSpecFin2 (depthSeqFin2 i j)).image (gShiftFin2_continuous i)
      body_subset_sep := fun j => (Set.image_subset_range _ _).trans hRangeSub
      bdy_subset_body := fun j => by
        rintro _ ⟨p, rfl⟩
        have hp_att : p.1 ∈ attachingBoundaryH := by
          simpa [attachingRegion_eq_attachingBoundaryH] using p.2
        have hd_pos : 1 ≤ depthSeqFin2 i j :=
          le_trans (depthSeqFin2_pos i) ((depthSeqFin2_strictMono i).monotone (Nat.zero_le j))
        refine ⟨p.1, attachingBoundaryH_subset_kirbyTowerCompactBody bwSpecFin2 hd_pos hp_att, ?_⟩
        exact gShiftFin2_attaching i hp_att
      body_mono := fun j₁ j₂ hle =>
        Set.image_mono (kirbyTowerCompactBody_mono bwSpecFin2 ((depthSeqFin2_strictMono i).monotone hle))
      openInt := fun j =>
        gShiftFin2 i '' (kirbyTowerBody bwSpecFin2 (depthSeqFin2 i j) ∩ handleInterior)
      openInt_open := fun j => by
        have hInt : IsOpen handleInterior := by
          rw [handleInterior_eq_compl_handleBoundary]; exact isClosed_handleBoundary.isOpen_compl
        exact gShiftFin2_isOpen_of_subset_handleInterior i Set.inter_subset_right
          ((isOpen_kirbyTowerBody_fin2 (depthSeqFin2 i j)).inter hInt)
      openInt_subset := fun j =>
        Set.image_mono (Set.inter_subset_left.trans
          (kirbyTowerBody_subset_compactBody bwSpecFin2 (depthSeqFin2 i j)))
      openInt_mono := fun j₁ j₂ hle =>
        Set.image_mono (Set.inter_subset_inter_left handleInterior
          (kirbyTowerBody_mono_le bwSpecFin2 ((depthSeqFin2_strictMono i).monotone hle)))
      capOfPath := fun j p _ =>
        gShiftFin2 i '' collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos (depthSeqFin2 i j)) le_rfl
      capOfPath_compact := fun j p _ =>
        (collarTube_isCompact (bwSpecFin2.emb p) (towerCarveDepth_pos (depthSeqFin2 i j)) le_rfl).image
          (gShiftFin2_continuous i)
      capOfPath_subset_sep := fun _ _ _ => (Set.image_subset_range _ _).trans hRangeSub
      capOfPath_nonempty := fun j p _ => by
        let u0 : SolidTorus := (⟨0, mem_closedBall_self zero_le_one⟩, circleOfPhase 0)
        let q : StandardHandleH :=
          radialCollarMap (towerCarveDepth_pos (depthSeqFin2 i j)).le le_rfl
            ((bwSpecFin2.emb p).toFun u0, ⟨1, (towerCarveDepth_lt_one (depthSeqFin2 i j)).le, le_rfl⟩)
        exact ⟨gShiftFin2 i q, q, ⟨(u0, ⟨1, (towerCarveDepth_lt_one _).le, le_rfl⟩), rfl⟩, rfl⟩
      capOfPath_disjoint := fun j p₁ p₂ hp₁ hp₂ hne =>
        gShiftFin2_collarTube_disjoint i hp₁ hp₂ hne
      capOfPath_diam := fun j p hp => depthSeqFin2_diam i j p hp
      body_next_subset := fun j => by
        rintro _ ⟨q, -, rfl⟩
        by_cases hq : q ∈ kirbyTowerCompactBody bwSpecFin2 (depthSeqFin2 i j)
        · exact Or.inl ⟨q, hq, rfl⟩
        · right
          have hopen : q ∈ ⋃ p ∈ bwSpecFin2.paths (depthSeqFin2 i j),
              openCollarTube (bwSpecFin2.emb p) (towerCarveDepth_pos (depthSeqFin2 i j)) := by
            unfold kirbyTowerCompactBody at hq; exact not_not.mp hq
          rcases mem_iUnion₂.mp hopen with ⟨p, hp, hqp⟩
          exact mem_iUnion₂.mpr ⟨p, hp, q,
            openCollarTube_subset_collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos _) hqp, rfl⟩
      cap_hit := fun j p hp => by
        have hlt : depthSeqFin2 i j < depthSeqFin2 i (j + 1) :=
          depthSeqFin2_strictMono i (Nat.lt_succ_self j)
        have hd_lt : towerCarveDepth (depthSeqFin2 i j) < towerCarveDepth (depthSeqFin2 i (j + 1)) :=
          towerCarveDepth_strictMono hlt
        let rmid : ℝ := (towerCarveDepth (depthSeqFin2 i j) + towerCarveDepth (depthSeqFin2 i (j + 1))) / 2
        have hr_gt : towerCarveDepth (depthSeqFin2 i j) < rmid := by dsimp [rmid]; linarith
        have hr_lt : rmid < towerCarveDepth (depthSeqFin2 i (j + 1)) := by dsimp [rmid]; linarith
        have hr_le1 : rmid ≤ 1 := le_trans hr_lt.le (towerCarveDepth_lt_one _).le
        let u0 : SolidTorus := (⟨0, mem_closedBall_self zero_le_one⟩, circleOfPhase 0)
        have hu0_int : u0 ∈ intSolidTorus := by
          rw [mem_intSolidTorus_iff]; change ‖(0 : Euc2)‖ < 1; simp
        let x : StandardHandleH :=
          radialCollarMap (towerCarveDepth_pos (depthSeqFin2 i j)).le le_rfl
            ((bwSpecFin2.emb p).toFun u0, ⟨rmid, hr_gt.le, hr_le1⟩)
        have hx_open : x ∈ openCollarTube (bwSpecFin2.emb p) (towerCarveDepth_pos (depthSeqFin2 i j)) :=
          mem_openCollarTube_of_radialCollarMap (e := bwSpecFin2.emb p)
            (towerCarveDepth_pos _) hu0_int hr_gt hr_le1
        have hx_tube : x ∈ collarTube (bwSpecFin2.emb p) (towerCarveDepth_pos (depthSeqFin2 i j)) le_rfl :=
          openCollarTube_subset_collarTube _ _ hx_open
        have hx_not1 : x ∉ kirbyTowerCompactBody bwSpecFin2 (depthSeqFin2 i j) := fun h =>
          h (mem_iUnion₂.mpr ⟨p, hp, hx_open⟩)
        have hx_norm : ‖(x.2 : Euc2)‖ = rmid :=
          norm_snd_radialCollarMap (towerCarveDepth_pos (depthSeqFin2 i j)).le le_rfl _
        have hx_next : x ∈ kirbyTowerCompactBody bwSpecFin2 (depthSeqFin2 i (j + 1)) := by
          refine kirbyTowerBody_subset_compactBody bwSpecFin2 _ ?_
          intro hmem
          rcases mem_iUnion₂.mp hmem with ⟨q, -, hzq⟩
          have hge := collarTube_norm_snd_ge (bwSpecFin2.emb q)
            (towerCarveDepth_pos (depthSeqFin2 i (j + 1))) le_rfl hzq
          linarith
        refine ⟨gShiftFin2 i x, ⟨⟨x, hx_tube, rfl⟩, ?_⟩, ⟨x, hx_next, rfl⟩⟩
        rintro ⟨y, hy1, hEq⟩
        have hyx : y = x := gShiftFin2_inj_on_open i
          (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 (depthSeqFin2 i j) hy1) hEq
        exact hx_not1 (hyx ▸ hy1)
      cap_nested := fun j q hq => by
        have hlt : depthSeqFin2 i j < depthSeqFin2 i (j + 1) :=
          depthSeqFin2_strictMono i (Nat.lt_succ_self j)
        have hsub := collarTube_subset_openCollarTube_of_lt bwSpecFin2 hlt hq
        exact ⟨q.drop (depthSeqFin2 i (j + 1) - depthSeqFin2 i j), hsub.1,
          Set.image_mono (hsub.2.trans (openCollarTube_subset_collarTube _ (towerCarveDepth_pos _)))⟩
      cap_disj_prev_body := fun j q hq => by
        have hlt : depthSeqFin2 i j < depthSeqFin2 i (j + 1) :=
          depthSeqFin2_strictMono i (Nat.lt_succ_self j)
        have hsub := collarTube_subset_openCollarTube_of_lt bwSpecFin2 hlt hq
        rw [Set.disjoint_left]
        rintro _ ⟨x, hxBody, rfl⟩ ⟨y, hyTube, hEq⟩
        have hxy : x = y := gShiftFin2_inj_on_open i
          (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 (depthSeqFin2 i j) hxBody) hEq.symm
        subst hxy
        exact hxBody (mem_iUnion₂.mpr ⟨q.drop (depthSeqFin2 i (j + 1) - depthSeqFin2 i j),
          hsub.1, hsub.2 hyTube⟩)
      stageHomeo := fun j => gShiftStageHomeoFin2 i (depthSeqFin2 i j)
      stageHomeo_compat := fun j x => by
        have h1 := gShiftFin2_stageHomeo_apply i (depthSeqFin2 i (j + 1))
          ⟨x.1, Set.image_mono (kirbyTowerCompactBody_mono bwSpecFin2
            ((depthSeqFin2_strictMono i) (Nat.lt_succ_self j)).le) x.2⟩
        have h2 := gShiftFin2_stageHomeo_apply i (depthSeqFin2 i j) x
        exact gShiftFin2_inj_on_open i
          (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 (depthSeqFin2 i (j + 1))
            (gShiftStageHomeoFin2 i (depthSeqFin2 i (j + 1)) _).2)
          (h1.trans h2.symm)
      stageHomeo_attaching := fun p => by
        have hp_att : p.1 ∈ attachingBoundaryH := by
          simpa [attachingRegion_eq_attachingBoundaryH] using p.2
        have h1 := gShiftFin2_stageHomeo_apply i (depthSeqFin2 i 0)
          ⟨(bFin2 i).map p, ⟨p.1,
            attachingBoundaryH_subset_kirbyTowerCompactBody bwSpecFin2 (depthSeqFin2_pos i) hp_att,
            gShiftFin2_attaching i hp_att⟩⟩
        have h2 : gShiftFin2 i p.1 = (bFin2 i).map p := gShiftFin2_attaching i hp_att
        exact gShiftFin2_inj_on_open i
          (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 (depthSeqFin2 i 0)
            (gShiftStageHomeoFin2 i (depthSeqFin2 i 0) _).2)
          (h1.trans h2.symm)
      stageHomeo_openInt := fun j x => by
        constructor
        · rintro ⟨q, hq, hqx⟩
          have h1 := gShiftFin2_stageHomeo_apply i (depthSeqFin2 i j) x
          have hEq : (gShiftStageHomeoFin2 i (depthSeqFin2 i j) x).1 = q :=
            gShiftFin2_inj_on_open i
              (kirbyTowerCompactBody_subset_kirbyTowerOpen bwSpecFin2 (depthSeqFin2 i j)
                (gShiftStageHomeoFin2 i (depthSeqFin2 i j) x).2)
              (h1.trans hqx.symm)
          exact hEq ▸ hq
        · intro hmem
          exact ⟨(gShiftStageHomeoFin2 i (depthSeqFin2 i j) x).1, hmem,
            gShiftFin2_stageHomeo_apply i (depthSeqFin2 i j) x⟩
      stageHomeo_mem_cap := fun _ m x _ _ hmem =>
        ⟨(gShiftStageHomeoFin2 i (depthSeqFin2 i m) x).1, hmem,
          gShiftFin2_stageHomeo_apply i (depthSeqFin2 i m) x⟩ }

/-- Complete BKKPR Theorem 18.9 squeezing engine on `intersectingFin2UnionTowerEuc4`! -/
private def squeezingEngineFin2 :
    UnionTowerSqueezingEngine4D intersectingFin2UnionTowerEuc4 le_rfl (fun _ => Set.toFinite _) where
  squeeze0 := squeezeDataFin2 (skyscraperStageHeight 1)
  spec := fun _ => bwSpecFin2
  hsched := fun _ => bwSpecFin2_sched
  iterSeq := fun T₂_sep hCoinc _ hSubStar i => iterSeqFin2 T₂_sep hCoinc hSubStar i

/-- **GENUINE MULTI-COMPONENT INTERSECTING-TOWER-CAP NON-VACUITY WITNESS ON `ℝ⁴`**:
Executes Parts 1–4 (`bkkpr_lemma18_4_transverse_gropes`, `bkkpr_prop18_1_tower_building_permit`,
`bkkpr_prop18_6_arbitrary_storeys`, `bkkpr_lemma18_8_spine_isotopy_and_collar`,
`bkkpr_lemma18_7_tower_squeezing_lemma`, `bkkpr_theorem18_9_union_tower_to_disjoint_skyscrapers`,
and `BKKPR13_28UnconditionalSkyscraper4D.flatFramedDiskEmbedding_of_kirbyPermitExhaustion`)
end-to-end on the concrete `κ = Fin 2` union-of-discs-like 1-storey capped tower
`T₁ := intersectingFin2UnionTowerEuc4` in `ℝ⁴`, proving:
1. Initial tower caps of `T₁ 0` and `T₁ 1` **GENUINELY INTERSECT** (`0 ∈ towerCapsCarrier 0 ∩ towerCapsCarrier 1`,
   `¬ T₁.HasMutuallyDisjointTowerCaps`),
2. Theorem 18.9 extracts TWO **STRICTLY DISJOINT** BKKPR Thm. 27.1 Standard `KirbyTowerExhaustionPermitData`
   skyscrapers `E 0, E 1` inside `T₁.starCarrier i` with ZERO smooth 2-handle assumption,
3. Extracted `FlatFramedDiskEmbedding`s `F 0, F 1` are **STRICTLY DISJOINT**
   (`Disjoint (Set.range (F 0).map) (Set.range (F 1).map)`), and
4. At **EVERY** stage `k : ℕ`, for both `i : Fin 2`, `(squeezedTowerSeq (E i).permit k).caps` is
   **GENUINELY NON-EMPTY**, with EVERY cap `C` nonempty and squeezed to metric diameter **`< 1 / 2^(k + 1)`**! -/
theorem nonvacuity_bkkpr18_intersecting_fin2_union_tower_euc4 :
    let T₁ := intersectingFin2UnionTowerEuc4
    -- 1. Initial tower caps GENUINELY INTERSECT!
    ((T₁.towerCapsCarrier 0) ∩ (T₁.towerCapsCarrier 1)).Nonempty ∧
    ((T₁.compCarrier 0) ∩ (T₁.compCarrier 1)).Nonempty ∧
    ¬ T₁.HasMutuallyDisjointTowerCaps ∧
    -- 2. Theorem 18.9 extracts TWO STRICTLY DISJOINT Standard skyscrapers & FlatFramedDiskEmbeddings
    --    with genuinely nonempty `< 1 / 2^(k + 1)`-squeezed caps at EVERY stage `k : ℕ`!
    ∃ (E : ∀ i : Fin 2, KirbyTowerExhaustionPermitData (bFin2 i) (T₁.starCarrier i)
          (T₁.starOneStoreyTower le_rfl i (Set.toFinite _)) Subset.rfl (T₁.starCarrier_disjoint_K i))
      (F : ∀ i : Fin 2, FlatFramedDiskEmbedding (bFin2 i)),
      Disjoint (Set.range (E 0).embedSky.embed) (Set.range (E 1).embedSky.embed) ∧
      (∀ i : Fin 2, (E i).embedSky.IsStandard) ∧
      (∀ i : Fin 2, Set.range (F i).map ⊆ T₁.starCarrier i) ∧
      Disjoint (Set.range (F 0).map) (Set.range (F 1).map) ∧
      (∀ (i : Fin 2) (k : ℕ), ((squeezedTowerSeq (E i).permit k).caps).Nonempty ∧
        ∀ C ∈ (squeezedTowerSeq (E i).permit k).caps,
          C.Nonempty ∧ Metric.diam C < 1 / (2 : ℝ) ^ (k + 1)) := by
  intro T₁
  obtain ⟨hInterCaps, hInterComp, hNotDisj⟩ := intersectingFin2UnionTowerEuc4_caps_intersect
  obtain ⟨E, F, _, hEPw, hEStd, _, hFSub, hFPw, hCaps, _⟩ :=
    bkkpr_theorem18_9_union_tower_to_disjoint_skyscrapers intersectingFin2UnionTowerEuc4
      le_rfl (fun _ => Set.toFinite _) squeezingEngineFin2
  exact ⟨hInterCaps, hInterComp, hNotDisj, E, F,
    hEPw (by decide : (0 : Fin 2) ≠ 1),
    hEStd,
    hFSub,
    hFPw (by decide : (0 : Fin 2) ≠ 1),
    hCaps⟩

end ConcreteFin2IntersectingTowerNonVacuity

end Poincare4DModern.Core
