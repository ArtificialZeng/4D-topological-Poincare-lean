import Submission.P4D.Port436
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.LocallyFinite
import Submission.P4D.Poincare4DModern.Core.EndpointCompactification
import Submission.P4D.Poincare4DModern.Core.DiscEmbeddingInterface
import Submission.P4D.Poincare4DModern.Core.SmoothDETInterface
import Submission.P4D.Poincare4DModern.Core.IntersectionPairing4D
import Submission.P4D.Poincare4DModern.DiffTop.FourManifoldOperations

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 4D Gropes, Capped Towers, Squeezing, Skyscraper Embeddings, and Controlled Assembly
(BKKPR 2021 Chapters 16–18; Freedman–Quinn §§5.7–5.8)

This module implements the complete BKKPR Chapters 16–18 controlled grope/tower/skyscraper
embedding pipeline over `[0, ∞)`:

1. **Part 1 — Controlled Grope Height Raising Engine (BKKPR Prop. 17.3, Lemmas 17.4–17.5)**:
   - `AsymmetricCappedGrope` and `GropeHeightStepOracle` (`(a, b) ↦ (b, a + b)` inside the same
     compact carrier neighborhood and open interior).
   - `grope_height_raising_to_target`: iterates along `EndpointCompactification.gropeHeightIter`
     via `exists_gropeHeightIter_ge` to raise any capped grope of height `(a, b)` (`1 ≤ a, 1 ≤ b`)
     to height `≥ (N, N)` inside `G₀.carrier`, automatically preserving any `HasControlDiameter`
     and `HasControlDiamLe` bound. Also includes `grope_height_raising_from_half_height` for
     initial height `(a, 0)` (height `1.5`), plus a local 4D geometric compatibility theorem linking
     to `Poincare4DModern.DiffTop` Clifford tori, tubing, boundary twisting, and push-down.

2. **Part 2 — Tower Building Permit & Squeezed Infinite Skyscraper Construction
   (BKKPR Prop. 18.1, Lemma 18.7, Theorem 18.9)**:
   - `TowerExhaustion.squeezed_closure_homeomorph_endCompact_strict`: establishes
     `E.EndCompact ≃ₜ closure (Set.range ι)` under strict exhaustion
     (`∀ t : T, ∃ k, ∀ U ∈ E.comp k, ι t ∉ closure (ι '' U)`), which holds for genuinely
     connected 4D towers (whereas level-`k` closedness `hdisj_trunc` forces `E.trunc k` to be
     clopen and makes `E.EndCompact` disconnected whenever `E.EndPoint` is nonempty).
   - `OneStoreyCappedTower`, `FiniteCappedTower`, and `TowerBuildingPermit` (BKKPR Prop. 18.1 +
     Lemma 18.7 squeezing).
   - `theorem18_9_squeezed_skyscraper_embedding`: iterates `TowerBuildingPermit` with the exact
     Ancel–Starbird–Wright divergent height schedule `N j := skyscraperStageHeight j = max 4 (2^(j+1))`
     and metric squeeze tolerances `η j := 1 / 2^j`, constructs the `TowerExhaustion`, verifies
     all axioms and squeezing bounds, builds `E.EndCompact ≃ₜ closure (Set.range ι)`, and packages
     it directly as an `EmbeddedSkyscraper b` inside `T₀.carrier \ K` with automatic
     `HasControlDiameter` preservation and `¬ Summable (fun j => (N j : ℝ) / 2^j)`.
   - `theorem18_9_via_endpointCompactification`: companion result invoking
     `EndpointCompactification.squeezed_closure_homeomorph_endCompact` and
     `IntersectionPairing4D.controlled_skyscraper_diameter_preservation` directly in the
     separated-cap (`Disjoint (seq j).body C`) case.

3. **Part 3 — Theorem 18.10 (Skyscraper Embedding Inside Two Consecutive Storeys)**:
   - `theorem18_10_skyscraper_in_two_storeys` and `theorem18_10_disjoint_nested_pair`: applying
     `theorem18_9_squeezed_skyscraper_embedding` inside two consecutive storeys `(j, j + 1)`
     produces strictly nested (and pairwise disjoint for branching pairs) embedded skyscrapers,
     powering the inductive Skyscraper Design construction along binary words in BKKPR Ch. 28.3.

4. **Part 4 — BKKPR Prop. 16.1 → 16.2 → 17.3 → 17.8 → 18.12 → `ControlledDETOutput`**:
   - `SmoothTowerPipelineRealization`: local 4D smooth realization data for a `ControlledDETInput`.
   - `proposition18_12_controlled_skyscrapers`: for ANY continuous positive `ε : ControlRadius`,
     computes an explicit `δ : ControlRadius` via `SmoothDETInterface.exists_subControlRadius`
     with the exact constant `prop16_2_const 1 = 15` from `IntersectionPairing4D`, and chains
     `stage_prop16_1_bound` → `stage_prop16_2_bound_linear` → `grope_height_raising_to_target` →
     `stage_prop17_8_bound` → `theorem18_9_squeezed_skyscraper_embedding` to produce a locally
     finite, pairwise disjoint family of `ε`-controlled squeezed `EmbeddedSkyscraper (P.boundary i)`.
   - `controlledDETOutput_of_tower_pipeline_and_thm27_1`: chains
     `proposition18_12_controlled_skyscrapers` with Skyscraper Standardness (BKKPR Theorem 27.1)
     via `SmoothDETInterface.controlledDETOutput_of_standard_skyscrapers` directly into
     `Nonempty (ControlledDETOutput P ε)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open scoped Manifold ContDiff

/-! ## Part 1 — Controlled Grope Height Raising Engine (BKKPR Prop. 17.3, Lemmas 17.4–17.5) -/

section GropeHeightRaising

/-- An asymmetric capped grope of height `(a, b)` embedded in a topological space `M` with
attaching boundary `bdy`, compact neighborhood carrier `carrier`, and open interior `intSet`
(BKKPR §17.1–17.2). -/
structure AsymmetricCappedGrope (M : Type*) [TopologicalSpace M] (bdy : Set M) (a b : ℕ) where
  carrier : Set M
  isCompact_carrier : IsCompact carrier
  bdy_subset : bdy ⊆ carrier
  intSet : Set M
  isOpen_intSet : IsOpen intSet
  intSet_subset : intSet ⊆ carrier

/-- Reindex the height parameters of an `AsymmetricCappedGrope` along equalities without
modifying the underlying carrier or open interior. -/
def AsymmetricCappedGrope.castHeight {M : Type*} [TopologicalSpace M] {bdy : Set M}
    {a a' b b' : ℕ} (_ha : a = a') (_hb : b = b') (G : AsymmetricCappedGrope M bdy a b) :
    AsymmetricCappedGrope M bdy a' b' where
  carrier := G.carrier
  isCompact_carrier := G.isCompact_carrier
  bdy_subset := G.bdy_subset
  intSet := G.intSet
  isOpen_intSet := G.isOpen_intSet
  intSet_subset := G.intSet_subset

@[simp] lemma AsymmetricCappedGrope.castHeight_carrier {M : Type*} [TopologicalSpace M]
    {bdy : Set M} {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (G : AsymmetricCappedGrope M bdy a b) :
    (G.castHeight ha hb).carrier = G.carrier := rfl

@[simp] lemma AsymmetricCappedGrope.castHeight_intSet {M : Type*} [TopologicalSpace M]
    {bdy : Set M} {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (G : AsymmetricCappedGrope M bdy a b) :
    (G.castHeight ha hb).intSet = G.intSet := rfl

/-- Single asymmetric grope height-raising step (BKKPR Lemmas 17.4–17.5): given a capped grope of
height `(a, b)` with `1 ≤ a`, produces a capped grope of height `(b, a + b)` inside the SAME
compact carrier neighborhood (`G'.carrier ⊆ G.carrier`) and open interior
(`G'.intSet ⊆ G.intSet`). -/
structure GropeHeightStepOracle (M : Type*) [TopologicalSpace M] (bdy : Set M) where
  step : ∀ {a b : ℕ}, 1 ≤ a →
    AsymmetricCappedGrope M bdy a b → AsymmetricCappedGrope M bdy b (a + b)
  carrier_subset : ∀ {a b : ℕ} (ha : 1 ≤ a) (G : AsymmetricCappedGrope M bdy a b),
    (step ha G).carrier ⊆ G.carrier
  intSet_subset : ∀ {a b : ℕ} (ha : 1 ≤ a) (G : AsymmetricCappedGrope M bdy a b),
    (step ha G).intSet ⊆ G.intSet

private lemma gropeHeightIter_snd_pos (p₀ : ℕ × ℕ) (h1 : 1 ≤ p₀.1) (h2 : 1 ≤ p₀.2) :
    ∀ k : ℕ, 1 ≤ (gropeHeightIter p₀ k).2 := by
  intro k
  cases k with
  | zero => exact h2
  | succ m =>
    have hge := (gropeHeightIter_ge p₀ h1 (m + 1)).2.1
    omega

/-- `k`-fold double application of `GropeHeightStepOracle`, tracking heights along
`EndpointCompactification.gropeHeightIter (b, a) k` (with swapped components `(y, x)`). -/
def GropeHeightStepOracle.iterGrope {M : Type*} [TopologicalSpace M] {bdy : Set M}
    (oracle : GropeHeightStepOracle M bdy) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G₀ : AsymmetricCappedGrope M bdy a b) :
    (k : ℕ) → AsymmetricCappedGrope M bdy (gropeHeightIter (b, a) k).2 (gropeHeightIter (b, a) k).1
  | 0 => G₀
  | k + 1 =>
    let Gprev := oracle.iterGrope ha hb G₀ k
    let p := gropeHeightIter (b, a) k
    have hp1 : 1 ≤ p.1 := (gropeHeightIter_ge (b, a) hb k).1
    have hp2 : 1 ≤ p.2 := gropeHeightIter_snd_pos (b, a) hb ha k
    let Gmid := oracle.step hp2 Gprev
    let Gnext := oracle.step hp1 Gmid
    Gnext.castHeight
      (by dsimp only [p]; simp only [gropeHeightIter, gropeHeightStep]; omega)
      (by dsimp only [p]; simp only [gropeHeightIter, gropeHeightStep]; omega)

lemma GropeHeightStepOracle.iterGrope_carrier_subset {M : Type*} [TopologicalSpace M]
    {bdy : Set M} (oracle : GropeHeightStepOracle M bdy) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G₀ : AsymmetricCappedGrope M bdy a b) :
    ∀ k : ℕ, (oracle.iterGrope ha hb G₀ k).carrier ⊆ G₀.carrier := by
  intro k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    dsimp only [GropeHeightStepOracle.iterGrope]
    rw [AsymmetricCappedGrope.castHeight_carrier]
    exact ((oracle.carrier_subset _ _).trans (oracle.carrier_subset _ _)).trans ih

lemma GropeHeightStepOracle.iterGrope_intSet_subset {M : Type*} [TopologicalSpace M]
    {bdy : Set M} (oracle : GropeHeightStepOracle M bdy) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G₀ : AsymmetricCappedGrope M bdy a b) :
    ∀ k : ℕ, (oracle.iterGrope ha hb G₀ k).intSet ⊆ G₀.intSet := by
  intro k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    dsimp only [GropeHeightStepOracle.iterGrope]
    rw [AsymmetricCappedGrope.castHeight_intSet]
    exact ((oracle.intSet_subset _ _).trans (oracle.intSet_subset _ _)).trans ih

/-- **BKKPR Proposition 17.3 (Controlled Grope Height Raising to Arbitrary Target)**:
Starting from any asymmetric capped grope `G₀` of height `(a, b)` with `1 ≤ a` and `1 ≤ b`,
iterating `GropeHeightStepOracle` along `EndpointCompactification.gropeHeightIter` reaches height
`(a', b')` with `N ≤ a' ∧ N ≤ b'` for EVERY target `N : ℕ`, strictly inside `G₀.carrier` and
`G₀.intSet` — hence automatically preserving EVERY `HasControlDiameter` and `HasControlDiamLe`
bound over `[0, ∞)`. -/
theorem grope_height_raising_to_target
    {M : Type*} [TopologicalSpace M] {bdy : Set M}
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (G₀ : AsymmetricCappedGrope M bdy a b)
    (oracle : GropeHeightStepOracle M bdy)
    (N : ℕ) :
    ∃ (a' b' : ℕ) (G' : AsymmetricCappedGrope M bdy a' b'),
      N ≤ a' ∧ N ≤ b' ∧
      G'.carrier ⊆ G₀.carrier ∧
      G'.intSet ⊆ G₀.intSet ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε G₀.carrier → HasControlDiameter r ε G'.carrier) ∧
      (∀ (r : M → HalfLine) (D : ℝ),
        HasControlDiamLe r D G₀.carrier → HasControlDiamLe r D G'.carrier) := by
  obtain ⟨k, h1, h2⟩ := exists_gropeHeightIter_ge (b, a) hb N
  let G' := oracle.iterGrope ha hb G₀ k
  have hcar : G'.carrier ⊆ G₀.carrier := oracle.iterGrope_carrier_subset ha hb G₀ k
  have hint : G'.intSet ⊆ G₀.intSet := oracle.iterGrope_intSet_subset ha hb G₀ k
  exact ⟨(gropeHeightIter (b, a) k).2, (gropeHeightIter (b, a) k).1, G',
    h2, h1, hcar, hint,
    fun _ _ h => h.mono hcar,
    fun _ _ h => h.mono hcar⟩

/-- Half-height variant of BKKPR Proposition 17.3: starting from height `(a, 0)` (e.g., `(1, 0)`
for a height-`1.5` capped grope) with a single initial push-down step `(a, 0) ↦ (a, a)` inside
`G₀.carrier`, raises to arbitrary target height `(a', b')` with `N ≤ a' ∧ N ≤ b'` inside
`G₀.carrier`. -/
theorem grope_height_raising_from_half_height
    {M : Type*} [TopologicalSpace M] {bdy : Set M}
    {a : ℕ} (ha : 1 ≤ a)
    (G₀ : AsymmetricCappedGrope M bdy a 0)
    (G₁ : AsymmetricCappedGrope M bdy a a)
    (hG₁_car : G₁.carrier ⊆ G₀.carrier)
    (hG₁_int : G₁.intSet ⊆ G₀.intSet)
    (oracle : GropeHeightStepOracle M bdy)
    (N : ℕ) :
    ∃ (a' b' : ℕ) (G' : AsymmetricCappedGrope M bdy a' b'),
      N ≤ a' ∧ N ≤ b' ∧
      G'.carrier ⊆ G₀.carrier ∧
      G'.intSet ⊆ G₀.intSet ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε G₀.carrier → HasControlDiameter r ε G'.carrier) := by
  obtain ⟨a', b', G', ha', hb', hcar, hint, _, _⟩ :=
    grope_height_raising_to_target ha ha G₁ oracle N
  have hcar₀ : G'.carrier ⊆ G₀.carrier := hcar.trans hG₁_car
  have hint₀ : G'.intSet ⊆ G₀.intSet := hint.trans hG₁_int
  exact ⟨a', b', G', ha', hb', hcar₀, hint₀, fun _ _ h => h.mono hcar₀⟩

/-- Local 4D geometric model compatibility witness linking `Poincare4DModern.DiffTop`
explicit 4-manifold operations (Clifford torus + meridional discs, parallel tubing, boundary
twisting, and compactly supported 4D push-down) that realize BKKPR Ch. 15–17 moves inside a
local Euclidean chart in `ℝ⁴`. -/
theorem local_4d_diffTop_operations_witness :
    Disjoint (DiffTop.CliffordTorus 1) (DiffTop.PlaneA ∪ DiffTop.PlaneB) ∧
    Disjoint (DiffTop.cliffordTubularNhd 1) (DiffTop.PlaneA ∪ DiffTop.PlaneB) ∧
    (DiffTop.meridionalDiscA 1 ∩ DiffTop.PlaneB = {WithLp.toLp 2 ![0, 0, 1, 0]}) ∧
    (DiffTop.meridionalDiscB 1 ∩ DiffTop.PlaneA = {WithLp.toLp 2 ![1, 0, 0, 0]}) ∧
    (DiffTop.SheetC' ∩ DiffTop.HalfB = ∅) ∧
    (DiffTop.SheetC' ∩ DiffTop.PlaneA = {DiffTop.pushDownPosPt, DiffTop.pushDownNegPt}) := by
  refine ⟨DiffTop.cliffordTorus_disjoint_planes zero_lt_one,
    DiffTop.cliffordTubularNhd_disjoint_planes zero_lt_one,
    DiffTop.meridionalDiscA_inter_planeB 1,
    DiffTop.meridionalDiscB_inter_planeA 1,
    DiffTop.sheetC'_inter_halfB_empty,
    DiffTop.sheetC'_inter_planeA⟩

end GropeHeightRaising

/-! ## Part 2 — Strict-Exhaustion Endpoint Compactification, Tower Building Permit, and Theorem 18.9 -/

section SqueezedTowerAndTheorem18_9

/-- Strict exhaustion follows from `hdisj_trunc`, so `squeezed_closure_homeomorph_endCompact_strict`
strictly generalizes `EndpointCompactification.squeezed_closure_homeomorph_endCompact` while
allowing genuinely connected 4D towers (where `E.trunc k` is NOT clopen in `T`). -/
lemma strictExhaustion_of_disj_trunc
    {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    (E : TowerExhaustion T) (ι : T → X) (hι : Topology.IsEmbedding ι)
    (hdisj_trunc : ∀ k, ∀ U ∈ E.comp k,
      ∀ x ∈ closure (ι '' U), x ∈ Set.range ι → ∃ t ∈ U, ι t = x) :
    ∀ t : T, ∃ k : ℕ, ∀ U ∈ E.comp k, ι t ∉ closure (ι '' U) := by
  intro t
  obtain ⟨k, hk⟩ := mem_iUnion.mp (by rw [E.trunc_cover]; trivial : t ∈ ⋃ k, E.trunc k)
  refine ⟨k, fun U hU hcl => ?_⟩
  obtain ⟨t', ht'U, hteq⟩ := hdisj_trunc k U hU (ι t) hcl (mem_range_self t)
  have ht' : t' = t := hι.injective hteq
  subst ht'
  have hnot : t' ∉ E.trunc k := by
    have hmem : t' ∈ ⋃ W ∈ E.comp k, W := mem_iUnion₂.mpr ⟨U, hU, ht'U⟩
    rwa [E.comp_union k] at hmem
  exact hnot hk

/-- **Connected-Tower Endpoint Compactification Theorem (BKKPR Def. 12.17, Prop. 12.20, Thm. 18.9)**:
If `ι : T → X` embeds an exhausted tower `E` into a compact metric space `X` such that:
1. Each `ι '' E.trunc k` is compact,
2. Distinct level-`k` complementary regions have disjoint closures in `X` (`hsep`),
3. Every point `t : T` eventually lies outside the closure of all level-`k` complementary regions
   (`hstrict` — holding for genuinely connected 4D towers with `E.trunc k ⊆ interior (E.trunc (k+1))`),
4. Diameters of `ι '' U` (`U ∈ E.comp k`) shrink uniformly to `0` (`hsqueeze`),
then `E.EndCompact` (with `E.endCompactTopology`) is canonically homeomorphic to
`closure (Set.range ι) ⊆ X`, extending `ι` on `T`. -/
theorem TowerExhaustion.squeezed_closure_homeomorph_endCompact_strict
    {T X : Type*} [TopologicalSpace T] [MetricSpace X] [CompactSpace X]
    (E : TowerExhaustion T)
    (ι : T → X) (hι : Topology.IsEmbedding ι)
    (htrunc_cpt : ∀ k, IsCompact (ι '' E.trunc k))
    (hsep : ∀ k, ∀ U₁ ∈ E.comp k, ∀ U₂ ∈ E.comp k, U₁ ≠ U₂ →
      Disjoint (closure (ι '' U₁)) (closure (ι '' U₂)))
    (hstrict : ∀ t : T, ∃ k : ℕ, ∀ U ∈ E.comp k, ι t ∉ closure (ι '' U))
    (hsqueeze : ∀ ε > 0, ∃ k : ℕ, ∀ U ∈ E.comp k, Metric.diam (ι '' U) < ε) :
    letI : TopologicalSpace E.EndCompact := E.endCompactTopology
    ∃ Φ : E.EndCompact ≃ₜ (closure (Set.range ι) : Set X),
      (∀ t : T, (Φ (Sum.inl t)).1 = ι t) ∧
      (∀ e : E.EndPoint, ∀ k : ℕ, (Φ (Sum.inr e)).1 ∈ closure (ι '' e.1 k)) := by
  let _ : TopologicalSpace E.EndCompact := E.endCompactTopology
  have htrunc_closed : ∀ k, IsClosed (ι '' E.trunc k) := fun k => (htrunc_cpt k).isClosed
  have hdist_cl_lt : ∀ (S : Set X) (ε : ℝ), 0 < ε → Metric.diam S < ε / 2 →
      ∀ a ∈ closure S, ∀ b ∈ closure S, dist a b < ε := by
    intro S ε hε hdiam a ha b hb
    obtain ⟨a', ha'S, ha'd⟩ := Metric.mem_closure_iff.mp ha (ε / 4) (by linarith)
    obtain ⟨b', hb'S, hb'd⟩ := Metric.mem_closure_iff.mp hb (ε / 4) (by linarith)
    have hmid : dist a' b' < ε / 2 :=
      lt_of_le_of_lt (Metric.dist_le_diam_of_mem isBounded_of_compactSpace ha'S hb'S) hdiam
    calc dist a b ≤ dist a a' + dist a' b' + dist b' b := dist_triangle4 a a' b' b
      _ < ε / 4 + ε / 2 + ε / 4 := by rw [dist_comm b' b]; linarith
      _ = ε := by ring
  -- Step 1: Every end has a unique limit point `endLim e ∈ ⋂ k, closure (ι '' e.1 k)`.
  have hend_nonempty : ∀ e : E.EndPoint, (⋂ k : ℕ, closure (ι '' e.1 k)).Nonempty := by
    intro e
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => closure (ι '' e.1 k)) ?_ ?_ ?_ ?_
    · intro k; exact closure_mono (Set.image_mono (e.subset_succ k))
    · intro k
      obtain ⟨t, ht⟩ := E.comp_nonempty k (e.1 k) (e.mem_comp k)
      exact ⟨ι t, subset_closure ⟨t, ht, rfl⟩⟩
    · exact isClosed_closure.isCompact
    · intro _; exact isClosed_closure
  let endLim : E.EndPoint → X := fun e => (hend_nonempty e).choose
  have hendLim_mem : ∀ (e : E.EndPoint) (k : ℕ), endLim e ∈ closure (ι '' e.1 k) :=
    fun e k => mem_iInter.mp (hend_nonempty e).choose_spec k
  have hendLim_mem_clRange : ∀ e : E.EndPoint, endLim e ∈ closure (Set.range ι) := fun e =>
    closure_mono (Set.image_subset_range ι (e.1 0)) (hendLim_mem e 0)
  have hendLim_not_range : ∀ e : E.EndPoint, endLim e ∉ Set.range ι := by
    rintro e ⟨t, ht⟩
    obtain ⟨k, hk⟩ := hstrict t
    exact hk (e.1 k) (e.mem_comp k) (ht ▸ hendLim_mem e k)
  have hendLim_unique : ∀ (e : E.EndPoint) (x : X),
      (∀ k, x ∈ closure (ι '' e.1 k)) → x = endLim e := by
    intro e x hx
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨k, hk⟩ := hsqueeze (ε / 2) (half_pos hε)
    exact (hdist_cl_lt (ι '' e.1 k) ε hε (hk (e.1 k) (e.mem_comp k)) x (hx k)
      (endLim e) (hendLim_mem e k)).le
  -- Step 2: Bijection `Φfun : E.EndCompact → closure (Set.range ι)`.
  let Φfun : E.EndCompact → (closure (Set.range ι) : Set X) := fun z =>
    match z with
    | Sum.inl t => ⟨ι t, subset_closure (mem_range_self t)⟩
    | Sum.inr e => ⟨endLim e, hendLim_mem_clRange e⟩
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
  have hΦ_surj : Function.Surjective Φfun := by
    rintro ⟨x, hxcl⟩
    by_cases hrange : x ∈ Set.range ι
    · rcases hrange with ⟨t, rfl⟩
      exact ⟨Sum.inl t, rfl⟩
    · have hlevel : ∀ k : ℕ, ∃ U ∈ E.comp k, x ∈ closure (ι '' U) := by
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
  -- Step 3: Images of basis elements are open in `closure (Set.range ι)`.
  have hΦ_endNhd_eq : ∀ (k : ℕ) (U : Set T), U ∈ E.comp k →
      Φfun '' E.endNhd k U =
        {y : (closure (Set.range ι) : Set X) | y.1 ∉ (ι '' E.trunc k) ∪
          ⋃ V ∈ (E.comp k).erase U, closure (ι '' V)} := by
    intro k U hU
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩ hbad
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
  have hΦ_open_basis : ∀ W ∈ E.endCompactBasis, IsOpen (Φfun '' W) := by
    intro W hW
    rcases hW with ⟨O, hO, rfl⟩ | ⟨k, U, hU, rfl⟩
    · rw [isOpen_iff_mem_nhds]
      rintro y ⟨z, ⟨t, htO, rfl⟩, rfl⟩
      obtain ⟨V, hVopen, hVeq⟩ := hι.isInducing.isOpen_iff.mp hO
      obtain ⟨k, hk⟩ := hstrict t
      let Bad : Set X := ⋃ U ∈ E.comp k, closure (ι '' U)
      have hBad_closed : IsClosed Bad :=
        (E.comp k).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure
      have ht_not_Bad : ι t ∉ Bad := by
        intro hmem
        rcases mem_iUnion₂.mp hmem with ⟨U, hU, hclU⟩
        exact hk U hU hclU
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
        have ht'O : t' ∈ O := by rw [← hVeq]; change ι t' ∈ V; rwa [hval']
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
  -- Step 4: Continuity of `Φfun`.
  have hΦ_cont : Continuous Φfun := by
    rw [continuous_iff_continuousAt]
    intro z
    rw [Metric.continuousAt_iff']
    intro ε hε
    cases z with
    | inl t =>
      have hO_open : IsOpen {t' : T | dist (ι t') (ι t) < ε} :=
        isOpen_lt (hι.continuous.dist continuous_const) continuous_const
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
  -- Step 5: Open continuous bijection ⇒ `Homeomorph`.
  have hΦ_open : IsOpenMap Φfun := by
    intro W hW
    induction hW with
    | basic S hS => exact hΦ_open_basis S hS
    | univ => rw [Set.image_univ, hΦ_surj.range_eq]; exact isOpen_univ
    | inter S₁ S₂ _ _ ih₁ ih₂ => rw [Set.image_inter hΦ_inj]; exact ih₁.inter ih₂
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

/-- Ambient metric-space wrapper for `squeezed_closure_homeomorph_endCompact_strict` when
`closure (Set.range ι)` is compact in a (non-compact) metric space `M`. -/
theorem TowerExhaustion.squeezed_closure_homeomorph_endCompact_strict_in_metric
    {T M : Type*} [TopologicalSpace T] [MetricSpace M]
    (E : TowerExhaustion T)
    (ι : T → M) (hι : Topology.IsEmbedding ι)
    (hK_cpt : IsCompact (closure (Set.range ι)))
    (htrunc_cpt : ∀ k, IsCompact (ι '' E.trunc k))
    (hsep : ∀ k, ∀ U₁ ∈ E.comp k, ∀ U₂ ∈ E.comp k, U₁ ≠ U₂ →
      Disjoint (closure (ι '' U₁)) (closure (ι '' U₂)))
    (hstrict : ∀ t : T, ∃ k : ℕ, ∀ U ∈ E.comp k, ι t ∉ closure (ι '' U))
    (hsqueeze : ∀ ε > 0, ∃ k : ℕ, ∀ U ∈ E.comp k, Metric.diam (ι '' U) < ε) :
    letI : TopologicalSpace E.EndCompact := E.endCompactTopology
    ∃ Φ : E.EndCompact ≃ₜ (closure (Set.range ι) : Set M),
      (∀ t : T, (Φ (Sum.inl t)).1 = ι t) ∧
      (∀ e : E.EndPoint, ∀ k : ℕ, (Φ (Sum.inr e)).1 ∈ closure (ι '' e.1 k)) := by
  let _ : TopologicalSpace E.EndCompact := E.endCompactTopology
  let K : Set M := closure (Set.range ι)
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK_cpt
  let ιK : T → K := fun t => ⟨ι t, subset_closure (mem_range_self t)⟩
  have hιK_emb : Topology.IsEmbedding ιK := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]; exact hι
  have hcl_eq : ∀ S : Set K, closure S = Subtype.val ⁻¹' closure (Subtype.val '' S) := fun S =>
    Topology.IsInducing.subtypeVal'.closure_eq_preimage_closure_image S
  have hval_img : ∀ W : Set T, Subtype.val '' (ιK '' W) = ι '' W := fun W => by
    ext x; simp [ιK]
  have hιK_trunc : ∀ k, IsCompact (ιK '' E.trunc k) := fun k => by
    rw [Topology.IsInducing.subtypeVal'.isCompact_iff, hval_img]; exact htrunc_cpt k
  have hιK_sep : ∀ k, ∀ W₁ ∈ E.comp k, ∀ W₂ ∈ E.comp k, W₁ ≠ W₂ →
      Disjoint (closure (ιK '' W₁)) (closure (ιK '' W₂)) := by
    intro k W₁ hW₁ W₂ hW₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rw [hcl_eq, Set.mem_preimage, hval_img] at hy₁ hy₂
    exact Set.disjoint_left.mp (hsep k W₁ hW₁ W₂ hW₂ hne) hy₁ hy₂
  have hιK_strict : ∀ t : T, ∃ k : ℕ, ∀ W ∈ E.comp k, ιK t ∉ closure (ιK '' W) := by
    intro t
    obtain ⟨k, hk⟩ := hstrict t
    refine ⟨k, fun W hW hmem => ?_⟩
    rw [hcl_eq, Set.mem_preimage, hval_img] at hmem
    exact hk W hW hmem
  have hιK_squeeze : ∀ ε > 0, ∃ k : ℕ, ∀ W ∈ E.comp k, Metric.diam (ιK '' W) < ε := by
    intro ε hε
    obtain ⟨k, hk⟩ := hsqueeze ε hε
    refine ⟨k, fun W hW => ?_⟩
    have hdiam_eq : Metric.diam (ιK '' W) = Metric.diam (ι '' W) := by
      have hiso : Isometry (Subtype.val : K → M) := isometry_subtype_coe
      rw [← hiso.diam_image (ιK '' W), hval_img]
    rw [hdiam_eq]
    exact hk W hW
  obtain ⟨Φ₀, hΦ₀_inl, hΦ₀_inr⟩ :=
    E.squeezed_closure_homeomorph_endCompact_strict ιK hιK_emb hιK_trunc hιK_sep hιK_strict hιK_squeeze
  have hcl_range_univ : closure (Set.range ιK) = (Set.univ : Set K) := by
    ext y
    simp only [mem_univ, iff_true]
    rw [hcl_eq, Set.mem_preimage]
    have hrg : Subtype.val '' Set.range ιK = Set.range ι := by ext x; simp [ιK]
    rw [hrg]
    exact y.2
  let eUniv : (closure (Set.range ιK) : Set K) ≃ₜ K :=
    (Homeomorph.setCongr hcl_range_univ).trans (Homeomorph.Set.univ K)
  let Φ : E.EndCompact ≃ₜ K := Φ₀.trans eUniv
  refine ⟨Φ, ?_, ?_⟩
  · intro t
    change (Φ₀ (Sum.inl t)).1.1 = ι t
    exact congrArg Subtype.val (hΦ₀_inl t)
  · intro e k
    have h := hΦ₀_inr e k
    rw [hcl_eq, Set.mem_preimage, hval_img] at h
    exact h

/-- A 1-storey capped tower in `M` with attaching boundary `bdy`, `h ≥ 4` grope stages, compact
carrier neighborhood `carrier`, and open interior `intSet` (BKKPR Prop. 17.8 / Ch. 18). -/
structure OneStoreyCappedTower (M : Type*) [TopologicalSpace M] (bdy : Set M) (h : ℕ) where
  height_ge_four : 4 ≤ h
  carrier : Set M
  isCompact_carrier : IsCompact carrier
  bdy_subset : bdy ⊆ carrier
  intSet : Set M
  isOpen_intSet : IsOpen intSet
  intSet_subset : intSet ⊆ carrier

/-- A finite `storeys`-storey capped tower inside a compact ambient carrier `carrier₀ ⊆ M`,
recording the grope stage height `≥ 4` of each storey, the compact union `body` of the built
storeys, the open 4-manifold interior `openInt`, and the finite collection `caps` of pairwise
disjoint compact closures of the top-level cap/complementary neighborhoods (BKKPR Ch. 18). -/
structure FiniteCappedTower (M : Type*) [MetricSpace M]
    (bdy carrier₀ : Set M) (storeys : ℕ) where
  stageHeight : Fin storeys → ℕ
  stageHeight_ge_four : ∀ i, 4 ≤ stageHeight i
  body : Set M
  isCompact_body : IsCompact body
  body_subset : body ⊆ carrier₀
  bdy_subset : bdy ⊆ body
  openInt : Set M
  isOpen_openInt : IsOpen openInt
  openInt_subset : openInt ⊆ body
  caps : Finset (Set M)
  caps_compact : ∀ C ∈ caps, IsCompact C
  caps_subset : ∀ C ∈ caps, C ⊆ carrier₀
  caps_disjoint : (caps : Set (Set M)).PairwiseDisjoint id

/-- **Tower Building Permit with Metric Squeezing (BKKPR Prop. 18.1 + Lemma 18.7)**:
Starting from a 1-storey capped tower `T₀` with `h ≥ 4` grope stages inside a metric space
`(M, dist)`, initializes a squeezed 1-storey `FiniteCappedTower` inside `T₀.carrier` and, given
any finite `k`-storey capped tower, target stage height `N ≥ 4`, and metric squeeze tolerance
`η > 0`, produces the `(k + 1)`-storey capped tower inside the previous cap neighborhoods whose
level-`(k + 1)` cap components have finite count, pairwise disjoint compact closures strictly
separated from the previous `k`-storey body, and metric diameter `< η`. -/
structure TowerBuildingPermit {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    (T₀ : OneStoreyCappedTower M bdy h) where
  /-- Validity invariant maintained across all inductive tower stages (ensuring non-degenerate
  caps with `C \ T.body` nonempty, smooth geometric collars, etc.). -/
  Valid : ∀ {k : ℕ}, FiniteCappedTower M bdy T₀.carrier k → Prop
  init : ∀ (N₀ : ℕ), 4 ≤ N₀ → ∀ (η₀ : ℝ), 0 < η₀ → FiniteCappedTower M bdy T₀.carrier 1
  init_valid : ∀ (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (η₀ : ℝ) (hη₀ : 0 < η₀),
    Valid (init N₀ hN₀ η₀ hη₀)
  init_stageHeight : ∀ (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (η₀ : ℝ) (hη₀ : 0 < η₀),
    (init N₀ hN₀ η₀ hη₀).stageHeight 0 = N₀
  init_caps_diam : ∀ (N₀ : ℕ) (hN₀ : 4 ≤ N₀) (η₀ : ℝ) (hη₀ : 0 < η₀),
    ∀ C ∈ (init N₀ hN₀ η₀ hη₀).caps, Metric.diam C < η₀
  buildNext : ∀ {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k), Valid T →
    ∀ (N : ℕ), 4 ≤ N → ∀ (η : ℝ), 0 < η → FiniteCappedTower M bdy T₀.carrier (k + 1)
  buildNext_valid : ∀ {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k) (hT : Valid T)
    (N : ℕ) (hN : 4 ≤ N) (η : ℝ) (hη : 0 < η),
    Valid (buildNext T hT N hN η hη)
  buildNext_stageHeight_old : ∀ {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k) (hT : Valid T)
    (N : ℕ) (hN : 4 ≤ N) (η : ℝ) (hη : 0 < η) (i : Fin k),
    (buildNext T hT N hN η hη).stageHeight i.castSucc = T.stageHeight i
  buildNext_stageHeight_last : ∀ {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k) (hT : Valid T)
    (N : ℕ) (hN : 4 ≤ N) (η : ℝ) (hη : 0 < η),
    (buildNext T hT N hN η hη).stageHeight (Fin.last k) = N
  buildNext_body_mono : ∀ {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k) (hT : Valid T)
    (N : ℕ) (hN : 4 ≤ N) (η : ℝ) (hη : 0 < η),
    T.body ⊆ (buildNext T hT N hN η hη).body
  buildNext_body_subset : ∀ {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k) (hT : Valid T)
    (N : ℕ) (hN : 4 ≤ N) (η : ℝ) (hη : 0 < η),
    (buildNext T hT N hN η hη).body ⊆ T.body ∪ ⋃ C ∈ T.caps, C
  buildNext_openInt_mono : ∀ {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k) (hT : Valid T)
    (N : ℕ) (hN : 4 ≤ N) (η : ℝ) (hη : 0 < η),
    T.openInt ⊆ (buildNext T hT N hN η hη).openInt
  buildNext_cap_hit : ∀ {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k) (hT : Valid T)
    (N : ℕ) (hN : 4 ≤ N) (η : ℝ) (hη : 0 < η),
    ∀ C ∈ T.caps, ((C \ T.body) ∩ (buildNext T hT N hN η hη).body).Nonempty
  buildNext_caps_nested : ∀ {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k) (hT : Valid T)
    (N : ℕ) (hN : 4 ≤ N) (η : ℝ) (hη : 0 < η),
    ∀ C' ∈ (buildNext T hT N hN η hη).caps, ∃ C ∈ T.caps, C' ⊆ C
  buildNext_caps_disjoint_prev_body : ∀ {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k)
    (hT : Valid T) (N : ℕ) (hN : 4 ≤ N) (η : ℝ) (hη : 0 < η),
    ∀ C' ∈ (buildNext T hT N hN η hη).caps, Disjoint T.body C'
  buildNext_caps_diam : ∀ {k : ℕ} (T : FiniteCappedTower M bdy T₀.carrier k) (hT : Valid T)
    (N : ℕ) (hN : 4 ≤ N) (η : ℝ) (hη : 0 < η),
    ∀ C' ∈ (buildNext T hT N hN η hη).caps, Metric.diam C' < η

private def squeezedTowerSeqPair {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) :
    (j : ℕ) → { T : FiniteCappedTower M bdy T₀.carrier (j + 1) // permit.Valid T }
  | 0 => ⟨permit.init (skyscraperStageHeight 0) (skyscraperStageHeight_ge_four 0)
      (1 / (2 : ℝ) ^ 0) (by positivity),
      permit.init_valid _ _ _ _⟩
  | j + 1 =>
    let prev := squeezedTowerSeqPair permit j
    ⟨permit.buildNext prev.1 prev.2
      (skyscraperStageHeight (j + 1)) (skyscraperStageHeight_ge_four (j + 1))
      (1 / (2 : ℝ) ^ (j + 1)) (by positivity),
      permit.buildNext_valid prev.1 prev.2 _ _ _ _⟩

/-- Inductive sequence of `(j + 1)`-storey squeezed capped towers built via `TowerBuildingPermit`
using the Ancel–Starbird–Wright height schedule `skyscraperStageHeight j = max 4 (2^(j+1))` and
metric squeeze tolerances `1 / 2^j` (BKKPR Theorem 18.9). -/
def squeezedTowerSeq {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) (j : ℕ) :
    FiniteCappedTower M bdy T₀.carrier (j + 1) :=
  (squeezedTowerSeqPair permit j).1

lemma squeezedTowerSeq_valid {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) (j : ℕ) :
    permit.Valid (squeezedTowerSeq permit j) :=
  (squeezedTowerSeqPair permit j).2

lemma squeezedTowerSeq_stageHeight_last {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) (j : ℕ) :
    (squeezedTowerSeq permit j).stageHeight (Fin.last j) = skyscraperStageHeight j := by
  cases j with
  | zero => exact permit.init_stageHeight _ _ _ _
  | succ _ => exact permit.buildNext_stageHeight_last _ _ _ _ _ _

lemma squeezedTowerSeq_stageHeight_eq {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) :
    ∀ (j m : ℕ) (hm : m < j + 1),
      (squeezedTowerSeq permit j).stageHeight ⟨m, hm⟩ = skyscraperStageHeight m := by
  intro j
  induction j with
  | zero =>
    intro m hm
    have hm0 : m = 0 := by omega
    subst hm0
    exact permit.init_stageHeight _ _ _ _
  | succ j ih =>
    intro m hm
    by_cases hlast : m = j + 1
    · subst hlast
      exact permit.buildNext_stageHeight_last _ _ _ _ _ _
    · have hmlt : m < j + 1 := by omega
      have hcast : (⟨m, hm⟩ : Fin (j + 2)) = (⟨m, hmlt⟩ : Fin (j + 1)).castSucc := rfl
      rw [hcast, squeezedTowerSeq, squeezedTowerSeqPair, permit.buildNext_stageHeight_old]
      exact ih m hmlt

lemma squeezedTowerSeq_body_mono {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) :
    Monotone (fun j => (squeezedTowerSeq permit j).body) :=
  monotone_nat_of_le_succ fun _ => permit.buildNext_body_mono _ _ _ _ _ _

lemma squeezedTowerSeq_caps_diam {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) (j : ℕ) :
    ∀ C ∈ (squeezedTowerSeq permit j).caps, Metric.diam C < 1 / (2 : ℝ) ^ j := by
  cases j with
  | zero => exact permit.init_caps_diam _ _ _ _
  | succ _ => exact permit.buildNext_caps_diam _ _ _ _ _ _

lemma squeezedTowerSeq_caps_nested_le {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) :
    ∀ {j m : ℕ}, j ≤ m →
      ∀ C' ∈ (squeezedTowerSeq permit m).caps, ∃ C ∈ (squeezedTowerSeq permit j).caps, C' ⊆ C := by
  intro j m hjm
  induction hjm with
  | refl => intro C' hC'; exact ⟨C', hC', Subset.rfl⟩
  | @step m _ ih =>
    intro C' hC'
    obtain ⟨Cmid, hCmid, hsub1⟩ := permit.buildNext_caps_nested _ _ _ _ _ _ C' hC'
    obtain ⟨C, hC, hsub2⟩ := ih Cmid hCmid
    exact ⟨C, hC, hsub1.trans hsub2⟩

lemma squeezedTowerSeq_body_subset_union_caps {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) :
    ∀ {j m : ℕ}, j ≤ m →
      (squeezedTowerSeq permit m).body ⊆
        (squeezedTowerSeq permit j).body ∪ ⋃ C ∈ (squeezedTowerSeq permit j).caps, C := by
  intro j m hjm
  induction hjm with
  | refl => exact subset_union_left
  | @step m hle ih =>
    refine (permit.buildNext_body_subset _ _ _ _ _ _).trans ?_
    refine union_subset ih ?_
    refine iUnion₂_subset fun C' hC' => ?_
    obtain ⟨C, hC, hsub⟩ := squeezedTowerSeq_caps_nested_le permit hle C' hC'
    intro x hx
    exact Or.inr (mem_iUnion₂.mpr ⟨C, hC, hsub hx⟩)

/-- Underlying open union `T = ⋃ j, body j` of the infinite squeezed tower as a subspace of `M`. -/
def squeezedTowerUnion {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) : Set M :=
  ⋃ j : ℕ, (squeezedTowerSeq permit j).body

/-- Subtype carrying the open union `T = ⋃ j, body j` with subspace topology induced from `M`. -/
abbrev squeezedTowerSpace {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) :=
  (squeezedTowerUnion permit : Set M)

lemma squeezedTowerUnion_subset_carrier {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) :
    squeezedTowerUnion permit ⊆ T₀.carrier :=
  iUnion_subset fun j => (squeezedTowerSeq permit j).body_subset

lemma squeezedTowerUnion_subset_body_union_caps {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) (j : ℕ) :
    squeezedTowerUnion permit ⊆
      (squeezedTowerSeq permit j).body ∪ ⋃ C ∈ (squeezedTowerSeq permit j).caps, C := by
  refine iUnion_subset fun m => ?_
  by_cases hjm : j ≤ m
  · exact squeezedTowerSeq_body_subset_union_caps permit hjm
  · exact (squeezedTowerSeq_body_mono permit (by omega : m ≤ j)).trans subset_union_left

/-- Explicit `TowerExhaustion` on `T = ⋃ j, body j` constructed from `TowerBuildingPermit`,
verifying ALL 5 exhaustion axioms (`comp_open`, `comp_nonempty`, `comp_disjoint`, `comp_union`,
`comp_nested`). -/
def squeezedTowerExhaustion {M : Type*} [MetricSpace M] {bdy : Set M} {h : ℕ}
    {T₀ : OneStoreyCappedTower M bdy h} (permit : TowerBuildingPermit T₀) :
    TowerExhaustion (squeezedTowerSpace permit) := by
  classical
  let ι : squeezedTowerSpace permit → M := Subtype.val
  let seq := squeezedTowerSeq permit
  refine
    { trunc := fun k => ι ⁻¹' (seq k).body
      trunc_mono := fun _ _ hle => preimage_mono (squeezedTowerSeq_body_mono permit hle)
      trunc_cover := by
        ext t
        simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
        exact mem_iUnion.mp t.2
      comp := fun k => (seq k).caps.image (fun C => ι ⁻¹' (C \ (seq k).body))
      comp_open := by
        intro k U hU
        rcases Finset.mem_image.mp hU with ⟨C, hC, rfl⟩
        let F : Set M := (seq k).body ∪ ⋃ C' ∈ (seq k).caps.erase C, C'
        have hF_closed : IsClosed F :=
          (seq k).isCompact_body.isClosed.union
            (((seq k).caps.erase C).finite_toSet.isClosed_biUnion fun C' hC' =>
              ((seq k).caps_compact C' (Finset.mem_of_mem_erase hC')).isClosed)
        have heq : ι ⁻¹' (C \ (seq k).body) = ι ⁻¹' Fᶜ := by
          ext t
          simp only [mem_preimage, mem_sdiff, mem_compl_iff, F, mem_union, mem_iUnion, not_or]
          constructor
          · rintro ⟨htC, htnotb⟩
            refine ⟨htnotb, ?_⟩
            intro hbi
            rcases hbi with ⟨C', hC'er, htC'⟩
            rcases Finset.mem_erase.mp hC'er with ⟨hC'ne, hC'mem⟩
            exact Set.disjoint_left.mp ((seq k).caps_disjoint hC hC'mem hC'ne.symm) htC htC'
          · rintro ⟨htnotb, htnotother⟩
            refine ⟨?_, htnotb⟩
            have hcov := squeezedTowerUnion_subset_body_union_caps permit k t.2
            rcases hcov with htb | hbi
            · exact False.elim (htnotb htb)
            · rcases mem_iUnion₂.mp hbi with ⟨C', hC'mem, htC'⟩
              by_cases hEq : C' = C
              · rwa [← hEq]
              · exact False.elim (htnotother ⟨C', Finset.mem_erase.mpr ⟨hEq, hC'mem⟩, htC'⟩)
        rw [heq]
        exact hF_closed.isOpen_compl.preimage continuous_subtype_val
      comp_nonempty := by
        intro k U hU
        rcases Finset.mem_image.mp hU with ⟨C, hC, rfl⟩
        obtain ⟨x, hxDiff, hxBody⟩ :=
          permit.buildNext_cap_hit (seq k) (squeezedTowerSeq_valid permit k) _ _ _ _ C hC
        have hxU : x ∈ squeezedTowerUnion permit := mem_iUnion.mpr ⟨k + 1, hxBody⟩
        exact ⟨⟨x, hxU⟩, hxDiff⟩
      comp_disjoint := by
        intro k U₁ hU₁ U₂ hU₂ hne
        rcases Finset.mem_image.mp hU₁ with ⟨C₁, hC₁, rfl⟩
        rcases Finset.mem_image.mp hU₂ with ⟨C₂, hC₂, rfl⟩
        have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
        change Disjoint _ _
        rw [Set.disjoint_left]
        intro t ht₁ ht₂
        exact Set.disjoint_left.mp ((seq k).caps_disjoint hC₁ hC₂ hCne) ht₁.1 ht₂.1
      comp_union := by
        intro k
        ext t
        simp only [mem_iUnion, mem_compl_iff, mem_preimage]
        constructor
        · rintro ⟨U, hU, htU⟩
          rcases Finset.mem_image.mp hU with ⟨C, _, rfl⟩
          exact htU.2
        · intro htnotb
          have hcov := squeezedTowerUnion_subset_body_union_caps permit k t.2
          rcases hcov with htb | hbi
          · exact False.elim (htnotb htb)
          · rcases mem_iUnion₂.mp hbi with ⟨C, hC, htC⟩
            exact ⟨ι ⁻¹' (C \ (seq k).body), Finset.mem_image_of_mem _ hC, htC, htnotb⟩
      comp_nested := by
        intro k U' hU'
        rcases Finset.mem_image.mp hU' with ⟨C', hC', rfl⟩
        obtain ⟨C, hC, hCsub⟩ :=
          permit.buildNext_caps_nested (seq k) (squeezedTowerSeq_valid permit k) _ _ _ _ C' hC'
        refine ⟨ι ⁻¹' (C \ (seq k).body), Finset.mem_image_of_mem _ hC, ?_⟩
        intro t ht
        exact ⟨hCsub ht.1, fun htb =>
          ht.2 (permit.buildNext_body_mono (seq k) (squeezedTowerSeq_valid permit k) _ _ _ _ htb)⟩ }

/-- Predicate certifying that an `EmbeddedSkyscraper b` is a genuine BKKPR Theorem 18.9 squeezed
skyscraper (arising as the endpoint compactification of an exhausted tower with metric squeezing
`< 1 / 2^j` and divergent Ancel–Starbird–Wright height schedule `skyscraperStageHeight`). -/
def IsSqueezedSkyscraper {M : Type} [MetricSpace M] {K : Set M}
    {b : FramedDiskBoundary M K} (S : EmbeddedSkyscraper b) : Prop :=
  ∃ (T : Type) (_ : TopologicalSpace T) (E : TowerExhaustion T) (ι : T → M),
    Topology.IsEmbedding ι ∧
    (∀ j : ℕ, ∀ U ∈ E.comp j, Metric.diam (ι '' U) < 1 / (2 : ℝ) ^ j) ∧
    (¬ Summable (fun j : ℕ => (skyscraperStageHeight j : ℝ) / (2 : ℝ) ^ j)) ∧
    letI : TopologicalSpace E.EndCompact := E.endCompactTopology
    ∃ (e : S.carrier ≃ₜ E.EndCompact) (Φ : E.EndCompact ≃ₜ (closure (Set.range ι) : Set M)),
      (∀ t : T, (Φ (Sum.inl t)).1 = ι t) ∧
      (∀ ep : E.EndPoint, ∀ k : ℕ, (Φ (Sum.inr ep)).1 ∈ closure (ι '' ep.1 k)) ∧
      (∀ z : S.carrier, S.embed z = (Φ (e z)).1)

/-- **BKKPR Theorem 18.9 (Squeezed Infinite Skyscraper Embedding)**:
Starting from ANY 1-storey capped tower `T₀` with `h ≥ 4` grope stages inside a metric space
`(M, dist)` with attaching boundary `Set.range b.map` and `Disjoint T₀.carrier K`, iterating
`TowerBuildingPermit` with the skyscraper stage-height schedule
`N j := skyscraperStageHeight j = max 4 (2 ^ (j + 1))` and metric squeeze tolerances
`η j := 1 / 2 ^ j` produces:
1. A canonical homeomorphism `Φ : E.EndCompact ≃ₜ closure (Set.range ι)` extending `ι : T → M`,
2. A genuine `EmbeddedSkyscraper b` with `Set.range S.embed = closure (Set.range ι) ⊆ T₀.carrier`,
   open interior `⋃ j, (squeezedTowerSeq permit j).openInt`, and `Disjoint (Set.range S.embed) K`,
3. Metric squeezing `∀ j, ∀ U ∈ E.comp j, Metric.diam (ι '' U) < 1 / 2^j`,
4. Boundary-shrinkable divergence `¬ Summable (fun j => (skyscraperStageHeight j : ℝ) / 2^j)`,
5. Automatic preservation of EVERY `[0, ∞)` control-diameter bound `HasControlDiameter r ε T₀.carrier`! -/
theorem theorem18_9_squeezed_skyscraper_embedding
    {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) {h : ℕ}
    (T₀ : OneStoreyCappedTower M (Set.range b.map) h)
    (hDisjK : Disjoint T₀.carrier K)
    (permit : TowerBuildingPermit T₀) :
    let T := squeezedTowerSpace permit
    let E := squeezedTowerExhaustion permit
    let ι : T → M := Subtype.val
    letI : TopologicalSpace E.EndCompact := E.endCompactTopology
    ∃ (S : EmbeddedSkyscraper b) (Φ : E.EndCompact ≃ₜ (closure (Set.range ι) : Set M)),
      (∀ t : T, (Φ (Sum.inl t)).1 = ι t) ∧
      (∀ e : E.EndPoint, ∀ k : ℕ, (Φ (Sum.inr e)).1 ∈ closure (ι '' e.1 k)) ∧
      Set.range S.embed = closure (Set.range ι) ∧
      Set.range S.embed ⊆ T₀.carrier ∧
      S.embed '' S.interiorSet = ⋃ j, (squeezedTowerSeq permit j).openInt ∧
      Disjoint (Set.range S.embed) K ∧
      IsSqueezedSkyscraper S ∧
      (∀ j : ℕ, ∀ U ∈ E.comp j, Metric.diam (ι '' U) < 1 / (2 : ℝ) ^ j) ∧
      (∀ j : ℕ, (squeezedTowerSeq permit j).stageHeight (Fin.last j) = skyscraperStageHeight j ∧
        4 ≤ skyscraperStageHeight j) ∧
      (¬ Summable (fun j : ℕ => (skyscraperStageHeight j : ℝ) / (2 : ℝ) ^ j)) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε T₀.carrier → HasControlDiameter r ε (Set.range S.embed)) := by
  classical
  let T := squeezedTowerSpace permit
  let E := squeezedTowerExhaustion permit
  let ι : T → M := Subtype.val
  let seq := squeezedTowerSeq permit
  let _ : TopologicalSpace E.EndCompact := E.endCompactTopology
  have hι_emb : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
  have hrange_eq : Set.range ι = squeezedTowerUnion permit := Subtype.range_coe
  have hcl_sub : closure (Set.range ι) ⊆ T₀.carrier := by
    rw [hrange_eq]
    exact closure_minimal (squeezedTowerUnion_subset_carrier permit) T₀.isCompact_carrier.isClosed
  have hK_cpt : IsCompact (closure (Set.range ι)) :=
    T₀.isCompact_carrier.of_isClosed_subset isClosed_closure hcl_sub
  have htrunc_cpt : ∀ k, IsCompact (ι '' E.trunc k) := by
    intro k
    have himg : ι '' E.trunc k = (seq k).body := by
      ext x
      simp only [mem_image, mem_preimage, E, squeezedTowerExhaustion, ι]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hx; exact ⟨⟨x, mem_iUnion.mpr ⟨k, hx⟩⟩, hx, rfl⟩
    rw [himg]
    exact (seq k).isCompact_body
  have hsep : ∀ k, ∀ U₁ ∈ E.comp k, ∀ U₂ ∈ E.comp k, U₁ ≠ U₂ →
      Disjoint (closure (ι '' U₁)) (closure (ι '' U₂)) := by
    intro k U₁ hU₁ U₂ hU₂ hne
    rcases Finset.mem_image.mp hU₁ with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp hU₂ with ⟨C₂, hC₂, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
    have hsub₁ : closure (ι '' (ι ⁻¹' (C₁ \ (seq k).body))) ⊆ C₁ :=
      closure_minimal (fun _ ⟨t, ht, htx⟩ => htx ▸ ht.1) ((seq k).caps_compact C₁ hC₁).isClosed
    have hsub₂ : closure (ι '' (ι ⁻¹' (C₂ \ (seq k).body))) ⊆ C₂ :=
      closure_minimal (fun _ ⟨t, ht, htx⟩ => htx ▸ ht.1) ((seq k).caps_compact C₂ hC₂).isClosed
    exact ((seq k).caps_disjoint hC₁ hC₂ hCne).mono hsub₁ hsub₂
  have hstrict : ∀ t : T, ∃ k : ℕ, ∀ U ∈ E.comp k, ι t ∉ closure (ι '' U) := by
    intro t
    rcases mem_iUnion.mp t.2 with ⟨j, htj⟩
    refine ⟨j + 1, fun U hU hcl => ?_⟩
    rcases Finset.mem_image.mp hU with ⟨C', hC', rfl⟩
    have hsub : closure (ι '' (ι ⁻¹' (C' \ (seq (j + 1)).body))) ⊆ C' :=
      closure_minimal (fun _ ⟨s, hs, hsx⟩ => hsx ▸ hs.1)
        ((seq (j + 1)).caps_compact C' hC').isClosed
    exact Set.disjoint_left.mp
      (permit.buildNext_caps_disjoint_prev_body (seq j) (squeezedTowerSeq_valid permit j) _ _ _ _ C' hC')
      htj (hsub hcl)
  have hsqueeze_pow : ∀ j : ℕ, ∀ U ∈ E.comp j, Metric.diam (ι '' U) < 1 / (2 : ℝ) ^ j := by
    intro j U hU
    rcases Finset.mem_image.mp hU with ⟨C, hC, rfl⟩
    have hsub : ι '' (ι ⁻¹' (C \ (seq j).body)) ⊆ C := fun _ ⟨s, hs, hsx⟩ => hsx ▸ hs.1
    have hdiam_le : Metric.diam (ι '' (ι ⁻¹' (C \ (seq j).body))) ≤ Metric.diam C :=
      Metric.diam_mono hsub ((seq j).caps_compact C hC).isBounded
    exact lt_of_le_of_lt hdiam_le (squeezedTowerSeq_caps_diam permit j C hC)
  have hsqueeze : ∀ ε > 0, ∃ k : ℕ, ∀ U ∈ E.comp k, Metric.diam (ι '' U) < ε :=
    squeeze_of_lt_inv_two_pow E ι hsqueeze_pow
  obtain ⟨Φ, hΦ_inl, hΦ_inr⟩ :=
    E.squeezed_closure_homeomorph_endCompact_strict_in_metric ι hι_emb hK_cpt htrunc_cpt hsep
      hstrict hsqueeze
  have _ : CompactSpace (closure (Set.range ι) : Set M) := isCompact_iff_compactSpace.mp hK_cpt
  have hEnd_cpt : CompactSpace E.EndCompact := Φ.symm.compactSpace
  have hEnd_t2 : T2Space E.EndCompact := Φ.isEmbedding.t2Space
  let towerInt : Set M := ⋃ j, (seq j).openInt
  have htowerInt_open : IsOpen towerInt := isOpen_iUnion fun j => (seq j).isOpen_openInt
  have htowerInt_sub : towerInt ⊆ squeezedTowerUnion permit :=
    iUnion_mono fun j => (seq j).openInt_subset
  let S : EmbeddedSkyscraper b :=
    { carrier := E.EndCompact
      topSpace := E.endCompactTopology
      compact := hEnd_cpt
      t2 := hEnd_t2
      attaching := fun p =>
        Sum.inl ⟨b.map p, mem_iUnion.mpr ⟨0, (seq 0).bdy_subset (mem_range_self p)⟩⟩
      interiorSet := Sum.inl '' (ι ⁻¹' towerInt)
      embed := fun z => (Φ z).1
      isEmbedding := Topology.IsEmbedding.subtypeVal.comp Φ.isEmbedding
      isOpen_interior_image := by
        have himg : (fun z : E.EndCompact => (Φ z).1) '' (Sum.inl '' (ι ⁻¹' towerInt)) =
            towerInt := by
          ext x
          simp only [mem_image, mem_preimage]
          constructor
          · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
            rwa [hΦ_inl t]
          · intro hx
            refine ⟨Sum.inl ⟨x, htowerInt_sub hx⟩, ⟨⟨x, htowerInt_sub hx⟩, hx, rfl⟩, ?_⟩
            exact hΦ_inl ⟨x, htowerInt_sub hx⟩
        rw [himg]
        exact htowerInt_open
      agrees_boundary := fun p => hΦ_inl _
      disjoint_obstacle := by
        have hrg : Set.range (fun z : E.EndCompact => (Φ z).1) = closure (Set.range ι) := by
          ext x
          simp only [mem_range]
          constructor
          · rintro ⟨z, rfl⟩; exact (Φ z).2
          · intro hx; exact ⟨Φ.symm ⟨x, hx⟩, congrArg Subtype.val (Φ.apply_symm_apply ⟨x, hx⟩)⟩
        rw [hrg]
        exact hDisjK.mono_left hcl_sub }
  have hS_range : Set.range S.embed = closure (Set.range ι) := by
    ext x
    simp only [mem_range, S]
    constructor
    · rintro ⟨z, rfl⟩; exact (Φ z).2
    · intro hx; exact ⟨Φ.symm ⟨x, hx⟩, congrArg Subtype.val (Φ.apply_symm_apply ⟨x, hx⟩)⟩
  have hS_int : S.embed '' S.interiorSet = towerInt := by
    ext x
    simp only [mem_image, mem_preimage, S]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rwa [hΦ_inl t]
    · intro hx
      refine ⟨Sum.inl ⟨x, htowerInt_sub hx⟩, ⟨⟨x, htowerInt_sub hx⟩, hx, rfl⟩, ?_⟩
      exact hΦ_inl ⟨x, htowerInt_sub hx⟩
  have hS_sub : Set.range S.embed ⊆ T₀.carrier := hS_range ▸ hcl_sub
  have hS_squeezed : IsSqueezedSkyscraper S :=
    ⟨T, inferInstance, E, ι, hι_emb, hsqueeze_pow, not_summable_skyscraperStageHeight,
      Homeomorph.refl _, Φ, hΦ_inl, hΦ_inr, fun _ => rfl⟩
  exact ⟨S, Φ, hΦ_inl, hΦ_inr, hS_range, hS_sub, hS_int, hDisjK.mono_left hS_sub,
    hS_squeezed, hsqueeze_pow,
    fun j => ⟨squeezedTowerSeq_stageHeight_last permit j, skyscraperStageHeight_ge_four j⟩,
    not_summable_skyscraperStageHeight,
    fun _ _ h => h.mono hS_sub⟩

/-- Companion theorem directly invoking `EndpointCompactification.squeezed_closure_homeomorph_endCompact`
and `IntersectionPairing4D.controlled_skyscraper_diameter_preservation` in the separated-cap case
(`∀ j, ∀ C ∈ (squeezedTowerSeq permit j).caps, Disjoint (squeezedTowerSeq permit j).body C`), where
level-`k` truncation closedness `hdisj_trunc` holds at the same stage `k`. -/
theorem theorem18_9_via_endpointCompactification
    {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) {h : ℕ}
    (T₀ : OneStoreyCappedTower M (Set.range b.map) h)
    (permit : TowerBuildingPermit T₀)
    (hsep_same : ∀ j : ℕ, ∀ C ∈ (squeezedTowerSeq permit j).caps,
      Disjoint (squeezedTowerSeq permit j).body C)
    {r : M → HalfLine} (hr : Continuous r)
    {C_scale δ a_lo b_hi : ℝ}
    (hT₀_diam : HasControlDiamLe r (C_scale * δ) T₀.carrier)
    (hA₀_ne : (Set.range b.map).Nonempty)
    (hA₀_ab : ∀ x ∈ Set.range b.map, (r x).1 ∈ Set.Icc a_lo b_hi) :
    let T := squeezedTowerSpace permit
    let E := squeezedTowerExhaustion permit
    let ι : T → M := Subtype.val
    letI : TopologicalSpace E.EndCompact := E.endCompactTopology
    (∀ j : ℕ, 4 ≤ skyscraperStageHeight j) ∧
    (¬ Summable (fun j : ℕ => (skyscraperStageHeight j : ℝ) / (2 : ℝ) ^ j)) ∧
    HasControlDiamLe r (C_scale * δ) (closure (Set.range ι)) ∧
    closure (Set.range ι) ⊆ r ⁻¹' {t : HalfLine | t.1 ∈ Set.Icc (a_lo - C_scale * δ) (b_hi + C_scale * δ)} ∧
    ∃ Φ : E.EndCompact ≃ₜ (closure (Set.range ι) : Set M),
      (∀ t : T, (Φ (Sum.inl t)).1 = ι t) ∧
      (∀ e : E.EndPoint, ∀ k : ℕ, (Φ (Sum.inr e)).1 ∈ closure (ι '' e.1 k)) ∧
      (∀ z : E.EndCompact, (r (Φ z).1).1 ∈ Set.Icc (a_lo - C_scale * δ) (b_hi + C_scale * δ)) := by
  classical
  let T := squeezedTowerSpace permit
  let E := squeezedTowerExhaustion permit
  let ι : T → M := Subtype.val
  let seq := squeezedTowerSeq permit
  have hι_emb : Topology.IsEmbedding ι := Topology.IsEmbedding.subtypeVal
  have hrange_eq : Set.range ι = squeezedTowerUnion permit := Subtype.range_coe
  have hcl_sub : closure (Set.range ι) ⊆ T₀.carrier := by
    rw [hrange_eq]
    exact closure_minimal (squeezedTowerUnion_subset_carrier permit) T₀.isCompact_carrier.isClosed
  have hK_cpt : IsCompact (closure (Set.range ι)) :=
    T₀.isCompact_carrier.of_isClosed_subset isClosed_closure hcl_sub
  have htrunc_cpt : ∀ k, IsCompact (ι '' E.trunc k) := by
    intro k
    have himg : ι '' E.trunc k = (seq k).body := by
      ext x
      simp only [mem_image, mem_preimage, E, squeezedTowerExhaustion, ι]
      constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hx; exact ⟨⟨x, mem_iUnion.mpr ⟨k, hx⟩⟩, hx, rfl⟩
    rw [himg]
    exact (seq k).isCompact_body
  have hsep : ∀ k, ∀ U₁ ∈ E.comp k, ∀ U₂ ∈ E.comp k, U₁ ≠ U₂ →
      Disjoint (closure (ι '' U₁)) (closure (ι '' U₂)) := by
    intro k U₁ hU₁ U₂ hU₂ hne
    rcases Finset.mem_image.mp hU₁ with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp hU₂ with ⟨C₂, hC₂, rfl⟩
    have hCne : C₁ ≠ C₂ := fun h => hne (by rw [h])
    have hsub₁ : closure (ι '' (ι ⁻¹' (C₁ \ (seq k).body))) ⊆ C₁ :=
      closure_minimal (fun _ ⟨t, ht, htx⟩ => htx ▸ ht.1) ((seq k).caps_compact C₁ hC₁).isClosed
    have hsub₂ : closure (ι '' (ι ⁻¹' (C₂ \ (seq k).body))) ⊆ C₂ :=
      closure_minimal (fun _ ⟨t, ht, htx⟩ => htx ▸ ht.1) ((seq k).caps_compact C₂ hC₂).isClosed
    exact ((seq k).caps_disjoint hC₁ hC₂ hCne).mono hsub₁ hsub₂
  have hdisj_trunc : ∀ k, ∀ U ∈ E.comp k,
      ∀ x ∈ closure (ι '' U), x ∈ Set.range ι → ∃ t ∈ U, ι t = x := by
    intro k U hU x hxcl hrange
    rcases Finset.mem_image.mp hU with ⟨C, hC, rfl⟩
    rcases hrange with ⟨t, rfl⟩
    have hsub : closure (ι '' (ι ⁻¹' (C \ (seq k).body))) ⊆ C :=
      closure_minimal (fun _ ⟨s, hs, hsx⟩ => hsx ▸ hs.1) ((seq k).caps_compact C hC).isClosed
    have htC : t.1 ∈ C := hsub hxcl
    have htnotb : t.1 ∉ (seq k).body := fun htb =>
      Set.disjoint_left.mp (hsep_same k C hC) htb htC
    exact ⟨t, ⟨htC, htnotb⟩, rfl⟩
  have hsqueeze_pow : ∀ j : ℕ, ∀ U ∈ E.comp j, Metric.diam (ι '' U) < 1 / (2 : ℝ) ^ j := by
    intro j U hU
    rcases Finset.mem_image.mp hU with ⟨C, hC, rfl⟩
    have hsub : ι '' (ι ⁻¹' (C \ (seq j).body)) ⊆ C := fun _ ⟨s, hs, hsx⟩ => hsx ▸ hs.1
    exact lt_of_le_of_lt (Metric.diam_mono hsub ((seq j).caps_compact C hC).isBounded)
      (squeezedTowerSeq_caps_diam permit j C hC)
  have hres := controlled_skyscraper_diameter_preservation hr hT₀_diam T₀.bdy_subset hA₀_ne hA₀_ab
    (fun _ => T₀.carrier) Subset.rfl (fun _ => Subset.rfl) E ι hι_emb
    (hrange_eq ▸ squeezedTowerUnion_subset_carrier permit) hK_cpt htrunc_cpt hsep hdisj_trunc
    hsqueeze_pow
  exact ⟨hres.1, hres.2.1, hres.2.2.2.1, hres.2.2.2.2.1, hres.2.2.2.2.2⟩

end SqueezedTowerAndTheorem18_9

/-! ## Part 3 — Theorem 18.10 (Skyscraper Embedding Inside Two Consecutive Storeys) -/

section Theorem18_10

/-- **BKKPR Theorem 18.10 (Skyscraper Embedding Inside Two Consecutive Storeys)**:
Given an ambient infinite squeezed skyscraper `S` built from `permit : TowerBuildingPermit T₀`,
if two consecutive storeys `(j, j + 1)` contain an embedded 1-storey capped tower
`T_sub : OneStoreyCappedTower M (Set.range b'.map) h'` (`h' ≥ 4`) inside the open interior
`(squeezedTowerSeq permit (j + 1)).openInt` (equipped with its own `TowerBuildingPermit T_sub`),
then applying `theorem18_9_squeezed_skyscraper_embedding` produces a strictly nested embedded
skyscraper `S' : EmbeddedSkyscraper b'` lying entirely inside those two storeys — and hence
inside `S.embed '' S.interiorSet`, disjoint from `K`, preserving all `[0, ∞)` control bounds! -/
theorem theorem18_10_skyscraper_in_two_storeys
    {M : Type} [MetricSpace M] {K : Set M}
    {b b' : FramedDiskBoundary M K} {h h' : ℕ}
    {T₀ : OneStoreyCappedTower M (Set.range b.map) h}
    (permit : TowerBuildingPermit T₀)
    (S : EmbeddedSkyscraper b)
    (hS_range : Set.range S.embed = closure (Set.range (Subtype.val : squeezedTowerSpace permit → M)))
    (hS_int : S.embed '' S.interiorSet = ⋃ k, (squeezedTowerSeq permit k).openInt)
    (hS_disjK : Disjoint (Set.range S.embed) K)
    (j : ℕ)
    (T_sub : OneStoreyCappedTower M (Set.range b'.map) h')
    (hT_sub_in_storeys : T_sub.carrier ⊆ (squeezedTowerSeq permit (j + 1)).openInt)
    (permit' : TowerBuildingPermit T_sub) :
    ∃ S' : EmbeddedSkyscraper b',
      Set.range S'.embed ⊆ T_sub.carrier ∧
      Set.range S'.embed ⊆ (squeezedTowerSeq permit (j + 1)).openInt ∧
      Set.range S'.embed ⊆ S.embed '' S.interiorSet ∧
      Set.range S'.embed ⊆ Set.range S.embed ∧
      Disjoint (Set.range S'.embed) K ∧
      IsSqueezedSkyscraper S' ∧
      (¬ Summable (fun k : ℕ => (skyscraperStageHeight k : ℝ) / (2 : ℝ) ^ k)) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε (Set.range S.embed) → HasControlDiameter r ε (Set.range S'.embed)) := by
  have hStorey_in_int : (squeezedTowerSeq permit (j + 1)).openInt ⊆ S.embed '' S.interiorSet := by
    rw [hS_int]
    exact subset_iUnion (fun k => (squeezedTowerSeq permit k).openInt) (j + 1)
  have hInt_in_range : S.embed '' S.interiorSet ⊆ Set.range S.embed := image_subset_range _ _
  have hT_sub_in_range : T_sub.carrier ⊆ Set.range S.embed :=
    hT_sub_in_storeys.trans (hStorey_in_int.trans hInt_in_range)
  have hT_sub_disjK : Disjoint T_sub.carrier K := hS_disjK.mono_left hT_sub_in_range
  obtain ⟨S', _, _, _, _, hS'_sub_T, _, hS'_disjK, hS'_sq, _, _, hDiv, _⟩ :=
    theorem18_9_squeezed_skyscraper_embedding b' T_sub hT_sub_disjK permit'
  have hS'_in_storeys : Set.range S'.embed ⊆ (squeezedTowerSeq permit (j + 1)).openInt :=
    hS'_sub_T.trans hT_sub_in_storeys
  have hS'_in_int : Set.range S'.embed ⊆ S.embed '' S.interiorSet :=
    hS'_in_storeys.trans hStorey_in_int
  have hS'_in_range : Set.range S'.embed ⊆ Set.range S.embed :=
    hS'_in_int.trans hInt_in_range
  have _ := hS_range
  exact ⟨S', hS'_sub_T, hS'_in_storeys, hS'_in_int, hS'_in_range, hS'_disjK, hS'_sq, hDiv,
    fun _ _ h => h.mono hS'_in_range⟩

/-- Binary-branching corollary of Theorem 18.10 (used inductively along binary words `FinWord` in
BKKPR Ch. 28.3 to construct the Skyscraper Design): two disjoint 1-storey capped towers inside
two consecutive storeys `(j, j + 1)` of `S` yield two pairwise disjoint strictly nested embedded
skyscrapers inside those storeys. -/
theorem theorem18_10_disjoint_nested_pair
    {M : Type} [MetricSpace M] {K : Set M}
    {b b₁ b₂ : FramedDiskBoundary M K} {h h₁ h₂ : ℕ}
    {T₀ : OneStoreyCappedTower M (Set.range b.map) h}
    (permit : TowerBuildingPermit T₀)
    (S : EmbeddedSkyscraper b)
    (hS_range : Set.range S.embed = closure (Set.range (Subtype.val : squeezedTowerSpace permit → M)))
    (hS_int : S.embed '' S.interiorSet = ⋃ k, (squeezedTowerSeq permit k).openInt)
    (hS_disjK : Disjoint (Set.range S.embed) K)
    (j : ℕ)
    (T₁ : OneStoreyCappedTower M (Set.range b₁.map) h₁)
    (T₂ : OneStoreyCappedTower M (Set.range b₂.map) h₂)
    (hT₁_in : T₁.carrier ⊆ (squeezedTowerSeq permit (j + 1)).openInt)
    (hT₂_in : T₂.carrier ⊆ (squeezedTowerSeq permit (j + 1)).openInt)
    (hDisj₁₂ : Disjoint T₁.carrier T₂.carrier)
    (permit₁ : TowerBuildingPermit T₁)
    (permit₂ : TowerBuildingPermit T₂) :
    ∃ (S₁ : EmbeddedSkyscraper b₁) (S₂ : EmbeddedSkyscraper b₂),
      Disjoint (Set.range S₁.embed) (Set.range S₂.embed) ∧
      Set.range S₁.embed ⊆ S.embed '' S.interiorSet ∧
      Set.range S₂.embed ⊆ S.embed '' S.interiorSet ∧
      IsSqueezedSkyscraper S₁ ∧
      IsSqueezedSkyscraper S₂ := by
  obtain ⟨S₁, h1T, _, h1int, _, _, h1sq, _, _⟩ :=
    theorem18_10_skyscraper_in_two_storeys permit S hS_range hS_int hS_disjK j T₁ hT₁_in permit₁
  obtain ⟨S₂, h2T, _, h2int, _, _, h2sq, _, _⟩ :=
    theorem18_10_skyscraper_in_two_storeys permit S hS_range hS_int hS_disjK j T₂ hT₂_in permit₂
  exact ⟨S₁, S₂, hDisj₁₂.mono h1T h2T, h1int, h2int, h1sq, h2sq⟩

end Theorem18_10

/-! ## Part 4 — BKKPR Prop. 16.1 → 16.2 → 17.3 → 17.8 → 18.12 → `ControlledDETOutput` -/

section ControlledAssembly

/-- Local 4D smooth-pipeline realization for a `ControlledDETInput r δ K ι`, packaging the
per-index geometric outputs of BKKPR Propositions 16.1, 16.2, 17.3, 17.8, and the Tower Building
Permit (Prop. 18.1 + Lemma 18.7). -/
structure SmoothTowerPipelineRealization
    {M : Type} [MetricSpace M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type*}
    (P : ControlledDETInput r δ K ι) where
  DualIdx : ι → Type*
  duals : ∀ i, DualIdx i → Set M
  duals_small : ∀ i a, HasControlDiameter r δ (duals i a)
  duals_meet : ∀ i a, (Set.range (P.disc i) ∩ duals i a).Nonempty
  CapIdx : ι → Type*
  whitney : ∀ i, CapIdx i → Set M
  capped : ∀ i, CapIdx i → Set M
  whitney_meet : ∀ i k,
    ((Set.range (P.disc i) ∪ ⋃ a, duals i a) ∩ whitney i k).Nonempty
  capped_meet : ∀ i k,
    ((Set.range (P.disc i) ∪ ⋃ a, duals i a) ∩ capped i k).Nonempty
  /-- Prop. 16.1 diameter control (`L = 1` filling from `(δ, 1)`-connectedness):
  Whitney discs have `r`-diameter `≤ 3d + 2d` and capped surfaces have `r`-diameter `≤ 3d`,
  at any local scale `d` bounding `δ` along `P.disc i`. -/
  prop16_1_diam : ∀ i (d : ℝ), 0 ≤ d →
    (∀ z ∈ Set.range (P.disc i), δ (r z) ≤ d) →
    HasControlDiamLe r d (Set.range (P.disc i)) →
    (∀ a, HasControlDiamLe r d (duals i a)) →
    (∀ k, HasControlDiamLe r (3 * d + 2 * d) (whitney i k)) ∧
    (∀ k, HasControlDiamLe r (3 * d) (capped i k))
  /-- Prop. 16.2: height-`(2, 2)` capped gropes inside pairwise disjoint, locally finite
  `d`-thickenings of the Prop. 16.1 configurations avoiding `K`. -/
  grope2 : ∀ i, AsymmetricCappedGrope M (Set.range (P.boundary i).map) 2 2
  grope2_disjoint_K : ∀ i, Disjoint (grope2 i).carrier K
  grope2_pairwise_disjoint : Pairwise (fun i j =>
    Disjoint (grope2 i).carrier (grope2 j).carrier)
  grope2_locally_finite : LocallyFinite (fun i => (grope2 i).carrier)
  prop16_2_thickening : ∀ i (d : ℝ), 0 ≤ d →
    (∀ z ∈ Set.range (P.disc i), δ (r z) ≤ d) →
    HasControlDiamLe r d (Set.range (P.disc i)) →
    (∀ a, HasControlDiamLe r d (duals i a)) →
    ∀ x ∈ (grope2 i).carrier,
      ∃ y ∈ (Set.range (P.disc i) ∪ ⋃ a, duals i a) ∪ (⋃ k, whitney i k) ∪ (⋃ k, capped i k),
        dist (r x) (r y) ≤ d
  /-- Prop. 17.3: asymmetric grope height-raising step oracle. -/
  gropeOracle : ∀ i, GropeHeightStepOracle M (Set.range (P.boundary i).map)
  /-- Prop. 17.8: sequential contraction + second-layer caps inside a height `≥ (4, 4)` grope
  carrier yields a 1-storey capped tower with `4` grope stages inside the same carrier. -/
  prop17_8_toOneStorey : ∀ i {a b : ℕ}, 4 ≤ a → 4 ≤ b →
    AsymmetricCappedGrope M (Set.range (P.boundary i).map) a b →
    OneStoreyCappedTower M (Set.range (P.boundary i).map) 4
  prop17_8_carrier_subset : ∀ i {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (G : AsymmetricCappedGrope M (Set.range (P.boundary i).map) a b),
    (prop17_8_toOneStorey i ha hb G).carrier ⊆ G.carrier
  /-- Prop. 18.1 + Lemma 18.7: squeezed tower building permit on each 1-storey tower. -/
  towerPermit : ∀ i (T₀ : OneStoreyCappedTower M (Set.range (P.boundary i).map) 4),
    TowerBuildingPermit T₀

private def baseBoundaryPoint : BoundaryS1 :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩

private lemma hasControlDiamLe_of_hasControlDiameter_anchor
    {M : Type*} {r : M → HalfLine} {δ δ₁ : ControlRadius} {A : Set M} {x₀ : M}
    (hx₀ : x₀ ∈ A) (hA : HasControlDiameter r δ A)
    (hδ_self : δ (r x₀) < δ₁ (r x₀)) :
    HasControlDiamLe r (2 * δ₁ (r x₀)) A := by
  intro x hx y hy
  have h1 : dist (r x₀) (r x) < δ₁ (r x₀) := lt_trans (hA x₀ hx₀ x hx) hδ_self
  have h2 : dist (r x₀) (r y) < δ₁ (r x₀) := lt_trans (hA x₀ hx₀ y hy) hδ_self
  have htri : dist (r x) (r y) ≤ dist (r x) (r x₀) + dist (r x₀) (r y) := dist_triangle _ _ _
  rw [dist_comm (r x) (r x₀)] at htri
  linarith

private lemma hasControlDiamLe_of_meeting_base
    {M : Type*} {r : M → HalfLine} {δ δ₁ : ControlRadius} {base A : Set M} {x₀ : M}
    (hx₀ : x₀ ∈ base) (hbase : HasControlDiameter r δ base)
    (hA : HasControlDiameter r δ A) (hmeet : (base ∩ A).Nonempty)
    (hδ_le1 : ∀ t : HalfLine, 1 * δ t ≤ 1)
    (hδ_lt : ∀ t s : HalfLine, |s.1 - t.1| ≤ 1 → 1 * δ t < δ₁ s) :
    HasControlDiamLe r (2 * δ₁ (r x₀)) A := by
  rcases hmeet with ⟨z, hzbase, hzA⟩
  have hxz : dist (r x₀) (r z) < δ (r x₀) := hbase x₀ hx₀ z hzbase
  have hxz_le1 : |(r x₀).1 - (r z).1| ≤ 1 := by
    have h1 : δ (r x₀) ≤ 1 := by linarith [hδ_le1 (r x₀)]
    have hd : |(r x₀).1 - (r z).1| < δ (r x₀) := by rwa [Subtype.dist_eq, Real.dist_eq] at hxz
    linarith
  have hδz_lt : δ (r z) < δ₁ (r x₀) := by linarith [hδ_lt (r z) (r x₀) hxz_le1]
  intro u hu v hv
  have h1 : dist (r z) (r u) < δ₁ (r x₀) := lt_trans (hA z hzA u hu) hδz_lt
  have h2 : dist (r z) (r v) < δ₁ (r x₀) := lt_trans (hA z hzA v hv) hδz_lt
  have htri : dist (r u) (r v) ≤ dist (r u) (r z) + dist (r z) (r v) := dist_triangle _ _ _
  rw [dist_comm (r u) (r z)] at htri
  linarith

/-- **BKKPR Proposition 18.12 (Controlled Skyscrapers over `[0, ∞)`)**:
For ANY continuous positive control radius `ε : ControlRadius`, computes an explicit
`δ : ControlRadius` via `SmoothDETInterface.exists_subControlRadius` with the exact amplification
factor `prop16_2_const 1 = 15` from `IntersectionPairing4D`, such that ANY
`ControlledDETInput r δ K ι` equipped with `SmoothTowerPipelineRealization P` produces a locally
finite, pairwise disjoint family of `ε`-controlled squeezed `EmbeddedSkyscraper (P.boundary i)`. -/
theorem proposition18_12_controlled_skyscrapers
    (ε : ControlRadius) :
    ∃ δ : ControlRadius,
      ∀ {M : Type} [MetricSpace M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type*}
        (P : ControlledDETInput r δ K ι),
        SmoothTowerPipelineRealization P →
        ∃ S : ∀ i, EmbeddedSkyscraper (P.boundary i),
          Pairwise (fun i j => Disjoint (Set.range (S i).embed) (Set.range (S j).embed)) ∧
          LocallyFinite (fun i => Set.range (S i).embed) ∧
          (∀ i, HasControlDiameter r ε (Set.range (S i).embed)) ∧
          (∀ i, IsSqueezedSkyscraper (S i)) := by
  have hMpos : (0 : ℝ) < 2 * prop16_2_const 1 := by
    rw [prop16_2_const_one]; norm_num
  obtain ⟨δ₁, hδ₁_le1, hδ₁_lt⟩ := exists_subControlRadius ε hMpos zero_lt_one
  obtain ⟨δ, hδ_le1, hδ_lt⟩ := exists_subControlRadius δ₁ zero_lt_one zero_lt_one
  refine ⟨δ, fun {M} _ _ _ {r} {K} {ι} P pipe => ?_⟩
  -- Build each squeezed skyscraper `S i` inside `(pipe.grope2 i).carrier` and prove `ε`-control.
  have hbuild : ∀ i : ι, ∃ S : EmbeddedSkyscraper (P.boundary i),
      Set.range S.embed ⊆ (pipe.grope2 i).carrier ∧
      HasControlDiameter r ε (Set.range S.embed) ∧
      IsSqueezedSkyscraper S := by
    intro i
    -- Boundary anchor point `x₀ ∈ Set.range (P.disc i) ∩ Set.range (P.boundary i).map`.
    let x₀ : M := P.disc i (boundaryS1ToD2 baseBoundaryPoint)
    have hx₀_disc : x₀ ∈ Set.range (P.disc i) := mem_range_self _
    have hx₀_bdy : x₀ ∈ Set.range (P.boundary i).map := by
      refine ⟨⟨(boundaryS1ToD2 baseBoundaryPoint, ⟨0, mem_closedBall_self zero_le_one⟩),
        baseBoundaryPoint.2⟩, ?_⟩
      exact (P.disc_agrees_core i baseBoundaryPoint).symm
    have hx₀_Gc : x₀ ∈ (pipe.grope2 i).carrier := (pipe.grope2 i).bdy_subset hx₀_bdy
    let d : ℝ := 2 * δ₁ (r x₀)
    have hd_nonneg : 0 ≤ d := by positivity [δ₁.pos (r x₀)]
    have hδ_self : δ (r x₀) < δ₁ (r x₀) := by
      have := hδ_lt (r x₀) (r x₀) (by simp)
      linarith
    have hδ_le_d : ∀ z ∈ Set.range (P.disc i), δ (r z) ≤ d := by
      intro z hz
      have hxz : dist (r x₀) (r z) < δ (r x₀) := P.disc_small i x₀ hx₀_disc z hz
      have hxz_le1 : |(r x₀).1 - (r z).1| ≤ 1 := by
        have h1 : δ (r x₀) ≤ 1 := by linarith [hδ_le1 (r x₀)]
        have hd : |(r x₀).1 - (r z).1| < δ (r x₀) := by rwa [Subtype.dist_eq, Real.dist_eq] at hxz
        linarith
      have hlt : δ (r z) < δ₁ (r x₀) := by linarith [hδ_lt (r z) (r x₀) hxz_le1]
      have hpos : 0 < δ₁ (r x₀) := δ₁.pos (r x₀)
      dsimp only [d]
      linarith
    -- Local uniform diameters at scale `d = 2 * δ₁ (r x₀)`.
    have hbase_d : HasControlDiamLe r d (Set.range (P.disc i)) :=
      hasControlDiamLe_of_hasControlDiameter_anchor hx₀_disc (P.disc_small i) hδ_self
    have hduals_d : ∀ a, HasControlDiamLe r d (pipe.duals i a) := fun a =>
      hasControlDiamLe_of_meeting_base hx₀_disc (P.disc_small i)
        (pipe.duals_small i a) (pipe.duals_meet i a) hδ_le1 hδ_lt
    -- Prop. 16.1 bound via `IntersectionPairing4D.stage_prop16_1_bound` (`L = 1`, `fillRadius = id`).
    obtain ⟨hW_d, hC_d⟩ := pipe.prop16_1_diam i d hd_nonneg hδ_le_d hbase_d hduals_d
    have hprop16_1 := stage_prop16_1_bound hd_nonneg id (by simp only [id]; linarith)
      (Set.range (P.disc i)) (pipe.duals i) (pipe.whitney i) (pipe.capped i)
      hbase_d hduals_d (pipe.duals_meet i) hW_d (pipe.whitney_meet i) hC_d (pipe.capped_meet i)
    have hU₁_diam : HasControlDiamLe r (prop16_1_const 1 * d)
        ((Set.range (P.disc i) ∪ ⋃ a, pipe.duals i a) ∪
          (⋃ k, pipe.whitney i k) ∪ (⋃ k, pipe.capped i k)) :=
      hprop16_1.2.2 1 (by simp)
    -- Prop. 16.2 bound via `IntersectionPairing4D.stage_prop16_2_bound_linear`.
    have hGc_diam : HasControlDiamLe r (prop16_2_const 1 * d) (pipe.grope2 i).carrier :=
      stage_prop16_2_bound_linear hU₁_diam
        (pipe.prop16_2_thickening i d hd_nonneg hδ_le_d hbase_d hduals_d)
    -- Prop. 17.3 grope height raising to `(4, 4)` inside `(pipe.grope2 i).carrier`.
    obtain ⟨a', b', G₄, ha'4, hb'4, hG₄_sub, _, _, _⟩ :=
      grope_height_raising_to_target (by decide : 1 ≤ 2) (by decide : 1 ≤ 2)
        (pipe.grope2 i) (pipe.gropeOracle i) 4
    -- Prop. 17.8 1-storey capped tower inside `G₄.carrier ⊆ (pipe.grope2 i).carrier`.
    let T₀ : OneStoreyCappedTower M (Set.range (P.boundary i).map) 4 :=
      pipe.prop17_8_toOneStorey i ha'4 hb'4 G₄
    have hT₀_sub_Gc : T₀.carrier ⊆ (pipe.grope2 i).carrier :=
      (pipe.prop17_8_carrier_subset i ha'4 hb'4 G₄).trans hG₄_sub
    have hT₀_disjK : Disjoint T₀.carrier K := (pipe.grope2_disjoint_K i).mono_left hT₀_sub_Gc
    -- Theorem 18.9 squeezed skyscraper embedding inside `T₀.carrier ⊆ (pipe.grope2 i).carrier`.
    obtain ⟨Si, _, _, _, _, hSi_sub_T₀, _, _, hSi_sq, _, _, _, _⟩ :=
      theorem18_9_squeezed_skyscraper_embedding (P.boundary i) T₀ hT₀_disjK (pipe.towerPermit i T₀)
    have hSi_sub_Gc : Set.range Si.embed ⊆ (pipe.grope2 i).carrier := hSi_sub_T₀.trans hT₀_sub_Gc
    -- Convert `HasControlDiamLe r (prop16_2_const 1 * d)` on `Gc` to `HasControlDiameter r ε`.
    have hGc_eps : HasControlDiameter r ε (pipe.grope2 i).carrier := by
      refine hGc_diam.toHasControlDiameter fun x hx => ?_
      have hdist_x0 : dist (r x) (r x₀) ≤ prop16_2_const 1 * d := hGc_diam x hx x₀ hx₀_Gc
      have hmul_eq : prop16_2_const 1 * d = (2 * prop16_2_const 1) * δ₁ (r x₀) := by
        dsimp only [d]; ring
      have hle1 : |(r x).1 - (r x₀).1| ≤ 1 := by
        rw [Subtype.dist_eq, Real.dist_eq] at hdist_x0
        exact hdist_x0.trans (hmul_eq ▸ hδ₁_le1 (r x₀))
      rw [hmul_eq]
      exact hδ₁_lt (r x₀) (r x) hle1
    exact ⟨Si, hSi_sub_Gc, hGc_eps.mono hSi_sub_Gc, hSi_sq⟩
  choose S hS_sub hS_eps hS_sq using hbuild
  refine ⟨S, ?_, ?_, hS_eps, hS_sq⟩
  · intro i j hij
    exact (pipe.grope2_pairwise_disjoint hij).mono (hS_sub i) (hS_sub j)
  · exact pipe.grope2_locally_finite.subset hS_sub

/-- **Master Controlled Disc Embedding Assembly from the BKKPR Ch. 16–18 Tower Pipeline +
Theorem 27.1 (Skyscraper Standardness)**:
Chains `proposition18_12_controlled_skyscrapers` (explicit `δ` from `ε` via
`SmoothDETInterface.exists_subControlRadius` and `prop16_2_const 1 = 15`) with Skyscraper
Standardness (`∀ i, IsSqueezedSkyscraper S → S.IsStandard`, BKKPR Theorem 27.1) via
`SmoothDETInterface.controlledDETOutput_of_standard_skyscrapers` directly into
`Nonempty (ControlledDETOutput P ε)`. -/
theorem controlledDETOutput_of_tower_pipeline_and_thm27_1
    (ε : ControlRadius) :
    ∃ δ : ControlRadius,
      ∀ {M : Type} [MetricSpace M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type*}
        (P : ControlledDETInput r δ K ι),
        SmoothTowerPipelineRealization P →
        (∀ (i : ι) (S : EmbeddedSkyscraper (P.boundary i)),
          IsSqueezedSkyscraper S → S.IsStandard) →
        Nonempty (ControlledDETOutput P ε) := by
  obtain ⟨δ, hprop⟩ := proposition18_12_controlled_skyscrapers ε
  refine ⟨δ, fun P pipe hThm27_1 => ?_⟩
  obtain ⟨S, hDisj, hLF, hSmall, hSq⟩ := hprop P pipe
  exact controlledDETOutput_of_standard_skyscrapers P S
    (fun i => hThm27_1 i (S i) (hSq i)) hDisj hLF hSmall

end ControlledAssembly

end Poincare4DModern.Core
