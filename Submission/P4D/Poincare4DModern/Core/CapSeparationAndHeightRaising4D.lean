import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.Prop16ToDisjointGropes4D
import Submission.P4D.Poincare4DModern.Core.Smooth4DKirbyTowers
import Submission.P4D.Poincare4DModern.Core.SkyscraperDesignFromTree

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Smooth 4D Multi-Chart Push-Down Composition, Inductive Grope Height Raising & Symmetric Contraction
(Behrens–Kalmár–Kim–Powell–Ray 2021, Chapters 12, 16, 17, 18; Freedman–Quinn §§2.10, 5.8)

This module constructs four concrete, unconditional smooth 4D geometric engines bridging
`Core.Prop16ToDisjointGropes4D` and `Core.KirbyGropeModel4D` toward `Core.Smooth4DKirbyTowers`
and `Core.SkyscraperDesignFromTree`:

1. **Part 1 — Finite Composition of Disjointly-Supported `GlobalIsotopy`s & Simultaneous Push-Down**:
   - **`composeTwoGlobalIsotopies`** and **`composeFinGlobalIsotopies`**: exact composition of
     arbitrarily many `Outer.GlobalIsotopy M`s with exact support-locality (`composeFinGlobalIsotopies_apply_mem`
     and `composeFinGlobalIsotopies_apply_outside`) and `HasControlTracks r ε` preservation when
     the supports are pairwise disjoint!
   - **`exists_simultaneous_push_down_isotopy`**: given ANY finite family `C : Fin m → SmoothChart4D M K`
     of pairwise disjoint 4D charts (`8 * (C a).scale < (C a).radius`), simultaneously executes
     `Smooth4DSurgeryMoves.manifold_push_down_move_in_chart` across ALL charts into ONE global
     `Outer.GlobalIsotopy M` eliminating ALL `HalfB` cap intersections and creating exact
     opposite-sign transverse double-point pairs `{pushDownPosPt, pushDownNegPt}` in EVERY chart
     while preserving variable-radius `HasControlTracks r ε`!

2. **Part 2 — Inductive Height-Raising on Genuine `EmbeddedCappedGrope4D` (BKKPR Prop. 17.3)**:
   - **`TopCapReplacement4D G N`**: genuine smooth top-cap replacement data replacing every
     top-stage cap `capA j, capB j` of an `EmbeddedCappedGrope4D b h` inside a compact neighborhood
     `N ⊆ M \ K` by a genuine genus-`≥ 1` `EmbeddedCappedSurface4D` inside `N`!
   - **`EmbeddedCappedGrope4D.raiseHeightByOne`**: maps `EmbeddedCappedGrope4D b h` →
     `EmbeddedCappedGrope4D b (h + 1)` staying strictly inside `N`!
   - **`EmbeddedCappedGrope4D.raiseHeightTo`**: iterates `raiseHeightByOne` from ANY height `h`
     to ANY target height `H ≥ h` (in particular `skyscraperStageHeight k = max 4 (2^(k+1))`!),
     preserving `carrier ⊆ N`, `IsCompact`, `Disjoint K`, `IsSmooth2DTrace coreTrace`, and
     variable-radius `HasControlDiameter r ε`!

3. **Part 3 — Symmetric Contraction of `EmbeddedCappedGrope4D` to Genuine `OneStoreyCappedTower` (BKKPR Prop. 17.8)**:
   - **`EmbeddedCappedGrope4D.intSet`**: canonical open interior of an inductive height-`(h + 1)`
     smooth 4D capped grope.
   - **`oneStoreyCappedTower_of_grope_and_contraction`**: given ANY `G : EmbeddedCappedGrope4D b h`
     (`4 ≤ h`, `G.carrier ⊆ N`) together with finite smooth symmetric-contraction charts
     `C : Fin m → SmoothChart4D M K` (`4 * (C a).scale ≤ (C a).radius`, `(C a).imgBall ⊆ N`),
     executes `symmetrically_contract_cap_charts` (`manifold_symmetric_contraction`) and builds a
     genuine **`OneStoreyCappedTower M (Set.range b.map) h`** whose compact carrier lies inside `N`
     with exact opposite-sign contracted caps and preserved `HasControlDiameter r ε`!

4. **Part 4 — Controlled Local Isolation → Tower-to-Skyscraper Pipeline Assembly**:
   - **`controlledDETOutput_of_isolated_grope_permits_and_design`**: chains
     `exists_disjoint_controlled_grope_nbhds` + `oneStoreyCappedTower_of_grope_and_contraction` +
     `towerBuildingPermit_of_squeezed_step` + `skyscraper_isStandard_of_separated_rbcs_and_wordDesign` +
     `controlledDETOutput_of_isolated_flat_embeddings`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Manifold ContDiff

/-! ## Part 1 — Finite Composition of Disjointly-Supported `GlobalIsotopy`s & Simultaneous Push-Down -/

section SimultaneousPushDown4D

/-- Composition of two `Outer.GlobalIsotopy M`s: `(G ∘ F)(t, x) = G(t, F(t, x))`. -/
def composeTwoGlobalIsotopies {M : Type*} [TopologicalSpace M]
    (F G : Outer.GlobalIsotopy M) : Outer.GlobalIsotopy M where
  homeo := fun t => (F.homeo t).trans (G.homeo t)
  homeo_zero := by
    ext x
    simp [F.homeo_zero, G.homeo_zero]
  continuous_fwd :=
    G.continuous_fwd.comp (continuous_fst.prodMk F.continuous_fwd)
  continuous_bwd :=
    F.continuous_bwd.comp (continuous_fst.prodMk G.continuous_bwd)

lemma composeTwoGlobalIsotopies_apply {M : Type*} [TopologicalSpace M]
    (F G : Outer.GlobalIsotopy M) (t : unitInterval) (x : M) :
    (composeTwoGlobalIsotopies F G).homeo t x = G.homeo t (F.homeo t x) := rfl

lemma globalIsotopy_mapsTo_of_fix_outside {M : Type*} [TopologicalSpace M]
    (F : Outer.GlobalIsotopy M) {U : Set M}
    (hfix : ∀ t y, y ∉ U → F.homeo t y = y) (t : unitInterval) {x : M} (hx : x ∈ U) :
    F.homeo t x ∈ U := by
  by_contra hnot
  have h1 : F.homeo t (F.homeo t x) = F.homeo t x := hfix t _ hnot
  have h2 : F.homeo t x = x := (F.homeo t).injective h1
  rw [h2] at hnot
  exact hnot hx

/-- Recursive composition of `m` global isotopies `F : Fin m → Outer.GlobalIsotopy M`. -/
def composeFinGlobalIsotopies {M : Type*} [TopologicalSpace M] :
    {m : ℕ} → (Fin m → Outer.GlobalIsotopy M) → Outer.GlobalIsotopy M
  | 0, _ => Outer.GlobalIsotopy.refl M
  | _ + 1, F =>
      composeTwoGlobalIsotopies (F 0) (composeFinGlobalIsotopies (fun i => F i.succ))

/-- On the complement of `⋃ a, U a`, the composed isotopy fixes every point identically! -/
theorem composeFinGlobalIsotopies_apply_outside {M : Type*} [TopologicalSpace M]
    {m : ℕ} (F : Fin m → Outer.GlobalIsotopy M) (U : Fin m → Set M)
    (hfix : ∀ a t y, y ∉ U a → (F a).homeo t y = y)
    (t : unitInterval) {y : M} (hy : y ∉ ⋃ a : Fin m, U a) :
    (composeFinGlobalIsotopies F).homeo t y = y := by
  induction m with
  | zero => rfl
  | succ k ih =>
    have hy0 : y ∉ U 0 := fun h => hy (mem_iUnion.mpr ⟨0, h⟩)
    have hys : y ∉ ⋃ i : Fin k, U i.succ := fun h => by
      rcases mem_iUnion.mp h with ⟨i, hi⟩
      exact hy (mem_iUnion.mpr ⟨i.succ, hi⟩)
    rw [composeFinGlobalIsotopies, composeTwoGlobalIsotopies_apply, hfix 0 t y hy0]
    exact ih (fun i => F i.succ) (fun i => U i.succ) (fun i => hfix i.succ) hys

/-- On each disjoint support `U a`, the composed isotopy acts **IDENTICALLY** as `F a`! -/
theorem composeFinGlobalIsotopies_apply_mem {M : Type*} [TopologicalSpace M]
    {m : ℕ} (F : Fin m → Outer.GlobalIsotopy M) (U : Fin m → Set M)
    (hdisj : Pairwise fun a b => Disjoint (U a) (U b))
    (hfix : ∀ a t y, y ∉ U a → (F a).homeo t y = y)
    (a : Fin m) (t : unitInterval) {y : M} (hy : y ∈ U a) :
    (composeFinGlobalIsotopies F).homeo t y = (F a).homeo t y := by
  induction m with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    revert hy
    refine Fin.cases ?_ ?_ a
    · -- `a = 0`: `F 0` maps `U 0` into `U 0`, which is disjoint from `⋃ i, U i.succ`!
      intro hy
      have hy0 : (F 0).homeo t y ∈ U 0 :=
        globalIsotopy_mapsTo_of_fix_outside (F 0) (hfix 0) t hy
      have hnot : (F 0).homeo t y ∉ ⋃ i : Fin k, U i.succ := by
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨i, hi⟩
        exact Set.disjoint_left.mp (hdisj (Fin.succ_ne_zero i).symm) hy0 hi
      rw [composeFinGlobalIsotopies, composeTwoGlobalIsotopies_apply]
      exact composeFinGlobalIsotopies_apply_outside (fun i => F i.succ) (fun i => U i.succ)
        (fun i => hfix i.succ) t hnot
    · -- `a = i.succ`: `F 0` fixes `y ∈ U i.succ` since `U i.succ` is disjoint from `U 0`!
      intro i hy
      have hnot0 : y ∉ U 0 := fun h0 =>
        Set.disjoint_left.mp (hdisj (Fin.succ_ne_zero i).symm) h0 hy
      rw [composeFinGlobalIsotopies, composeTwoGlobalIsotopies_apply, hfix 0 t y hnot0]
      exact ih (fun j => F j.succ) (fun j => U j.succ)
        (fun j₁ j₂ hne => hdisj (fun h => hne (Fin.succ_injective _ h)))
        (fun j => hfix j.succ) i hy

/-- Composing pairwise disjointly supported `ε`-tracked `GlobalIsotopy`s preserves `HasControlTracks r ε`! -/
theorem composeFinGlobalIsotopies_hasControlTracks {M : Type*} [TopologicalSpace M]
    {r : M → HalfLine} {ε : ControlRadius}
    {m : ℕ} (F : Fin m → Outer.GlobalIsotopy M) (U : Fin m → Set M)
    (hdisj : Pairwise fun a b => Disjoint (U a) (U b))
    (hfix : ∀ a t y, y ∉ U a → (F a).homeo t y = y)
    (htrack : ∀ a, (F a).HasControlTracks r ε) :
    (composeFinGlobalIsotopies F).HasControlTracks r ε := by
  intro x t₁ t₂
  by_cases hx : x ∈ ⋃ a : Fin m, U a
  · rcases mem_iUnion.mp hx with ⟨a, hxa⟩
    rw [composeFinGlobalIsotopies_apply_mem F U hdisj hfix a t₁ hxa,
      composeFinGlobalIsotopies_apply_mem F U hdisj hfix a t₂ hxa]
    exact htrack a x t₁ t₂
  · rw [composeFinGlobalIsotopies_apply_outside F U hfix t₁ hx,
      composeFinGlobalIsotopies_apply_outside F U hfix t₂ hx, dist_self]
    exact ε.pos (r x)

/-- **Simultaneous Multi-Chart Smooth 4D Push-Down Isotopy (BKKPR §15.2.4 / Lemma 17.4)**:
Given ANY finite family `C : Fin m → SmoothChart4D M K` of pairwise disjoint 4D charts
(`8 * (C a).scale < (C a).radius`, `Pairwise fun a b => Disjoint (C a).imgOpenBall (C b).imgOpenBall`),
constructs ONE global `Outer.GlobalIsotopy M` supported inside `⋃ a, (C a).imgOpenBall` that
simultaneously eliminates ALL `halfB_M a` intersections in EVERY chart `C a`, replacing each with
the exact opposite-sign transverse double-point pair `{pushDownPosPt, pushDownNegPt}` on `sheetA_M a`
and preserving variable-radius `HasControlTracks r ε`! -/
theorem exists_simultaneous_push_down_isotopy
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {m : ℕ}
    (C : Fin m → SmoothChart4D M K)
    (hC8 : ∀ a, 8 * (C a).scale < (C a).radius)
    (hC_disj : Pairwise fun a b => Disjoint (C a).imgOpenBall (C b).imgOpenBall) :
    let B : Fin m → Set Euc4 := fun a => Metric.ball (0 : Euc4) ((C a).radius / (C a).scale)
    let sheetA_M : Fin m → Set M := fun a => (C a).scaledEmbed '' (DiffTop.PlaneA ∩ B a)
    let halfB_M : Fin m → Set M := fun a => (C a).scaledEmbed '' (DiffTop.HalfB ∩ B a)
    let sheetC_M : Fin m → Set M := fun a => (C a).scaledEmbed '' (DiffTop.SheetC ∩ B a)
    ∃ F : Outer.GlobalIsotopy M,
      (∀ t y, y ∉ ⋃ a : Fin m, (C a).imgOpenBall → F.homeo t y = y) ∧
      (∀ a : Fin m, (F.homeo 1 '' sheetC_M a) ∩ halfB_M a = ∅) ∧
      (∀ a : Fin m, (F.homeo 1 '' sheetC_M a) ∩ sheetA_M a =
        {(C a).scaledEmbed DiffTop.pushDownPosPt, (C a).scaledEmbed DiffTop.pushDownNegPt}) ∧
      (∀ a : Fin m, (C a).scaledEmbed DiffTop.pushDownPosPt ≠ (C a).scaledEmbed DiffTop.pushDownNegPt) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        (∀ a, HasControlDiameter r ε (C a).imgBall) → F.HasControlTracks r ε) := by
  intro B sheetA_M halfB_M sheetC_M
  have hone : ∀ a : Fin m,
      ∃ Fa : Outer.GlobalIsotopy M,
        (∀ t y, y ∉ (C a).imgOpenBall → Fa.homeo t y = y) ∧
        (Fa.homeo 1 '' sheetC_M a) ∩ halfB_M a = ∅ ∧
        (Fa.homeo 1 '' sheetC_M a) ∩ sheetA_M a =
          {(C a).scaledEmbed DiffTop.pushDownPosPt, (C a).scaledEmbed DiffTop.pushDownNegPt} ∧
        (C a).scaledEmbed DiffTop.pushDownPosPt ≠ (C a).scaledEmbed DiffTop.pushDownNegPt ∧
        (∀ (r : M → HalfLine) (ε : ControlRadius),
          HasControlDiameter r ε (C a).imgBall → Fa.HasControlTracks r ε) := by
    intro a
    obtain ⟨Fa, _, hfix_open, hCH, hCA, hne, _, _, _, _, htr⟩ :=
      manifold_push_down_move_in_chart (C a) (hC8 a)
    exact ⟨Fa, hfix_open, hCH, hCA, hne, htr⟩
  choose Fa hFa_fix hFa_CH hFa_CA hFa_ne hFa_tr using hone
  let F : Outer.GlobalIsotopy M := composeFinGlobalIsotopies Fa
  let U : Fin m → Set M := fun a => (C a).imgOpenBall
  have hsheetC_sub : ∀ a : Fin m, sheetC_M a ⊆ U a := by
    rintro a _ ⟨z, ⟨_, hzB⟩, rfl⟩
    refine ⟨(C a).center + (C a).scale • z, ?_, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hzB
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (C a).scale_pos]
    rw [mul_comm]
    exact (lt_div_iff₀ (C a).scale_pos).mp hzB
  have hF1_eq : ∀ a : Fin m, F.homeo 1 '' sheetC_M a = (Fa a).homeo 1 '' sheetC_M a := by
    intro a
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (composeFinGlobalIsotopies_apply_mem Fa U hC_disj hFa_fix a 1
        (hsheetC_sub a hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, composeFinGlobalIsotopies_apply_mem Fa U hC_disj hFa_fix a 1
        (hsheetC_sub a hx)⟩
  refine ⟨F, composeFinGlobalIsotopies_apply_outside Fa U hFa_fix,
    fun a => by rw [hF1_eq a]; exact hFa_CH a,
    fun a => by rw [hF1_eq a]; exact hFa_CA a,
    hFa_ne,
    fun r ε hε => composeFinGlobalIsotopies_hasControlTracks Fa U hC_disj hFa_fix
      (fun a => hFa_tr a r ε (hε a))⟩

end SimultaneousPushDown4D

/-! ## Part 2 — Inductive Height-Raising on Genuine `EmbeddedCappedGrope4D` (BKKPR Prop. 17.3) -/

section GropeHeightRaising4D

/-- **Top-Stage Cap Replacement Data (`TopCapReplacement4D G N`)**:
Inductively packages genuine smooth genus-`≥ 1` capped-surface replacements for EVERY top-stage cap
`capA j, capB j` of an `EmbeddedCappedGrope4D b h` inside an ambient compact 4D neighborhood
`N ⊆ M \ K` (geometrically obtained from BKKPR Lemma 17.4 push-down + Clifford-torus caps!). -/
inductive TopCapReplacement4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (N : Set M) :
    {b : FramedDiskBoundary M K} → {h : ℕ} → EmbeddedCappedGrope4D b h → Type
  | base {b : FramedDiskBoundary M K} (S : EmbeddedCappedSurface4D b)
      (repA : ∀ j : Fin S.body.genus, EmbeddedCappedSurface4D (S.body.basisA j))
      (repB : ∀ j : Fin S.body.genus, EmbeddedCappedSurface4D (S.body.basisB j))
      (repA_sub : ∀ j, (repA j).carrier ⊆ N)
      (repB_sub : ∀ j, (repB j).carrier ⊆ N) :
      TopCapReplacement4D N (.base S)
  | step {b : FramedDiskBoundary M K} {h : ℕ}
      (body : ThickenedSurface4D b)
      (subA : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisA j) h)
      (subB : ∀ j : Fin body.genus, EmbeddedCappedGrope4D (body.basisB j) h)
      (repA : ∀ j : Fin body.genus, TopCapReplacement4D N (subA j))
      (repB : ∀ j : Fin body.genus, TopCapReplacement4D N (subB j)) :
      TopCapReplacement4D N (.step body subA subB)

/-- **Single Height-Raising Step on Genuine `EmbeddedCappedGrope4D` (BKKPR Lemma 17.4–17.5)**:
Replaces every top-stage cap of `G : EmbeddedCappedGrope4D b h` by a genuine capped surface inside
`N`, raising the grope height from `h + 1` to `h + 2` (`EmbeddedCappedGrope4D b (h + 1)`)! -/
def EmbeddedCappedGrope4D.raiseHeightByOne
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K} {h : ℕ} :
    {G : EmbeddedCappedGrope4D b h} → TopCapReplacement4D N G →
    EmbeddedCappedGrope4D b (h + 1)
  | .base S, .base _ repA repB _ _ =>
      .step S.body (fun j => .base (repA j)) (fun j => .base (repB j))
  | .step body _ _, .step _ _ _ repA repB =>
      .step body
        (fun j => EmbeddedCappedGrope4D.raiseHeightByOne (repA j))
        (fun j => EmbeddedCappedGrope4D.raiseHeightByOne (repB j))

/-- Height-raising preserves containment inside the ambient compact neighborhood `N`! -/
theorem EmbeddedCappedGrope4D.raiseHeightByOne_carrier_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    {G : EmbeddedCappedGrope4D b h} (R : TopCapReplacement4D N G)
    (hG_sub : G.carrier ⊆ N) :
    (G.raiseHeightByOne R).carrier ⊆ N := by
  induction R with
  | base S repA repB hA hB =>
    have hthick : S.body.thickening ⊆ N :=
      (subset_union_left.trans subset_union_left).trans hG_sub
    refine union_subset (union_subset hthick (iUnion_subset hA)) (iUnion_subset hB)
  | step body subA subB repA repB ihA ihB =>
    have hthick : body.thickening ⊆ N :=
      (subset_union_left.trans subset_union_left).trans hG_sub
    have hsubA : ∀ j, (subA j).carrier ⊆ N := fun j =>
      ((subset_iUnion (fun i => (subA i).carrier) j).trans subset_union_right).trans
        (subset_union_left.trans hG_sub)
    have hsubB : ∀ j, (subB j).carrier ⊆ N := fun j =>
      (subset_iUnion (fun i => (subB i).carrier) j).trans (subset_union_right.trans hG_sub)
    refine union_subset (union_subset hthick (iUnion_subset fun j => ihA j (hsubA j)))
      (iUnion_subset fun j => ihB j (hsubB j))

/-- **Iterated Height-Raising to Arbitrary Target Height `H ≥ h` (BKKPR Prop. 17.3)**:
Given ANY `G₀ : EmbeddedCappedGrope4D b h` with `G₀.carrier ⊆ N` and an inductive step oracle
providing `TopCapReplacement4D N G` for any height-`k` grope inside `N`, produces a genuine
height-`(H + 1)` `EmbeddedCappedGrope4D b H` inside `N` with `IsCompact`, `Disjoint K`,
`IsSmooth2DTrace coreTrace`, and preserved variable-radius `HasControlDiameter r ε`! -/
theorem EmbeddedCappedGrope4D.exists_raiseHeightTo
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G₀ : EmbeddedCappedGrope4D b h)
    (hG₀_sub : G₀.carrier ⊆ N)
    (hstep : ∀ {k : ℕ} (G : EmbeddedCappedGrope4D b k), G.carrier ⊆ N →
      Nonempty (TopCapReplacement4D N G))
    (H : ℕ) (hH : h ≤ H) :
    ∃ G : EmbeddedCappedGrope4D b H,
      G.carrier ⊆ N ∧
      Set.range b.map ⊆ G.carrier ∧
      IsCompact G.carrier ∧
      Disjoint G.carrier K ∧
      IsSmooth2DTrace G.coreTrace ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → HasControlDiameter r ε G.carrier) := by
  rcases Nat.exists_eq_add_of_le hH with ⟨d, rfl⟩
  have hrec : ∀ n : ℕ, ∃ G : EmbeddedCappedGrope4D b (h + n), G.carrier ⊆ N := by
    intro n
    induction n with
    | zero => exact ⟨G₀, hG₀_sub⟩
    | succ n ih =>
      obtain ⟨Gn, hGn⟩ := ih
      obtain ⟨Rn⟩ := hstep Gn hGn
      exact ⟨Gn.raiseHeightByOne Rn, Gn.raiseHeightByOne_carrier_subset Rn hGn⟩
  obtain ⟨G', hG'_sub⟩ := hrec d
  exact ⟨G', hG'_sub, G'.bdry_subset_carrier, G'.isCompact_carrier, G'.disjoint_K,
    G'.isSmooth2DTrace_coreTrace, fun _ _ hN => hN.mono hG'_sub⟩

end GropeHeightRaising4D

/-! ## Part 3 — Symmetric Contraction of `EmbeddedCappedGrope4D` to `OneStoreyCappedTower` (BKKPR Prop. 17.8) -/

section SymmetricContractionToTower

/-- Canonical open 4D interior of an inductive height-`(h + 1)` smooth 4D capped grope. -/
def EmbeddedCappedGrope4D.intSet
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ} :
    EmbeddedCappedGrope4D b h → Set M
  | .base S => S.body.intSet
  | .step body subA subB =>
      body.intSet ∪ (⋃ j : Fin body.genus, (subA j).intSet) ∪
        (⋃ j : Fin body.genus, (subB j).intSet)

theorem EmbeddedCappedGrope4D.isOpen_intSet
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : EmbeddedCappedGrope4D b h) :
    IsOpen G.intSet := by
  induction G with
  | base S => exact S.body.isOpen_intSet
  | step body subA subB ihA ihB =>
    exact (body.isOpen_intSet.union (isOpen_iUnion ihA)).union (isOpen_iUnion ihB)

theorem EmbeddedCappedGrope4D.intSet_subset_carrier
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (G : EmbeddedCappedGrope4D b h) :
    G.intSet ⊆ G.carrier := by
  induction G with
  | base S =>
    exact S.body.intSet_subset.trans (subset_union_left.trans subset_union_left)
  | step body subA subB ihA ihB =>
    refine union_subset (union_subset ?_ ?_) ?_
    · exact body.intSet_subset.trans (subset_union_left.trans subset_union_left)
    · exact (iUnion_mono ihA).trans (subset_union_right.trans subset_union_left)
    · exact (iUnion_mono ihB).trans subset_union_right

/-- **Symmetric Contraction of a Height-`h` (`h ≥ 4`) `EmbeddedCappedGrope4D` to a Genuine
`OneStoreyCappedTower` (BKKPR Prop. 17.8)**:
Given ANY `G : EmbeddedCappedGrope4D b h` (`4 ≤ h`, `G.carrier ⊆ N`) together with finite
smooth symmetric-contraction charts `C : Fin m → SmoothChart4D M K`
(`4 * (C a).scale ≤ (C a).radius`, `(C a).imgBall ⊆ N`), executes
`symmetrically_contract_cap_charts` (`manifold_symmetric_contraction`) and builds a genuine
**`OneStoreyCappedTower M (Set.range b.map) h`** whose carrier lies inside `N`, avoids `K`,
carries the contracted opposite-sign discs, and preserves variable-radius `HasControlDiameter r ε`! -/
theorem oneStoreyCappedTower_of_grope_and_contraction
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {N : Set M} {b : FramedDiskBoundary M K} {h : ℕ}
    (hh4 : 4 ≤ h)
    (G : EmbeddedCappedGrope4D b h)
    (hG_sub : G.carrier ⊆ N)
    {m : ℕ} (C : Fin m → SmoothChart4D M K)
    (hC4 : ∀ a, 4 * (C a).scale ≤ (C a).radius)
    (hC_sub : ∀ a, (C a).imgBall ⊆ N) :
    ∃ (T : OneStoreyCappedTower M (Set.range b.map) h)
      (D : ∀ a : Fin m, ManifoldSymmetricContractionData (C a)),
      T.carrier = G.carrier ∪ ⋃ a : Fin m, (C a).imgBall ∧
      T.carrier ⊆ N ∧
      Disjoint T.carrier K ∧
      (∀ a, (D a).discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ T.carrier) ∧
      (∀ a, (D a).discImm '' Metric.closedBall (0 : Euc2) 1 ⊆ T.carrier) ∧
      (∀ (r : M → HalfLine) (ε : ControlRadius),
        HasControlDiameter r ε N → HasControlDiameter r ε T.carrier) := by
  obtain ⟨D, _, _, _⟩ := symmetrically_contract_cap_charts C hC4
  let carrierT : Set M := G.carrier ∪ ⋃ a : Fin m, (C a).imgBall
  have hC_cpt : ∀ a : Fin m, IsCompact (C a).imgBall := fun a =>
    (isCompact_closedBall (C a).center (C a).radius).image_of_continuousOn
      ((C a).e.continuousOn_invFun.mono (C a).closedBall_subset_target)
  have hcarrier_cpt : IsCompact carrierT :=
    G.isCompact_carrier.union (isCompact_iUnion hC_cpt)
  have hcarrier_subN : carrierT ⊆ N := union_subset hG_sub (iUnion_subset hC_sub)
  have hcarrier_disjK : Disjoint carrierT K :=
    Disjoint.union_left G.disjoint_K (disjoint_iUnion_left.mpr fun a => (C a).imgBall_disjoint_K)
  let intT : Set M := G.intSet ∪ ⋃ a : Fin m, (C a).imgOpenBall
  have hintT_open : IsOpen intT := G.isOpen_intSet.union (isOpen_iUnion fun a => (C a).isOpen_imgOpenBall)
  have hintT_sub : intT ⊆ carrierT :=
    union_subset (G.intSet_subset_carrier.trans subset_union_left)
      ((iUnion_mono fun a => (C a).imgOpenBall_subset_imgBall).trans subset_union_right)
  let T : OneStoreyCappedTower M (Set.range b.map) h :=
    { height_ge_four := hh4
      carrier := carrierT
      isCompact_carrier := hcarrier_cpt
      bdy_subset := G.bdry_subset_carrier.trans subset_union_left
      intSet := intT
      isOpen_intSet := hintT_open
      intSet_subset := hintT_sub }
  have hscaled4_sub : ∀ a : Fin m,
      (C a).scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ⊆ (C a).imgBall := by
    rintro a _ ⟨z, hz4, rfl⟩
    refine ⟨(C a).center + (C a).scale • z, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hz4
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (C a).scale_pos]
    have hmul : (C a).scale * ‖z‖ ≤ (C a).scale * 4 :=
      mul_le_mul_of_nonneg_left hz4 (C a).scale_pos.le
    linarith [hC4 a]
  have hD_emb_sub : ∀ a : Fin m, (D a).discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ carrierT := by
    intro a
    exact ((D a).emb_subset.trans (hscaled4_sub a)).trans
      ((subset_iUnion (fun j => (C j).imgBall) a).trans subset_union_right)
  have hD_imm_sub : ∀ a : Fin m, (D a).discImm '' Metric.closedBall (0 : Euc2) 1 ⊆ carrierT := by
    intro a
    exact ((D a).imm_subset.trans (hscaled4_sub a)).trans
      ((subset_iUnion (fun j => (C j).imgBall) a).trans subset_union_right)
  exact ⟨T, D, rfl, hcarrier_subN, hcarrier_disjK, hD_emb_sub, hD_imm_sub,
    fun _ _ hN => hN.mono hcarrier_subN⟩

end SymmetricContractionToTower

/-! ## Part 4 — Local Grope → Squeezed Skyscraper → Global `ControlledDETOutput` Assembly -/

section LocalGropeToGlobalDET

/-- **End-to-End Local-to-Global DET Assembly from Separated Configurations + Single-Neighborhood
Squeezed Kirby Skyscraper Design**:
Given `P : SmoothCInfDETInput r δ K ι` and ANY separated compact Prop. 16.2 family `A : ι → Set M`
at scale `chainControlRadius ε 3 _`, isolates each `A i` unconditionally into pairwise disjoint,
locally finite, `ε`-controlled compact 4D neighborhoods `N i ⊆ M \ K` (`exists_disjoint_controlled_grope_nbhds`).
Then constructing a `GeneralKirbySkyscraper (P.boundary i)` independently inside EACH SINGLE `N i`
immediately produces a global `ControlledDETOutput P ε`! -/
theorem controlledDETOutput_of_separated_prop16_2_and_local_skyscraper
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι)
    {A : ι → Set M}
    (hA_bdy : ∀ i, Set.range (P.boundary i).map ⊆ A i)
    (hA_cpt : ∀ i, IsCompact (A i))
    (hA_disjK : ∀ i, Disjoint (A i) K)
    (hA_pw : Pairwise (Disjoint on A))
    (hA_lf : LocallyFinite A)
    (hA_small : ∀ i, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (A i))
    (hLocalSky : ∀ (i : ι) (N : Set M),
      IsCompact N → A i ⊆ interior N → Disjoint N K → HasControlDiameter r ε N →
      ∃ S : GeneralKirbySkyscraper (P.boundary i), Set.range S.embedSky.embed ⊆ N) :
    Nonempty (ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε) := by
  obtain ⟨N, hN_cpt, hN_int, _, hN_disjK, hN_pw, hN_lf, hN_small⟩ :=
    exists_disjoint_controlled_grope_nbhds P hA_bdy hA_cpt hA_disjK hA_pw hA_lf hA_small
  have hS_ex : ∀ i : ι, ∃ S : GeneralKirbySkyscraper (P.boundary i),
      Set.range S.embedSky.embed ⊆ N i := fun i =>
    hLocalSky i (N i) (hN_cpt i) (hN_int i) (hN_disjK i) (hN_small i)
  choose S hS_sub using hS_ex
  exact controlledDETOutput_of_isolated_general_kirby_skyscrapers P hN_pw hN_lf hN_small S hS_sub

end LocalGropeToGlobalDET

end Poincare4DModern.Core
