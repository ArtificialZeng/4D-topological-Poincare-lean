# CL-003-STDSTAGES — Partial box charts and standard Whitehead stages (Addendum D for standard inclusions)

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-BOXCHART** (Codex PASS `1671775c`), **CL-003-UNCLASP** (submitted `8c9deab1`), **CL-003-MOVETOOLS** (submitted `8209e5ba`), **CL-003-BOXSHRINK-2** (Codex PASS), **CL-003-RELNULL-2** (MERGED), **CL-003-TWISTS** (MERGED). Sixth task of the standard Whitehead model programme; the design-facing packaging of the lane.
- Dependencies: `CL-003-BOXCHART` (`BoxChartShrinking`: `IsOpenEmbedding.exists_transport`, `exists_homeomorph_of_pairwise_disjoint_supports`), `CL-003-UNCLASP` (`Unclasp`: `whiteheadTube`, `unclaspMove`, `exists_unclasp_tube`, `unclaspMove_apply_of_notMem`, `unclaspMove_mem_solidTorus`, `θ₀ R₁ R₂`), `CL-003-MOVETOOLS`, `CL-003-BOXSHRINK-2` (`boxShrink`, `boxNorm_boxShrink_le_one`, `dist_boxShrink_center_le`, `norm_snd_le`, `isCompact/isConnected_closedBox`), `CL-003-RELNULL-2` (`DefiningSequence`: `ShrinksInside`), `CL-003-TWISTS`. Mathlib: `OpenPartialHomeomorph.isOpenEmbedding_restrict`, `Homeomorph.subtype`, `Subtype.isCompact_iff`, `Subtype.image_preimage_coe`, `IsCompact.image_of_continuousOn`, `IsCompact.uniformContinuousOn_of_continuous`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-STDSTAGES/`, `coord/tasks/CL-003-STDSTAGES.md` (+ `coord/handoffs/CL-003-STDSTAGES-*.md`, outside the candidate diff).
- Source: Freedman 1982, Theorem 7.4 Addendum D (p. 424): "`S` has a defining sequence consisting of a disjoint union of 4-dimensional solid tori `{X_n} = {∐ S¹ × D³'s}`, each `S¹ × D³` being null homotopic in its containing `S¹ × D³`. The discussion of Addendum B applies to give the shrinking"; Addendum A (p. 423): the nondegenerate elements of a Whitehead decomposition are the components of `⋂ T_i`, `T_i` a finite disjoint union of solid tori, `T_{i+1} ⊂ interior T_i` with inessential inclusions on components; Addendum B (pp. 423–424).

## Exact Lean content (namespace `Poincare4D.BingShrinking`, file `StandardStages.lean`)

```lean
-- Z X : Type*, [TopologicalSpace Z] [TopologicalSpace X] [T2Space X]
theorem OpenPartialHomeomorph.exists_transport' (e : OpenPartialHomeomorph Z X) (h : Z ≃ₜ Z) {K : Set Z}
    (hK : IsCompact K) (hKs : K ⊆ e.source) (hid : ∀ z, z ∉ K → h z = z) (hinv : ∀ z ∈ K, h z ∈ K) :
    ∃ H : X ≃ₜ X, (∀ z ∈ e.source, H (e z) = e (h z)) ∧ ∀ x, x ∉ e '' K → H x = x

structure PartialBoxChart (X : Type*) [TopologicalSpace X] where
  e : OpenPartialHomeomorph Ambient X
  θ₀ : Real.Angle;  R₁ R₂ : ℝ;  hR₁ : 0 < R₁;  hR₁π : R₁ < π;  hR₂ : 0 < R₂
  box_subset : {p : Ambient | boxNorm θ₀ R₁ R₂ p ≤ 1} ⊆ e.source
namespace PartialBoxChart  -- X : Type*, [MetricSpace X], c : PartialBoxChart X
def modelBox (r : ℝ) : Set Ambient := {p | boxNorm c.θ₀ c.R₁ c.R₂ p ≤ r}
def closedBox : Set X := c.e '' c.modelBox 1;   def halfBox : Set X := c.e '' c.modelBox (1 / 2)
theorem halfBox_subset_closedBox, isCompact_closedBox, isConnected_closedBox
theorem exists_shrink (hε : 0 < ε) : ∃ H : X ≃ₜ X, (∀ x, x ∉ c.closedBox → H x = x) ∧
    (∀ x ∈ c.closedBox, H x ∈ c.closedBox) ∧ ∀ x ∈ c.halfBox, ∀ x' ∈ c.halfBox, dist (H x) (H x') < ε
end PartialBoxChart

theorem shrinksInside_of_partialBoxCharts_of_move {X : Type*} [MetricSpace X] {T : ℕ → Set X} {A : Set X}
    (hT : ∀ i, ∃ (g : X ≃ₜ X) (n : ℕ) (c : Fin n → PartialBoxChart X),
      (∀ x ∈ A, g x = x) ∧ (∀ x, x ∉ T i → g x = x) ∧ (∀ x ∈ T i, g x ∈ connectedComponentIn (T i) x) ∧
      (∀ k, (c k).closedBox ⊆ T i) ∧ (∀ k, Disjoint (c k).closedBox A) ∧
      (Pairwise fun k k' => Disjoint (c k).closedBox (c k').closedBox) ∧
      ∀ x ∈ T (i + 1), ∃ k, g '' connectedComponentIn (T (i + 1)) x ⊆ (c k).halfBox) :
    ShrinksInside T A

namespace Whitehead
def unclaspK : ℕ;  def unclaspRadius : ℝ            -- chosen from `exists_unclasp_tube`
theorem unclaspRadius_spec : 0 < unclaspRadius ∧ whiteheadTube unclaspRadius ⊆ solidTorus 1 ∧
    ∀ p ∈ whiteheadTube unclaspRadius, boxNorm θ₀ R₁ R₂ (unclaspMove unclaspK p) ≤ 1 / 2
def standardTube : Set Ambient := whiteheadTube unclaspRadius      -- the standard clasped tube
theorem standardTube_subset : standardTube ⊆ solidTorus 1
theorem whiteheadLoop_subset_standardTube : whiteheadLoop ⊆ standardTube
theorem boxNorm_unclaspMove_le_half (hp : p ∈ standardTube) : boxNorm θ₀ R₁ R₂ (unclaspMove unclaspK p) ≤ 1 / 2
theorem solidTorus_mono (h : r ≤ r') : solidTorus r ⊆ solidTorus r'
theorem closedBox_subset_solidTorus (hp : boxNorm θ₀ R₁ R₂ p ≤ 1) : p ∈ solidTorus (7 / 8)
def standardChart (φ : OpenPartialHomeomorph Ambient X) (hφ : solidTorus 1 ⊆ φ.source) : PartialBoxChart X
end Whitehead

/-- Addenda B and D for standard inclusions -/
theorem shrinksInside_of_standardWhiteheadStages {X : Type*} [MetricSpace X] {T : ℕ → Set X}
    (hT : ∀ i, ∃ (n : ℕ) (φ : Fin n → OpenPartialHomeomorph Ambient X),
      (∀ k, solidTorus 1 ⊆ (φ k).source) ∧ (∀ k, φ k '' solidTorus 1 ⊆ T i) ∧
      (Pairwise fun k k' => Disjoint (φ k '' solidTorus 1) (φ k' '' solidTorus 1)) ∧
      ∀ x ∈ T (i + 1), ∃ k, connectedComponentIn (T (i + 1)) x ⊆ φ k '' standardTube) :
    ShrinksInside T ∅
```

## Faithfulness notes

- **Transport along a partial chart.** The source of `e` is invariant under `h` (identity off `K ⊆ source`, `K` invariant), so `h` restricts to a homeomorphism of the subtype `e.source`; `e` restricted to its source is an open embedding (`isOpenEmbedding_restrict`), and `IsOpenEmbedding.exists_transport` (CL-003-BOXCHART) gives `H`. Empty source: `H = id`.
- **Partial box charts** replace the total open embeddings of `BoxChart`: the only use of totality in CL-003-BOXCHART was uniform continuity on the compact closed box and the transport of the box shrink, both of which need the chart only on the closed box (`box_subset`). Statements and proofs of the criterion are unchanged.
- **Standard stages = Addendum D with standard inclusions.** Freedman's `X_{n+1} ⊂ X_n` are 4-dimensional solid tori with null-homotopic inclusions; the standard model fixes *one* such inclusion, `standardTube ⊂ solidTorus 1` (the closed `unclaspRadius`-tube around the standard clasped loop, `Unclasp`), and the theorem takes as hypothesis that every inclusion of the design is this one up to a chart `φ k` (an open partial homeomorphism of the model into `X` defined on an open set containing `solidTorus 1`). The stage-`i` move is the transported `unclaspMove unclaspK` on each charted torus (`exists_transport'`), combined over the pairwise disjoint supports (`exists_homeomorph_of_pairwise_disjoint_supports`); the charted tori are connected images of `solidTorus 1`, so the move preserves components; the box chart is the transported standard box, which lies in `solidTorus (7/8) ⊂ solidTorus 1`; the moved standard tube lies in the half-box (`boxNorm_unclaspMove_le_half`). Then `shrinksInside_of_partialBoxCharts_of_move`, and through `nearHomeomorphismRel_of_definingSequence` (CL-003-RELNULL-2) the near-homeomorphism conclusion.
- **What the design must supply (D6).** Exactly the chart data: for each stage, the finitely many disjoint charted solid tori and, for each component of the next stage, the chart in which it is the standard tube. "Null homotopic but not null isotopic" (p. 422) is realised by the standard clasp; no general position or isotopy extension is used anywhere. If the design's inclusions are standard only up to a homeomorphism of pairs, that homeomorphism composes with `φ`.
- **Not claimed.** The hypothesis is a *standardness* hypothesis, stronger than Freedman's "null homotopic" (which is a theorem about all such inclusions in dimension 4); it is the form in which the §6 design can be matched. `unclaspRadius` is defined by choice from `exists_unclasp_tube` (noncomputable, `Classical.choice`).

## Nonvacuity and consumers

- Any `T` with `T i = ∅` satisfies the hypothesis with `n = 0`; the model itself with `T 0 = solidTorus 1`, `T 1 = standardTube`, `φ = ` the identity chart (`OpenPartialHomeomorph.refl`) satisfies the stage-`0` hypothesis (the self-similar continuation needs a parametrisation of the tube, deferred). Consumer: the §8 Step α₁ (Addendum D) once D6 provides the charts; `nearHomeomorphismRel_of_definingSequence`.

## Completion criteria

`tools/lean_check.py --task CL-003-STDSTAGES` over the import closure (`WhiteheadModel BoxShrink BingShrinking NullShrinking RelativeBing DefiningSequence BoxChartShrinking MoveTools Unclasp StandardStages`); all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
