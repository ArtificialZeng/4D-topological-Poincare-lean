# CL-003-BOXCHART — Box charts: the transported box shrink and the box-chart criterion for `ShrinksInside`

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-BOXSHRINK-2** (submitted `3d398ef8`), **CL-003-RELNULL-2** (MERGED; `DefiningSequence.lean`, `ShrinksInside`) and **CL-003-TWISTS** (MERGED). Third task of the standard Whitehead model programme (`research/git_claude/docs/D7-GEOMETRIC-INPUTS.md`): the box shrink of the model is carried along a chart into the actual space, and the resulting criterion isolates the geometric work of Theorem 7.4 / Addendum B in a chart-level hypothesis.
- Dependencies: `CL-003-BOXSHRINK-2` (`BoxShrink`: `boxShrink`, `boxShrink_apply_of_one_le`, `boxNorm_boxShrink_le_one`, `dist_boxShrink_center_le`, `isCompact_closedBox`, `isConnected_closedBox`), `CL-003-RELNULL-2` (`DefiningSequence`: `ShrinksInside`; through it `RelativeBing`, `NullShrinking`, `BingShrinking`), `CL-003-TWISTS` (`WhiteheadModel`). Mathlib: `Topology.IsOpenEmbedding.toOpenPartialHomeomorph` (`_left_inv`, `_target`), `OpenPartialHomeomorph.continuousOn`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.uniformContinuousOn_iff`, `IsPreconnected.subset_connectedComponentIn`, `mem_connectedComponentIn`, `Fin.eq_zero_or_eq_succ`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-BOXCHART/`, `coord/tasks/CL-003-BOXCHART.md` (+ `coord/handoffs/CL-003-BOXCHART-*.md`). The candidate diff adds `BoxChartShrinking.lean` only (plus evidence/contract/handoff).
- Source: Freedman 1982, Theorem 7.4 (p. 423): the shrinking homeomorphisms are "tapered continuously … to the identity near `∂T_i`" and make the next stage small; Addendum B (p. 424): "`T_{i+1}` may be shrunk small inside `T_i`" after the 4-dimensional isotopy ("homotopy implies isotopy for 1-complexes in 4-manifolds"). The transport of a chart-supported homeomorphism and the finite composition of homeomorphisms with disjoint supports are standard (not numbered statements); the criterion is the formal shape of "`T_{i+1}` lies in a small chart ball inside `T_i`, so a radial shrink makes it small".

## Exact Lean content (file `BoxChartShrinking.lean`)

```lean
namespace Poincare4D.BingShrinking
-- Z X : Type*, [TopologicalSpace Z] [TopologicalSpace X] [T2Space X] [Nonempty Z], e : Z → X, he : IsOpenEmbedding e
def transportFun (he : IsOpenEmbedding e) (h : Z → Z) (x : X) : X        -- e (h (e⁻¹ x)) on range e, x elsewhere
theorem transportFun_apply_e (z : Z) : transportFun he h (e z) = e (h z)
theorem transportFun_apply_of_notMem (hx : x ∉ range e) : transportFun he h x = x
theorem transportFun_apply_of_notMem_image (hid : ∀ z, z ∉ K → h z = z) (hx : x ∉ e '' K) : transportFun he h x = x
theorem continuous_transportFun (hh : Continuous h) (hK : IsCompact K) (hid : ∀ z, z ∉ K → h z = z) :
    Continuous (transportFun he h)
theorem Homeomorph.symm_apply_of_notMem (h : Z ≃ₜ Z) (hid : ∀ z, z ∉ K → h z = z) (hz : z ∉ K) : h.symm z = z
theorem Topology.IsOpenEmbedding.exists_transport (he : IsOpenEmbedding e) (h : Z ≃ₜ Z) (hK : IsCompact K)
    (hid : ∀ z, z ∉ K → h z = z) :
    ∃ H : X ≃ₜ X, (∀ z, H (e z) = e (h z)) ∧ ∀ x, x ∉ e '' K → H x = x

-- X : Type*, [TopologicalSpace X]
theorem exists_homeomorph_of_pairwise_disjoint_supports {n : ℕ} (B : Fin n → Set X) (H : Fin n → X ≃ₜ X)
    (hB : Pairwise fun k k' => Disjoint (B k) (B k')) (hmaps : ∀ k, ∀ x ∈ B k, H k x ∈ B k)
    (hid : ∀ k, ∀ x, x ∉ B k → H k x = x) :
    ∃ G : X ≃ₜ X, (∀ k, ∀ x ∈ B k, G x = H k x) ∧ ∀ x, (∀ k, x ∉ B k) → G x = x

structure BoxChart (X : Type*) [TopologicalSpace X] where
  e : Ambient → X
  isOpenEmbedding : IsOpenEmbedding e
  θ₀ : Real.Angle
  R₁ R₂ : ℝ
  hR₁ : 0 < R₁
  hR₁π : R₁ < π
  hR₂ : 0 < R₂

namespace BoxChart  -- X : Type*, [MetricSpace X], c : BoxChart X
def modelBox (r : ℝ) : Set Ambient := {p | boxNorm c.θ₀ c.R₁ c.R₂ p ≤ r}
def closedBox : Set X := c.e '' c.modelBox 1
def halfBox : Set X := c.e '' c.modelBox (1 / 2)
theorem halfBox_subset_closedBox : c.halfBox ⊆ c.closedBox
theorem isCompact_closedBox : IsCompact c.closedBox
theorem isConnected_closedBox : IsConnected c.closedBox
theorem exists_shrink (hε : 0 < ε) :
    ∃ H : X ≃ₜ X, (∀ x, x ∉ c.closedBox → H x = x) ∧ (∀ x ∈ c.closedBox, H x ∈ c.closedBox) ∧
      ∀ x ∈ c.halfBox, ∀ x' ∈ c.halfBox, dist (H x) (H x') < ε
end BoxChart

/-- box-chart criterion with a preliminary move `g` (Freedman's isotopy of Addendum B) -/
theorem shrinksInside_of_boxCharts_of_move {X : Type*} [MetricSpace X] {T : ℕ → Set X} {A : Set X}
    (hT : ∀ i, ∃ (g : X ≃ₜ X) (n : ℕ) (c : Fin n → BoxChart X),
      (∀ x ∈ A, g x = x) ∧ (∀ x, x ∉ T i → g x = x) ∧ (∀ x ∈ T i, g x ∈ connectedComponentIn (T i) x) ∧
      (∀ k, (c k).closedBox ⊆ T i) ∧ (∀ k, Disjoint (c k).closedBox A) ∧
      (Pairwise fun k k' => Disjoint (c k).closedBox (c k').closedBox) ∧
      ∀ x ∈ T (i + 1), ∃ k, g '' connectedComponentIn (T (i + 1)) x ⊆ (c k).halfBox) :
    ShrinksInside T A

/-- box-chart criterion, no preliminary move (`g = id`) -/
theorem shrinksInside_of_boxCharts {X : Type*} [MetricSpace X] {T : ℕ → Set X} {A : Set X}
    (hT : ∀ i, ∃ (n : ℕ) (c : Fin n → BoxChart X),
      (∀ k, (c k).closedBox ⊆ T i) ∧ (∀ k, Disjoint (c k).closedBox A) ∧
      (Pairwise fun k k' => Disjoint (c k).closedBox (c k').closedBox) ∧
      ∀ x ∈ T (i + 1), ∃ k, connectedComponentIn (T (i + 1)) x ⊆ (c k).halfBox) :
    ShrinksInside T A
```

## Faithfulness notes

- `ShrinksInside T A` (`DefiningSequence`, CL-003-RELNULL-2) is the input of `nearHomeomorphismRel_of_definingSequence`: for every stage `i` and `ε` some later stage `T j` can be made `ε`-small, component by component, by a homeomorphism supported in `T i`, moving points of `T i` within their components and fixing `A`. The criterion produces it with `j = i + 1` from a chart-level hypothesis in two steps, exactly as in Freedman's Addendum B: first a homeomorphism `g` supported in `T i` (fixing `A`, moving points of `T i` within their components — the end of the 4-dimensional isotopy "`T_{i+1}` may be shrunk small inside `T_i`", obtained by lifting and twisting), after which the components of `T (i+1)` sit in the inner half-boxes of finitely many pairwise disjoint box charts whose closed boxes lie in `T i` and miss `A`; then the radial shrink inside the charts. The composite `g` followed by the combined box shrinks is the required homeomorphism (`shrinksInside_of_boxCharts_of_move`); the components of `T i` are preserved because `g` preserves them and the closed boxes are connected subsets of `T i` (`connectedComponentIn_eq`). The unclasping task therefore only has to deliver `g` and the box charts; `shrinksInside_of_boxCharts` is the special case `g = id`.
- Transport: `e ∘ h ∘ e⁻¹` on `range e` (open; `e⁻¹` is the inverse of Mathlib's `IsOpenEmbedding.toOpenPartialHomeomorph`), the identity elsewhere; continuity is checked on the open cover `{range e, (e '' K)ᶜ}` (`e '' K` compact, hence closed since `X` is Hausdorff), and the inverse is the transport of `h.symm` (also the identity off `K`). Composition of finitely many disjointly supported homeomorphisms: induction on `n` with `Fin.cases`, each `H k` preserving its support `B k` so that the later factors never move a point into an earlier support.
- `BoxChart.exists_shrink`: `e` is uniformly continuous on the compact closed box (Heine–Cantor, `Metric.uniformContinuousOn_iff`), giving `δ` for `ε`; with `l := min 1 (δ / (2 · max R₁ R₂))` the box shrink moves the half-box into the ball of radius `max R₁ R₂ · l / 2` about the centre (`dist_boxShrink_center_le`), so two of its points are at distance `< δ` and their images at distance `< ε`. Finitely many charts are essential: for infinitely many disjoint boxes the combined map need not be continuous at accumulation points.
- No Whitehead curve, torus, or isotopy is involved; the metric on `X` is arbitrary (no compactness of `X` needed here; the consumer `nearHomeomorphismRel_of_definingSequence` adds `[CompactSpace X]`).

## Nonvacuity and consumers

- The criterion is satisfiable in the trivial case `T i = ∅` for all `i` (`n = 0`; `shrinksInside_empty` is already in `DefiningSequence`), and nontrivially by any chart whose half-box contains the next stage. Consumer: `CL-003-UNCLASP` (the unclasping moves place each component of the standard Whitehead stage `T(i+1)` into a half-box inside `T(i)`), then `nearHomeomorphismRel_of_definingSequence` (Theorem 7.4 / Addendum B conclusion) and the §8 Step α₁.

## Completion criteria

`tools/lean_check.py --task CL-003-BOXCHART research/git_claude/shrinking/WhiteheadModel.lean research/git_claude/shrinking/BoxShrink.lean research/git_claude/shrinking/BingShrinking.lean research/git_claude/shrinking/NullShrinking.lean research/git_claude/shrinking/RelativeBing.lean research/git_claude/shrinking/DefiningSequence.lean research/git_claude/shrinking/BoxChartShrinking.lean` (import closure); all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
