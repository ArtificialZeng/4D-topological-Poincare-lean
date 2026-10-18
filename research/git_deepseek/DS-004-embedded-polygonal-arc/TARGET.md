# DS-004: actual embedded polygonal arc

Pinned Lean 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
Namespace `Freedman4D`. Ambient space `E4 := EuclideanSpace ℝ (Fin 4)`.

## Exact target

1. In a real normed vector space, construct the actual two-leg path
   `(Path.segment a z).trans (Path.segment z b)` and prove

```lean
{a z b : E} (haz : a ≠ z) (hzb : z ≠ b)
(hmeet : segment ℝ a z ∩ segment ℝ z b ⊆ {z}) :
∃ γ : Path a b, Function.Injective γ ∧
  Set.range γ = segment ℝ a z ∪ segment ℝ z b
```

Also derive `Topology.IsClosedEmbedding γ` from compactness of the unit
interval and Hausdorffness.

2. Consume `Freedman4D.exists_vertex_avoiding_forbidden_segments` with its
   unchanged original `U, u, v, a, b` hypotheses and produce an actual
   injective embedded `γ : Path a b` with `Set.range γ ⊆ U`, the exact image
   `segment ℝ a z ∪ segment ℝ z b`, and, for every original index `i`,
   `Disjoint (Set.range γ) (segment ℝ (u i) (v i))`.

## Actual declarations

`research/git_deepseek/DS-004-embedded-polygonal-arc/EmbeddedPolygonalArc.lean`:

```lean
theorem exists_injective_path_union_segments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a z b : E} (haz : a ≠ z) (hzb : z ≠ b)
    (hmeet : segment ℝ a z ∩ segment ℝ z b ⊆ {z}) :
    ∃ γ : Path a b, Function.Injective γ ∧
      Set.range γ = segment ℝ a z ∪ segment ℝ z b

theorem exists_embedded_arc_avoiding_forbidden_segments
    {ι : Type*} [Fintype ι]
    {U : Set E4} (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (u v : ι → E4) {a b : E4} (haU : a ∈ U) (hbU : b ∈ U) (hab : a ≠ b)
    (ha_forbid : ∀ i, a ∉ segment ℝ (u i) (v i))
    (hb_forbid : ∀ i, b ∉ segment ℝ (u i) (v i)) :
    ∃ (z : E4) (γ : Path a b),
      z ∈ U ∧
      Function.Injective γ ∧
      Topology.IsClosedEmbedding γ ∧
      Set.range γ = segment ℝ a z ∪ segment ℝ z b ∧
      Set.range γ ⊆ U ∧
      (∀ i, Disjoint (Set.range γ) (segment ℝ (u i) (v i)))
```

Supporting declarations: `injective_trans` (adapted reference helper, credited),
`polygonalArc`, `range_polygonalArc`, `injective_polygonalArc`,
`isClosedEmbedding_of_injective_path`.

## Genuine-obstacle regression test

`Freedman4D.genuine_obstacle_test` instantiates the consumer with
`U = univ`, `ι = Unit`, `a = 0`, `b = e₀`, and the whole forbidden segment
joining `p = 2e₀ + e₁` to `q = 2e₀ - e₁`, where
`e₀ = EuclideanSpace.single 0 1` and `e₁ = EuclideanSpace.single 1 1`. It
proves:

* `p ≠ q`, because their second coordinates are `1` and `-1`;
* `0 ∉ segment ℝ p q` and `e₀ ∉ segment ℝ p q`, because every point of that
  whole segment has first coordinate `2` (`test_segment_coord0`), while
  `0 0 = 0` and `e₀ 0 = 1`;
* the consumer's actual `z, γ`, with injectivity, closed embedding, exact
  image `[0,z] ∪ [z,e₀]`, range contained in `U`, and disjointness from the
  whole nondegenerate forbidden segment.

This is a nondegenerate forbidden-segment regression test, not a claim that
the segment blocks every path from `0` to `e₀` or that it obstructs the
straight segment `[0,e₀]`.

## Boundary

This is a finite compact two-leg polygonal arc, not an infinite proper ray, not
locally flat, and not a normal tube. It does not prove arbitrary protected-arc
avoidance, global ray/tube theorems, or the original Freedman theorem. The
reference concatenation helper is reused with attribution; no global ray or
tube statement is claimed.
