# Freeze: CL-RESUME-COMPACT-CHART-PIECE-COVER

- **Build.** `source/CompactChartPieceTarget.lean` is built as `build/CompactChartPieceTarget-001.json`: exit 0, zero warnings, std3. It is byte-identical to probe run `001` and committed BEFORE any proof.
- **Environment.** My objects directory, then root's COMMITTED `actual_local_track_branch_readout` LEAN_PATH verbatim (`66f71a17b`, 1108 entries). This is the real consumer's path, so root can prepend my objects directly. The new module names `CompactChartPiece*` were checked unused on it.
- **Imports.** Only `IncomingAtlas` and `ManifoldRelativeTarget`.
- **`chartLocalPieceTarget`.** Take any `X : Type` with `[TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]`, any `φ : PartialDiffeomorph ICoord JFour Ambient X ∞`, any `g : ℂ → Ambient` with `ContDiff ℝ ∞ g`, and any `x` with `g x ∈ φ.source`. Then there is `δ > 0` with `g '' closedBall x δ ⊆ φ.source`, and there is `e : ℂ → X` with `ContMDiff IPlane JFour ∞ e` and `∀ y ∈ closedBall x δ, e y = φ (g y)`.
- **`chartCompactPieceCoverTarget`** (the contract's form). For every compact `K` with `∀ x ∈ K, g x ∈ φ.source`: `∃ n (e : Fin n → ℂ → X) (L : Fin n → Set ℂ)`, with the `e i` smooth, the `L i` compact, and `∀ x ∈ K, ∃ i, x ∈ L i ∧ e i x = φ (g x)`.
- **`chartCompactPieceFaithfulTarget`.** The same, plus `∀ i, ∀ y ∈ L i, g y ∈ φ.source ∧ e i y = φ (g y)`.
- **`ieChartCompactPieceCoverTarget`.** For all `T`, `v : Vertex T 1`, `idx : FIndex T v`, smooth `g` and compact `K` with `g x ∈ fSrc T v idx` on `K`, under `lChartedSpace (ieFamily T v)`: finite smooth pieces with compact `L i`, satisfying
  - `∀ x ∈ K, ∀ hx, ∃ i, x ∈ L i ∧ e i x = fMap T v idx ⟨g x, hx⟩`;
  - `∀ i, ∀ y ∈ L i, ∃ hy, e i y = fMap T v idx ⟨g y, hy⟩`.
- **`compactChartPieceTarget`** is the conjunction. `compactChartPieceExactRaw` is the literal raw consumer.
- No input beyond the contract's explicit quantifiers. `IsManifold` is not even needed, because `ContMDiffAt.comp` only needs charted spaces.
