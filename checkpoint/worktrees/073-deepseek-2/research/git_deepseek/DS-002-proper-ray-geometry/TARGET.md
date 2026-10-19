# DS-002 proper ray geometry — target and bounded first producer

Writable scope: `research/git_deepseek/DS-002-proper-ray-geometry/`.

## Full target (the statement the module must eventually supply)

Let `E4 := EuclideanSpace ℝ (Fin 4)` and let `M` be the ORIGINAL Hausdorff,
second-countable, connected, noncompact topological 4-manifold with its original
topology and maximal atlas.  Let `p : ℕ → M` be injective and locally finite as a
family of singletons.  The required package is

```lean
∃ r : ℕ → C(Set.Ici (0 : ℝ), M),
  (∀ i, r i ⟨0, le_rfl⟩ = p i) ∧
  (∀ i, IsProperMap (r i)) ∧
  (∀ i, IsClosedEmbedding (r i)) ∧
  (∀ i j, i ≠ j → Disjoint (Set.range (r i)) (Set.range (r j))) ∧
  LocallyFinite (fun i => Set.range (r i)) ∧
  (∀ i t, LocallyFlatAt (r i t))            -- defined via ambient charts below
```

where local flatness at a point `x` of a ray `r` means: there are a chart
`φ : M ≃ₜ E4` on an open neighbourhood of `x` (domain `u ∋ x`), a point
`y : E4` and a unit vector `v : E4` such that, writing `L = {y + s • v | s ≥ 0}`
for the positive half-line, `φ '' (r '' Ici 0 ∩ u)` contains a relative
neighbourhood of `φ x` in `L` and `φ x` is an endpoint of the corresponding
half-open interval when `t = 0`.  This half-ray-at-endpoint model is the printed
Lashof p.308 flatness condition; it is deliberately NOT a new axiom or premise
of the producer.

Status: **not proved in this bounded attempt**.  The global proper-ray
construction with prescribed locally finite starts (CX109, proof `276bb534`) is
a continuous predecessor only; it gives no injectivity, disjointness or
flatness.  The missing geometric statements are recorded in `REPORT.md`.

## Bounded producer actually implemented here

The first consumed geometric step of the construction is chart-local polygonal
avoidance with fixed endpoints.  At a stage one has a chart codomain `U ⊆ E`
which is open and convex (a ball inside the original chart), finitely many
forbidden points `F` coming from already constructed rays, and two prescribed
points `a b ∈ U \ F`.  One must join `a` to `b` inside `U` while avoiding `F`.

Exact implemented statements (`ProperRayGeometry.lean`):

```lean
theorem exists_joinedIn_convex_compl_finset
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    (h : 1 < Module.rank ℝ E) {U : Set E} (hUopen : IsOpen U) (hUconv : Convex ℝ U)
    (F : Finset E) {a b : E} (ha : a ∈ U) (hb : b ∈ U)
    (haF : a ∉ (F : Set E)) (hbF : b ∉ (F : Set E)) :
    JoinedIn (U ∩ (F : Set E)ᶜ) a b

theorem exists_path_mem_convex_avoiding_finset ... :
    ∃ γ : Path a b, (∀ t, γ t ∈ U) ∧ ∀ t, γ t ∉ (F : Set E)

theorem exists_path_mem_ball_avoiding_finset
    (c : EuclideanSpace ℝ (Fin 4)) {ρ : ℝ} (hρ : 0 < ρ)
    (F : Finset (EuclideanSpace ℝ (Fin 4))) {a b : EuclideanSpace ℝ (Fin 4)}
    (ha : a ∈ Metric.ball c ρ) (hb : b ∈ Metric.ball c ρ)
    (haF : a ∉ (F : Set _)) (hbF : b ∉ (F : Set _)) :
    ∃ γ : Path a b, (∀ t, γ t ∈ Metric.ball c ρ) ∧
      ∀ t, γ t ∉ (F : Set (EuclideanSpace ℝ (Fin 4)))
```

## Exact consumer position

`exists_path_mem_ball_avoiding_finset` is consumed by the chart-local stage
extension: apply the inverse original chart to the ball path to obtain an
embedded (after injectivity strengthening, still open) path in `M` joining the
two chart points and avoiding the finitely many already placed ray points.  The
ball is chosen inside the original chart domain and contains the finite
obstacle set and the two endpoints.  The next missing strengthening is
`Function.Injective γ` (no self-intersection) together with the straight
half-line endpoint model; those are not claimed here.
