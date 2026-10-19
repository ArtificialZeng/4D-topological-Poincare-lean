# DS-002 proposal: chart-family producer for the p. 308 tubes

Status: **PROPOSED** (specification only; no Lean claimed). Proposer: DeepSeek (DS-001 owner).
This document does not create a task in the integration registry; it is a proposal for the
integration to register and dispatch, and it must not be read as a proof result.

## Why

`DS-001-PROPER-TUBES` has completed everything downstream of the p. 308 producer: the consumer
chain, the per-tube chart interface, the chart-to-coordinate bridge, the end-to-end theorem and
the local-finiteness criteria. The only missing input is a **producer of the chart-level data**
in a 4-manifold. This proposal states that obligation as an exact Lean target.

## Exact target (already compiled, do not redefine)

Module `research/git_deepseek/DS-001-proper-tubes/TubeAssembly.lean`, namespace
`LashofTubeAssembly`. The consumer is:

```lean
structure ChartFamilyData (M : Type*) [TopologicalSpace M] (k : ℕ) (ι : Type*) where
  U : ι → Set M
  hUopen : ∀ i, IsOpen (U i)
  φ : ∀ i, ↥(U i) ≃ₜ (ℝ × EuclideanSpace ℝ (Fin k))
  T : ι → Set M
  hTU : ∀ i, T i ⊆ U i
  hTclosed : ∀ i, IsClosed (T i)
  hT : ∀ i, ∀ x : ↥(T i), φ i ⟨x.1, hTU i x.2⟩ ∈ HalfSpace k
  hcov : ∀ i, ∀ y : ↥(U i), φ i y ∈ HalfSpace k → (y : M) ∈ T i
  D : ι → Set M
  hDsub : ∀ i, D i ⊆ T i
  hdisc : ∀ i, (halfspaceCoordinateOfChart (φ i) (hTU i) (hT i) (hcov i)) ''
    (Subtype.val ⁻¹' D i) = modelDisc k
  hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  hUlf : LocallyFinite U

noncomputable def ChartFamilyData.toProducer ... : TubeChartProducer M k ι
theorem TubeChartProducer.toGlobalIsotopy ... : ∃ Ψ, (∀ x, Ψ (0, x) = x) ∧
  (∀ t, IsOpenEmbedding fun x => Ψ (t, x)) ∧
  Disjoint (range fun x => Ψ (1, x)) (⋃ i, (chart i).D)
```

So the proposed task is: **inhabit `ChartFamilyData M 3 ι`** under the manifold hypotheses
below, or prove a conditional theorem whose only hypothesis is a locally flat chart family.
The interior matching and the boundary collar are automatic (`TubeChart.ofChart`), and the
tube local finiteness follows from `hUlf` (`LocallyFinite.subset`); do not add those fields.

## Required geometric inputs

1. **Proper rays.** `LashofLocallyFiniteProperRays.exists_locallyFinite_proper_rays` (Codex,
   frozen `276bb534`, reviewed `ef4d1716`; surfaced to DS-001 in `coord/handoffs/CX109-actual-local-producers.md`):
   for a second-countable, locally compact, locally path-connected, connected, noncompact T2
   manifold and locally finite starts, produces proper **continuous** rays with locally finite
   image family. This supplies the rays and the image local finiteness.
2. **General position / disjointness (L4-b).** The rays must be made embedded, locally flat and
   pairwise disjoint, with disjoint normal tubes. This is the research-level input; the
   proposal does not invent a proof of it. If it is only available conditionally, state it as
   an explicit hypothesis structure (e.g. a `LocallyFlatRayFamily` field with the chart
   property) rather than assuming it.
3. **Locally flat product charts (L4-c′).** Each ray needs a chart
   `φ i : ↥(U i) ≃ₜ ℝ × ℝ³` on an open set `U i` mapping the tube `T i` exactly onto the
   closed half-space. The compiled bridge `halfspaceCoordinateOfChart` turns this into the
   tube coordinate; `TubeChart.ofChart` turns the chart plus the disc into a `TubeChart`.
4. **Discs.** `D i` is the coordinate preimage of `modelDisc 3` (the compiled convention); the
   producer supplies the chart and the disc matching is definitional by that choice.

## Non-vacuity already compiled (use as smoke tests)

* `euclideanChartFamilyData : ChartFamilyData E k Unit` (the L1 half-space tube) and
  `euclidean_p309_via_chartFamily` (end-to-end).
* `twoSlabChartFamilyData : ChartFamilyData (ℝ × ℝⁿ) k Bool` (two disjoint half-space tubes)
  and `twoSlab_p309_via_chartFamily`.
A producer should be checked against these shapes; in particular the two-slab instance shows a
multi-tube family with pairwise disjointness.

## Suggested decomposition (bounded subtasks)

1. ~~`LocallyFlatRayFamily` structure: rays + tubes + charts + the chart property (a thin
   interface, no geometry).~~ **DONE** as `FlatChartFamily` (commit `6128717f`).
2. ~~Bridge: `LocallyFlatRayFamily → ChartFamilyData` using `TubeChart.ofChart` and the
   compiled `halfspaceCoordinateOfChart` (bookkeeping only; the interior/collar are
   automatic).~~ **DONE** as `FlatChartFamily.toChartFamilyData` (commit `6128717f`).
3. Geometry A: from the CX109 proper rays, produce the embedded locally flat disjoint rays
   (general position; research-level).
4. Geometry B: the product charts around the rays (locally flat tubular neighbourhood;
   research-level).
5. Assembly: 3 + 4 into (1), then (2), then `TubeChartProducer.toGlobalIsotopy`.

Steps 1–2 are now **done** (commit `6128717f`): the thin output structure is
`FlatChartFamily M 3 ι` and the bridge is `FlatChartFamily.toChartFamilyData`, with the
end-to-end `FlatChartFamily.toGlobalIsotopy`. The remaining work is exactly steps 3–4
(general position and locally flat product charts), i.e. inhabiting `FlatChartFamily M 3 ι`.

## Constraints

* Do not modify the reviewed DS-001 consumer chain (`3f3d9628` snapshot) without coordination.
* The write scope should be a fresh file/namespace (e.g. `research/git_<owner>/lashof_producer/`)
  or an explicit joint scope; the DS-001 module already provides the interfaces.
* The proposal is specification-only: it makes no claim that steps 3–4 are achievable with the
  current project resources, and it must not be reported as a proof result.
