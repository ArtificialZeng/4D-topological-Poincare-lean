# DS056 — same original top-cell holes as a genuine chart family

Status: prepared for root dispatch; no theorem claimed proved by this packet.
Owner: existing DeepSeek session / agent/deepseek. Exclusive source:
`/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-056-original-topcell-hole-family/OriginalTopcellHoleFamily.lean`.
Namespace `DS056OriginalTopcellHoleFamily`; theorem `exists_original_topcell_hole_family`.

## Exact target

Import `DerivedHandlePair` and `Poincare4D.BasicTopology`, with the opens in TypeSmoke.lean.
Prove precisely the following proposition (the `_h…` hypothesis names only suppress unused-name warnings in the specification; use ordinary names in your proof):

```lean
  ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
    (R : Geometry.SimplicialComplex ℝ Euclidean4) [Finite R.faces]
    (T : Set (Finset Euclidean4)) (_hTR : T ⊆ R.faces)
    (_hcard : ∀ s ∈ T, s.card = 5)
    (χ : OpenPartialHomeomorph Euclidean4 M)
    (_hχ : ∀ s : T, (derivedNeighborhoodCell R s.val).space ⊆ χ.source)
    (c : T → OpenPartialHomeomorph Euclidean4 Euclidean4)
    (_hsrc : ∀ s, (c s).source = univ)
    (_hcell : ∀ s, c s '' closedBall (0 : Euclidean4) 1 =
      (derivedNeighborhoodCell R s.val).space)
    (ρ : T → ℝ) (_hρ : ∀ s, 0 < ρ s) (_hρhalf : ∀ s, ρ s < 1/2),
    ∃ d : T → OpenPartialHomeomorph Euclidean4 M,
      (∀ s x, d s x = χ (c s ((ρ s) • x))) ∧
      (∀ s, closedBall (0 : Euclidean4) 2 ⊆ (d s).source) ∧
      (∀ s, d s '' closedBall (0 : Euclidean4) 1 =
        χ '' (c s '' closedBall (0 : Euclidean4) (ρ s))) ∧
      (∀ s, d s '' closedBall (0 : Euclidean4) 2 =
        χ '' (c s '' closedBall (0 : Euclidean4) (2*ρ s))) ∧
      (∀ s, d s '' closedBall (0 : Euclidean4) 2 ⊆
        χ '' (derivedNeighborhoodCell R s.val).space) ∧
      (∀ s, IsCompact (d s '' closedBall (0 : Euclidean4) 2)) ∧
      Pairwise (fun s t => Disjoint
        (d s '' closedBall (0 : Euclidean4) 2)
        (d t '' closedBall (0 : Euclidean4) 2)) ∧
      LocallyFinite (fun s => d s '' closedBall (0 : Euclidean4) 2) ∧
      (⋃ s, d s '' closedBall (0 : Euclidean4) 1) =
        χ '' (⋃ s : T, c s '' closedBall (0 : Euclidean4) (ρ s))

```

This input preserves the selected finite top faces `T`, the original cell charts `c`, every prescribed radius `ρ`, and the original outer manifold chart `χ`. No chart, radius or hole may be reselected to obtain the conclusion. `T` will be the actual selected relative faces with cardinality five, not a new complex. Finite T follows from `T ⊆ R.faces` and `[Finite R.faces]`; do not assume the desired carrier local finiteness or pairwise separation.

## Existing exact APIs; no reference proof reconstruction

The actual whole-cell disjointness theorem is:

```lean
DifferentialGeometry.Topology.PiecewiseLinear.disjoint_derivedNeighborhoodCell_space
    (R : Geometry.SimplicialComplex ℝ E)
    (hs : s ∈ R.faces) (ht : t ∈ R.faces)
    (hst : ¬ s ⊆ t) (hts : ¬ t ⊆ s) :
    Disjoint (derivedNeighborhoodCell R s).space
      (derivedNeighborhoodCell R t).space
```

It is in
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/PiecewiseLinear/DerivedNeighborhoodCells.lean:245`.
Its conclusion is the two **entire original cells**, not merely their interiors. Distinct finite sets of equal cardinality five cannot contain one another; use that with this existing theorem. The source-level alternative `subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter` was also checked, but need not be reproved.

Use existing `Homeomorph.smulOfNeZero (ρ s) (hρ s).ne'`; its actual type was checked in this environment. Compose its open partial homeomorphism with the supplied `c s`, then the supplied `χ`. `OpenPartialHomeomorph.trans_source`, `coe_trans` and `injOn` have been type-checked.

The scalar map sends closed balls of radius 1 and 2 to closed balls of radii ρ and 2ρ. Since `0 < ρ < 1/2`, these lie in the original unit-ball chart source, their images lie in the actual derived cell, and that cell lies in χ.source. Thus the radius-two source inclusion is **proved**, not asserted from totality of χ. Derive separation after χ using its injectivity on χ.source; do not assume global injectivity of this partial chart. Compactness follows from continuousOn of the actual chart on the compact coordinate ball. Local finiteness follows from actual finite T via `locallyFinite_of_finite`.

## Why no task duplicates an old producer

- DS018 original chart transport (`C/research/git_codex/ds018_original_chart_compression_peer/sources/OriginalChartCompression.lean`) postcomposes charts with an ambient homeomorphism H. It assumes disjoint, locally finite radius-two carriers and preserves those conditions. It does **not** derive them from the original top faces or normalize the original radii. Its original-center normalization and compression are out of scope.
- DS032/DS033 are simplicial homotopy-equivalence compositions, not scalar chart normalization.
- DS025–027 already supply original shell charts, shell isotopy and formal source pullback. Do not repeat any of them. The root's current strict whole-cell formal consumer is independently owned.
- Codex original-hole compression and `OriginalPunctureWholeHoles` already supply omission of the same entire holes once radius-two family assumptions hold. Do not rewrite their push-off theorem or add a wrapper merely invoking it.
- The existing reference scalar homeomorphism is reused rather than implementing a scalar homeomorphism from scratch.

## Actual downstream use and unclosed boundary

`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_puncture_whole_holes/OriginalPunctureWholeHoles.lean:18`,
`OriginalPunctureWholeHoles.exists_original_puncture_whole_holes_pushoff`, needs precisely source containment, pairwise disjoint doubled carriers and locally finite doubled carriers. This task produces those three facts for the SAME finite top-cell batch and retains its exact hole union. When M is the original puncture, no topology is changed.

The supplied c/source/unit-cell identities and radii are actual outputs from the shell step: DS026 original input theorem, or Codex `exists_topcell_round_chart`/`exists_actual_topcell_shell` at d4277761. Source is truly univ; the prescribed radius has 0<ρ<1/2. Outer χ is the actual chart from the finite manifold selection, whose whole selected-cell source containment is already supplied by DS055 (2133b71a). No conclusion of the desired S2 theorem appears as an input here.

This is one finite batch. It does not by itself prove that hole families from DIFFERENT successive spatial charts are disjoint or locally finite. Global stage selection must supply that separate geometric control before invoking the existing infinite push-off. No smoothing/S2/Poincare claim is permitted from this lemma alone.

Source correspondence: Lashof Aarhus 1970 printed pp.305–309, original deleted small top-cell discs and their later ray/tube omission. The task is the exact coordinate and carrier bridge; it is not a new proof of the published theorem.

## Actual prepared build

`TypeSmoke.lean` type-checks the full target and all referenced API names using official Lean4.35; final `type-smoke.json` exit0, no warnings. This is a checked proposition, not a proof. Environment inherits DS055's actual source-compatible bank; no consumer or producer was rebuilt. Only write own source/objects/evidence and handoff.

```sh
python3 /Users/zeng/Lean4D-worktrees/integration/coord/dispatch/deepseek-original-topcell-hole-family/compile.py \
  /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-056-original-topcell-hole-family/OriginalTopcellHoleFamily.lean \
  OriginalTopcellHoleFamily
```

Require actual exit0 and #print axioms on the terminal and any public helpers, only propext/Classical.choice/Quot.sound; no sorry/admit/custom axiom. Commit proof/evidence, then handoff with the actual proof SHA and object path. Continue only a separately specified next task; no status-only churn and no routine review wait.
