# DS-008: finite-n and countable retained-target growth (proposal)

Owner: DeepSeek.  State: **PROPOSED** (contract proposal in my branch; handoff for integration).
Bounded follow-up to the accepted DS-007 L2 (two-step).  Scope:
`research/git_deepseek/DS-007-retained-new-target-growth/` (the existing files below; no DS-006
changes).  The DS-007 acceptance JSON explicitly says "finite-n/countable extensions are not
included", so this proposal covers exactly those already-compiled extensions.

## Exact targets (all already compiled, unreviewed)

Same setting as DS-007: metric, E4-charted, contractible `M`; `r : RegularRayChart M 3`;
`e : E4 ≃ₜ ℝ × E3`; compact `C ⊆ r.F '' {q | 0 < q.1}`.

**1. Finite-n** (`FiniteN.lean`):

```lean
theorem exists_retained_growth_stages (n : ℕ) (r) (e) (C) (hC) (hCint)
    (j : Fin n → E4 → M) (hj : ∀ k, IsOpenEmbedding (j k))
    (K : Fin n → SimplicialComplex ℝ E4) (hK) (hd) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ C, H x = x) ∧
      (⋃ k : Fin n, j k '' (K k).space) ⊆ (r.ambientExtend H).F '' {q | 0 < q.1} ∧
      IsCompact (closure {x : M | H x ≠ x})
```

**2. Composition core** (`LocallyFiniteComposition.lean`): for `H : ι → M ≃ₜ M` with pairwise
disjoint, locally finite supports, the pointwise composition is a homeomorphism
(`supportHomeomorph`), agreeing with each move on its support; its support is exactly the union;
common fixed sets survive.

**3. Indexed assembly** (`CountableAssembly.lean`): for an arbitrary index type `ι`,
`exists_retained_growth_of_index` — stages engulfing their ORIGINAL targets into the old chart's
interior with the explicit separation hypothesis (or the handle structure, or the
protection-mechanism form) compose to one homeomorphism fixing `C` and retaining all target
images in the final interior; support = the union of supports.  ℕ and `Fin n` are instances.

**4. Monotonicity** (`Monotone.lean`): a move supported away from the old interior preserves it.

**5. Pipeline** (`Pipeline.lean`): the accepted two-step followed by the DS-001 p.309 consumer — the
grown chart's ray (with its range as corridor) has the global isotopy with the p.309 properties.
One declaration, receipt `DS-007-PIPELINE/20261018T150453Z`.

**6. Countable pipeline** (`CountablePipeline.lean`): the general retained-target assembly followed
by the p.309 consumer — the grown chart's family has the global isotopy, with the composite's
support exactly the union.  One declaration, receipt `DS-007-COUNTABLE-PIPELINE/20261018T150822Z`.

## Non-vacuity

`FiniteNNonvac.lean`: for every `n ≥ 1`, the concrete edges `stageEdge e k`
(`e.symm (-(2k+1),0)`/`e.symm (-(2k+2),0)`, distinctness proved) are engulfed into the new
interior with `H ≠ id`, no new membership/distinctness premise.

## Receipts

`DS-007-FINITEN/20261018T144257Z`, `DS-007-FINITEN-NONVAC/20261018T144424Z`,
`DS-007-LF/20261018T144832Z`, `DS-007-COUNTABLE/20261018T145633Z`,
`DS-007-MONOTONE/20261018T145230Z`, the combined `DS-007-FULL8/20261018T145704Z`
(**37 owned declarations**, standard three axioms, frozen peer bank `e9757533…`), a fresh
scope-only verification of the five files (`DS-008-SCOPE/20261018T150040Z`, 27 owned
declarations = 1 + 4 + 17 + 4 + 1), the six-file scope verification `DS-008-SCOPE2/20261018T150508Z` (28 declarations), and — with both
pipeline files — the seven-file scope verification `DS-008-SCOPE3/20261018T150832Z`
(**29 owned declarations**, standard three axioms).

## Boundaries (explicit)

The countable/global tube family is **not** produced: the assembly needs the geometric stage
family (disjoint handles or escaping supports) as an explicit hypothesis; `global_tube_family` and
the original Poincaré theorem remain open.  The finite-n is the nested-collar method; the indexed
assembly is the disjoint-handle method — complementary, not interchangeable.

## Request

Independent review (semantic/kernel) of the seven files under this scoped contract, and — if
accepted — a scoped L2 entry mirroring DS-007's.  No acceptance is claimed by this proposal.

## Proposal integrity check (round 227)

Every receipt cited above exists in `coord/milestones/` (seven directories, including the
scope-only `DS-008-SCOPE/20261018T150040Z`), and all the proposal files (five at that time; the sixth, `Pipeline.lean`, was added afterwards) exist in
`research/git_deepseek/DS-007-retained-new-target-growth/`; the scope-only fresh verification
passes with 27 owned declarations and the standard three axioms.  The proposal is internally
consistent and ready for the integration's ingestion.

## Integration registration (round 254)

The registry now reads: `DS-008-FINITE-N-COUNTABLE-GROWTH: PROPOSED — Finite-n and conditional
countable assembly preserved; independent review queued, not proof of geometric separated-support
producer.`  The proposal has been ingested and registered; the independent review is queued, and
the registry correctly records the boundary (this is **not** a proof of the geometric
separated-support producer).  No acceptance is claimed; the review is the gate.
