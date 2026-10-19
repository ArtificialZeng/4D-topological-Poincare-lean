# DS070 — compact collapse properness and the actual levelwise quotient

Status: two typechecked proof obligations; no checkpoint proof is supplied in this packet. Continue directly from CP1 to CP2 without waiting for ordinary review.

## Exact scope and targets

Suggested worker scope: `research/git_deepseek/DS-070-compact-collapse-quotient/`.
Output module: `CompactCollapseQuotient.lean`.
Namespace: `DS070CompactCollapseQuotient`.
Import `CompactCollapseQuotientContract`; open `Poincare4D.BingShrinking.Whitehead` and its `CompactCollapseQuotientContract` namespace.

- `compact_collapse_checkpoint : CompactCollapseCheckpoint.{u}` — for **every** original `X : Type u` with `MetricSpace X` and nonempty compact `K : Set X`, prove `IsProperMap (collapseMap K) ∧ IsQuotientMap (collapseMap K)`.
- `actual_level_collapse_checkpoint : ActualLevelCollapseCheckpoint` — prove the same two properties for the existing literal `PrototypeLimitQuotientContract.levelCollapse : Ambient → Collapse whSpatial × ℝ`.

Retain original maps, types and metric topologies. Do not add `ProperSpace X`, `CompactSpace X`, nullity, flatness, shrinking, quotient or properness inputs. Do not rebuild or replace `Collapse`, `collapseMap`, `whSpatial`, `levelCollapse`, or their metrics.

## Mandatory reuse / exact remaining work

The full short `DesignProperQuotient.lean` was read. Its theorem
`Poincare4D.BingShrinking.Whitehead.isClosedMap_collapseMap hK hne`
**already proves generic closedness without any ambient proper-space condition**. It originated at Claude `063f21a344108720482706cb036f707048a69a25` and remains in `6a29c34a9f87e940c617051c3a9cd53e3822de69`. Do not prove its compactness/modulus/sequence argument again.

A narrow search of the relevant `Design*.lean` and `*Quotient*.lean` found no `IsProperMap`, `IsQuotientMap` or compact-fiber producer for these maps. Thus CP1 still needs the real compact-fiber argument plus the standard proper/quotient implications; CP2 still needs the real original coordinate/product transport.

CP1 route:

1. For any quotient point y choose x with `collapseMap K x = y` by `surjective_collapseMap`.
2. The fiber is closed by `continuous_collapseMap`, and `collapseMap_eq_iff K hK.isClosed hne` puts it inside the compact set `{x} ∪ K` (or identify it explicitly with `{x}` / K). This gives compact fibers without any proper ambient metric assumption.
3. Apply `isProperMap_iff_isClosedMap_and_compact_fibers` using the existing closedness and continuity.
4. Apply `IsClosedMap.isQuotientMap` with the same existing continuity and surjectivity.

CP2 route:

1. Use `PrototypeLimitQuotientContract.isCompact_whSpatial` and `whSpatial_nonempty` in CP1 with the original spatial `Real.Angle × ℂ`.
2. `Ambient` is **definitionally `Real.Angle × (ℝ × ℂ)`**, and `levelCollapse x` is `(collapseMap whSpatial (x.1, x.2.2), x.2.1)`. Use the coordinate permutation homeomorphism to `(Real.Angle × ℂ) × ℝ`, then `Prod.map (collapseMap whSpatial) id`. For example combine `Homeomorph.prodCongr (Homeomorph.refl Real.Angle) (Homeomorph.prodComm ℝ ℂ)` with `(Homeomorph.prodAssoc Real.Angle ℂ ℝ).symm`.
3. `IsProperMap.prodMap` plus `isProperMap_id` and `Homeomorph.isProperMap` yields properness. Prove the exact equality with the original `levelCollapse`, rather than silently changing the map.
4. Derive surjectivity from the product and coordinate permutation, then closedness + continuity + surjectivity gives the quotient property.

The maps already have actual metric fiber laws. The present theorem supplies the missing quotient-topology justification. It does **not** turn compact injective images into locally flat disks, nor prove a near-homeomorphism, signed/ramified alpha, Casson standardness, DET or Poincaré.

## APIs and producer files

- Claude `shrinking/WhiteheadQuotient.lean`: `continuous_collapseMap`, `surjective_collapseMap`, `collapseMap_eq_iff`.
- Claude `shrinking/DesignProperQuotient.lean:92`: `isClosedMap_collapseMap`.
- Claude `shrinking/WhiteheadLimitQuotient.lean:40,44,73`: compact/nonempty spatial continuum and original `continuous_levelCollapse`.
- `Mathlib/Topology/Maps/Proper/Basic.lean:225`: `isProperMap_iff_isClosedMap_and_compact_fibers`; `:162` product; `:271` proper identity; `Homeomorph.isProperMap` immediately above.
- `Mathlib/Topology/Maps/Basic.lean:576`: `IsClosedMap.isQuotientMap`.

## Actual consumer and validation

The result lets actual decomposition/quotient relation and lifting consumers use the existing metric target as the genuine topological quotient of the same original spatial/level decomposition. Combined with original quotient-image nullity and disk injectivity, it is groundwork for the prototype design consumer; those geometric facts are unchanged.

Use the packet's `environment.json` with own output objects prepended and packet objects retained. `python3 compile.py CompactCollapseQuotient` compiles actual worker source with official Lean 4.35.0. Audit the two actual checkpoint theorems (and any owned helpers), commit exact own scope, then write handoff with SHA/build/axiom evidence. Do not recompile unchanged Claude, DS068 or DS069 producers.

Fixed specification8b967582; read-only source/objects/environment/driver at `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/compact_collapse_quotient_contract/`. Current closed-map producer is Claude DesignProperQuotient (mandatory reuse), not a new DS070 obligation.
