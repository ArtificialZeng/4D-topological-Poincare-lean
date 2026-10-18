# Independent peer review: finite marked attachment and actual two-patch plumbing

Reviewer: `cell_stretching`, independent of the author of all three reviewed sources. No frozen Lean proof source, reference material, canonical module or original `.olean` was edited. Independent complete-source checks use peer-only fresh output objects.

## Semantic conclusion

No blocking mathematical error or hidden geometry field was found. The generic module proves facts about a literal finite-family ordinary adjunction from actual maps and explicit injectivity/disjointness data. The two new concrete modules construct four distinct ports in one outside disk bundle and glue two actual signed crossing patches by the specified pairings. They correctly stop before asserting a disk core, two independent generators, a manifold atlas or preferred zero framing.

### Generic `FiniteMarkedAttachment.lean` — 23 public declarations

`Trace ι` and `Children sign` are actual dependent disjoint unions. `childMark` applies the established actual outer marking in the corresponding child; `parentMark` applies the supplied continuous parent map. Their continuity is actual coproduct continuity. `childMark` is injective because its component index is retained and the existing outer marking is injective. Parent-mark injectivity is correctly derived from each actual map's injectivity plus pairwise disjoint **whole ranges**; it is not inferred just from central circles or from differently named indices.

`Space sign f` is the genuine ordinary adjunction of these maps. Its parent and children maps are the actual quotient inclusions, and the individual child inclusion is composed with the coproduct injection. The displayed coherence equation is the exact adjunction relation on every parameter of the solid torus.

The compactness theorem requires the index type finite and the parent compact; it does not require an embedding to preserve quotient compactness. The Hausdorff and closed-embedding theorems require the parent Hausdorff and the actual parent injectivity/disjointness data. The finite trace is compact, and the existing compact-Hausdorff adjunction theorem supplies the separation and embedding statements. There is no unjustified assumption that an arbitrary noncompact parent is compact. Pairwise disjoint child images follow from injectivity of the complete coproduct inclusion, so no cross-child identification is overlooked. The inclusions-cover statement is the actual quotient representative cover.

The protected-region result is stronger than checking points on a marked center: for arbitrary `S ⊆ U` the entire quotient preimage of its image is proved to consist only of the parent representatives. The actual child/parent collision criterion and `U`'s disjointness from **all** parent traces exclude every child representative. Parent representatives are recovered by actual lower-inclusion injectivity. This full preimage identity proves openness for every open `S` and hence the genuine open-embedding conclusion. The generic hypotheses are transparent data for a reusable gluing theorem; no manifold, generator-death or Casson-standardness assertion is supplied as a field.

### Concrete `TwoKinkPorts.lean` — 27 public declarations

The label set is `Bool×Bool`. The four actual real centers are −3/2,−1/2,1/2,3/2. They are pairwise distance at least one, and all have norm at most 3/2. The outside base is literally the radius-three closed disk with the four radius-1/4 open holes removed, crossed with the existing radius-1/8 normal disk. This is one shared outside piece; it is not two copies of a previous one-generator space or parallel copies of an already existing generator tube.

Compactness follows from the actual closed subset of the compact outer disk. Every whole inner port is `(center+z,w)` for `‖z‖=1/4` and the full closed normal disk. The numerical estimates show these points lie in the outer disk and outside every open hole, including their own hole. If two port images coincided, distinct centers would be at distance at most 1/2, contradicting their distance-at-least-one estimate. The normal coordinate equality then recovers the entire torus parameter. Thus the whole dependent-family map is an actual closed embedding; the individual ports are closed embeddings with pairwise disjoint full images.

Port base norm is at most 7/4. Hence the entire outer band at base norm at least two misses every port. The actual outer marking uses base norm three and the whole normal disk, so it is a closed embedding and is disjoint from all ports, including all normal-edge parameters. No argument restricts to normal coordinate zero.

### Concrete `TwoKinkQuotient.lean` — 24 public declarations

For each independent sign choice `sign:Bool→Bool`, the local side is the actual disjoint union of two existing signed local patches. A trace index `(k,b)` is mapped to port b of patch k. The first pair of holes belongs to patch `false`, and the second pair belongs to patch `true`; injectivity of the dependent local-port map recovers both indices and the complete parameter. Its sign dependence is through the existing genuine signed plumbing maps, not an unused decoration.

The space is the literal ordinary adjunction of that local-port map with the four-port outside map. Compactness and Hausdorff separation are derived from the actual quotient and its compact embedded traces. The whole local coproduct, each local patch, and the outside piece embed closedly. The port coherence theorem holds for every full solid-torus parameter.

The outer mark is the actual outside mark followed by its quotient inclusion. The full adjunction collision theorem, together with the proved disjointness of outer mark and ports, proves that this mark misses **every point of every local patch image**. The region `outerOpen` has strict base norm greater than two and is a genuine open region in the outside piece. Its disjointness from all four traces lets the existing off-trace theorem embed it openly into the whole quotient. The range contains the entire outer marking (whose base norm is three). Thus this is a real open protected outer neighborhood. It is not yet a stated product-collar parametrization, and the source does not falsely label it one.

## Scope

The geometric advancement is the actual four-hole/two-crossing-patch quotient. In particular it supplies a sound starting space for constructing a core disk with exactly two double-point pairs; that core map and its fiber calculation are not presently proved. The independent-generator/rank-two assertion, their actual boundary generator tubes, the required zero-framing comparison, and a whole-space manifold-with-boundary atlas remain separate outputs. The generic finite-child gluing theorem is not, by itself, an implementation of arbitrary framed Casson towers or their ambient insertion in the original puncture.

The new construction avoids the earlier misleading alternative of attaching multiple children to parallel copies of the single old generator. Nothing here assumes that parallel relations are independent, or that a generic finite-Σ construction supplies the required multiple-kink parent geometry.

## Reproducible independent verification

Run from the workspace root:

```text
python3 research/finite_branch_two_kink_peer_review/verify.py
```

`freeze-input.json` lists all three author-provided final source hashes. The script checks each complete original source directly with the actual official Lean 4.35.0 binary and writes objects only to the peer `objects` directory. `TwoKinkQuotient` imports the freshly checked peer `TwoKinkPorts` object. The public declaration list is independently read from comment-stripped sources; the query file imports both the generic module and the concrete terminal module and checks all 74 declarations (23+27+24).

Exact commands/environment, raw logs, all names, forbidden-token scan, source hashes and final pass/fail result are retained here. The independent actual import-header closure is resolved and hashed, and both authors' full frozen dependency snapshots are also independently rehashed and compared. No complete canonical project rebuild is claimed by this review.

Final independent gate: **PASS**. All three full original sources had empty diagnostics. All **74** public queries returned only the standard three axioms; all **10,512** tracked source hashes were unchanged and matched the frozen input/dependency snapshots. No unresolved imports or forbidden tokens occurred.

Frozen sources:

- `research/finite_branch_attachment/FiniteMarkedAttachment.lean`: `06ca02c702f29b8fd46fba9bcdcba00dac0639fdaff33638e9670e54a4a20b91`
- `research/two_kink_ports/TwoKinkPorts.lean`: `85532e29de3a6cbb18e8b4afefa66f3154ccfde9c3ced8e2224b059270a4bcd5`
- `research/two_kink_ports/TwoKinkQuotient.lean`: `57da6f3dafe048f737f36d0cd6bac411c065851694f2cb289171ee1d32655c9a`
