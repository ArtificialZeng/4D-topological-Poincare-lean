# MixedTriplePosition — independent semantic and kernel review

**FINAL PASS**. Read every line of the 312-line final source, including `AvoidOn`, all seven public theorem proofs and private `exists_common_bound`. Independently compiled the entire source to own fresh objects on official Lean 4.35.0, then queried every public declaration. No source or configuration was changed. No mathematical blocker or repair recommendation was found.

Source: [MixedTriplePosition.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/MixedTriplePosition.lean); SHA256 **`db41df13d8a36b877c8d9fc2fb6abb9334ea981928e64d292a3ef944372aec1b`**.

Evidence: [verification.json](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mixed_triple_position_peer_review/evidence/verification.json), [all eight public queries](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mixed_triple_position_peer_review/evidence/AxiomAudit.lean), [before](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mixed_triple_position_peer_review/evidence/scope-hashes-before.json), [after](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mixed_triple_position_peer_review/evidence/scope-hashes-after.json). Reproduce: `python3 research/mixed_triple_position_peer_review/verify.py`.

## What the predicate means

`AvoidOn δ f T L` (19–21) means: for every external patch `i`, every **ordered source pair** `(z,w)∈T`, and every `u∈L i`, the two evaluations of the **same disk** do not simultaneously equal `f i u`. It is a mixed `δ(z)=δ(w)=f_i(u)` exclusion. It is not a claim that `δ` is embedded, that the external surface has unique fibres, or that all pairs of auxiliary disks are already in general position.

## All actual construction steps checked

- The private finite common bound (23–39) is a positive finite minimum construction, including the empty family. It does not silently assume a uniform bound for an infinite family.
- `exists_small_avoiding_pair_translations` (44–69) uses the actual globally differentiable map `((z,w),u)↦(δz-f_i u,δw-f_i u)`, from real dimension **6** to **8**. Countable-image avoidance really selects the independent translation pair. If both translated evaluations equalled the same external value, that pair would lie in this actual image; the two algebraic equalities have the correct signs. The target parameter is not assumed generic as an input.
- `exists_double_separating_cutoffs` (73–89) applies the existing actual bump construction at `(z,w)` and the reversed pair. Intersecting the two actual open pair neighborhoods gives the four exact values `(1,0,0,1)`. Both centers being movable and distinct are used explicitly. Whole cutoff supports lie in `W`; their overlap away from this marked neighborhood is harmless and is handled by DoubleCutoff's full transition estimates.
- `exists_small_preserving_avoidance` (93–107) applies compact triple stability to the actual **`T×L_i`** and takes a common positive bound for finite `i`. It preserves avoidance of new as well as old candidate triples, but only on those compact domains.
- The actual pair-region step (111–143) first derives the old-region C⁰ stability threshold and then obtains the same chosen parameter's genuine C⁰/C¹-small immersed double-cutoff map. On the new pair region the four cutoff values make it **exactly** the independent translations selected above. On the old compact region C⁰ stability applies. No final-map avoidance witness or desired next move is supplied as a hypothesis.
- The finite-region induction (147–210) really perturbs its current map `d`, not a stale original map. It includes `B` and all previously handled compact `A_k` in the preservation domain, preserves original immersion on `S`, divides each value/derivative error budget by two, and unions the actual compact source supports. The composed fixed-germ direction is correct. `S` need not be compact: only the supports and preservation regions used by each step are compact.
- The movable-pair theorem (215–251) constructs every cutoff and neighborhood, chooses actual small closed pair balls inside those neighborhoods, extracts a finite subcover of `T`, and invokes the preceding induction. It does not assume the finite cover, cutoffs or final map. Arbitrary (even uncountable) source-pair indexing is reduced to a finite subcover; only the external patch family is finite.

## Exact meaning of the relative protected hypothesis

The final theorem (258–310) assumes **initial** mixed-triple exclusion whenever **at least one** source lies outside `W` (265–266). This is stronger than the self-position theorem's *both*-protected-pair regularity. It is an explicit condition on the original `δ`; it is neither an assumption about the unknown final `g` nor a conclusion proved from an arbitrary original Whitney boundary.

The proof uses this hypothesis correctly and materially. The actual coincidence locus `Q_i⊂T×L_i` is closed and compact; the finite union `Bad` of its pair projections is compact (274–283). Initial protected avoidance forces **all** of `Bad` into `W×W` (284–291). A positive closed-thickening radius keeps it there. The near region `A=T∩cthickening(r,Bad)` is genuinely movable, while the complementary compact `B=T\thickening(r,Bad)` is initially triple-free. Movable-pair construction handles `A` and uniform C⁰ stability preserves `B`; these regions really cover all of `T` (308–310). No point near their boundary or protected-source pair is omitted. Empty `Bad` is also covered.

When the Whitney boundary lies on the external surface, verifying this protected hypothesis includes proving that its relevant protected values are not also attained at another relevant disk source. Boundary germ preservation by itself, finiteness of self-pairs by itself, or ordinary data at just one exit point does **not** provide that statement. Its geometric verification remains a separate obligation, exactly as the source comments state.

## Scope limits relevant to the next consumer

The output gives one smooth disk with immersion on `S`, global value/derivative error control, compactly supported modification inside `W`, and avoidance on the given compact **distinct-pair `T`** against the given compact **`L_i`**. It does not itself capture all possible external source parameters outside `L_i`, all self-pairs outside `T`, or every point of the open source disk. Those require the properness/near-diagonal-separation localization consumers.

It also does not exclude `g(z)=f_i(u)=f_j(v)` for distinct external sheets or prove external `f`-fibre uniqueness. It is one precise mixed-triple component of the ordinary-intersection input. No properness, finite exceptional fibres, full normal Whitney collar, final clearing regular homotopy, arbitrary-manifold filling or complete Lemma 3.1 is claimed here.

## Verification scope

Fresh whole-source compilation: exit 0, empty diagnostic log. All **8** public queries: exit 0, only `propext`, `Classical.choice`, `Quot.sound`; every expected public name returned. **24** explicit source/config/direct-object/audit hashes are unchanged, including the source snapshot, three direct dependency sources and their actually selected object artifacts. The source SHA stayed fixed throughout.

The new review scope is this one source/eight public declarations (plus full reading of its private helper). Previously checked large geometry is cached, as requested. Direct DoubleCutoff and CountableImage objects are the reviewer's previous independent fresh objects; CompactTripleAvoidance is a separately tested prerequisite authored by this reviewer and is **not** represented as newly independently self-reviewed here. The direct Simultaneous object/environment is recorded as a cached prerequisite. This is not a fresh rebuild or new complete hash audit of the historical transitive geometric closure. No 4.36 result is claimed.
