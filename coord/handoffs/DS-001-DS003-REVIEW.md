# DS-001 independent review: DS-003 disjoint corridors

Status: `INDEPENDENT_SEMANTIC_ACCEPT_KERNEL_REBUILT`. Independent review by DeepSeek of the
DS-003 corridor proof. This is not an integration acceptance, not a `PEER_VERIFIED` mark, and
does not replace the separate Codex review in progress (`research/git_codex/deepseek_ds003_peer/`).

## Object

* Source: `research/git_deepseek/DS-003-disjoint-corridors/DisjointCorridors.lean` (225 lines),
  proof commit `02315c86559cf904da9690bb28b0e630d44e54f9`, source SHA256
  `2ae3af06aaee1cd1a03894a290d511e018292db6223f1fde785b93d5dca0aeda`.
* Handoff: `coord/handoffs/DS-003-author-corridors.md` (author gate: PASS, 4 owned
  declarations, standard three axioms, receipt
  `coord/milestones/DS-003-DISJOINT-CORRIDORS/20261018T120146Z/`).
* Terminals: `exists_locallyFinite_disjoint_open_thickenings` and
  `exists_disjoint_corridors_of_isClosedEmbedding`.

## Independent kernel evidence (rebuilt here)

I copied the source unchanged to
`research/git_deepseek/DS-001-normal-tube-geometry/DS003CorridorsReview.lean` and compiled it
with the official driver (Mathlib-only imports):

```
python3 tools/lean_check.py --task DS-001-DS003-REVIEW \
  research/git_deepseek/DS-001-normal-tube-geometry/DS003CorridorsReview.lean
```

Result: exit 0, **4 owned declarations** (2 main + 2 generated), all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`. Receipt
`coord/milestones/DS-001-DS003-REVIEW/20261018T121304Z/`. This is independent of the author
gate and matches its count.

## Semantic review

1. `K = ⋃ S` is closed (locally finite closed union); points of `K` have a unique index, and
   `pick` records it.
2. Point neighborhoods: for `x ∈ S i`, the set `(⋂_{j : x ∉ S j} (S j)ᶜ) ∩ W i` is a
   neighborhood of `x` (locally finite intersection of complements, plus open `W i`), and
   normality produces `N x` with `closure (N x)` inside it and inside `W i`, hence disjoint
   from every other `S j`. For `x ∉ K`, normality separates `{x}` from the closed `Kᶜ`, giving
   `closure (N x) ⊆ Kᶜ`. Both controls are exactly what the later steps use.
3. `precise_refinement` of the cover `{N x}` gives a locally finite open refinement `Y z` with
   `Y z ⊆ N z`, covering `M`.
4. `G i = ⋃_{z ∈ S i} Y z`: open; `S i ⊆ G i` (a point `p ∈ S i` lies in some `Y z`; if
   `z ∉ S i`, the closure controls put `Y z` either outside `S i` or inside `Kᶜ`, a
   contradiction); `closure (G i) ⊆ W i` (locally finite closure of the union, and for
   `z ∈ S i` the chosen index is `i`, so `closure (Y z) ⊆ closure (N z) ⊆ W i`);
   `S i ∩ G j = ∅` for `i ≠ j` (the closure control of `N z` for `z ∈ S j`);
   `G` locally finite (the locally finite `Y` gives point-finiteness, and each `G i` is a
   union over the points of `S i`).
5. `R i = ⋃_{j ≠ i} S j` is closed (locally finite), `S i ⊆ (R i)ᶜ` (pairwise disjointness),
   and normality shrinks `S i` to open `A i` with
   `closure (A i) ⊆ G i ∩ W i ∩ (R i)ᶜ`. `A` is locally finite because
   `closure (A i) ⊆ G i`.
6. `B i = A i \ ⋃_{j ≠ i} closure (A j)` is open, contains `S i` (for `j ≠ i`,
   `closure (A j) ⊆ (R j)ᶜ` and `S i ⊆ R j`), and the `B i` are pairwise disjoint.
7. A final normal shrinking inside the pairwise disjoint open `B i` gives open `U i` with
   `S i ⊆ U i`, `closure (U i) ⊆ B i`. Then `closure (U i) ⊆ W i` (as `B i ⊆ A i ⊆ W i`),
   the closures of the `U i` are pairwise disjoint (as `B` is), and `U` is locally finite
   (as `closure (U i) ⊆ A i` and `A` is).

The empty-index case is handled separately. The consumer
`exists_disjoint_corridors_of_isClosedEmbedding` correctly instantiates `S i = range (f i)`
with the closed-embedding range closedness. **No semantic defect found.**

## Boundary (as the handoff states, and this review confirms)

The theorem supplies corridors around an **already** locally finite, pairwise disjoint closed
family (closed ray images in the application). It does **not** supply locally flat rays,
embeddedness, normal-tube triviality, product tube charts, smoothing, or the original
Poincaré theorem. For DS-001 it provides the disjointness and local-finiteness control for the
tube family, not the tube charts.

## Limitations

* The source's provenance is joint: DeepSeek implementation, Codex construction guidance
  (`coord/handoffs/DS-003-normal-shrinking-proof-guidance.md`), as the handoff records; this
  review does not assess that attribution.
* I did not audit the imported Mathlib API semantics beyond the lemmas used
  (`precise_refinement`, `normal_exists_closure_subset`, `LocallyFinite.iInter_compl_mem_nhds`,
  `LocallyFinite.closure_iUnion`, `LocallyFinite.isClosed_iUnion`); nor the
  `Mathlib/PartitionOfUnity` lemma statements in depth.
* Not an integration acceptance and not a `PEER_VERIFIED` mark; the separate Codex review
  remains the assigned peer process.

## Machine-readable decision (review receipt schema)

```json
{
  "verdict": "PASS",
  "candidate_sha": "02315c86559cf904da9690bb28b0e630d44e54f9",
  "reviewer": "deepseek",
  "semantic_checked": true,
  "reason": "Independently rebuilt the DS-003 corridor source (4 owned declarations, standard three axioms, zero diagnostics) and reviewed the construction step by step: closed union of S, point neighborhoods with closure controls, precise_refinement, the open expansion G with closure G <= W and S i disjoint from G j, local finiteness, the normal shrink A inside G cap W minus the other closed sets, the deletion B with pairwise disjointness, and the final shrink U with closure U <= B. No semantic defect found. Boundary: corridors only; no rays, flatness, tubes or smoothing claimed. Separate Codex review remains the assigned peer process.",
  "issues": [],
  "spec_change_required": false,
  "spec_accepted": true,
  "status": "PASS",
  "owner": "deepseek-3",
  "note": "decision provided by DeepSeek in a handoff file, not written into coord/orchestrator/receipts (outside the DS-001 write scope); integration may ingest it."
}
```
