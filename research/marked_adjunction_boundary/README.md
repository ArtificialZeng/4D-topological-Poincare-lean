# Compatible literal marked sets in an ordinary adjunction

`MarkedAdjunctionBoundary.lean` is frozen at SHA256
`7e040f89b006d514d7c04e940c53707c4260f7d1b874bdf0e05eebd052415170`.
It imports the frozen canonical `Poincare4D.AdjunctionOffTrace` and changes
no main, reference, or other research source. The namespace is
`Poincare4D.MarkedAdjunctionBoundary`.

For actual maps `i:A→B` and `f:A→X`, the definition is the literal subset

```
quotientSet i f BC BX =
  adjunctionCell i f '' BC ∪ adjunctionLower f '' BX
```

The membership and saturation theorems take only injectivity of `i` and `f`
and the explicit attaching-trace compatibility equations

```
hC : ∀ a, i a ∈ BC ↔ a ∈ K
hX : ∀ a, f a ∈ BX ↔ a ∈ K
```

No topology on `A`, boundary structure, chart data, compactness, or
Hausdorffness is needed for these algebraic quotient statements.

The public interface, with arguments `i f hi hf BC BX K hC hX`, includes:

* `cell_mem_iff ... b`: `cell b ∈ quotientSet ... ↔ b∈BC`.
* `lower_mem_iff ... x`: `lower x ∈ quotientSet ... ↔ x∈BX`.
* `preimage_cell` and `preimage_lower`: the corresponding exact subset
  preimage equations on the entire original branches.
* `preimage_quotientSet`: the **whole disjoint-sum quotient preimage** is
  `Sum.inl '' BC ∪ Sum.inr '' BX`, including every representative.
* `seam_cell_mem_iff ... a` and `seam_lower_mem_iff ... a`: actual marked
  seam-point membership is exactly `a∈K`.
* `quotientSet_inter_trace`: intersection with the entire actual attaching
  trace is exactly `(adjunctionCell i f ∘ i) '' K`.
* `seam_image_eq`: the child and parent images of `K` agree by actual
  attaching coherence. This equation itself needs no injectivity premise.

`quotientSet_eq_image_sum` additionally identifies the defined set with
the actual quotient image of that disjoint-sum subset.

The proofs use the already proved genuine same-branch injectivity and
cross-branch equality classification of the ordinary quotient. Thus no
extra representatives can acquire membership by passing through the seam:
the two compatibility equations force the matching original membership.

After installing only topologies on `B` and `X`,
`isClosed_quotientSet ... hBC hBX` proves closedness directly from the full
quotient preimage and `isQuotientMap_adjunctionMk`. The sum inclusions are
closed embeddings, so the full preimage is closed. **No compactness,
continuity of the attaching maps, or separation assumption is used.**
`isClosed_quotientSet_iff` also proves the converse: the marked quotient set
is closed exactly when both original marked subsets are closed, under the
same explicit trace compatibility hypotheses.

This is a generic literal-set descent lemma. Whether particular retained
subsets of actual plumbing blocks are their manifold boundaries, and the
normal-coordinate seam condition producing `K`, remain separate actual
geometric proofs supplied by the consumer. No boundary or atlas conclusion
is encoded as an input field here.

Run `python3 research/marked_adjunction_boundary/verify.py` from the workspace
root. The official Lean **4.35.0** complete-source check has empty diagnostics.
The entire source body plus all **13 public axiom queries** also passes,
with zero warnings and only `propext`, `Classical.choice`, and `Quot.sound`.
All **2,300 actual recursively resolved source files**, plus the toolchain
and dependency manifest, have identical **2,302 before/after hashes**.
Exact commands, environment, raw logs, queries, and hashes are in
`evidence/verification.json` and its neighboring evidence files.
