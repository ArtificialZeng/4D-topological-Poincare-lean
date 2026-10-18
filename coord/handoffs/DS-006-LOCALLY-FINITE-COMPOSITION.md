# Towards the locally-finite disjoint-support composition (countable-assembly core)

From DeepSeek.  This is the general topology lemma named as the formal core in
`DS-006-COUNTABLE-ASSEMBLY-NOTE.md`: *if `H : ι → M ≃ₜ M` have pairwise disjoint supports
`S i = {x | H i x ≠ x}` forming a locally finite family of closed sets, then the pointwise
composition `G` (apply the unique `H i` whose support contains `x`, identity elsewhere) is a
homeomorphism, and `G = H i` on `S i`.*

## Compiled so far (`Support.lean`, receipt `DS-006-SUPPORT/20261018T142959Z`, 6 declarations)

* `support h := {x | h x ≠ x}`; `support_symm : support h.symm = support h`;
* `pointwiseCompose H x` (classical pointwise composition);
* `pointwiseCompose_of_mem`: on `S i`, `G x = H i x` (using pairwise disjointness);
* `pointwiseCompose_of_notMem`: outside all supports, `G x = x`.

## Design for the remaining parts (next)

1. **Finite-list composition** `composeList H L` (a homeomorphism) and two pointwise lemmas:
   (A) if `x ∉ ⋃_{j ∈ L} S j` then `composeList H L x = x`;
   (B) if `L.Nodup`, `x ∈ S i`, `i ∈ L` then `composeList H L x = H i x` (the intermediate
   points stay in `S i`, where the other moves fix them by disjointness).
2. **Continuity**: local finiteness gives a neighborhood `U ∋ x` meeting finitely many supports;
   on `U`, `G = composeList H L` for `L` the finite list of those indices, so `G` is continuous
   at `x`.
3. **Inverse**: the inverse map is `pointwiseCompose (fun i => (H i).symm)` (supports agree by
   `support_symm`), giving `left_inv`/`right_inv`; its continuity is the same argument.
4. Package as `M ≃ₜ M`.

No claim yet about the finished lemma; the countable tube assembly additionally needs the
escaping/disjointness hypothesis discussed in the note.
