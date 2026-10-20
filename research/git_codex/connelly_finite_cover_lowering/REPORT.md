# Actual finite peaked cutoffs and finite collar-depth termination

Task: `CX-CONNELLY-FINITE-COVER-LOWERING`. Author: Codex internal `relative_collar_gluing_source`. This packet modifies only this directory. No Git, scheduler, UI, previous source packet, or other author's files were modified.

## Actual supplier, with no terminal cutoff hypothesis

The existing Mathlib `BumpCovering` is stronger than a partition of unity for this consumer. Its field `eventuallyEq_one'` says that every covered point has a bump function equal to one on a neighborhood. `BumpCovering.exists_isSubordinate_of_locallyFinite` constructs these functions from a normal space and a locally finite open cover of a closed set. A finite family is locally finite; a compact Hausdorff space is normal. Thus neither finite-max normalization nor a new Urysohn theory is needed.

`ConnellyPeakedCutoffs.lean` proves, for the EXACT given finite cover:

```lean
exists_peaked_cutoffs_of_finite_cover [Finite ι] [NormalSpace B]
  (U : ι → Set B) (ho : ∀ i, IsOpen (U i))
  (hc : ∀ b, ∃ i, b ∈ U i) :
  ∃ l : ι → C(B, ℝ),
    (∀ i, tsupport (l i) ⊆ U i) ∧
    (∀ i b, l i b ∈ Set.Icc 0 1) ∧
    (∀ b, ∃ i, l i b = 1) ∧
    (∀ b, ∃ i, (l i : B → ℝ) =ᶠ[𝓝 b] (fun _ => 1))
```

`exists_peaked_cutoffs_of_compact_finite_cover` derives normality internally from compact Hausdorff assumptions. `exists_finite_peaked_cutoffs` also accepts an ARBITRARY indexed open cover of compact Hausdorff B and constructs a genuine finite subcover, original patch indices `idx : Fin n → ι`, and the actual functions `l : Fin n → C(B,ℝ)` with these properties. Original patch membership is retained through `idx`. Empty B is allowed without a fake nonempty-index assumption.

`cutoff_zero_of_not_mem` derives `l i b = 0` from `b ∉ U i` and closed support subordination. This is the actual side seam needed by the finite push. It is not an extra patch-fixing input.

## Real recursive depth, SAME scalar formula

`ConnellyFiniteLowering.lean` imports the previously compiled `ConnellyFiberPush`. The new sequence is genuinely defined by an explicit `Nat.rec` and continuous-map ring operations:

```
depth l 0 = 0
depth l (k+1) b = (1-l k b) * depth l k b-l k b
               = ConnellyFiberPush.lowered (depth l k b) (l k b).
```

Thus every depth is already a continuous map. The code proves:

- `depth_mem`: values lie in `[-1,0]` from cutoff values in `[0,1]`.
- `depth_succ_le` / `depth_antitone`: every step lowers or retains the depth.
- `depth_bottom_persists`: a depth already equal to -1 remains exactly -1 at every later step. No range assumption is needed for this absorbing-value identity.
- `depth_bottom_of_hit`: if `l k b=1` and `k<n`, then `depth l n b=-1`.
- `depth_add_one_eq_prod`: the independently proved exact identity `depth l n b+1 = ∏ k∈range n, (1-l k b)`.
- `boundedDepth`: the same sequence, with actual continuous codomain `Set.Icc (-1) 0` for the expanded-region induction record.

The finite ordered family is extended by zero after its last member. This changes no earlier step and makes every subsequent push the identity. `finiteDepth_succ_of_lt` is the original finite-patch formula with the SAME `l ⟨k,hk⟩`; `finiteDepth_succ_of_ge` is identity thereafter.

`finiteDepth_terminal` consumes the actual peak property `∀ b, ∃ i : Fin n, l i b=1` and derives `finiteDepth l n b=-1`. It does not assume the terminal height. `finiteDepth_after_terminal` proves persistence past n.

`finiteBoundedDepth` is the interval-valued form of this SAME finite sequence, and `finiteBoundedDepth_terminal` proves equality of continuous maps to `bottomDepth`, the constant -1 map. This avoids changing the induction record's depth definition merely at the final stage.

Finally, `exists_compact_cover_lowering` combines the compact open-cover supplier with the recursive bounds, monotonicity and terminal theorem. Its only geometric inputs are the original actual open cover and compact Hausdorff B; the desired cutoff family and final -1 height are outputs.

## Source and consumer

Mathematical source: Connelly, *A New Proof of Brown's Collaring Theorem*, Proc. AMS27 (1971), printed180–181. The primary source and exact push formula were already established in the preceding packet. This packet adds the missing supply and finite termination proof rather than repeating the fiber homeomorphism or the local product-chart construction.

Direct code dependencies: Mathlib `Topology.PartitionOfUnity`, compactness and tactics; previous local module `ConnellyFiberPush`. The latter source SHA-256 is `fe72c62d671cdea564411df6ab3f2892149226af97fe3a3601f119c45a0d89b0`. Its full local search path is reused, without rebuilding unrelated source libraries. The current root commit SHA for that local predecessor is to be bound by the root host at integration; this author was instructed not to operate Git.

The root expanded-region induction can now select these actual finite `l`, set the initial depth to zero, and apply its exact finite-push theorem in the produced original patch order. Once actual embeddings and exact epigraph ranges have been advanced through all n patches, `finiteBoundedDepth_terminal` supplies the genuine terminal depth. No quotient equivalence, global embedding, collar, ambient isotopy, bicollar, handle exchange, or original Poincaré theorem is asserted by this packet.

Compile receipts, all-owned standard-axiom results and source hashes are in `REPORT.json` and `READY_FOR_COMMIT.json`.

## Gate implementation detail

An initial pattern-matching recursive declaration caused Lean to generate an owned `_unsafe_rec` compiler helper. The audit rejected it. The definition was rewritten using the explicit trusted `Nat.rec`, without changing the recursive function or any mathematical contract. Final receipts audit every owned helper as well as every named declaration; the rejected development audit is preserved and not presented as a pass.
