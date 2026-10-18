# Independent review: actual corrected normal index

Reviewer: `cell_stretching`. Author of the reviewed source: `supported_avoidance`. Result: **PASS**, 2026-10-16. No author source was edited.

Reviewed frozen source: `research/corrected_normal_index/CorrectedNormalIndex.lean`, SHA-256 `996319889bc473a71e24e55e9519bf7262db1673b15d8e7b5f5c86a8dec8df7b`, 16 public declarations. The reviewer authored the coordinate dependency and earlier local-derivative dependencies; this is an independent review of the new consumer's complete 16-declaration source, not a new independence claim for those dependencies. `ComplexNormalCoordinates.lean` was rebuilt into this review's own object directory solely as a dependency; its own independent review is by the root agent.

## Mathematical review

The full proof source was read. No blocker or requested correction was found.

- `continuous_actualNormal` uses the actual cutoff field's global continuity, multiplication by the arbitrary complex parameter, and the actual linear isometry `planeTwist`. It does not claim the cutoff field is globally differentiable.
- `actualNormal_eq_zero_iff` cancels the explicitly nonzero parameter and the injective real-linear twist. It then uses the already proved exact zero classification of the actual field. Both directions are retained; no extra zero is discarded.
- `actualZeroSet_eq_pair` includes the actual closed radius-three disk condition. Both listed zeros are proved to lie in its interior, so the equality is between the full disk zero set and the actual pair. Boundary nonvanishing follows from their actual norm `3/2`, distinct from the boundary norm `3`.
- The derivative assertions refer to `actualNormal`, whose polynomial germ was previously proved. The local polynomial and actual zero-position conventions agree by Boolean cases. The determinant is `‖w‖²/9` for `negative = true` and its negative for `negative = false`; positivity and nondegeneracy use only `w ≠ 0`. No bound or positive-real restriction on `w` is silently needed.
- The all-zero regularity endpoints use the exact zero classification, so they quantify over every member of the actual zero set.
- `actual_normal_sign_sum` begins with the actual zero-set subtype and the sign of each actual derivative determinant. It transports that sum to set membership, rewrites the proved full zero-set equality, and uses `zeroPoint_injective` to justify the two distinct summands before evaluating them. Thus the result `+2` or `-2` is computed from two actual derivatives and is not stipulated in the definition of an index.
- `normalIndex_actualNormal` is definitionally the same sum as `ComplexNormalIndex.normalIndex`; the final closed-normal-disk specialization is immediate and does not strengthen the arbitrary-complex-parameter theorem.

The 16 declarations concern this one explicitly constructed field. They do not assert invariance for an arbitrary field, identify a global relative intersection invariant, or identify a preferred longitude/framing. The separately authored generic `ComplexNormalIndex` invariance theorem is not needed to establish this computation and is not silently assumed here.

## Independent kernel and provenance gate

Reproduce from the project root:

```sh
python3 research/corrected_normal_index_peer_review/verify.py
```

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`:

- The frozen coordinate dependency and the entire reviewed source were compiled into this review's own `objects/`, with empty diagnostics. The import path used those fresh objects first and the official canonical environment; no author research objects were reused.
- All 16 public declarations were independently scanned, matched against the author declaration list, and queried in `evidence/AxiomAudit.lean`.
- Every query succeeded; the only axioms were `Classical.choice`, `Quot.sound`, and `propext`.
- Forbidden-token and unresolved-import scans were empty.
- All 4,790 actual recursive import-header source hashes and 40 additional configuration, manifest, checker, and semantic-read records remained unchanged: 4,830 tracked hashes in total. Author freeze hashes and the read-source hashes matched before and after the gate.
- The author's final PASS record was checked before this independent run. The reviewed source SHA remained unchanged.

The complete commands, private environment, full-source logs, axiom output, declaration list, and before/after hashes are under `evidence/`. Machine-readable endpoint: `evidence/verification.json`.
