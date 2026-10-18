# Finite-family pre-clearing capture — independent review

FINAL PASS under official Lean 4.35.0. Reviewed complete geometry-authored source `FamilyPreClearingCapture.lean`, SHA256 `922c586396bf903dd67adfd868593c403d8d7cbdebe18a93736c80d1670e0230`. No source or supplied environment was changed.

## Genuine construction and raw fields

The two primary declarations are `PreClearingBandData` and `exists_family_preclearing_capture`. The structure has 18 fields. They are exactly the original per-surface band inputs: closedness of the original map, an actual stationary source chart, smooth sheet parametrizations, the explicit derivative independence and two corner orientation conditions, original source-chart target/formula/shared-curve conditions, complete original central fibers, and diameter avoidance. There is no compact capture, clean disk interior, `BoundaryData`, final perturbation, or other desired output among its fields. Its raw full-fiber condition is a strong original geometric input, not asserted to follow for arbitrary maps.

For **each actual member** the proof calls the previously independently reviewed `exists_preclearing_boundary_capture`, obtaining a genuine compact `K i` inside the strict half-disk. It then constructs `K₀ = ⋃ i, K i`. Finiteness of the index type proves compactness of that actual union, and each original hit has its first source in its member's `K i`, hence in `K₀`. No capture is obtained by projecting a structure field. No disk-clearing theorem or clean-interior conclusion is used, so the order remains noncircular.

The theorem assumes neither boundary injectivity nor continuity of the interior filling `d`; its capture uses only the actual open boundary-germ equality. This is sound because arbitrary interior behavior can occur only in the compact complement of that boundary collar. The empty finite family is included: the constructed union is empty, and the per-member conclusion is vacuous in the correct way.

## Important restriction on the family

The contract is **not** a construction for an arbitrary finite obstacle family. Every member uses the same `σ`, the same source type `N`, and the same model `I`. Its `target`, `formula`, and `shared` fields imply

```text
σ (UpperArc.circle t) = f i ((data i).a.symm t),  -1 ≤ t ≤ 1.
```

Thus **each** stationary surface in the family contains the same complete upper boundary arc, with the stated unique full source fiber. The open diameter avoids each stationary surface. There is no inconsistency inherent in this contract—for instance a family may repeat the same admissible stationary surface—but this source does not prove `Nonempty (PreClearingBandData …)` for any arbitrarily supplied map. In particular, an obstacle whose entire image avoids the upper boundary arc cannot satisfy `shared`; that useful disjoint-boundary situation needs a different constructor/case.

Only `σ` is shared in the type. The fields `χ` and `S` are selected separately by `data i`, so the complete moving-band extension `χ` need not be common across the family. The short structure comment about a shared moving boundary map should be read as the shared zero-section parametrization `σ`, not an equality of all member-specific `χ`.

The output captures all **original** strict-interior hits of `d` against every such family member and the whole external source. It does not assert finite/transverse hits, a future-map stability bound, arbitrary obstacle modeling, or that a later perturbation automatically preserves the capture. Those are separate consumers.

## Independent kernel check

Session `54883` completed with exit code zero. A clean independent `evidence/objects` directory received the freshly compiled whole source; its log has zero bytes and no warnings. All 21 queries passed: the two primary declarations, the actual structure constructor, and **every one of the 18 field projections**. Their axioms are confined to `propext`, `Classical.choice`, and `Quot.sound`. Nineteen explicit source/object/config/freeze/checker/query hashes are unchanged, and the author-frozen source hash matches exactly.

The author's module directory was removed from the import search path. The two pre-clearing prerequisites were reused from this reviewer's earlier independent fresh objects; the actual parameter geometry and legacy/reference caches retain their documented order. This is a focused own-source/field gate, not a recursive rebuild or a claim to have independently constructed all raw band data.

Evidence: `evidence/verification.json`. Reproduction: `python3 research/whitney_filling_position/family-capture-peer-review/verify.py`. No mathematical repair is requested; the family restriction above must remain explicit in subsequent claims.
