# DS010: independent semantic/kernel review PASS

Exact reviewed proof commit: `e21dcf8048658b2f9c2ac5994b554beb6b9217d3`. The complete345-line source was captured read-only from that immutable Git commit, SHA256 `f8ea6ed0bfc38ccceacf0407708f5cef561903bf901955286d2097d9352a6cd0`, and compiled as a byte-identical local snapshot under the SAME flat module name `FinitePointCell`. No author source was edited. No mathematical defect or required repair was found. This is a non-author Codex review of DeepSeek's proof; root/integration acceptance is separate.

## Exact result and genuine consumer

`DSFinitePointCell.exists_precompact_open_cell_containing_finite` (source line306) proves exactly:

```lean
{M : Type*} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]
(a : M) (S : Finset M) :
∃ u : E4 → M, Topology.IsOpenEmbedding u ∧
  ((S : Set M) ∪ {a}) ⊆ Set.range u ∧ IsCompact (closure (Set.range u))
```

There is no fitted cell, desired H/u, hconn/hnewman, arbitrary-compact engulfing certificate, smooth atlas or PL-manifold premise. The original metric topology is the chart topology. The anchor is an actual M inhabitant, and every point of the original S and the original anchor is retained. The final theorem promises anchor membership, rather than an additional final coordinate normalization u0=a; that is exactly the approved contract.

The literal compiled calibration (line327) takes original M=E4, anchor0, S={2e0}, with actual twoE0=2•EuclideanSpace.single0 1 and a separate coordinate proof twoE0≠0 (line319). It supplies one precompact open cell containing BOTH original points; this is not empty data or a fitted cell supplied as an input. The finite-Set companion (line334) is also freshly compiled and audited.

## Mathematical review

The actual singleton complex is constructed, proved to have geometric space exactly{v}, finite faces, and face card≤2. It legitimately fits the real DS005 at-most-one-dimensional input; it is not an unproved geometric certificate. The original chart at each requested point and a genuinely contained coordinate ball construct the needed whole-space open chart. Its inverse-chart continuity, openness and injectivity hold on the actual chart target. The finite induction protects B=oldS∪{a}, genuinely compact and already contained in the current cell. DS005 constructs H, fixes every original B point and puts the new original point j0 in H''rangeu. The next chart is H∘u; this composition has the correct orientation and preserves the original point identities. Empty S and an anchor also belonging to S need no extra hypothesis.

After induction, actual finite preimages are chosen and bounded by a finite NNReal supremum plus1, producing R>0. The explicit beta=R•unitBall has exactly rangeball0R in both directions, so u∘beta preserves all original selected points. Its image lies in compact u''closedBall0R. Because metric M is Hausdorff, that compact image is closed; closure_minimal and closed-subset compactness give actual compact closure. The proof does not commute closure with arbitrary images, assume u is proper/onto M, or use boundedness in M as compactness. Full details and inherited roles are in PROOF_NOTES.md.

The actual imported DS005 source was read at its selected accepted path: centered_fresh_reference_gate/source-snapshots/DS005.lean, SHA424417ce4c54d3b06946747076d37ca5989978c766fe8c55865ff20aefd2649e, with selected fresh accepted main1b0b316dc1cc965b4a76a902c079df163d0b86144e8d880fb94bf3a30c3e2cf7. It is the real public producer, not the earlier conditional draft requiring connectivity/Newman as input. Its mathematical prerequisites are inherited under the accepted centered L1 bank, not reproved here.

## Actual fresh gate and warnings

Official Lean4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc was pinned by executable hash. A new EMPTY target prefix was used; LEAN_PATH contains only this peer's evidence/objects and the accepted frozen centered_fresh_reference_gate/fresh_gate_02/objects bank. No DeepSeek or author/development target object is a fallback. Complete-source compile exited0. The newly produced main SHA is `4b33d1ceb5a273c9cf086ece3d7b147b83065626d87e9310961ca94fdcad5b65`; exact output family hashes are in evidence/fresh-source-object-pairs.json. Fresh compilation does not require bitwise equality with the author driver's differently located output; the exact source, selected prerequisites, actual command and our output are recorded.

ALL29 native-owned stored declarations were audited:19 public,10 internal/generated,0 private. The stored-module enumeration and independent environment owner-index set agree exactly, with29 unique names. Every new declaration rejects isAxiom/isUnsafe/isPartial/implemented_by and has transitive axioms contained in propext/Classical.choice/Quot.sound. The two terminal types, actual nonzero-coordinate theorem and literal calibration were printed with their axioms. The new target's strict profile has no exception.

All THREE original warnings are preserved without modifying the source or disabling a linter: haveI style at47:4, deprecated dif_pos at233:17, and unused hu at226:5. There are1113 raw diagnostic bytes in the independent source log. Source errors0; no sorry-like diagnostic. The two reader/discovery runs exited0 without warning headers. The handoff's earlier28-declaration/one-warning text is not the current source's precise result; exact variant is29 with3 warnings.

## Actual inherited production and cache scope

Actual loader6364=1 fresh target+6363 inherited modules. All old module names equal the committed author's loader set excluding FinitePointCell, but the independent run binds its ACTUAL selected paths rather than trusting those names. Each selected old source/main and available native family has an exact matching accepted ledger entry. There are37159 old native-family files and43557 controlled hashes, all fixed before/after;0 unpaired/current-only modules and0 new reference builds. Available old native-family companions, including ir.sig, and alias physical resolutions are checked. Full maps are evidence/actual-source-object-pairs.json, inherited-source-object-pairs.json, native-family-bindings.json and namespace-aliases.json.

The old-role breakdown is6079 unaffected historical modules,277 genuinely rebuilt reference modules,4 previously fresh verbatim affected references,1 previously fresh Codex core and2 previously fresh DeepSeek proofs (Assembly and DS005). This identifies actual reuse, not a claim that the whole old library was freshly compiled or newly semantically accepted in this review.

The actual277 intersection is FULL277. The exact TEN original generated compiler companions are present in the loaded old reference modules and remain separately governed by root disposition06bb278bd2cff40305d0102037e7661876865b5c. Original277 source-production records/fresh pairs and root disposition are hash-anchored. Its original strict-safety FAIL is preserved; there is no suffix wildcard exemption or new-target relaxation, and this report does not call277 uniformly strict-safe. Accepted centered L1 receipt0e544e73 and its f897ab21 frozen bank are the explicit reuse authority. No missing-source/object discovery or broad reference rebuilding was performed.

## Attribution and remaining obligations

DeepSeek authored this new finite-point chart/induction/shrink proof and the literal calibration. The task supplied a concrete route; this is not from-zero autonomous-discovery timing. DS005's DeepSeek assembly, Codex core proof and reference production/independent-review contributions retain their distinct attribution. This review is not implementation credit. The reviewer previously authored the mechanical centered reference gate and independently reviewed core/reference prerequisites; neither role is authorship of DS010.

Only finite-point precompact enclosure is proved. Arbitrary compact engulfing, prescribed finite-configuration movement, original-center compression, a global locally finite tube/ray family, full relative B/S2 and four-dimensional Poincare are not conclusions. No reciprocal Claude seal or human expert confirmation is claimed. No author/shared cache/Git state was modified. Root acceptance remains pending.
