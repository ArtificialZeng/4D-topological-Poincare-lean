# Actual finite attachment with both trace legs normalized

`FiniteAttachmentNormalization.lean` has 11 public declarations. It consumes the actual child-trace and parent-trace homotopies, followed by the canonical actual finite-kink parent replacement, to compare the original ordinary finite attachment with

```lean
Span (FiniteChildTraceHomotopy.componentConstants childSign)
  (FiniteParentTraceHomotopy.canonicalMark count)
```

The source is the genuine `FiniteKinkActualChildren.Next sign count childSign`, not a space defined to have the desired homotopy type. The final model is independent of the original parent signs; all child indices and child blocks remain. No connectedness of their disjoint union is required, and all finite counts, including zero, are permitted.

`pinchedEquiv` is the composition of the two proved leg changes. Both maps keep every original child and every pinched-parent point exactly. `nextEquiv` composes that comparison with the actual ordinary-attachment/cylinder comparison and the two actual parent SDRs already supplied by `FiniteKinkParentReplacement`.

The four forward/inverse `nextEquiv` endpoint formulas make the geometric meaning explicit: original parent points map by the actual parent projection; the inverse uses the actual parent inclusion. Original child coordinates are compared after genuine collar absorption. They do not assert that the ordinary unabsorbed collar is pointwise fixed. No formula forces the mapping-cylinder interior to stay fixed.

This is a homotopy comparison. Circle-trace reduction, an entire branching-stage group-generation theorem, preferred framing, actual ambient insertion, Casson relative standardness and the final original Poincare endpoint are not proved here.

## Verification

Frozen source SHA256: `777fc9670340234349d6b17797a9a548d06120a053429bafbd0c9cd604ec903e`.

The author gate freshly compiles the three unintegrated parent/child dependencies and this complete source to its own objects using official Lean 4.35.0, then queries all 11 public declarations. All four complete source logs are empty; all queries report only `propext`, `Classical.choice`, `Quot.sound`. Actual header traversal covers 5167 source files; the full 5205 source/configuration/provenance hashes remain unchanged. No forbidden token or unresolved import was found.

Run `python3 research/finite_attachment_normalization/verify.py` from the workspace root. Evidence is under `evidence/`; freeze and declaration manifests are included. Independent review is recorded separately under `research/finite_attachment_normalization_peer_review/` when complete; this author record alone does not claim it.
