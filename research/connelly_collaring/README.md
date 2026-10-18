# Compact Connelly collaring: actual graph moves

This research branch implements the compact case of Robert Connelly's known proof of Brown collaring. It does not modify canonical, reference, configuration, or earlier frozen files. `sources/` is untouched.

Primary provenance: Robert Connelly, *A New Proof of Brown's Collaring Theorem*, Proc. Amer. Math. Soc. **27** (1971), 180–182, especially p. 181. [Primary PDF](https://www.maths.gla.ac.uk/~mpowell/Connely%20collars.pdf), [JSTOR record](https://www.jstor.org/stable/2037284). The downloaded primary PDF and its extracted text are preserved here as `Connelly1971.pdf` and `Connelly1971.txt`. Nikhil Sahoo's [expanded recounting](https://e.math.cornell.edu/people/Nikhil_Sahoo/files/notes/Connelly-collaring.pdf) was read to check all closed-piece overlaps. No theorem from either text is imported as an axiom.

## Exact public terminal

Namespace `Poincare4D.ConnellyCollaring`, file `CompactCollaring.lean`:

`exists_compact_collar (B : Set X)` assumes only:

- `[TopologicalSpace X] [CompactSpace X] [T2Space X] [CompactSpace B]`;
- each `b : B` has an actual open `U : Set B` containing it and `HasLocalCollar B U`.

The predicate `HasLocalCollar` means that an actual continuous map
`h : C(closure U × unitInterval, X)` is supplied, with:

- injectivity;
- `h (x,0) = x.val.val`;
- for every point of the whole closed product, `h p ∈ B ↔ p.2 = 0`;
- `h '' {p | p.1.val ∈ U ∧ (p.2:ℝ)<1}` open in `X`.

The theorem constructs `c : C(B × unitInterval, X)` and proves:

- `IsClosedEmbedding c`;
- `c (b,0)=b.val` for every original boundary point;
- `c p ∈ B ↔ p.2=0` on the whole closed cylinder;
- `c '' {p | (p.2:ℝ)<1}` is genuinely open in `X`.

The local data are geometric hypotheses, to be instantiated by an actual half-space-chart construction. No global collar, target homeomorphism, finite refinement, patch-gluing operator, or GoodPair existence is a hypothesis of this terminal.

## Source chain and proof content

| Source | Public declarations | Content |
|---|---:|---|
| FiberGraphPush | 26 | Explicit affine fibre homeomorphism `[f(x),1] → [g(x),1]`, reverse formula, exact bottom/top/fixed-fibre values; actual lowered graph `(1−χ)f−χ`. |
| CollarExtensionSpace | 31 | Actual ordinary adjunction `X⁺ = X ∪_B (B × [-1,0])`; compact/T2 and both closed embeddings; open entire negative strip; initial GoodPair and extraction of the final genuine collar. |
| ClosedGraphReplacement | 7 | Full closed two-piece homeomorphism, with both overlap identities checked. |
| ExtendedLocalPatch | 8 | Actual closed extension of each local collar through the added negative cylinder; all representative collisions and readout identities. |
| GraphPatchGeometry | 10 | The literal three closed pieces cover the complete graph region; every overlap lies on a fixed fibre or the top. |
| LocalGraphMove | 11 | Conjugates the affine fibre homeomorphism into the whole actual closed local image and proves both fixed-overlap directions. |
| GraphRegionPush | 5 | Full graph-region homeomorphism, exact global boundary graph, and derived `goodPair_push`. |
| CompactCollaring | 4 | Actual compact refinement, Urysohn functions, finite induction, completed graph, and terminal collar. |

There are 102 named public declarations in these eight sources. Private lemmas are checked by whole-source compilation.

The `GoodPair` predicate records an intermediate proof invariant for a particular continuous `g : X → X⁺`: its full image is `old(X)` together with the region in the added cylinder above the actual height graph, and its value on every original boundary point is precisely that graph point. Initial existence and the local induction step are proved. The terminal is not a conditional GoodPair wrapper.

## Validation records

- `source-freeze-fiber.json`, `verify_fiber.py`, `evidence_fiber/verification.json`: author fresh whole source and all 26 queries.
- `source-freeze-extension.json`, `verify_extension.py`, `evidence_extension/verification.json`: fresh fibre dependency plus whole extension source and all 31 queries.
- Foundation independent review: `../connelly_collaring_foundation_peer_review/REPORT.md`; two fresh sources and all 57 public queries PASS.
- `source-freeze-push.json`, `verify_push.py`, `evidence_push/verification.json`: six new source hashes and their two frozen dependencies, fresh eight-source chain and all 45 new public queries. Final status is the JSON `pass` field, not merely the earlier direct checks.

All final checks use the official Lean 4.35.0 toolchain and normal project caches. Each gate resolves actual recursive import headers, records their source hashes plus toolchain/package configuration, requires unchanged before/after hashes, rejects forbidden proof tokens, and permits only `propext`, `Classical.choice`, and `Quot.sound`. Independent review of the six new sources is complete: `../connelly_collaring_push_peer_review/REPORT.md` and its `evidence/verification.json` record fresh eight-source compilation, all 45 new queries, zero diagnostics, and 4823 unchanged tracked hashes. The two peer scopes together cover all 102 public declarations.

## Scope

This is the compact general collaring theorem with an explicit finite proof. It is not yet an application to the actual dumbbell exterior: that needs the separate actual exterior local-collar data and their boundary-parameter transport. It proves neither an ambient standard-position theorem nor a Kirby/framing statement. In particular, an ambient homeomorphism merely enlarging an embedded ball would not itself supply this product collar; the graph-image invariant is the stronger information used here.
