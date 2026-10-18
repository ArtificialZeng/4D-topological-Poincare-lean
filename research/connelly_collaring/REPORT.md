# Connelly compact collaring: author report

The complete compact collaring theorem is proved in the eight-source chain ending in `CompactCollaring.exists_compact_collar`. This formalizes the known finite graph-push proof of Robert Connelly (1971), rather than treating a literature theorem as a Lean axiom.

The theorem applies to compact Hausdorff `X` and a compact literal subspace `B : Set X`. At each `b : B` it takes an actual local closed-product collar over `closure U`, with all zero-section values, the entire preimage of `B`, and the relatively open initial strip verified. It constructs one closed embedding `B × I → X` that fixes every original boundary point at time zero, meets `B` exactly at time zero, and has open half-open initial-strip image. No global collar, gluing operation, finite cover or GoodPair is an input of this final theorem.

The key distinction from a finite ambient shrinking argument is retained formally. The image of every intermediate embedding `X → X⁺` is exactly the old `X` together with the part of the newly attached cylinder above a continuous graph. The affine replacement is a homeomorphism of the complete graph regions. It and its inverse are fixed on all actual overlaps. Urysohn functions and a compact finite refinement lower the entire boundary graph to −1. Only then is the embedding proved surjective, and its actual inverse extracts the product collar. An enclosing ambient Euclidean chart by itself would not give this conclusion.

## Kernel and public-axiom results

All checks use official Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`).

| Batch | Fresh complete sources | Public queries | Result |
|---|---:|---:|---|
| Fibre foundation author | 1 | 26 | PASS; zero diagnostics; standard three axioms |
| Extension/terminal extraction author | 1 frozen prerequisite + 1 own | 31 | PASS; zero diagnostics; standard three axioms |
| Foundation independent peer | 2 | 57 | PASS; zero diagnostics; 4771 actual header sources / 4813 tracked hashes fixed |
| Graph push and compact induction author | 2 frozen prerequisites + 6 own | 45 | PASS; zero diagnostics; 4782 actual header sources / 4819 tracked hashes fixed |
| Graph push and compact induction independent peer | 2 frozen prerequisites + 6 own | 45 | PASS; zero diagnostics; 4782 actual header sources / 4823 tracked hashes fixed |

The six new-source author result is `evidence_push/verification.json`; both before/after manifests, fresh-object hashes, complete logs, and all-public audit are in that directory. All final source freezes match. Forbidden proof tokens and unresolved imports are absent. All reported dependencies use only `propext`, `Classical.choice`, and `Quot.sound`. Earlier failed elaboration logs are retained separately; their status is not represented as a successful check.

Independent foundation evidence is in `../connelly_collaring_foundation_peer_review/`. The six new sources also have a complete independent FINAL PASS in `../connelly_collaring_push_peer_review/REPORT.md` and `evidence/verification.json`. Thus all eight sources and all 102 public declarations have independent fresh-source/public-axiom coverage (2/57 plus 6/45).

## Source provenance and exact remaining application

The primary paper is Connelly, *A New Proof of Brown's Collaring Theorem*, Proc. Amer. Math. Soc. 27 (1971), 180–182 ([primary PDF](https://www.maths.gla.ac.uk/~mpowell/Connely%20collars.pdf), [record](https://www.jstor.org/stable/2037284)). The whole primary text, including the graph equations and fixed overlap faces on p. 181, was read; its downloaded hash is recorded in `primary-source.json`. Sahoo's expanded recounting was also read to check the three closed-piece bookkeeping. This is a compact specialization with an explicit inverse and all compact quotient obligations proved.

No canonical, reference, configuration, or synced project source was edited. No smoothness, preferred framing, Kirby standardness, or ambient equivalence is asserted. The actual dumbbell application still needs the separate exterior local-collar construction transported from its original frontier parameterization to the literal subset `B ⊂ Exterior`; this report does not claim that consumer has already been compiled. An interior radial collar and its gluing to an exterior collar are also separate from the theorem delivered here.
