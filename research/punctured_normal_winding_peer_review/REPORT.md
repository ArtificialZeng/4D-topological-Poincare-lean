# Independent review: punctured normal winding

Reviewer: `cell_stretching`. Author: `geometry_replacement`. Result: **PASS**. The frozen source was read in full and was not edited.

Frozen source: `research/framing_invariant_audit/PuncturedNormalWinding.lean`

SHA-256: `8b84670d257a3205775f317489a29e8628cf4981e71fde509be530bfe5c8c849`.

## Mathematical contract

All 25 public declarations were inspected, including their definitions and proof bodies.

- `phase` is the actual normalized nonzero complex number, not a formal angle label. Its norm-one proof, multiplication by a genuine unit complex number, and positive-real normalization are correct. `normalPhase` is continuous because its denominator is nonzero on the actual punctured disk.
- `polarCoordinates` is an actual homeomorphism of the punctured closed disk with `(0,r] × Circle`, with explicit inverse `(s,c) ↦ s*c` and verified two-sided equalities. It is valid for arbitrary real `r`: for `r ≤ 0` both source and target are empty. It does not assert compactness of the punctured disk or introduce a positive-radius premise silently.
- `normalAngle` uses exactly the inverse of the existing period-one complex-circle coordinate. `normalWinding` applies Mathlib's native winding number to the actual mapped based path class. The integer is not assigned by a convention naming the desired result.
- `rotatedNormal` is the actual nonzero normal component `(phaseCoordinate z)^m * w`. Its membership, continuity, normal phase, and basepoint identities are proved from the actual unit-circle multiplication. `normalRotationLoop` is the image of the once-positive standard period-one loop, with justified endpoint casts.
- `normalRotationLoop_productTwist` and `normalRotationLoop_outerTwist` read the actual normal trajectories of the existing product and finite-child outer-torus twists for every nonzero normal point. They preserve the same angular parameter.
- `normalWinding_rotation` proves winding `m` for the positive real reference point `a`, with `0 < a ≤ r`. Its proof genuinely lifts the mapped trajectory to the real path `t ↦ m*t` and applies `AddCircle.windingNumber_eq_div`. This theorem's quantifiers are **not** an arbitrary-basepoint winding statement; the broader arbitrary-normal statements in this module are the trajectory formulas.
- `normalWinding_homotopic` uses actual based path homotopy classes after applying the continuous normal-angle map. It asserts invariance for loops at the same actual punctured-disk point. It does not silently replace based homotopy by arbitrary free homotopy or identify basepoints.

No mathematical correction is needed. These are genuine coordinate-relative winding facts. There is no global immersed-disk longitude, global orientation, relative self-intersection invariant, preferred framing integer, zero-framing comparison, or framing-correction theorem in the endpoint contracts. In particular, the verified integer `m` measures rotation in the already fixed product normal coordinate; its equality with an immersed disk's preferred framing is a separate missing identification.

The reviewer previously authored the **transport** dependency `FiniteOuterTorusTwist`; this review makes no new independent-authorship claim about that dependency. That dependency has a separate independent review by `supported_avoidance`. The present full-source peer review concerns only the new winding module, whose definitions and proofs were authored by `geometry_replacement`.

## Independent kernel and provenance gate

The author's final PASS record was checked before this independent run. Then the full source was freshly compiled into this review directory's `objects/`; the author object's directory was absent from `LEAN_PATH`. All 25 public declarations were independently scanned from the complete source, compared with the author inventory, and queried in `evidence/AxiomAudit.lean`.

Actual results:

- Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- One complete fresh source compilation, exit 0, empty diagnostics.
- 25 of 25 public axiom queries, exit 0; no warnings.
- Axioms exactly `Classical.choice`, `Quot.sound`, `propext`.
- 4976 recursively resolved actual import-header source files.
- 5015 total distinct source/configuration/provenance hashes, all unchanged before and after.
- Frozen source hash matched exactly; no forbidden proof-placeholder tokens or unresolved imports.
- No author source or canonical source was modified.

Reproduce from the repository root:

```
python3 research/punctured_normal_winding_peer_review/verify.py
```

The complete commands, source logs, public declaration inventory, query output, fresh object hash, environment, and before/after hashes are in `evidence/verification.json` and the other files under `evidence/`. This evidence directory is separate from the author's records.
