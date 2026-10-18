# Independent review: literal-coordinate periodic tube

Verdict: **PASS**, no defect found. Reviewer `geometry_replacement`, independent of author `supported_avoidance`. The final complete proof source was read and independently checked. No author source/object, canonical source, previous evidence, or delivered archive was modified.

## Frozen identity

`research/explicit_periodic_tube/ExplicitPeriodicTube.lean`, SHA-256 `4e19811152a1e62aede15acaf7dd3f5b2de353ec9f30b2c8848ec908d83b043e`, **25** public declarations. The completed author gate and final manifest were checked before the independent run. The actual uniform-tube compactness theorem, existing periodic-family local-inverse consumer and real/complex coordinate restriction were also inspected; `semantic-read-hashes.json` records their source identities.

## Semantic review

The transverse coordinates are genuinely `(Re w, Im w)` for every point of the whole closed normal disk. The strict real-width condition follows from `abs(Re w) ≤ norm w ≤ δ < width`; the imaginary coordinate is retained without an artificial restriction. The real/complex coordinate inverse is checked pointwise, so the transverse coordinate map is continuous and injective.

`diskMap` is defined directly as the existing actual `periodicFamily` composed with these coordinates. Its whole-map formula is definitional. The proof does not choose an unspecified tube map from a weaker existential statement. Only a radius is chosen, and the resulting `tube_apply` remains the literal all-parameter formula for that same actual map. Both values of the sign parameter retain their original periodic family and full circle parameter.

The radius existence theorem invokes the actual compact-core uniform-open-embedding result. Its geometric hypotheses are supplied by the already proved actual core-circle injectivity and the actual local inverse at every core point, including both seams; they are not tube/injectivity inputs of this new theorem. The open transverse coordinate image contains zero and hence a real metric ball. Choosing `min (ε/2) (width/2)` proves positive radius, strict width margin, and containment of the complete closed disk, including its boundary, in the true inverse neighborhood.

Global injectivity of the closed tube is derived from that proved uniform embedding plus injectivity of the explicit disk coordinates. Compactness of the circle times the closed disk and the actual Hausdorff target then give a closed embedding. For the interior, the disk-coordinate map is an actual open embedding because its composition with the transverse plane chart is exactly the ordinary open-ball inclusion. The real product/subtype maps preserve the actual open topologies, and composition with the uniform family embedding gives the entire open embedded interior. No invariance-of-domain, smoothness, global atlas or framing conclusion is assumed here.

The central normal value is exactly zero and is proved to map pointwise to the original actual periodic core circle. Every fixed normal value gives the displayed actual continuous push-off, retaining its complete real and imaginary coordinates. For a nonzero value, disjointness from the entire central circle follows from injectivity of the closed tube: an intersection would force that normal value to equal zero. This is a statement about this tube's central periodic generator circle; it does not assert avoidance of all other plumbing cores or a protected outer collar.

## Scope and remaining distinctions

This batch proves a genuine explicit-coordinate closed solid-torus tube, open embedded interior, exact central circle and exact constant-normal push-offs disjoint from that central circle. It does **not** identify the new chosen radius/map with the previously chosen tube object, prove an isotopy or framing comparison with it, prove avoidance of the old collar, calculate a preferred-framing integer or self-linking number, or show zero framing. It does not update any existing attachment to use this new object. Those are distinct geometric consumers and cannot be inferred from the explicit coordinates or central-circle equality alone.

## Fresh independent verification

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The complete frozen source was recompiled into this review directory's own fresh object. No author object was used. The source log is empty: zero diagnostics and zero warnings.

All **25** public declarations were independently extracted with leading whitespace accepted, matched with the author's complete per-file list, and queried against the fresh object. Only `propext`, `Classical.choice`, and `Quot.sound` occur. There are no forbidden proof tokens or unresolved imports.

Actual import-header traversal resolved **4986** Lean source files. With package/configuration/provenance records, **5025** hashes stayed identical before and after. The final source SHA matches the freeze and completed author gate. The independent object hash is recorded separately.

Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, `evidence/declarations.json`, `evidence/environment.json`, `evidence/ExplicitPeriodicTube.log`, `evidence/all-public-axioms.log`, `evidence/fresh-object-hashes.json`, and before/after hash manifests. Replay from the workspace root: `python3 research/explicit_periodic_tube_peer_review/verify.py`.
