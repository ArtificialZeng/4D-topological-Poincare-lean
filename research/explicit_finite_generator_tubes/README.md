# Explicit finite generator product tubes

This batch transports the **literal** `ExplicitProtectedTube.tube` through the already proved common open quotient coordinates into every actual finite-kink space. It only chooses a smaller positive radius for each existing kink. It never chooses a map from an existence theorem about embeddings and never substitutes an equality with the old chosen tube.

## Sources and endpoints

The four frozen sources have 43 public declarations (27 + 4 + 7 + 5):

1. `ExplicitFiniteGeneratorTubes.lean`: compactness of the actual central circle supplies a uniformly small transverse disk inside `range (FiniteKinkGeneratorTubes.oldMap sign)`. The coordinate inverse is the inverse of this actual open embedding. `tube` is the actual common map composed with that coordinate lift. Its closed embedding and pairwise disjointness are derived from the corresponding real embeddings and Sigma labels. `coordinateLift_re_im` retains the full original formula `periodicFamily (sign k) (z,(Re w,Im w))` on the whole closed disk. `coreCircle_eq_original` identifies only the central circle with the canonical actual generator, pointwise with the same circle parameter.
2. `ExplicitFiniteTubeBoundary.lean`: full representativewise physical-boundary compatibility of the common quotient proves whole-tube literal boundary membership, including the transverse edge, followed by actual closed embeddings into `FiniteKinkBoundary.BoundarySpace sign` and pairwise disjointness.
3. `ExplicitFiniteTubeInterior.lean`: the whole `loopCircle × ball 0 radius` restriction is an open embedding into the actual literal boundary. It uses the actual boundary-coordinate common embeddings and the literal protected tube's open disk interior, not a statement only about the center.
4. `ExplicitFiniteTubeProtection.lean`: the entire common-coordinate image misses the actual **closed** `FiniteChildOuterCollar.collar sign`. Outside representatives have base norm strictly below `bandRadius n`; local representatives could meet the collar only through actual ports, whose range is already disjoint from the retained band. Thus every whole transported closed tube also misses the entire retained collar.

All results quantify over arbitrary finite `n`, signs, and existing indices `k : Fin n`. There is no assumption `0 < n`: at `n = 0` the indexed family is empty. No framing, preferred integer, zero longitude, linking number, or isotopy of tube choices is asserted. Agreement of central circles is not promoted to equality of the complete old and new tubes.

The common quotient maps, literal-boundary comparison, and actual central-circle common membership are reused from canonical source. The only new raw dependency is the separately frozen `research/explicit_protected_tube/ExplicitProtectedTube.lean`; its exact hash is included in this batch's manifest. Its full coordinate map is retained without changing either Re or Im by a rescaling.

## Verification

From the repository root:

```
python3 research/explicit_finite_generator_tubes/verify.py
```

The author verifier uses official Lean 4.35.0, freshly compiles the frozen protected-tube dependency and all four new sources into a private object directory, then runs all 43 public `#print axioms` queries. It hashes the recursively resolved source-header import closure and project configurations before and after, validates all frozen source hashes, and checks for proof placeholders and unresolved imports. Details, commands, empty source logs, and the complete query file are under `evidence/`.

An author gate is not an independent peer review. `supported_avoidance` is assigned the independent review of these four sources in `research/explicit_finite_generator_tubes_peer_review`; its fresh compilation of its own protected-tube dependency is an environment check, not independent peer review of that dependency.
