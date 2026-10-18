# Constructed exterior local collars

This batch constructs local collars in the actual exterior of the same marked dumbbell ball. It does not assume a global collar, an ambient standard ball pair, or a desired collar datum.

`HalfSpaceLocalCollar.lean` starts with a genuine centered ambient open partial homeomorphism whose whole source recognizes the ball as the nonnegative coordinate half-space. It selects a positive closed coordinate box inside the target. The boundary patch U is the actual inverse zero-plane image with strict tangential norm bound. Its closure is proved to lie inside a compact closed coordinate patch, so the original chart applies everywhere on closure U.

The map is literally

```text
h(x,t) = e.symm ((tangent(e x).1, -a*t), tangent(e x).2).
```

The complete proof establishes continuity and injectivity on closure U × I, compactness of the closed patch, a closed embedding into the exterior, h(x,0) equal to the original boundary inclusion, exact boundary preimage t=0, and relative openness of the initial strip U × [0,1). The latter is proved by an explicit two-way image equality with the open chart region given by strict tangential bounds and height greater than -a; it is not inferred from a closed embedding.

`DumbbellExteriorLocalCollar.lean` consumes the actual complete boundary chart theorem, derives all local data at every point of the literal original marked S2 image, and supplies the actual boundary inclusion as a closed embedding into the actual compact exterior. The frontier parameter type is explicitly proved equal to the marked sphere-boundary range, and the inclusion range has the exact literal membership formula.

Both complete sources now pass official Lean 4.35.0 direct checking with empty diagnostics. The generic 47-declaration body remains byte-identical to its earlier frozen author-PASS result. The actual 13-declaration consumer is now compiled against the normal canonical497 cache. The two-source / 60-public final author gate is `python3 research/exterior_local_collar/verify.py`, with fresh objects under `objects/` and machine result under `evidence/verification.json`. Exact final source hashes are in `source-freeze.json`; the separate earlier generic check remains under `evidence_generic/`.

No frozen canonical/reference source or configuration was edited. No raw dependency overlay was used. The conclusion supplies actual local exterior collar data; the subsequent transport to the boundary subset and global compact collar patching are separate consumers.
