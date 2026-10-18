# Author result: actual exterior local collars

Verified result: **PASS, two complete sources / all 60 public declarations (47 + 13)**. Both sources are frozen and compile officially with empty diagnostics. Independent peer review is a separate gate by geometry.

`HalfSpaceLocalCollar.lean`, frozen SHA256 `2887505dc7ebd18f26992e770cb1dde11ed3d82cff56c80e3eef17754140e0cb`, constructs a concrete local exterior collar from a genuine centered whole-source half-space chart. It selects a positive closed coordinate box, defines the original boundary zero-plane open patch U, and proves closure U is compact and remains inside the chart source. Its literal negative-coordinate map on closure U × I is continuous and injective, hence a closed embedding. At time zero it equals the original boundary inclusion; it meets the boundary exactly when time is zero. The initial strip U × [0,1) has open image in the exterior by an explicit two-way image equality with a relatively open chart region. No collar data, boundary-map extension, or desired image equality is an input.

`DumbbellExteriorLocalCollar.lean`, frozen SHA256 `9ed9113ff66fb08f2610636dd3ebfaf5fe1737bf1f1aa55efe1f8d94aaa1ba27`, actually applies this construction at every point of the original marked sphere-boundary in the same S³. It derives the compact exterior, compact actual boundary, and the original boundary inclusion as a closed embedding; the boundary parameter set is proved exactly equal to the literal `range sphereBoundary`, and the inclusion range has the exact marked-membership formula. Its two terminal coverage theorems require only an actual boundary point. They conclude all local collar properties, including the whole initial-strip relative openness, rather than assuming them.

The full `verify.py` gate rebuilt both complete sources into fresh `objects/` without development-object reuse, against normal canonical497 / 8337 dependencies. It queried all 60 public declarations, including abbreviations and named instances, via `evidence/AxiomAudit.lean`. Official Lean 4.35.0 returned empty source diagnostics; all queries use only `propext`, `Classical.choice`, and `Quot.sound`. No forbidden tokens or unresolved imports were found. All 5762 actual import-header sources and 5799 tracked source/configuration/control hashes were unchanged. Exact commands, environment, object hashes and final PASS are in `evidence/verification.json`.

Reproduce from the repository root:

```sh
python3 research/exterior_local_collar/verify.py
```

The generic source is byte-identical to its earlier 47-only frozen result, separately preserved under `evidence_generic/`. A temporary wait for the normal canonical chart dependency has been resolved; both final sources are now checked. No canonical or reference source/configuration was edited, and no raw dependency overlay was used.

This supplies actual local collar data. The j-range homeomorphism transport and global compact collar patching belong to the separate supported-agent consumer. The batch itself does not assert a global collar, a Schoenflies conclusion, a standard complementary ball, ambient isotopy, or the original four-dimensional theorem. `HANDOFF.md` records exact downstream APIs.
