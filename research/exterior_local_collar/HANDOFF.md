# Actual local exterior collar handoff

The completed source order is `HalfSpaceLocalCollar.lean` (47 public declarations), then `DumbbellExteriorLocalCollar.lean` (13). Both now compile officially with empty diagnostics against the normal canonical497 / 8337 dependency cache. The exact final hashes are in `source-freeze.json`; the generic body is unchanged from `generic-source-freeze.json`.

Run the full author gate with:

```sh
python3 research/exterior_local_collar/verify.py
```

Use `evidence/verification.json` for the actual final pass status, not the development objects. The earlier 47-only check is separately preserved under `evidence_generic/`.

`DumbbellExteriorLocalCollar.exists_exterior_local_collar` takes an actual point of `Boundary negative := frontier (ballImage negative)`. `boundary_eq_marked` proves this is exactly the original marked `range sphereBoundary`. The local data is an open U containing the point, and a continuous closed embedding `h : closure U × I → Exterior negative`. It has `h(q,0)=boundaryInclusion negative q.val`, actual marked-boundary preimage exactly `t=0`, and relatively open initial strip `h '' {p | p.1.val∈U ∧ (p.2:ℝ)<1}`. The `at_marked` variant takes an actual S3 point with literal marked-range membership and supplies the same data.

`boundaryInclusion` is proved a closed embedding. `mem_range_boundaryInclusion_iff` is the exact literal marked-range formula. `compactBoundary` and `compactExterior` are derived instances, not fields. Supported owns the actual j-range homeomorphism transport and the separate global Connelly consumer, so this batch intentionally does not duplicate that transport.

The root-authored four-declaration chart theorem was independently reviewed before its canonical integration; that evidence is at `research/dumbbell_local_flatness_peer_review`.

No global collar, complementary ball standardness, ambient isotopy or four-dimensional conclusion is claimed by these two source files.
