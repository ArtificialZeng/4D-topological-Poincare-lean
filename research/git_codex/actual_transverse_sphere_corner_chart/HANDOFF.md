# Frozen actual transverse sphere corner chart

Exclusive scope: `research/git_codex/actual_transverse_sphere_corner_chart/`.

Official Lean 4.35.0 author compilation and all-owned standard-three audit PASS. Two math modules, 53 audited owned declarations including generated declarations (15 + 38). No old math, core, Git/index, reference rebuild, DS100 overlap, or other worktree edits.

Terminal producer:

```lean
Poincare4D.ActualTransverseSphereCornerChart.exists_actual_corner_chart
  O T Q S a b u v h ht :
  Nonempty (ActualCornerChart O T Q S a b (normalSlice O T a u))
```

Inputs are SAME actual full tube diffeomorphisms, literal parameters, actual meeting, and existing `MeetTransverseAt`. The produced ambient chart is centered at zero, source inside BOTH actual tube opens, smooth on its whole source, inverse smooth on its whole target, and has the exact two coordinate-zero iff ORIGINAL slice-range statements. Native interior is internally proved from the actual tube's surjective derivative, with no boundaryless ambient assumption.

Direct original consumer `exists_actual_band_corner_chart` builds both actual band tubes internally from the original index-two/index-three `D₂,D₃` and SAME actual smooth regular-band transport `B`; the second exact zero-section identity is `bandAttachingTube_zero_section`. The output explicitly refers to `actualBandParallelBeltSphere` and ORIGINAL `bandAttachingSphere`. Genuine regular band, original source energies, smooth `P`, native-smooth `g`, and actual transversality remain honest inputs; no crossing band is fabricated.

Final receipts:

* `build/ActualPairedNormalProjection-011.json` and `.log` — exit0, stable, math SHA256 `dc6d9847546d5444dd9e864410aa26484674607632977c5fd480f13a3ebbc4c4`.
* `build/ActualTransverseCornerChart-011.json` and `.log` — exit0, stable, math SHA256 `eef18d188e2331db58116fc956f9dcc2afcacd279eab8710d5d5b01328d64ef7`.
* `build/Audit-001.json` and `.log` — exit0, stable; all-owned 53 standard-three, no owned axiom/unsafe/partial/implementedBy.

`environment.json` pins existing object-bank paths; `compile.py` compiles only explicitly named owned sources and records source-before/source-after hashes. `SOURCE_MANIFEST.json` pins owned sources/docs. Local failed development receipts are not PASS evidence. All final math is frozen and author-compiled; parent handles review, commit, and shared recording.

Next exact local consumer: construct a small actual smooth embedded corner quadrant via the produced inverse chart, with its coordinate-axis boundary germs on the SAME two original spheres and its positive interior avoiding both. Choose a true small product neighborhood in the actual target and prove embedding/domain restrictions; do not assume the desired corner patch. A global embedded Whitney disk, global disjoint boundary arcs, framing/move, DET/cancellation/product remain unproved. Do not duplicate DS100 endpoint-velocity independence.
