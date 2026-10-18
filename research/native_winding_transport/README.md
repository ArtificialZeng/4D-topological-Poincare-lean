# Native winding transport

Frozen source: `NativeWindingTransport.lean`, SHA-256
`09b230cc476690987cc9ab60ac249d51b3a1fe65107be315d621e79a3caf587e`.
Namespace: `Poincare4D.NativeWindingTransport`.

For every real period `p` with `[Fact (0 < p)]`, every `x a : AddCircle p`,
and every actual loop `γ : Path x x`, the proved endpoints are:

* `windingNumber_translatedLoop`: the native Mathlib winding of
  `translatedLoop a γ`, pointwise `γ t + a`, equals that of `γ`.
* `windingNumber_subtractedLoop`: the corresponding subtraction theorem,
  with arbitrary constant and arbitrary original basepoint.
* `windingNumber_centeredLoop`: `centeredLoop γ : Path 0 0`, pointwise
  `γ t - x`, has the same native winding.
* `centeredCircleMap φ` is the actual continuous map `z ↦ φ z - φ 0`.
  `centeredLoop_map` identifies its mapped path, including the stated
  zero endpoints, with centering the original mapped loop.
  `windingNumber_centeredCircleMap` proves equality of the resulting
  native winding numbers for every source-zero loop.

The main proof takes the genuine real path lift `f` supplied by
`AddCircle.isCoveringMap_coe p`. Choose a real representative `a₀` of
the arbitrary target constant. The continuous map `f + a₀` is proved
pointwise to lift the translated path. Applying Mathlib's
`AddCircle.windingNumber_eq_div` to both paths reduces the result to
`(f 1 + a₀) - (f 0 + a₀) = f 1 - f 0`.
The subtraction theorem explicitly casts the endpoints, and
`windingNumber_cast` justifies this harmless relabelling. No comparison
with a separately chosen cyclic-group isomorphism, sphere degree, or
normal index is used.

## Verification

Run from the workspace root:

```text
python3 research/native_winding_transport/check.py
python3 research/native_winding_transport/verify.py
```

The author gate passed with official Lean `4.35.0`, one freshly compiled
whole source with an empty diagnostic log, all **15** public declarations
queried, and only `propext`, `Classical.choice`, `Quot.sound`.
The actual header import closure contains **3369** Lean sources; all source
and configuration hashes stayed unchanged. No forbidden proof tokens or
unresolved imports were found. Evidence is in `evidence/verification.json`,
`evidence/AxiomAudit.lean`, the full logs, and before/after hash manifests.
This is the author gate; independent peer review is separate.

Only the new research directory was written. Canonical modules, reference
sources, project configuration, and the frozen BallBoundaryDegree batch
were preserved. This result removes a target-basepoint restriction on
native winding comparisons. It does not itself prove an index/winding
identification, preferred framing, or the four-dimensional Poincaré theorem.
