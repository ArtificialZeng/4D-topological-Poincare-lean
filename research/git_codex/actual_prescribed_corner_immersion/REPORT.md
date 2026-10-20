# Actual prescribed corner immersion — author-compiled candidate

The exact generic theorem and mandatory actual two-tube consumer have compiled with the official Lean 4.35.0 compiler. This is an author-compiled local result awaiting guarded host commit and independent semantic review. The original theorem remains incomplete.

`PrescribedCornerImmersion.prescribed_patch_mfderiv_injective` retains the given `C`, `ε`, `H`, and `hH` and proves injectivity of the actual manifold derivative of `H` at every point of the original `openSquare ε`. Its only curve inputs are the original smoothness, original-slice memberships, and nonzero actual ambient velocities. No coordinate-velocity or desired-derivative certificate is assumed.

The proof obtains the true chart derivative injectivity from the smooth partial chart and its true smooth inverse. It uses original slice membership on a neighborhood of each curve parameter to make the appropriate opposite coordinate identically zero locally. The manifold chain rule and nonzero original velocities then force the surviving ordinary coordinate velocities to be nonzero. DS104 supplies only the pure normed mixed derivative lemma. The actual inverse-chart formula gives `C.chart ∘ H = mixedCornerCoordinates` on the entire original open square; this is a neighborhood identity at each point. Its genuine chain rule then forces injectivity of `mfderiv H`.

`ActualTwoTubeCornerImmersion.exists_actual_two_tube_immersed_prescribed_corner_patch` invokes DS102's literal two-tube producer exactly once and returns its SAME `C`, `ε`, `H`, and `hH`, appending only derivative injectivity. The complete original closed embedding, exact prescribed edges, sphere loci, tube containment, and positive-interior avoidance remain in `hH` unchanged.

## Frozen successful evidence

| Module | Receipt | Exit | Source stable | Owned declarations |
|---|---|---|---|---|
| PrescribedCornerImmersion | build/PrescribedCornerImmersion-004.json | 0 | true | 9 |
| ActualTwoTubeCornerImmersion | build/ActualTwoTubeCornerImmersion-001.json | 0 | true | 1 |
| Audit | build/Audit-001.json | 0 | true | audits all 10 |

The all-owned audit uses module ownership IDs, including private/generated declarations and declarations in any namespace. All ten declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`; owned axioms, unsafe/partial declarations, and `implementedBy` are rejected. Current source, environment, object, and actual log hashes were independently matched to every successful receipt. The generic module has only harmless unused-section-variable lint warnings; the actual consumer has no diagnostic output. Earlier failed exploratory receipts remain locally preserved and are not the frozen successful evidence.

Each receipt records the absolute compiler argv and cwd, actual source hashes before/after, observed completion time, exit code, log path/hash, and compiled object hash. No dependency was rebuilt. The exact official environment is preserved with own and DS104 object banks prepended while retaining every inherited path in order. DS104 was used after its actual source-stable compilation and before its host commit was relayed; the environment metadata accurately records that historical state, while the final host pin is frozen below and in the JSON manifests.

## Full prerequisite pins

- DS102: `a98630c680cedf4c74a9319d71eaecb57d4a2f1d`.
  - `PrescribedLocalCornerPatch.lean` SHA256 `855e9de5d98668a1b1016e6c043fd67c16f4dc7f4ee471e423609eb6bd860ca5`.
  - `ActualTwoTubeCornerPatch.lean` SHA256 `2d739fe68364a7143266495b34be5bc0d24a33df683776977c0eb94c7099f72a`.
  - `environment.json` SHA256 `6e8d57d46c9a4c46520992759c649a523ddc4b0d22725900c27466bb22b62eb3`.
- Codex53: `16dd8b499e245292e566fe0eae4eaba8bf8c869a`.
  - `ActualPairedNormalProjection.lean` SHA256 `dc6d9847546d5444dd9e864410aa26484674607632977c5fd480f13a3ebbc4c4`.
  - `ActualTransverseCornerChart.lean` SHA256 `eef18d188e2331db58116fc956f9dcc2afcacd279eab8710d5d5b01328d64ef7`.
  - `environment.json` SHA256 `4787592c18e0dc9dfa28e2d9ad5b6e329e9cd0669a79592f055c8ca8829adf66`.
- DS101: `26f1cd37eec61c99f541e46dbc0ba12f2b39f5ed`.
  - `PiecewiseSmoothCircle.lean` SHA256 `fe54c68a220babcf9a57ba5c9d90334ce736652dfcce30366c301a2f79c9d279`.
  - `ActualPiecewiseSmoothWhitneyCircle.lean` SHA256 `e074e661e02b9d572da9babc69a7d18c2496d7719f475ca5e17ab5248b92c9d2`.
  - `environment.json` SHA256 `d1c747a6bcd45888fef999e44321a0c8f0c599479598d29d28becfde19d07ae2`.
- DS104: `d4420df43580279a2a9910f42484578c8958cb29`.
  - `MixedCoordinateDerivative.lean` SHA256 `12875efcd5cb65fde3f1bf8059b5b713f9442fbbeb2d2c72f4b34efef4477438`.
  - `Audit.lean` SHA256 `3ec580310e01c0b1179bb3ffc840c14bc61ccf4f03d929b1ee8b28cab4d1243a`.
  - `environment.json` SHA256 `88660748cfac3be594b38bf2b23587bd9c681ecf0b8357adfa06fafda4b8fe47`.

## Current owned source hashes

- `research/git_codex/actual_prescribed_corner_immersion/PrescribedCornerImmersion.lean`: `65811021da38115baccfba4a8e357a6bd753aba7b24ee429ec8291bf2d4cf852`.
- `research/git_codex/actual_prescribed_corner_immersion/ActualTwoTubeCornerImmersion.lean`: `587b35e400c1e36119c5548e5602a83ee981be28680327608177f03e421a9d4b`.
- `research/git_codex/actual_prescribed_corner_immersion/Audit.lean`: `1e8d1e7c1caec2b5669dac1b54fdafe4f2d81ebe25c9a778c57cdf03c5babedb`.

## Scope and claim boundary

Only this new directory was written. No Git/index/state/reference/dependency source was edited, no worker was launched, and all synced project references stayed read-only. The mandatory consumer honestly uses two literal full tubes. It does not infer a second tube from a generic frame or assert smoothness at a piecewise-smooth circle join.

This result is a local immersed prescribed patch. It proves no Whitney-boundary framing extension, global disk filling, local-flatness theorem, Whitney move, DET, cancellation, product, or Poincare conclusion. Semantic acceptance and original-theorem completion are not claimed.

## Next step

Root performs guarded host commit and independent semantic review of this exact local immersion candidate; the original theorem remains incomplete. Any subsequent local normal-quotient-frame theorem must use the SAME chart/radius/patch and prove its additional conclusions.
