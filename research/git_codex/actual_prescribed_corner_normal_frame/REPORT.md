# SAME prescribed corner patch: continuous normal-quotient frame

The generic actual frame producer and the mandatory same-object two-tube consumer compiled with the official Lean 4.35.0 compiler. Their all-owned audit passed for all 54 declarations. This is an author-compiled candidate awaiting guarded host commit and independent semantic review. The original theorem remains incomplete.

## Exact result

`ContinuousNormalFrameOn H W` records actual derivative injectivity at every point of `W`, two ambient tangent vectors at every `H z`, continuity of those lifts as maps from the square subtype into the actual ambient tangent bundle, and a genuine `Fin 2` basis of the quotient of `TangentSpace (𝓡∂ 4) (H z)` by the range of the actual `mfderiv H z`. The basis elements are the quotient classes of those exact continuous lifts.

`actualPrescribedCornerNormalFrame` produces this structure on the SAME full `openSquare ε`, from the exact original generic immersion telescope: the given chart `C`, curves `A/B`, their smoothness and true original-slice memberships, their nonzero actual manifold velocities, and the given `ε`, `H`, and complete `hH`. No desired frame, complement, coordinate velocity, derivative certificate, or derivative inverse is an input.

Write `α(t)=(C.chart (A t)).2` and `β(t)=(C.chart (B t)).1`. The explicit coordinate columns are `(J β′(z.2),0)` and `(0,J α′(z.1))`, where `J(v₀,v₁)=(-v₁,v₀)` is DS105's actual continuous linear quarter-turn. The ambient vectors are these columns transported through the inverse of the actual chart differential at `H z`, using the canonical normed tangent identification. `actualNormalVector_chart_coordinates` verifies their exact coordinate values. `actualPrescribedCornerNormalFrame_vector` verifies that these explicit lifts are exactly the produced frame vectors.

The actual coordinate curves are smooth on their true source intervals, so their derivative values at `1` vary continuously there. The genuine smooth inverse-chart tangent map gives continuity of the ambient lifts on the WHOLE original square. The actual manifold chain rule identifies `mfderiv H` in the chart with the real mixed derivative. DS105's full linear equivalence at the derived nonzero actual coordinate velocities then identifies its first two columns with that true derivative and its remaining two columns with these explicit normals. A quotient-kernel construction produces the genuine quotient basis at each actual point.

`exists_actual_two_tube_prescribed_corner_normal_frame` invokes the previously compiled actual immersed-patch producer exactly ONCE, retains its SAME `C`, `ε`, `H`, and `hH`, and appends the normal frame together with its exact-vector identity. The complete original closed embedding, prescribed edges, sphere loci, tube containments and positive-interior avoidance remain in the original `hH`. Neither the square nor the chart/patch is replaced or shrunk.

## Successful current-source evidence

| Module | Frozen receipt | Exit | Stable source | Owned declarations |
|---|---|---|---|---|
| ActualPatchNormalFrame | build/ActualPatchNormalFrame-009.json | 0 | true | 53 |
| ActualTwoTubeCornerNormalFrame | build/ActualTwoTubeCornerNormalFrame-001.json | 0 | true | 1 |
| Audit | build/Audit-001.json | 0 | true | audits all 54 |

The audit enumerates by actual module ownership ID, including structure-generated declarations, hidden proofs, private/internal declarations and every namespace. It permits only `propext`, `Classical.choice`, and `Quot.sound`, and rejects owned axioms, unsafe/partial declarations and `implementedBy`. All 54 declarations passed. The successful logs and receipts are included in the exact host manifest.

Current source, environment, compiled object and actual log hashes match every successful receipt. Each receipt records the absolute compiler argv/cwd, before/after source hashes, actual observed completion time, source stability, exit code, and log/object hashes. The core module has only unused-section-variable and unnecessary-simplification lint warnings; the actual consumer has no diagnostics. Earlier exploratory errors remain locally preserved but are not the frozen successful evidence. No dependency was rebuilt.

The successful compiler environment is retained byte-for-byte. Its historical DS105 pending-host metadata reflects the moment of compilation; the full subsequently relayed host pin is frozen below and in both final JSON manifests. The inherited path order remains intact, with the new own and DS105 object banks prefixed.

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
- ActualPrescribedCornerImmersion: `080549c97ace23625879f52ad00efe59aedae23e`.
  - `PrescribedCornerImmersion.lean` SHA256 `65811021da38115baccfba4a8e357a6bd753aba7b24ee429ec8291bf2d4cf852`.
  - `ActualTwoTubeCornerImmersion.lean` SHA256 `587b35e400c1e36119c5548e5602a83ee981be28680327608177f03e421a9d4b`.
  - `Audit.lean` SHA256 `1e8d1e7c1caec2b5669dac1b54fdafe4f2d81ebe25c9a778c57cdf03c5babedb`.
  - `environment.json` SHA256 `3c5517ee76b4baf6adcb7b304ca9fc60de4de387b46070174431f37703166932`.
- DS105: `3e28724d4e345a25b35dae98701c265aeb51ce3c`.
  - `MixedCornerFrame.lean` SHA256 `047395e0348ffb00e30ee12af2dcec444812096452eb53608184703117cd1885`.
  - `Audit.lean` SHA256 `9b33b69e09b9cc4e0577a501d6e191e198e08bdbf3494a2a843fa044147cae11`.
  - `environment.json` SHA256 `0771a3da4bf0ea6cef8bb440e5201c4d67ca25c23a363d8f88559d5e8111af88`.

## Owned source hashes

- `research/git_codex/actual_prescribed_corner_normal_frame/ActualPatchNormalFrame.lean` SHA256 `7ca974670e2bb7320c4e6006030bce5f9c5373729dc5bfcf54232ab2372997b6`.
- `research/git_codex/actual_prescribed_corner_normal_frame/ActualTwoTubeCornerNormalFrame.lean` SHA256 `ebbb1e97a0b5ed9a62c0b8f4ad19ad33c7ca1b67c0ffebdf53ac0de286549c82`.
- `research/git_codex/actual_prescribed_corner_normal_frame/Audit.lean` SHA256 `e2db7bfc03a5cead311235b1274e6a27a0dde84daf694baf4563c89d80354a86`.

## Honest boundary and scope

This is a continuous normal-quotient frame on an actual local immersed patch. The formal structure supplies continuous ambient lifts and actual quotient bases; it does not separately define or prove an equivalence of topologized total normal-quotient bundles. No canonical or prescribed Whitney boundary framing is an input or an output, and no extension of such a framing over a global disk is claimed. It proves no global Whitney disk, disk filling, Whitney move, DET, cancellation, product, or Poincare conclusion.

The actual consumer uses the two literal original full tubes. It does not infer a second full tube from a generic normal frame. Existing sphere-specific normal-frame definitions are untouched. No thickening or local inverse-theorem chart work is duplicated here.

Only this new scope was written during this task. The previous 10-declaration immersion candidate stayed frozen. No old math, dependency, reference, Git/index/state, or synced source was edited, and no worker was launched. Root handles trusted-host commit and independent semantic review.

## Next step

Root performs guarded host commit and independent semantic review of this exact SAME-patch continuous normal-quotient-frame candidate. The original theorem remains incomplete. Any prescribed Whitney boundary-framing extension is a separate unresolved statement; this candidate supplies no such extension.
