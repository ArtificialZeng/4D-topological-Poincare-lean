# Actual corrected push-off germs

This batch connects the actual cutoff normal section and actual quotient push-off to their local derivatives. It has three frozen Lean sources and 37 public declarations. The proof sources are listed with exact hashes in `source-freeze.json`.

`ActualNormalFieldDerivative.lean` transfers the real derivative of the literal quadratic normal graph to the actual cutoff field through the proved neighborhood equality. Its ordered graph/core frame uses the actual derivatives and has determinant `if negative then ‖w‖²/9 else -(‖w‖²/9)`. It is bijective for every nonzero complex normal parameter.

`CorrectedOutsideGerms.lean` constructs the radius-1/8 neighborhoods of both actual zeros inside the source disk. Every point of each neighborhood lies in the true strict outside chart domain: both hole distances exceed the port radius, the base norm is below 3, and the actual normal norm is strictly below the normal radius. This remains true for normal parameters on the boundary of the closed normal disk. On the entire neighborhood the actual corrected quotient map is the outside chart of `(z, N(z))` and the original core is the chart of `(z, 0)`. The inverse readout uses the homeomorphism supplied by the actual open embedding.

`CorrectedCrossingGerms.lean` proves that the corrected push-off equals the constant push-off on every closed hole piece. It therefore gives the actual affine local-chart formula on each open normal-radius source disk and the same ordered crossing derivative frame as the canonical constant push-off. The determinant is `if negative then -1 else 1`, with a proved bijective frame. The displaced original-core source point is identified exactly.

This batch does not assert global differentiability of the cutoff field, a final four-point sum, a relative intersection invariant, or a preferred framing. The cutoff is only needed to be continuous globally and agrees with smooth polynomial or constant maps in the stated neighborhoods. The final signed-count and orientation-transition consumer is a separate root-owned batch.

## Verification

Run from the project root:

```sh
python3 research/corrected_push_off_germs/verify.py
```

The author gate passed on official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. It compiled seven frozen research dependencies and all three new sources into a private fresh object directory. All ten full-source logs were empty. All 37 public declarations were queried, with only `Classical.choice`, `Quot.sound`, and `propext`; the forbidden-token and unresolved-import lists were empty. All 4,794 transitive source hashes and nine verifier/configuration hashes were unchanged. Commands, environment, queries, full logs, and before/after hashes are recorded under `evidence/`; the machine-readable result is `evidence/verification.json`.

The independent reviewer `supported_avoidance` also passed a separate fresh-source and all-public gate. Its evidence is in `../corrected_push_off_germs_peer_review/`, including `REPORT.md` and `evidence/verification.json`. The independent gate records the same 4,794 source hashes plus 47 additional configuration, manifest, and checker files. It did not edit the frozen sources.
