# Whitney self-position consumer

Import raw `FiniteSelfExceptionSet` with this directory first in `LEAN_PATH`, followed by `research/core_reembedding/family-development-environment.json`'s path. Namespace: `Poincare4D.WhitneySelfPositionBridge`.

- `exists_uniform_self_separation`: actual compact closed-ball immersion gives a radius and C1 tolerance, uniform over subsequent smooth perturbations. The original closed ball alone suffices for derivative-error control.
- `exists_compact_convex_self_separation`: same result for any compact convex source.
- `isCompact_self_coincidences`: actual distinct coincident source pairs are compact once positively separated.
- `exists_finite_exceptionalSet`: actual self-transversality on distinct coincident source pairs gives a constructed finite exceptional subset and source-fibre uniqueness outside it.

See `REPORT.md` for exact signatures, proof, assumptions and limitations. Frozen files: `finite-source-freeze.json`. Reproduce the complete two-source author gate:

```text
python3 research/whitney_self_position_bridge/verify_finite.py
```

Final status: `finite_evidence/verification.json`. This is an author gate; independent peer review and canonical integration are separate.
