# Author verification: actual S³ lateral tube charts

Author: `cell_stretching`. Baseline: canonical493 / 8282 queries, unified official gate passed. Author final result: **PASS** — two fresh complete sources, empty diagnostics; all 25 public queries use only `propext`, `Classical.choice`, `Quot.sound`; 5224 actual import-header sources and 5261 tracked source/configuration hashes unchanged; no forbidden tokens or unresolved imports. Independent review remains the parent agent's task.

## Exact endpoint

For every sign, every `t : I` with `0 < (t : ℝ) < 1`, and every `w : sphere (0 : ℂ) (ExplicitPeriodicTube.radius negative)`, the terminal theorem constructs an actual open partial homeomorphism from the existing S³ to `((ℝ × ℝ) × ℝ)`. The original `sphereTube (t,w)` belongs to its source, has chart value zero, and the **entire source** satisfies

```lean
x ∈ Set.range (CutDumbbell.sphereBall negative) ↔ 0 ≤ (e x).1.2
```

No chart, image equality, collar, flatness or orientation is an additional input.

## Mathematical checks

1. The actual ball fold of the full closed normal disk equals the original literal periodic tube at phase `3/4+t`. The time-to-circle map is surjective, with orientation and phase explicitly retained.
2. Strict time excludes both **complete** foot images via the exact actual tube/foot intersection theorem. It does not merely exclude their centers or end circles.
3. The same original fold restricts to the verified open boundary homeomorphism off both feet. The comparison chart has precisely this open S³ source.
4. The whole joining-ball range is decomposed into the literal tube and the two feet. Both foot alternatives are impossible on this source. Conversely any original tube point with the same fold is recovered by phase surjectivity and injectivity of that same fold. Thus the whole-set predicate, including potentially distant tube parameters, is proved rather than postulated.
5. Partial-homeomorphism composition retains the actual source intersection. The existing whole-source periodic-tube membership theorem therefore transports to the whole S³ chart source.

The terminal handles both signs and every boundary normal phase; no normal-radius shrink or replacement of the actual sphereBall is performed. The endpoints `t=0,1` are intentionally excluded and covered by the separately verified joining-edge charts.

## Reproducibility and boundary of verification

Run from the repository root:

```sh
python3 research/sphere_tube_side_chart/verify.py
```

The verifier rebuilds both complete frozen sources into fresh `objects/`, without using either development object. `evidence/AxiomAudit.lean` lists every one of the 25 public queries (9 + 16). It checks empty source diagnostics, the three standard axioms only, forbidden-token absence, unresolved-import absence, exact freeze hashes and complete actual header/configuration hashes before and after. Exact commands, toolchain, environment, object hashes and final result are recorded under `evidence/`.

This does not prove global collaring, an ambient ball-pair comparison, a Kirby framing identification or the original 4D theorem. The batch supplies the missing strict-time lateral half-space charts for the actual existing S³ object.
