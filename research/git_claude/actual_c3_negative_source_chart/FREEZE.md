# Freeze — CL-RESUME-C3-NEGATIVE-SOURCE

- `source/NegativeSourceTarget.lean`: built into `build/NegativeSourceTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `001`. Committed BEFORE any proof.
- Frozen: `negativeSourceChartTarget`, the contract text, with its raw consumer `negativeSourceChartExactRaw`.
- **`ψ.source`** is stated as the literal set `{0 < x.1 < 1/4, 0 < x.2 < 1/4}`, which is the contract's "existing `radiusSource`".
- **The last clause** gives BOTH the pointwise gluing identity `ψ x = originalDiskGluing (Sum.inr ⟨(t, radialSource m true r), _⟩)` and the consequence `f (ψ x) = truncC3Map …`, with `h0`/`h1` derived (existential).
- **Environment.** Own objects, then my `negative_corner_formula` objects, then root's committed `actual_c3_corner_source_chart` LEAN_PATH. All 14373 shared modules resolve to the identical files as in the negative-corner environment.
