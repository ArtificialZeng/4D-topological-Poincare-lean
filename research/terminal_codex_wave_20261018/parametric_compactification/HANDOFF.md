# Parametric radial compactification handoff

The requested joint norm-two seam producer is proved in `ParametricRadialCompactification.lean`. The same file also proves the actual scale-3/2 consumer and its native sup-norm `E4 := Fin 4 → ℝ` open-cube specialization. Canonical integration belongs to root.

## Exact result and assumptions

For arbitrary `[TopologicalSpace P]`, `[NormedAddCommGroup E]`, `[NormedSpace ℝ E]`, an actual family `f : P → (E ≃ₜ E)`, and a single `C : ℝ`, assume:

- `Continuous (fun q : P × E => f q.1 q.2)`;
- `Continuous (fun q : P × E => (f q.1).symm q.2)`;
- `∀ p x, ‖f p x - x‖ ≤ C`.

`Homeomorph.parametric_radialCompactification_spec` proves both joint continuities for the exact existing `(f p).radialCompactification (hbound p)`. It also proves preservation of every identity parameter, forward and inverse fixation on the entire complement of `ball 0 2` (including its boundary), and agreement with `f p x` when **both** `‖x‖ ≤ 1` and `‖f p x‖ ≤ 1`.

The proof needs no finite-dimensional hypothesis; in particular it applies to the requested Euclidean model. The forward continuity theorem uses only forward joint continuity. The inverse theorem uses inverse joint continuity and derives its global displacement bound from the forward bound by evaluating at `(f p).symm x`.

## Proof mechanism and construction identity

`OpenPartialHomeomorph.continuous_parametric_radialCompression_conjugateMap` proves the actual piecewise map jointly continuous. In the open ball it composes the existing compression, the supplied jointly continuous family, and the existing inverse compression. At and outside norm two, it subtracts the source point and applies `squeeze_zero_norm'` using the existing `norm_radialCompression_conjugate_sub_le` and the parameter-independent majorant

```text
2 * C * max 0 (2 - ‖x‖).
```

This majorant tends to zero at every point of norm at least two. No extension homeomorphism, seam continuity, or selected isotopy is an additional input.

## Scale 3/2 and concrete consumer

`Homeomorph.parametric_radialCompactification_scale_three_halves_spec` uses only the existing operations:

```text
g p := (f p).rescale (2/3)
hb p x := (f p).norm_rescale_sub_le (hbound p) (2/3) x
G p := ((g p).radialCompactification (hb p)).rescale (3/2).
```

It proves both joint continuities, preservation of identity parameters, forward and inverse fixation on `(ball 0 3)ᶜ`, and `G p x = f p x` when **both** original source and original image norms are at most `3/2`. The inner conjugation by `2/3` is part of the proved formula and is needed to retain agreement with the original family.

`Homeomorph.ball_three_eq_openCube_four` identifies the native sup-norm ball with `{x : Fin 4 → ℝ | ∀ i, |x i| < 3}`. `Homeomorph.parametric_radialCompactification_scale_three_halves_E4` gives the same result with fixation on the complement of this actual open cube, including all its boundary faces. Thus the set of moved points lies in the open cube; no claim that its closed topological support is compactly contained in that open cube is made.

The concrete existing consumer is `research/parallel_codex/edwards_kirby_periodization/ACTUAL_ALPHA_SPEC.md`, §4, step 5. Once its actual uniformly bounded lift family is supplied, this producer supplies the parameter-continuous supported homeomorphism family used there. The upstream alpha, torus map, and bounded lift are not inputs disguised as outputs of this file. They remain separate obligations of that consumer. A parameter-and-time Alexander deformation is also outside this bounded deliverable; no parameterwise choice of the reference existential isotopies was used.

## Entry points

- `OpenPartialHomeomorph.continuous_parametric_radialCompression_conjugateMap`
- `Homeomorph.continuous_parametric_radialCompactification`
- `Homeomorph.continuous_parametric_radialCompactification_symm`
- `Homeomorph.radialCompactification_eq_refl_of_eq_refl`
- `Homeomorph.parametric_radialCompactification_spec`
- `Homeomorph.continuous_parametric_rescale_const`
- `Homeomorph.parametric_radialCompactification_scale_three_halves_spec`
- `Homeomorph.ball_three_eq_openCube_four`
- `Homeomorph.parametric_radialCompactification_scale_three_halves_E4`

## Native evidence and reproduction

The final whole source was compiled successfully with the official `lean-4.35.0-darwin_aarch64/bin/lean`, with explicit `-o objects/ParametricRadialCompactification.olean`. `compile.py` reconstructs the exact native `LEAN_PATH` recorded in the assigned reference environment and prepends only this task's `objects` directory. It writes objects and logs only inside this task directory. The source compile has one harmless upstream-API deprecation warning for `Set.mem_setOf_eq` at line 215.

```sh
python3 compile.py
python3 compile.py Audit.lean
```

`Audit.lean` imports the compiled module, selects every constant by its compiled module provenance (without restricting namespaces or excluding private/generated names), and calls native `Lean.collectAxioms` for each. It rejects any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, and rejects new axioms, unsafe/partial declarations, and `implemented_by`. The final audit results and hashes are recorded in `axiom-audit.json` and `verification.json`; `source.sha256` records the source hash. Earlier core-only evidence is preserved in `axiom-audit.core.json` and `logs/Audit.core.log`.

The continuation model metadata is `gpt-6.1-sol`, reasoning effort `max`. No other workers, canonical sources, reference sources, shared native objects, toolchains, dependencies, or configuration were modified. The original topological four-dimensional Poincare formalization remains incomplete.
