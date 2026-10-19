# Actual constructed stages on the original puncture

Task `CX-ACTUAL-PUNCTURE-CONSTRUCTED-STAGES`.
Import `ActualPunctureConstructedStages`; namespace
`LashofActualPunctureConstructedStages`.

The terminal `exists_actual_puncture_constructed_stages h p` takes only the
original homotopy equivalence `h : M ≃ₕ Sphere4`, the original point p, and the
original topological four-manifold instances. It does not take a formal seed,
compact exhaustion, stage sequence, regular map, or smoothing as an input.

It outputs, on the original puncture `({p}ᶜ : Set M)`:

* an actual global formal representative φ with domain top and constant zero base;
* a genuine compact exhaustion K with K 1 empty;
* actual states s, starting from the proved empty initial state;
* monotone actual carriers and original open-hole unions;
* every exhaustion-core coverage invariant;
* complete original-time representative agreement between successive states;
* a Type-valued actual FiniteRun history for every successor step.

## Original topology and atlas

The puncture uses exactly the original subtype topology and
`TopologicalSpace.Opens.instChartedSpace` for the open complement of p. The
metrizable instance in the statement is explicitly the proved
`actual_puncture_metrizable h p`. This is a Prop asserting metrizability of
that topology, not a replacement topology or a chosen MetricSpace instance.

Second countability comes from the original homotopy-sphere hypothesis; the
original charted space supplies local compactness. These give the actual
`CompactExhaustion.choice` on P. The existing builder prepends two empty sets
and actually performs Nat recursion through the finite annular stage producer.

`ActualGlobalFormalSeed.exists_actual_puncture_global_formal_seed` supplies φ
over the prescribed constant zero base map. Thus the formal seed is actually
constructed from the existing puncture tangent-germ trivialization, not assumed.

## Validation and scope

Official Lean 4.35.0: the source compiles exit 0, zero warnings. Both public
terminals have only propext, Classical.choice and Quot.sound. The exact command,
source hash and final log are in `verification.json` and its build receipt.
No unchanged producer was rebuilt.

```sh
python3 research/git_codex/actual_puncture_constructed_stages/compile.py ActualPunctureConstructedStages
```

This closes the formal-seed/exhaustion inputs of the actual-stage builder on
the original puncture. It does not yet assemble the globally indexed same-hole
family, prove its global separation/local finiteness in this module, construct
the final global regular map or claim smoothing/DET/Freedman's theorem. Those
remain separate actual consumers. Validation here is author evidence, not an
independent semantic acceptance of that full chain.
