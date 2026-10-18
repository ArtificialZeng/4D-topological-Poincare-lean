# Parameter-and-time Alexander rescaling

The new `ParametricAlexander.lean` and concrete `OriginalLocalExtensionAlexander.lean` both compile with official Lean 4.35.0 and zero diagnostics. The native axiom census passes every declaration owned by both compiled modules: 20 generic declarations and 13 concrete-consumer declarations, including generated declarations. All transitive axioms belong to `propext`, `Classical.choice`, and `Quot.sound`.

No earlier completed source, object, or author verification/progress file was changed. New build objects, logs, census, and task progress are under `resume-003/`. Root retains acceptance and canonical integration.

## Exact generic result

`Homeomorph.continuous_parametric_rescale` proves:

```lean
Continuous (fun q : P × ℝ × E => (f q.1).rescale q.2.1 q.2.2)
```

Its inputs are an arbitrary topological space `P`, a real normed space `E`, the actual family `f : P → (E ≃ₜ E)`, joint forward continuity, and one global bound `∀ p x, ‖f p x - x‖ ≤ C`. There is no separation, compactness, finite-dimensionality, completeness, or nonnegativity assumption added to those inputs.

`Homeomorph.continuous_parametric_rescale_symm` supplies the analogous joint inverse continuity from the original joint inverse continuity and the same forward bound. `norm_symm_sub_le_of_bound` derives the inverse bound, rather than requiring another estimate.

At time zero the proof applies `squeeze_zero_norm` to the actual reference estimate `Homeomorph.norm_rescale_sub_le`, with the parameter-independent majorant `|t| * C`. Away from zero it uses `Homeomorph.rescale_apply_of_ne_zero` and joint continuity of the original family. Thus it handles parameter and time simultaneously and includes the zero seam.

`Homeomorph.parametric_rescale_spec` collects both joint continuities, the existing `rescale_zero` and `rescale_one` endpoint identities, forward and inverse bounds `|t| * C`, and identity parameters at every real time. `rescale_refl` and `parametric_rescale_identity_parameter` prove the latter identity directly for the existing operation. No replacement rescaling or input isotopy is used.

## Support and the concrete estimate

`norm_sub_le_of_fixed_outside_ball` derives

```lean
‖f x - x‖ ≤ 2 * R
```

from `0 ≤ R` and `EqOn f id (Metric.ball 0 R)ᶜ`. Injectivity prevents an interior point from mapping to an exterior point, because every exterior point is already fixed. The inverse bound follows from the forward bound. Inverse exterior fixation is also derived from the homeomorphism, so forward support suffices.

`rescale_fixed_outside_ball_of_mem_Icc` proves that both the actual rescaling and its inverse fix the same exterior for every `t ∈ Set.Icc 0 1`. The operation is the raw reference `rescale`, so this fixed-radius support assertion is deliberately restricted to that time interval. Both joint continuities and the displacement estimates hold at all real times.

`exists_parametric_alexander_of_fixed_outside_ball` constructs a real-time family with its exact equality `A p t = (f p).rescale t`, endpoints, joint continuities, both bounds, support, and identity-parameter preservation. There is no input isotopy or assumed desired conclusion.

For the native space `Fin 4 → ℝ`, `ball_three_eq_open_cube_four` identifies `Metric.ball 0 3` with `{x | ∀ i, |x i| < 3}`. Consequently `norm_sub_le_six_of_fixed_outside_cube_three` derives the concrete global bound 6 from the existing cube support. `parametric_rescale_cube_three` is a generic consumer for families in exactly those coordinates.

## Actual existing consumer, compiled

`OriginalLocalExtensionAlexander.lean` imports root's frozen `OriginalLocalExtension` and defines:

```lean
EdwardsKirbyPeriodization.originalLocalExtensionAlexander h t :=
  (originalLocalExtension h).rescale t
```

It uses exactly `originalExtensionNeighborhood`. `originalLocalExtensionAlexander_parameter_nonempty` exhibits the original inclusion parameter using `originalInclusion_mem_extensionNeighborhood`. No parameter space is replaced and no nonemptiness is assumed.

`originalLocalExtension_bound_six` derives the required global estimate from `(originalLocalExtension_outside h).1`. The following declarations are proved with no new hypotheses:

- `continuous_originalLocalExtensionAlexander` and its `_symm` companion: joint original-embedding/time/point continuity, including time zero.
- `originalLocalExtensionAlexander_zero` and `_one`: identity at zero and exactly `originalLocalExtension h` at one.
- `originalLocalExtensionAlexander_inclusion`: the actual original inclusion remains identity at every real time.
- `originalLocalExtensionAlexander_apply_of_ne_zero`: the literal reference formula `t • originalLocalExtension h (t⁻¹ • x)`.
- `originalLocalExtensionAlexander_bound` and `_symm_bound`: displacement at most `|t| * 6`.
- `originalLocalExtensionAlexander_outside`: both directions fix the complement of the open three-cube throughout `Icc 0 1`.
- `exists_original_local_extension_alexander`: a constructed real-time family collecting all these conclusions and exact equality to the actual `rescale` operation.

This is a genuine isotopy from identity to the existing extension, with joint dependence on the original embedding parameter. The original extension's central agreement at the terminal time is retained by the exact `_one` identity. The result does not assert a full relative Edwards–Kirby theorem, S2, or completion of the original topological four-dimensional Poincaré formalization.

## Reproduction and evidence

From this assigned directory:

```sh
python3 resume-003/compile.py ParametricAlexander.lean
python3 resume-003/compile_consumer.py OriginalLocalExtensionAlexander.lean
python3 resume-003/compile_consumer.py Audit003.lean
```

Every command uses the exact official compiler and explicit `-o` in `resume-003/objects`. The generic module uses the native path with only its own new object prefix. The concrete consumer and census additionally use only the exact frozen `original-local-evidence/objects` research prefix, which contains the 21 recorded prerequisites. They do not search the old worker objects or development/peer objects.

`resume-003/axiom-census.json` records all declarations by their owning imported compiled module, without a namespace filter, together with their native `Lean.collectAxioms` results. The audit rejects any own axiom, unsafe declaration, or unapproved transitive axiom. `verification-003.json` records the source/object hashes, clean whole-source builds, assumptions, outputs, exact paths, preservation checks, and scope. `resume-003/progress.json` is the task progress record; the prior author progress/verification files remain frozen.
