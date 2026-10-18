# Actual fixed-end deformations enter the controlled-exhaustion chain

**Author FINAL PASS, independent root review pending.** Official Lean 4.35.0 compiled both complete frozen sources into fresh objects, with zero diagnostics and zero warnings. Both public declarations use exactly `Classical.choice`, `Quot.sound`, and `propext`. No additional agent was launched and no old source, object or configuration was edited.

## Exact two-source endpoints

Namespace: `Poincare4D.ProperStrongEndControl`.

- `ActualStrongEndControl.lean::exists_actual_strong_controlled_ends h p`.
- `StrongSmoothEndControl.lean::exists_actual_strong_smooth_controlled_barriers h p c hc`.

Frozen proof hashes:

```
ActualStrongEndControl.lean
0e3d5f0e0d3d5c0355fdc3547502e715cebd55f0eb677d9abbfad8a741de4eae
StrongSmoothEndControl.lean
49735a85d8808dab897bda84565ac8dcfe4727fe943b6b67bc824dfcdd0c172d
```

`source-freeze.json` records these exact files. The proof bodies are now frozen.

## One actual cap and one literal W

The first theorem calls `exists_actual_both_strong_deformations h p` exactly once. That one returned cap-and-end-data witness provides the genuine nonempty open cap, its closed four-disk embedding, its actual partial chart, the two exact retractions r/s, and the two proper relative homotopies R/S on **the same literal `CappedCylinder U`**. The underlying F/G/H construction has already been discharged by that actual predecessor theorem; it is not introduced as an input here. The cap's existing actual partial chart is consumed by `ActualProductConsumer.capHomeomorph`, giving a genuine U≃R4. The closed-cap embedding and its exact interior-image/partial-chart data are retained in the output.

The theorem derives, on this very W:

- contractibility, by the bottom homotopy equivalence constructed from the exact retraction and the reverse of its relative deformation;
- simple connectivity as a consequence of that contractibility;
- simple connectivity at infinity by the actual bottom proper domination from the original puncture's SCI;
- SCI on U, for the three-space exhaustion theorem, by the actual top proper domination. Here the exact retraction makes the homotopy on U the reflexive homotopy cast along `s.comp top = id`; it is proper because the time interval is compact.

The original deformations R/S are **not** reversed or replaced in the output or in `StepControl`. The internal SCI transfer uses the required reverse homotopy separately. In the returned data each retains type

```
HomotopyRel id (inclusion.comp retraction) (range inclusion).
```

These are two deformations, each fixed on its own whole end, not a single deformation retracting onto both ends.

`ControlledExhaustion.exists_controlled_exhaustion` is instantiated on the original-direction underlying maps of these exact R/S. Its returned E controls, at every consecutive pair of stages, the entire closed-time traces of both maps and loop contractions in W and both actual ends. No unrelated cap/exhaustion is selected from an older existential result.

Although imports contain previously proved weaker consumers, neither new source calls `exists_actual_W_package`, `exists_actual_controlled_ends` or `exists_actual_smooth_controlled_barriers`. The fresh checker explicitly guards against such a second existential selection. Only the reusable cap-homeomorphism definition, SCI transport and generic controlled-exhaustion construction are used.

## Conditional smooth refinement preserves all this same data

The second theorem adds a chosen `ChartedSpace Euclidean4 P` on the **same puncture topology**, and an explicit `IsManifold ... ∞ P` proof for it. Existence of this compatible smooth structure is not derived or assumed implicitly from the topological original hypotheses.

It obtains one output from the first theorem and calls only B6's generic `exists_capped_smooth_controlled_refinement` on that chosen U, R/S and E. The returned existential retains:

- cap homeomorphism and complete closed-cap/partial-chart data;
- W contractible, simply connected and SCI;
- the two exact retraction identities, proper inclusions/retractions and the original relative R/S;
- all five controls for E with those same maps;
- a genuine compact exhaustion D with D(n) the actual ambient smooth superlevel at 1/2;
- E(2n)⊆interior D(n) and D(n)⊆interior E(2n+1);
- ambient smoothness, nonnegativity and compact support of every function f(n), with the prescribed lower bound on E(2n);
- smoothness and compact support on every entire fixed-height face;
- frontier containment in the actual 1/2-level and the literal complete bottom/top preimage equations;
- all five consecutive-stage controls for D, still using those exact original R/S maps.

No threshold regularity, frontier equality, Morse structure or smoothness of the topological deformations is claimed.

## Fresh verification and exact reuse

Execution session **74433**, exit **0**, is recorded in `evidence/verification.json`. Its `runs` contain the actual commands. `evidence/objects/` was initially empty and all preliminary objects were excluded. Both complete-source logs are empty. `AxiomAudit.lean` queries every public declaration; there are two public theorems and no private helper or output structure.

The actual recursive import resolution includes automatic Init: **6181 source headers / 6179 reused old objects**. **31 research objects** come exclusively from previously accepted independent review directories, including the accepted top and bottom deformations, controlled exhaustion, actual cap-homeomorphism interface, proper SCI transport and B6 smooth barriers. Every selected research source matches its accepted source freeze and the selected object has its successful independent build command. Exact source/object hashes, paths and evidence are in `cache-reuse.json` and `freeze-input.json`. The prior caches were not rebuilt or overwritten.

**12437 source/object/configuration/toolchain/control hashes** are unchanged before/after. There are no unresolved imports, missing objects, forbidden proof tokens or target-module fallbacks. `environment.json` is the development environment; `evidence/environment.json` is the exact fresh-prefix environment. The checker refuses to overwrite completed fresh objects.

Only frozen B6 source interfaces and its independent evidence were read. No B7 file or live proof branch was read or modified. `FINAL_ARTIFACT_FREEZE.json` records the completed handoff snapshot separately from the proof freeze.

## Honest endpoint boundary

This is the actual end-fixed input to the five-control stage at the start of the proper h-cobordism argument, now genuinely consumed by the compact exhaustion and conditional smooth-barrier machinery. The original topology/cap/SCI/SDRs are conclusions of original h,p. Only the smooth atlas in the second theorem remains an explicit additional input.

No compatible smoothing existence, simultaneous regular value, regular/Morse frontier, handle structure/exchange/cancellation, topological product, Casson standardness, DET or original Poincare recognition theorem is proved. Independent review and any later integration are separate stages. No publication/submission is made. Work stops at this frozen author checkpoint for root review.
