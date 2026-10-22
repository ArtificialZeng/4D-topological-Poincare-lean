# Actual finite mixed-triple parameter choice

This packet proves `Poincare4D.ActualMixedTripleFiniteChoice.mixedTripleFiniteChoiceTarget`. It selects one actual parameter in a prescribed common ball for the fixed finite chart/bump family, clearing the compact initial residual and every compact mixed-triple core. The sphere map `g : CellBoundary 3 → X` is unchanged throughout. The local avoidance theorem is the genuinely compiled six-to-eight dimensional fixed-sphere Sard step, not the old three-disk theorem.

## Exact interface

Import `MixedTripleChoiceConsumer`. The literal expanded theorem is `actual_fixed_sphere_finite_mixed_triple_choice`; the raw theorem is `mixedTripleFiniteChoiceTarget_holds`.

The raw input is an actual native smooth four-manifold `X`, original disk map `d`, smooth fixed sphere map `g`, `n : ℕ`, permitted source set `U`, and the frozen `MixedTripleCoverData d g U (center i)` for each `i : Fin n`. It also has a positive radius `η`, a compact initial set `R` with `NoMixedTriplesOn d g R`, and two explicit supplier conditions on the SAME actual master family throughout `ball 0 η`: global smoothness of each slice and chart safety on each original source buffer.

The output is `v : Parameters (n*2)` with `‖v‖ < η` and

```
NoMixedTriplesOn (mixedMasterFamily D v) g (R ∪ ⋃ i, (D i).core)
```

The definitions `mixedPacketCharts`, `mixedPacketBumps`, and `mixedPacketBuffers` expand the new packets into adjacent left/right coordinates. `mixedMasterFamily D` is literally `masterFamily (mixedPacketCharts D) (mixedPacketBumps D) d`; no arbitrary successful family is supplied. There is no successful parameter, final avoidance, rank certificate, or changed sphere hidden in these definitions.

The finite packets and common-ball controls are intentionally visible **intermediate inputs**. This theorem does not claim to construct them from the original Whitney collar. Their actual producer and stability suppliers are distinct parts of the final assembly. No `Boundaryless` instance, sphere injectivity, finite sphere fibres, or unchanged triple centers are required.

## Proof and parameter consistency

`mixed_master_after_two_updates` proves the exact algebraic identity between the next two coordinate updates of this master family and `triplePatch` of its current prefix. It reuses the old `leftIndex`, `rightIndex`, `packetIndex`, `updateTwo`, zero-tail/prefix lemmas, and the genuine `two_patch_eq_sum` theorem. The disjoint supports in the new packets justify the sum identity even outside the ambient chart; no chart-containment conclusion is assumed to replace the algebra.

At step `k`, coordinates from `2*k` onwards are still zero. The current parameter lies in the original ball. The next local Sard gate is exactly

```
{p : Parameters 2 | updateTwo v i p ∈ ball 0 η}
```

It is proved open by continuity of the two-coordinate update, and contains zero by the zero-tail invariant. The local fixed-sphere theorem chooses an actual parameter in this gate while retaining the old compact residual and previously processed compact cores. The current disk chart safety follows from the common-ball input; fixed sphere chart safety is the packet field `fixed_sphere_safe`. Each new core lies in both its buffer and its actual mixed-source chart, so the local result on `W ∩ a.source` covers the whole new core.

The induction begins at the zero parameter, where the actual master family equals the original disk `d`. This directly includes `n=0`; no center or positive packet count is demanded. After the last step the processed set is proved equal to `R ∪ ⋃ i,core i`.

## Verification and provenance

The target was compiled and frozen before any proof source was written. Official Lean 4.35.0 receipts bind source snapshots, selected objects, logs, environment and watchdog results. The literal consumer and all-owned gate check definitional equality with the unchanged frozen target. `AuditMixedTripleChoice-001` passed: ALL30 across 5 logical proof modules, 15 generated/internal declarations and 0 private declarations; only `propext`, `Classical.choice`, and `Quot.sound`, with all-owned safety and exact frozen/raw consumer checks. Accepted warning count is 0. Seven builds are retained: six accepted modules and the one failed processed-set attempt. `VERIFICATION.json` records the exact source/object/log bindings.

The first `MixedTripleProcessed-001` attempt failed because the token sequence `j.val<i.val` was parsed using Lean's `<i` notation. The sole repair inserted spaces in `j.val < i.val`; the failed source and log are retained. Target and proof contracts did not change. Accepted builds have zero warnings.

Direct source/object/receipt pins are restricted to the frozen new coverage record, the compiled local mixed Sard consumer, and the reused finite master algebra/prefix suppliers. No old library bank was rebuilt, scanned, or edited. The geometric cover author remains independent.

## Actual remaining consumer

The intended complete successor is the existing `ActualMixedTripleExclusion.fixedSheetMixedTripleExclusionTarget`, followed by the original `originalRelativeMixedPositionTarget`. To finish it, the original data must supply the actual finite cover, one common stability ball fixed after the family, the resulting separated compact residual with original avoidance, and every required retained property such as no self-triples, mixed transversality and boundary cleanliness. A final near-diagonal and core/residual argument must cover all actual mixed triples. This chooser alone proves none of those upstream conditions or the final complete `ProtectedGenericDisk` record.

No embedded Whitney disk, geometric clearing, global cancellation, infinite Casson standardness, or DET is asserted.
