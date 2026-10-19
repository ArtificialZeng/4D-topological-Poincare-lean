# Original batch recurrence data

Import `OriginalBatchRecurrenceData`; namespace
`LashofOriginalBatchRecurrenceData`. The final terminal is
`original_batch_recurrence_data (g : BufferedShellData χ D K B C)
(d : OriginalHoleFamily g)`.

## The actual recursive mismatch resolved

DS058 needs original full-cell charts with a radius strictly below 1/2 and the
whole closed-unit-ball shell already in the old carrier. `d.charts`, however,
normalizes the existing holes to radius 1. Passing those normalized charts to
DS058 with radius 1/4 would change the holes.

We instead define exactly
`originalCharts g s := (g.charts s).trans χ`. Its value is `χ (g.charts s x)`.
These are the existing unnormalized charts, with the original radius 1/4.
No choice, replacement chart, rescaling into a different hole, or global source
assumption on χ is involved. Only `closedBall 0 1 ⊆ (originalCharts g s).source`
is proved, using the original cell's inclusion in χ.source.

For every existing selected top face, the module proves:

* the original unit closed ball maps to the same whole cell;
* the original open radius-1/4 hole equals `d.charts s '' ball 0 1`;
* the original closed radius-1/4 hole equals `d.charts s '' closedBall 0 1`;
* the original closed radius-1/2 doubled carrier equals `d.charts s '' closedBall 0 2`;
* the original full shell `closedBall 0 1 \ ball 0 (1/4)` maps to exactly the
  already constructed actual shell and is contained in `g.carrier`.

The scalar open-ball identity is Mathlib's `smul_unitBall_of_pos`, used with
`d.formula`; the two closed-ball identities directly consume `d.same1` and
`d.same2`. No normalized-hole construction is repeated.

## Exact original recurrence ledger

`originalOpenHoles g` is the union of these original open radius-1/4 holes.
Using the already proved `exact_perforated_geometry g d`, the module proves

```
g.carrier = final_original_manifold_carrier \ originalOpenHoles g
Disjoint g.carrier (originalOpenHoles g)
D ⊆ g.carrier
(χ '' C) \ originalOpenHoles g ⊆ g.carrier
```

The last statement is genuine **open-hole** coverage. It follows from the exact
carrier equality and `final_manifoldCarrier_covers ... g.covers`; it is stronger
than the prior isolated closed-hole coverage and does not discard the hole's
boundary. The final terminal also returns the existing finite top-face set,
closedness of the carrier, strict radius bounds, and all per-face identities.
There is no extra `ExactPerforatedGeometry` assumption: its proved constructor
is called on these actual g/d records.

This is a concrete per-batch ledger. A future recurrence must still maintain
coverage of its entire exhaustion core, the previous batches and complete
finite chart cover. The present theorem covers the actual selected C only;
it does not assert an infinite sequence, eventual stationarity, global regular
map, smoothing, Casson/DET, or Freedman's theorem.

## Validation and source boundary

Official Lean 4.35.0 darwin_aarch64. `OriginalBatchRecurrenceData` compiles exit 0,
zero warnings. All 16 public declarations have only `propext`, `Classical.choice`,
`Quot.sound`. Receipt and exact command: `build/OriginalBatchRecurrenceData-002.json`,
matching log and `verification.json`.

```sh
python3 research/git_codex/original_batch_recurrence_data/compile.py OriginalBatchRecurrenceData
```

The actual producer and DS056/DS057 proofs are imported unchanged. No DS059
new-versus-old placement or sigma-family local finiteness work is repeated;
this module supplies the different original-chart/old-shell recurrence input.
Only this new scope is modified. Validation is author compilation/axiom audit,
not an independent assembled semantic review.
