# Actual native adapted Whitney move

Reported dispatch `6b87c6d706063bf0cfc979b986dcc3b399ffcc53`.
The exact TASK/SPEC/SUPPLIERS snapshots and hashes are in `environment/task.json`.
This packet's writes are confined to `actual_adapted_whitney_move/`.
The sealed prescribed-framing predecessor remains byte-identical in all 187
manifest entries. No Git, models/subagents, foreign writes or push were used.

## Actual proved consumer

The frozen `actualAdaptedWhitneyMoveTarget` is proved. Its raw inputs are:

* the SAME native half-space-model four-manifold `X`;
* the two original actual sets `Sheet0`, `Sheet1` and `η > 0`;
* a genuine open partial homeomorphism `c : (Fin 4 → ℝ) → X`, with BOTH native
  smoothness directions on its source/target;
* containment of the standard Whitney domain in `c.source`;
* the exact original whole-chart preimage equivalences
  `c y ∈ Sheet0 ↔ y ∈ whitneyA 4 2` and
  `c y ∈ Sheet1 ↔ y ∈ whitneyB 4 2`, for EVERY `y ∈ c.source`.

There is no isotopy, inverse, avoidance, vector field or successful gradient
strip input. From those raw data the Core internally reuses the existing real
standard compactly supported Whitney family and the official partial-chart
extension theorem. It constructs a common compact `C`, contained in
`c '' whitneyDom 4 η ⊆ c.target`, and an actual ambient family
`Φ : ℝ → X ≃ₘ⟮JFour,JFour⟯ X`.

The output proves forward and inverse joint native smoothness, both families
fixed outside `C` for all real times, identity at nonpositive times, and terminal
stationarity from time one. Both directions preserve the entire chart target.
The internally constructed standard `D` is retained as output, with its actual
joint smooth inverse and avoidance theorem; both native chart formulas are
proved, including `Φ t (c y) = c (D t y)` throughout `c.source`.

For the actual original points `p− = c (whitneyPt 4 (-1))` and
`p+ = c (whitneyPt 4 1)`, the producer proves genuine distinctness, membership
of both points in `C`, and the exact equalities/conclusions:

```text
(Sheet0 ∩ Sheet1) ∩ c.target = {p−, p+}
Disjoint ((Φ 1 '' Sheet0) ∩ c.target) (Sheet1 ∩ c.target)
(Φ 1 '' Sheet0) ∩ Sheet1 = (Sheet0 ∩ Sheet1) \ {p−, p+}
```

The changed sheet is the FIRST sheet; the comparison is with the ORIGINAL
second sheet. The theorem does not assert that `Φ` pointwise fixes the second
sheet. Applying `Φ` to both sheets would transport their intersection rather
than cancel it, and is not the conclusion.

`MapRangeWhitneyMoveConsumer.lean` literally expands the same raw data with
`Sheet0 = range f`, `Sheet1 = range g`, and proves the final intersection using
`range (fun z => Φ 1 (f z))` and the ORIGINAL `range g`. No source smoothness,
immersion or embedding is fabricated from range preimage equalities.
`FiniteIntersectionWhitneyMoveConsumer.lean` adds only finiteness of the original
intersection and proves final finiteness and

```text
((Φ 1 '' Sheet0) ∩ Sheet1).ncard + 2 = (Sheet0 ∩ Sheet1).ncard.
```

## Source-faithful proof

`StandardIntersection.lean` checks all four standard coordinates and proves
`whitneyA 4 2 ∩ whitneyB 4 2 = {whitneyPt 4 (-1), whitneyPt 4 1}`. Positivity
of `η` places both points in the domain. The packet consistently uses the
existing `Poincare4D.ReferenceWhitneyIsotopy` definitions for domain, sheets,
points and coordinates, including in the raw Target and standard supplier.
There is no mixing with a permuted lens/Cayley coordinate convention, and no
new extraction or reconstruction of the official standard isotopy proof.

`NativeAdaptedTransport.lean` is the native-target consumer of the already
source-checked Euclidean `WhitneyChartTransport.exists_move` template. It calls
the existing `WhitneyIsotopyDiffeomorph.exists_whitney_diffeomorph` and official
`exists_diffeomorph_extension_of_partial_chart_family c.symm ...` directly.
Injection plus the common compact support proves chart-source invariance for
`D` and its inverse; the native family similarly preserves the whole target in
both directions. The old standard proof and Euclidean transport were not rebuilt.
The physical native `JFour` model is retained, with no global empty-boundary or
compact-`X` hypothesis.

`ActualAdaptedWhitneyMoveCore.lean` consumes the whole-chart original sheet
equivalences. In the chart, inverse target invariance places each first-sheet
preimage back in the source; the standard final avoidance then excludes the
original second sheet. Outside the chart, fixedness and ambient injection
preserve exactly all original intersections. The two points must belong to the
support: otherwise fixedness would contradict the proved chart avoidance.

Public entry point:
`Poincare4D.ActualAdaptedWhitneyMove.actualAdaptedWhitneyMoveFinal`, importing
`ActualAdaptedWhitneyMoveConsumers`. Its `RawActualAdaptedWhitneyMoveConsumer`
literally repeats the compiled frozen Target. The map-range and finite consumers
are `rawMapRangeWhitneyMoveConsumer` and `rawFiniteIntersectionWhitneyMoveConsumer`
in the same namespace.

## Compiled checkpoints and provenance

| Checkpoint | All-owned audited declarations | Receipt |
| --- | ---: | --- |
| Actual standard two points | 13 | `CP1_ACTUAL_STANDARD_TWO_POINTS.json` |
| Genuine native supported transport | 15 | `CP2_NATIVE_SUPPORTED_TRANSPORT.json` |
| Exact global two-point removal | 18 | `CP3_EXACT_GLOBAL_TWO_POINT_REMOVAL.json` |
| Map-range and finite ncard consumers | 20 | `CP4_MAP_RANGE_AND_FINITE_NCARD.json` |

The final gate covers all eight owned proof modules, including private and
generated declarations, and all four declaration-free gate modules. In
particular, it also audits a generated equation declaration in the reference
namespace whose actual owning module is `StandardIntersection`. Every owned
declaration has transitive axioms contained in
`{propext, Classical.choice, Quot.sound}`. Owned axioms, unsafe/partial
declarations and implementation substitutions are rejected.

Official Lean 4.35.0 Release `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` was actually
queried and its executable hash pinned. Twelve of 16 build attempts passed.
Four failures and their exact source snapshots/logs remain: the initial Target
used reserved `Σ` binder syntax, a set-pair annotation was needed in Core,
a consumer header duplicated the `Standard` abbreviation, and the first
map-range consumer had malformed substituted binder names. The initial Target
freeze and failed source are preserved separately; verification checks that
the corrected frozen Target differs ONLY by the bound-set identifier renaming.
The corrected Target compiled before every Core and was never altered afterward.
No watchdog failure occurred; the 240-second/5-GiB wrapper limits remain.

Six relevant supplier source/object pairs are snapshotted, hashed and checked
against actual first resolution. Four old core-reembedding bank sources match
the named CORE sources byte for byte. The official partial-chart extension's
first-resolved dependency object matches the official DG bank object exactly.
The native-model supplier also has a matching original success receipt.

**Provenance limit:** original source-bound build receipts are unavailable for
the four legacy core-bank objects and the official DG bank object. Their current
source/object/first-resolution bindings, byte comparisons, old transport summary,
current official435 import/consumer compilation and axiom checks are recorded.
These facts are not upgraded into a claim of reconstructed original build
history. The legacy standard model and massive high-dimensional DG chain were
not rebuilt. This is an evidence-history limitation, not an additional assumed
isotopy/avoidance input to the proved Target.

`environment/verify.py` rechecks every current build source/log/environment/object,
checkpoint, first-resolved supplier pin, the Target freeze and syntax-only
correction, literal full raw consumer, exact map-range substitution, all-owned
gate coverage, and all 187 sealed predecessor entries. `RECEIPTS.json` indexes
all attempts; `MANIFEST.json` hashes every packet file except itself.

## Honest remaining DAG

The assigned conditional native adapted-chart move, exact global set equality,
map-range consumer and optional finite-minus-two corollary are complete.
The unresolved original geometric route remains:

```text
actual embedded/framed Whitney disk with the required boundary framing
  + simultaneous actual sheet straightening / whole-chart identifications
  → genuine native adapted chart with BOTH exact original sheet preimages
    [INPUT HERE, NOT PRODUCED]
  → this packet's actual compactly supported one-sheet native isotopy
    and exact global two-point removal [PROVED]
  → compatibility of whole original source maps, seams and all remaining sheets
    + actual Morse attaching/belt identifications and marking/control
  → actual geometric marked cancellation and proper assembly
    [NOT PRODUCED HERE]
```

The preceding normal-family `H` or an arbitrary free normal frame alone does not
supply this whole-chart adapted geometry. This packet constructs no embedded or
framed Whitney disk, no prescribed-framing obstruction-zero proof, no arbitrary
self-intersecting disk source-pair cancellation, no new embedded DET core,
no actual Morse cancellation, no same-`W` product and no original 4D topological
Poincare theorem completion.
