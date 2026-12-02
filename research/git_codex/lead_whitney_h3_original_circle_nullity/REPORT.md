# Original H3 Whitney circle contracts in the actual level

`originalCircleNullity_holds` takes the original `BSystem T i` and any already selected `SheetPair B.signs`. The descending half of the literal `physicalLoop p` stays in `T.N i 1` by `B.d_first`. The ascending half stays there by `B.a_eq`, `T.Nfirst i` and the first original inclusion. The lifted path has the same pointwise values in the physical cobordism and the same selected first hit as basepoint.

The actual `N1 → N2` inclusion kills the based loop class by `T.Ndeath i 1`. The inclusions `N2 → N3 → N4 → N5 → N6 → N7` carry that based homotopy to the original level. The image path agrees pointwise with the existing `physicalLoop p`, so the exact existing `physicalCircle p` is nullhomotopic there. `physicalCircle_nullhomotopic` supplies this input directly for a filling of the same circle.

The result preserves each selected arc and the exact based point. It requires neither smoothness of the arcs nor global simple connectivity of the ambient level. The native middle collars, the shadow to the tower root collar, the comparison with the specified normal framing, and the embedded Whitney disk remain separate.

## Verification

| Final official build | Elapsed | Peak RSS |
| --- | ---: | ---: |
| [Raw statement 003](build/H3OriginalCircleNullityRaw-003.json) | 15.02 s | 4.60 GiB |
| [Proof 002](build/H3OriginalCircleNullity-002.json) | 9.88 s | 4.61 GiB |
| [Audit 001](build/H3OriginalCircleNullityAudit-001.json) | 16.62 s | 4.91 GiB |

Official Lean 4.35.0 ran with the 240 s, 8 GiB and 8,000,000-heartbeat guards. The final runs have zero warnings. [VERIFICATION.json](VERIFICATION.json) confirms source, snapshot, object, log and effective binding for the three final runs and for `H3OriginalSheetPairRaw`, `H3Target` and `H2R5PortPostPassRaw` at their integrated revisions. The [audit](build/H3OriginalCircleNullityAudit-001.log) checked the two literal theorem types, direct calls to the original level’s `Ndeath` and the circle nullity equivalence, ten owned constants and 61,494 constants in their dependency closure. Each theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`. The six known Lean Init runtime override implementations do not occur in the kernel proof closure.

The first raw attempt lacked the `ContDiff` scope, the second identified a proposition declared as a definition, and the first proof attempt needed explicit subtype casts. The later successful receipts retain the attempts’ provenance.
