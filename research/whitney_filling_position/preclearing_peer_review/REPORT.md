# Pre-clearing boundary capture — independent review

FINAL PASS under official Lean 4.35.0. Read both complete root-authored sources and the complete actual boundary-band theorem they consume. No author source, original environment or frozen dependency was edited.

| Reviewed source | Public declarations | SHA256 |
| --- | ---: | --- |
| `HalfDiskSourceGeometry.lean` | 7 | `bdb2ff3d9f253f1fb9f7c2849eb158cc659a28d6c0bf2f1afc899ce705e6df5a` |
| `PreClearingBoundaryCapture.lean` | 1 | `b035bb795d4779ad71555a976a4e5c28189de8a19421100cfe2ba5bb4945c338` |

## Mathematical review

`circle_parameter_of_upper` explicitly constructs the real parameter `z.re / (1 + z.im)`. For an entire upper unit-circle point the denominator is strictly positive, and the unit-circle identity proves both the parameter bounds and the full complex Cayley formula. Both endpoints are included. The remaining source facts establish compactness of the actual closed half-disk and boundary, openness of the strict half-disk, and the exact difference `closedHalfDisk \ openHalfDisk = halfBoundary`. No boundary edge is omitted.

The capture theorem starts directly with `ActualBoundaryBands.exists_actual_boundary_band_map`. That original theorem assumes the original smooth band parametrizations, actual stationary source chart and complete central fibers, paired orientation/linear-independence conditions, and the diameter avoiding the stationary surface. It has **no clean-interior hypothesis**. Its `F` zero section equals the original `δ`, and its whole stationary preimage is the explicit stationary model.

The new source constructs the actual open set

```text
B = {z | (z,0) ∈ U ∪ V} ∩ Jd.
```

The two complete boundary arcs lie in it: the upper arc uses the proved complete Cayley parametrization, and the diameter uses its actual real coordinate. On `openHalfDisk ∩ B`, the input `d = δ` on `Jd` identifies `F(z,0)` with the *same* `d z`. If this were in the entire stationary range, the band recognition would force `normSq z = 1`, contrary to strict interior membership. This derives genuine pre-clearing collar cleanliness from the original boundary data.

The source then defines `K = closedHalfDisk \ B`. It proves `K` compact and contained in `openHalfDisk`, using the exact boundary difference. Every actual interior hit of `d` lies in `K`. More generally every future map `g` **equal to `d` on this `B`** has all its interior hits in the same `K`. This is full first-source capture, not merely a restriction to an arbitrary compact core. The second-source stationary range is unrestricted.

There is no use of `BoundaryData`, a disk-clearing conclusion, `D.exists_move`, or the later clean-half-disk consumer. Therefore the proof order is noncircular. Conversely the result does not make all of the interior clean, prove finite/transverse hits, or position a future perturbation. Its future-map conclusion requires actual equality on the constructed collar `B`; mere C0 closeness or support somewhere in the open half-disk does not imply that equality. The original geometric band conditions are retained, not obtained from a bare nullhomotopy.

## Independent kernel check

Session `62528` completed with exit code zero. Both full sources were recompiled to a newly cleared independent `evidence/objects` directory; both logs have zero bytes and no warnings. All eight public declarations were queried and use only `propext`, `Classical.choice`, and `Quot.sound`. Eighteen explicit source/object/config/checker/query hashes are unchanged; no forbidden proof token was found.

The author directory was excluded from module search for both new sources. Parameter geometry and half-disk consumer prerequisites were reused from previous independent fresh outputs. The original legacy `RelativeSmoothGerm` and actual boundary-band/reference caches retain their documented priorities. This focused result is not a recursive import-closure rebuild or an independent re-review of every prerequisite.

Evidence: `evidence/verification.json`. Reproduction: `python3 research/whitney_filling_position/preclearing_peer_review/verify.py`. No repair is requested.
