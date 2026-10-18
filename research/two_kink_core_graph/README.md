# Actual two-kink core: a strong retract and an exact interval quotient

These two new research sources consume the frozen canonical
`Poincare4D.TwoKinkCoreFibers`. All canonical and earlier research sources
are unchanged. Namespace: `Poincare4D.TwoKinkCoreGraph`.

`TwoKinkCoreGraph.lean` constructs the real interval inclusion
`[-3/2,3/2] → SourceDisk` and clamps the real coordinate to this interval.
The straight-line homotopy lies in the actual closed radius-three complex
disk by convexity. It fixes every point of the real interval, hence all
four actual source centers. The exact proved fibers of `coreDisk` therefore
remain fibers at every time. The actual continuous surjection from the
compact disk onto its Hausdorff image is a quotient map. Its product with
the compact interval permits descent of the jointly continuous homotopy.
No continuity of a chosen representative is assumed; the representative
only defines the descended function, and fiber preservation proves the
quotient lifting identity.

The endpoint lies in the actual image of the real interval, and the entire
image is fixed for every time. The final result is an actual
`StrongDeformationRetract (graphSet sign)` inside `range (coreDisk sign)`,
with homotopy equivalence `homotopyEquivGraph sign`. Its inverse is exactly
the subtype inclusion.

`TwoKinkIntervalQuotient.lean` proves a more precise description of that
image. It defines the sign-independent relation on the interval explicitly:
equal points, or the pair of centers belonging to the same kink with the
second Boolean label flipped. The values are exactly
`(-3/2,-1/2)` and `(1/2,3/2)`. It proves that these are the complete fibers
of the actual graph map. The relation's equivalence laws are derived from
this fiber theorem for a fixed actual sign choice; the relation is not
defined as an unspecified target kernel. The induced map from its quotient
to the actual interval image is continuously bijective. Compactness of the
interval quotient and Hausdorffness of the actual image give
`intervalQuotientHomeomorph sign`. Thus

```lean
homotopyEquivPinchedInterval (sign : Bool → Bool) :
  CoreImage sign ≃ₕ PinchedInterval
```

is a proved statement about the actual two-kink disk image. This also gives
a concrete interval quotient suitable for a future graph computation.
No computation of its fundamental group, rank-two assertion, generator
neighborhoods, framing, ambient embedding theorem, manifold atlas or
Casson-handle standardness is claimed here.

## Verification and freeze

Run from the project workspace:

```text
python3 research/two_kink_core_graph/verify.py
```

Official Lean 4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, freshly compiled both complete
sources to separate author-gate objects with empty diagnostics. All **45**
public declarations (**29 + 16**, including definitions and the named
compactness instance) were queried. Their dependencies use only
`propext`, `Classical.choice`, `Quot.sound`; there is no `sorryAx` and no
forbidden proof token in either source. All **4,075** sources in the
independently parsed import-header closure had unchanged before/after
hashes; there are no unresolved imports. Exact commands, logs, environment,
all declaration names and hashes are in `evidence/`.

Frozen source SHA256:

- `TwoKinkCoreGraph.lean`:
  `f3cba40fe5ca5594a3ada477783d57f8f57de2703143469c1affb80c6f4db88c`
- `TwoKinkIntervalQuotient.lean`:
  `39b377afe7684a1dcf30e4a547f93732f0a92103d27e927777817f272e05bbba`

This is author verification. Root's independent peer review is separate.
