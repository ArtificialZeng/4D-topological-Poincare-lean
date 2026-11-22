# Original H3 middle-edge rooms and native sheet tubes

Author base `2eab1c78282f6ce8affa141beabae28499f25d5d`. The inputs are the
literal `BPairCertificate` and the actual original corner chart and
orientation packet. The work uses `B.d k` and `B.a j` in `T.N i 7`.

## Compact rooms and overlap parameters

- `original_rooms_at_radii` works at any positive pair of radii in the
  original puncture charts whose open disks contain the trimmed traces.
  `original_rooms` obtains such radii by compactness. The two rooms
  separate compact physical traces in the Hausdorff level. Each room
  avoids every opposite-family sheet by the corresponding original
  clean-arc theorem.
- For each selected sheet, the forbidden set is its full image of the
  compact complement of the open coordinate disk on the original
  sphere. The room captures the entire selected sheet there, with
  equivalent open- and closed-disk image formulas. The original
  full-sheet embeddings give the relative closed embeddings of the
  restricted disk reads. Their source is the pinned
  `H3OriginalSheetPair` packet.
- Both middle-edge real parameters run from the first physical hit
  toward the second. The descending read uses `D(t)` and the ascending
  read uses the exact reversal `A(1-t)`. The physical circle arguments
  are `descHalf t` and `ascHalf (unitInterval.symm t)`.
- `corner_alignment` accepts any common positive cut `δ < 1/2` strictly
  within both actual corner radii. `rooms_between_corners` supplies one
  from those radii. The closed middle is exactly `[δ,1-δ]`. The first
  and second guaranteed corner bands are `[0,1] ∩ {t < r₀}` and
  `[0,1] ∩ {1-r₁ < t}`. Their intersections with the closed middle contain
  the corresponding cut parameters, and the bands and closed middle cover
  the parameter interval. `rooms_from_admitted_corners` consumes the
  prior chart-admission theorem on the exact two original events.

## Native charted tubes

`DiskAdmission` asks for native smoothness on an open neighborhood of
the whole chosen closed disk, injective derivative there on the disk,
and interior image on the disk. `extend_disk` uses an explicit smooth
radial source cutoff into the admitted neighborhood. The cutoff is
identity on an open neighborhood of the original disk, so the supplied
global read agrees in value and first jet there.

`original_tubes` invokes the pinned
`nativeWhitneyDiskMiddleTubeTarget_holds` and
`nativeWhitneyMiddleTubeChartTarget_holds` for each literal disk read
through that cutoff. The supplier uses the original disk radius.
Each chart retains its selected normal family and exact product source.
Its target lies in its actual room, and its incidence and inverse
derivative kernel refer to the full original sheet and its literal read.

The two charts share a maximal open interval containing the closed trim.
The interval is the connected component of the admissible parameter set
inside `(δ/2,1-δ/2)` where both curves lie in their chart bases.
Both original coordinate curves are proved injective and regular on
`[0,1]`. The exported `nativeMiddleArcChartProperty` certificates use the
constructed smooth supplier reads and the unchanged physical edges.
Local smoothness, axes, inverse readouts and kernel for the literal reads
are supplied separately. `middle_tubes_circle_reads` and
`middle_tubes_corner_reads` give exact pointwise readouts on the open
middle and on both actual parameter overlaps.

## Residual

The pinned original corner admissions concern endpoint neighborhoods.
The two whole-disk native admissions for the chosen original radii
remain geometric inputs to the tube conclusion. The next consumers are
the actual collar jets and the comparison with the prescribed framing.

## Verification

The [verification record](VERIFICATION.json) binds 32
input modules and 10 local builds. The native suppliers
are bound to the disk-tube packet `9e25a843c9`, the tube-chart packet
`094ce45d4d` and the middle-arc property packet `62375e4dfc`, using their
official receipts and live objects. Lean resolved the pinned original H3,
corner and supplier modules. The inventory checked 12,499
resolved imports for conflicting objects.

Official Lean 4.35.0 compiled the raw room contract, the native tube and
literal overlap results, and the audit under the 240 s, 8 GiB and
8,000,000-heartbeat guards. `H3MiddleEdgeSafety-001` passed in 219.7 s
at 4.97 GiB peak RSS. It checked 197 owned mathematical
declarations and 63,939 constants in their type and value dependencies,
including inductive constructors. The results use only `propext`,
`Classical.choice` and `Quot.sound`.
