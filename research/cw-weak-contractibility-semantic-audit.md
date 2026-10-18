# Independent review: arbitrary CW-domain maps into the benchmark puncture

Result: **PASS**, with the scope below. No author source, canonical source,
reference source, or previous frozen port was edited.

The exact nine proof sources in `cw_weak_contractibility/source-freeze.json`
were reviewed in full. The manifest SHA256 is
`fc51b173453e8d6837349fb5f6177d77be703bd24113265a697ef5a1c68e61e3`;
the frozen combined source hash is
`9e73599145409e60915f976ac6801e67251010134609a61dfaa33dc6269b9b73`.
These are six further upstream modules and three new proof modules, 1,190 lines.

## Actual independent checks

Official Lean **4.35.0** freshly compiled all nine full sources into a separate
review-owned object directory, in dependency order. All checks exited zero
with empty diagnostics. Every one of the **18 named public declarations** was
independently enumerated and queried with `#print axioms`, also exit zero and
zero warnings. Only `propext`, `Classical.choice`, and `Quot.sound` occur.
The **60 recorded source/configuration hashes** were unchanged before/after.

The fresh import overlay was prepended to the actual pinned project import
path. Lean resolves an import prefix at directory granularity: the first
consumer attempt exposed a missing old dependency in the otherwise fresh
`PoincareLib` overlay. This was an audit environment issue, retained in
`preflight-incomplete-prefix-overlay.log`. Completing the overlay with
symlinks to the unchanged, previously audited 35 dependency objects allowed
the final full nine-source pass. The six new upstream objects and three new
objects were all freshly generated in the independent directory; the author
objects for those nine were not used as substitutes for source checks.

Evidence: `cw_weak_contractibility_peer_review/verification.json`,
`kernel/`, `all-public-axioms.log`, `AllPublicAudit.lean`,
`environment.json`, `hashes-before.json`, `hashes-after.json`, and the
reproducible `run_review.py`.

## Provenance and preserved contracts

All six original files were independently hashed against the recorded snapshot
`62db01af9388dc1d9b56b66d6674f4c09b2318a2`. All **14 inherited public
contracts** match the original source headers exactly up to whitespace.
Four proof files remain byte-identical; the other two only change the
deprecated proof lemma spellings `dif_pos`/`dif_neg` to
`dite_eq_left`/`dite_eq_right`. There is no changed dimension bound or new
geometric premise. Detailed comparisons and original hashes are in
`migration-contract-comparison.json` and `original-provenance-checks.json`.
This review checks that minimal closure, not the entire upstream 3D project.
The upstream qualified licensing record is not enlarged by this audit.

## Mathematical checks

`SphereDiskExtension` actually constructs the cube-boundary quotient sphere.
A based nullhomotopy is descended through its full fibers; all boundary
points agree throughout time. The cone quotient then fills an actual closed
disk with the prescribed boundary. `unitSphereHomeomorph` accounts for the
Euclidean versus sup-norm sphere, rather than identifying their norms.

`DiskRelativeHomotopy` constructs a homeomorphism from the characteristic
prism to a higher-dimensional disk and identifies the entire boundary:
both time ends and the spatial sphere. The prescribed maps factor through
the actual compact boundary quotient. Consequently the filler preserves
both endpoints and the side homotopy exactly, including their intersections.

`CWCellPasting` uses the unique open cell/interior coordinate off the previous
skeleton and the prescribed old map on that skeleton. Closed characteristic
disk maps agree on their full boundaries. `continuous_of_cw_disks` really
invokes Mathlib's `RelCWComplex.closed` weak-topology criterion: inverse
images of closed target sets have closed intersections with every closed
cell and the relative base. Compact characteristic disks and Hausdorff
ambient `X` justify those closed intersections. No continuity of the pasted
map is assumed.

In `CWLimitPasting.lean:19–67`, compatibility for successive levels is first
extended to all ordered levels. A chosen containing finite skeleton defines
each point's value; the common maximum of two levels proves independence.
Every closed cell lies in one finite skeleton, and the relative base lies
in level zero. These give precisely the hypotheses of the proved weak-
topology criterion. There is no finite-dimensional cutoff or assumed
continuity of the limit.

In `CWNullHomotopy.lean:23–105`, zero-cells use actual paths in `Y`; positive
cells use the relative prism filler in the correct degree. The recursive
successor homotopy agrees with its predecessor on the entire old skeleton
at every time. Currying gives exactly compatible maps into `C(I,Y)`.
The proved infinite pasting is applied to those maps, then uncurried.
Mathlib's uncurry requires local compactness of **I**, not of the arbitrary
CW complex or its product; that requirement is actually met. Whole-space
endpoints follow at each point by a containing finite skeleton. No product
CW structure, countability, or bound on dimension is assumed.

## Exact scope

`CWNullHomotopy.homotopic_const` proves every map from an actual Hausdorff
CW domain to a path-connected space with all positive based homotopy groups
trivial homotopic to the chosen constant. `CWPunctureMaps.nullhomotopic`
applies this to the exact benchmark assumptions on `M`: `T2Space M`,
`ChartedSpace Euclidean4 M`, and the actual `M ≃ₕ Sphere4`.

The CW hypothesis belongs only to the map's **domain C**. No CW structure,
CW homotopy type, or CW domination of the puncture is assumed or constructed.
The puncture's identity map therefore cannot yet be substituted. This is a
real unrestricted-CW map-nullity theorem, not a proof that the puncture is
contractible and not the completed 4D Poincare formalization.
