# Second independent circle-coordinate audit: boundary compatibility

Result: pass, with no source edits or repair suggestions.

Frozen `GlobalPlumbingCircleCoordinate.lean` SHA256:
`3f36f9c3ddff83989512539c946359a7b56a3d144fa3daacf5d1c5b48c2d720c`.
`GlobalPlumbingBoundaryLoop.lean` still has its final frozen SHA256:
`8ca9e1903f484f2582a1fb2f38c3b813f67833613fad7d6599209ff039df1a96`.

The coordinate descends through the actual compact core quotient, using
the proved exact core fibers. The entire two source hole disks map to
the interval endpoints, which become the same zero in the additive
circle. Consequently the actual time-one geometric retraction gives
coordinate zero on the **entire** local plumbing piece, not only on its
axes or on the selected boundary path. On the outside piece it preserves
the actual base, so the coordinate is exactly the displayed clamped
real-part formula, independent of the original normal coordinate.

The final homotopy-equivalence definition has `toFun := coordinate`
exactly. It proves the inverse homotopies by composing the actual marked
circle with that coordinate, using the endpoint-preserving interval
reparametrization homotopy. It does not claim the clamped interval
parameter is injective or invertible; its constant intervals are valid.

For the actual boundary loop, the local portion has coordinate zero
for both signs, including the negative common-phase arc. The outside
path has base real part `1−2t`, the same real part as the source
connector used by the marked circle. Thus the local-then-reversed-outside
convention is compatible with one reverse circle traversal with stutters.
This is a check of parameter compatibility, not an additional formal
generator theorem; the generator consumer must prove the corresponding
homotopy or induced fundamental-group assertion.

Independent direct-source checking of the coordinate returned exit 0,
with an empty diagnostic log and zero warnings. Five key axiom checks
returned exit 0 with only `propext`, `Classical.choice`, and `Quot.sound`.
Three additional kernel queries passed: the equivalence's forward map
is definitionally the actual coordinate; the actual local boundary path
has coordinate zero; and the actual outside boundary path has the
exact stated outside coordinate formula.

The latest direct source check **and** repeated target build of the
frozen boundary-loop file also returned exit 0 with zero warnings.
The earlier errors on its lines 513/515 arose before the final fix of
the `0+1` interval-bound elaboration. The final frozen file already
contains that fix; no further source change was made in this audit.

Evidence: `global_plumbing_circle_coordinate_audit/verification.json`,
`kernel.log`, `axioms_queries.log`, `KeyAxioms.lean`, together with
`global_plumbing_boundary_loop/latest_direct_kernel.log` and
`latest_rebuild.log`.
