# Actual global intersection coordinates

`sourceChart` is the translation chart on an open source disk, with its open
embedding into the original closed source disk proved. The pushed-off branch
on the entire open disk of radius normalRadius and the original core branch
on the entire open disk of radius portRadius are identified with `affineSheet`
in the actual open ambient chart `GlobalPlumbingInteriorCharts.localChart`.

The two intersections from `GlobalPlumbingPushOff` lie in this chart even when
the normal parameter is on the boundary of its closed disk: the opposite arm
of the open cross contains them, since normalRadius < portRadius. Their
original-core source coordinate `planeTwist w` is strictly inside the core
source chart. Thus the local calculations apply on open neighborhoods and
are not just coincident point values or abstract tangent-plane labels.

`intersectionFrame` is the actual sum of the two derivative columns in these
coordinates, in push-off/core order. Both frames are invertible and have
determinant equal to the plumbing sign. `two_intersections_with_signed_sum`
combines the exhaustive two-point intersection set, their distinctness, and
the sum of these two determinants, which is twice the plumbing sign.

This is a calculation in the common physical coordinate convention. It does
not establish global orientation compatibility of the entire model, a
relative-intersection invariant or its boundary-twist variation, or a
preferred zero longitude. The parent generator tube's Kirby framing remains
a separate comparison problem.

Frozen dependencies and source hashes are in `source-freeze.json`.
Author gate: `evidence/verification.json` (2 fresh raw dependencies + 1 new
source + all 16 public axiom queries). Independent review is separate.

Independent review: `../global_push_off_coordinates_peer_review/REPORT.md` and its `evidence/verification.json`, PASS. Integrated into canonical358 after author and independent gates; unified Lean 4.35.0 build and all 6182 requested axiom queries passed.
