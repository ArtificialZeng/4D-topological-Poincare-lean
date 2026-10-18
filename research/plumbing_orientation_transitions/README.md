# Orientation compatibility of actual plumbing interior charts

`PlumbingOrientationTransitions.lean` proves exact affine transition formulas for every actual overlap of the canonical local, outside and seam charts. It includes proofs that the local/outside chart images do not meet and that different seam indices cannot collide. The linear parts are identity or the actual signed swap; both have real determinant one. Consequently each actual overlap has a positive-determinant transition.

Author and independent geometry_replacement gates passed for the complete source and all 19 public declarations; see local `evidence/verification.json` and `../plumbing_orientation_transitions_peer_review/REPORT.md`.

This explicitly certifies the orientation compatibility of this physical interior atlas. It does not assert a generic Mathlib orientation instance, a relative intersection invariant, or a preferred longitude.
