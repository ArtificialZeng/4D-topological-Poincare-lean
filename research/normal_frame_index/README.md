# Frame sign and derivative index

`NormalFrameIndex.lean` proves that the existing real four-dimensional
frame-sign convention agrees with the native sign of its determinant,
including the zero case. For an ordered normal graph/core frame the
determinant is the determinant of the real normal derivative, giving the
corresponding sign equality.

The one source and both public declarations pass author and independent
fresh-source compilation under Lean 4.35.0. All queried dependencies use
only the standard three axioms. See `evidence/verification.json` and
`../normal_frame_index_peer_review/REPORT.md`.

This is an algebraic compatibility theorem; its application to genuine
intersection charts is provided separately by the general push-off sources.
