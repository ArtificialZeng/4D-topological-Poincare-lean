# Corner-compatible smoothing and supported perturbation

2026-10-17. These are actual constructions, not a construction of the original Whitney boundary.

- `CorneredSmoothFilling.exists_smooth_relative_filling_off_closed_set`: smooth a continuous map off a closed exceptional set Z, retaining the entire map germ outside a constructed compact C contained in the allowed open U disjoint from Z. The old map is smooth outside Z union a specified compact interior set. A cutoff splits off the interior defect; the existing smooth approximation is applied to that part and the original corner germs are added back.
- `CorneredCutoffPerturbation.exists_small_relative_doublePerturbation`: the background need only be continuous globally and smooth on an open O containing the two actual compact cutoff supports. A smooth map agreeing near those supports is constructed with a third cutoff. Existing uniform perturbation estimates transfer back by equality of germs. The final map stays continuous, is smooth on O, immersed on S intersect O, is globally C0/C1 close, and fixes every germ outside the original supports. At nonsmooth points the total fderiv equality follows from the unchanged germ; no differentiability there is asserted.

- `CorneredSelfSeparation.exists_small_separated_doublePerturbation`: actually consumes the new Mathlib-only protected-region separation theorem with this literal two-cutoff family. One small parameter bound and one separation radius apply to every perturbation parameter. Protected local injectivity and a genuine regular compact buffer are inputs; no derivative at a protected corner, final injectivity or finite-pair conclusion is assumed.

Author verification: `corner-compatible-separated-evidence/verification.json`, three complete fresh sources, all three public declarations, Lean 4.35.0, no diagnostics and only propext/Classical.choice/Quot.sound. Cached prerequisite objects are reused; this is not a full fresh rebuild of the transitive geometry library.

Independent perturbation verification: `../cornered_cutoff_peer_review/evidence/verification.json` (PASS). Independent smoothing verification: `../cornered_smooth_filling_peer_review/evidence/verification.json` (PASS). Independent combined actual-family separation: `../cornered_self_separation_peer_review/evidence/verification.json` (PASS).

## Exact boundary of the result

No conclusion about finite self-intersections, whole-disk fibre uniqueness, complete boundary collars, protected mixed-triple absence, or the original theorem is claimed here. These lemmas permit a disk parametrization with protected corner points. They do not require changing the existing half-disk boundary-band model: its source itself has corners, so its globally smooth parametrization is compatible with those corners. The separate choice/bridge between that half-disk and the unit-disk clearing source remains open; see `../corner_boundary_consumer_audit/REPORT.md`.
