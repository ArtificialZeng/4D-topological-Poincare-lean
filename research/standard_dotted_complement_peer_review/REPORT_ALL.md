# Independent full-batch review: actual standard dotted complement

**FINAL PASS — 2 frozen sources / all 30 public declarations (17 + 13).** Both complete proof sources and their relevant existing coordinate/gauge inputs were read. Neither author objects nor the earlier first-source peer object were reused: `verify_all.py` recreates `objects_all`, builds the first source there, builds the second against that fresh first object, and queries all public declarations in `evidence_all/AxiomAudit.lean`.

`evidence_all/verification.json` records official Lean 4.35.0, zero diagnostic bytes for both whole sources, only `propext`, `Classical.choice`, and `Quot.sound` across all 30 public queries, and forbidden / unresolved counts zero. The actual recursive import-header closure has 5,027 source files. All 5,067 tracked source/configuration/checker/provenance hashes are unchanged before and after. Both exact proof SHA values match `source-freeze-all.json`:

- `StandardDottedComplement.lean`: `f06a6bcc727f6121f25cef812acbcfa442ea5f5c98d6a22e1c4a942cf1c595c4`.
- `RadialBodyBall.lean`: `33d8f90914439f984d7bee28316e3db2874cdf11f6c218938c76bfdf3dae1e97`.

No author proof, canonical source, reference source, or configuration was edited. There are no repair requests. The earlier first-source `REPORT.md` and `evidence/verification.json` are preserved independently; this full-batch report and `evidence_all` are the final 2/30 review.

## Actual four-ball region and complete tube

The carrier remains the independently specified coordinate region `‖z‖²+‖w‖²≤1 ∧ ε≤‖z‖`. Its Euclidean four-ball interpretation is proved using the genuine E4 real-coordinate homeomorphism's squared norm equation, rather than the complex-product sup norm. For ε>0, both polar coordinate maps are explicit; radius positivity follows from the actual inequalities, and both whole inverse laws and continuity directions are proved.

Under ε>0, 0<r<1, and ε²+r²≤1, the complete independent reference solid torus is inside that region and on its literal original S3 face. Its entire closed complex normal disk is retained in the first-stage coordinates: the phase is `phaseCoordinate θ` and the radial-body point is `(sqrt(1-‖w‖²),w)`. The closed embedding follows from the actual independent reference tube's full injectivity. These statements do not assume a plumbing-parent comparison or choose a framing integer.

## Genuine radial-body three-ball

The second source identifies the actual radial body with `cap ε = closedBall(0:E3)1 ∩ {x | ε≤x₀}` by the existing explicit ordered real-coordinate homeomorphism and its Euclidean norm formula. It proves convexity, closedness, compactness, and boundedness. For the stated natural conditions 0<ε<1, the explicit point with first coordinate `(ε+1)/2` and other coordinates zero lies in an open subset of the cap; hence its interior is genuinely nonempty.

The existing Mathlib theorem `exists_homeomorph_image_interior_closure_frontier_eq_unitBall` is then applied with those proved hypotheses. Its exact source statement and proof were inspected. The chosen ambient homeomorphism straightens the cap, interior, and frontier; restricting that actual homeomorphism through the proved image equalities yields `radialBodyBall`. The final `productBallCoordinates` is the composition of the proved whole polar homeomorphism and this actual radial-body homeomorphism. It proves an actual topological homeomorphism of the entire independent region to `Circle × closedBall(0:E3)1`, not merely a homotopy equivalence and not a ball-type field.

The second source correctly requires ε<1; it does not extend the three-ball conclusion to the collapsed ε=1 cap or empty ε>1 case. The first source's polar-coordinate theorem only requires ε>0 and remains valid for those degenerate empty cases without asserting a nonempty ball.

## Scope of marking and orientation

The exact phase/complex-normal formulas are for the explicit polar coordinates before cap straightening. After `productBallCoordinates`, the radial point is further sent through the constructed cap homeomorphism. No assertion that this latter normalization preserves a separately specified flat normal disk or an orientation sign is made by these sources. In particular, the full-batch theorem is an independent standard complement model, not yet an actual-parent marked-pair comparison, parent Kirby-zero framing calculation, preferred-longitude theorem, or complete original four-dimensional conclusion.
