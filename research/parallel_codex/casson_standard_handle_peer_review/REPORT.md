# Independent review — standard marked product two-handle / ball pair

Verdict: FINAL PASS for the frozen `casson_standard_handle/StandardMarkedBall.lean`, SHA-256 `e14067a54c09f4b4ad247af83d95f555bc02bd961c9fd76cf2d8f90772883261`. No author source, prior source, configuration or object was edited. This review was not an author of the module.

## Mathematical contract and source review

I read the entire new source, all of canonical `ClosedCrossBall.lean`, `CrossGauge.lean`, and `StandardKirbyReference.lean`, and the actual ambient/closedTube/closedCrossSet carrier definitions in `KinkyPlumbing.lean`. I also read the final author HANDOFF and REPORT. No private declarations occur in the new source; all 18 new public declarations were reviewed.

`bidiskCross` is the actual product of two closed unit complex disks, transported to the equal-radii canonical closed cross; at equal radii its gauge is precisely `max ‖z‖ ‖w‖`. The canonical radial homeomorphism therefore gives an actual homeomorphism `markedBall : Disk × Disk ≃ₜ closedBall (0:E4) 1`. Its forward formula and norm formula retain all points, including the origin (handled by the actual total radial map) and both product corners. There is no assumption that the target is a ball or that an attaching-region comparison already exists.

The independent standard sphere is the genuine Euclidean sphere equation `‖z‖² + ‖w‖² = 1`, transported through its exact real-coordinate homeomorphism. Its tube is `(height w * phaseCoordinate θ, w)` on the entire closed normal disk. `mem_range_tube_iff` reconstructs a longitude using the nonzero first coordinate, whose positive norm follows from `r < 1`; the criterion is exactly `‖w‖ ≤ r`, without dropping the normal rim.

At `canonicalRadius = sqrt(1/2)`, `‖w‖ ≤ height w` holds on the whole normal disk. Substituting the genuine radial inverse gives the exact two inverse coordinates: the first is `phaseCoordinate θ`, the second is `w / height w` (real scalar multiplication). The denominator is strictly positive on the whole closed parameter disk, including the rim. In particular the normal parameter is changed; the source accurately states the change, rather than claiming it stays fixed.

For every lateral-face point `(z,w)` with `‖z‖ = 1`, its image has unit Euclidean norm and second-coordinate norm `‖w‖ / sqrt(1 + ‖w‖²) ≤ sqrt(1/2)`. This proves the full forward set inclusion. Conversely every entire canonical tube parameter has inverse first-coordinate norm one, hence belongs to the actual `standardAttaching` range. These two literal inclusions prove `markedBall_attaching_image` for the entire attaching `Circle × D²`, with no interior-only restriction or surjectivity field supplied as an assumption.

## Independent kernel / axiom evidence

After reading the author verification result and checking its final source hash, I built from an empty independent object directory. The author target-object prefix is removed; no target fallback exists in the remaining search path. The one entire new source compiled under official Lean 4.35.0 with exit code zero and zero diagnostic bytes. The source inventory and compiled ownership census agree on all 18 public declarations (including both abbreviations and all definitions); there are no additional generated public declarations. Every declaration's transitive axiom query succeeds with only `propext`, `Quot.sound`, and `Classical.choice`.

The gate resolves 5,131 actual source headers, including implicit Init, and records the 5,130 selected old module objects and their loader sidecars as read-only snapshots. All 47,571 source, object, sidecar, configuration, tool, verifier and author-result hashes are identical before and after. Prior canonical/library dependencies were reused, not freshly rebuilt in this review. See `evidence/verification.json`, `runs.json`, `compiled-declarations.json`, `cache-reuse.json`, and `hashes-{before,after}.json` for the exact evidence.

## Accepted scope and remaining work

Accepted: this independent standard bidisk/ball pair, the whole attaching-region set equality, and the two explicit inverse parameter formulas. No mathematical repair is requested.

Not proved by this source: a comparison with the original finite Filled attaching pair, any ambient homeomorphism of that original pair, a preserved original normal parameter, preferred framing, arbitrary Casson-handle standardness, DET, or the original Poincare theorem. The author documents preserve those distinctions.
