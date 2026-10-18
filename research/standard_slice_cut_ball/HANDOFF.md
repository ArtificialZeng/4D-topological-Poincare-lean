# Frozen handoff

* Source order: `StandardSliceCut.lean` (22 public), then `StandardSliceCutBall.lean` (29 public).
* Author FINAL PASS: `evidence/verification.json`, exec `84302` completed exit 0; two empty full-source logs, 51 standard-three queries, 5,066 stable tracked hashes. Reproduce with `python3 research/standard_slice_cut_ball/verify.py` from the project root.
* No raw research dependencies. Imports use the normal canonical lake environment plus the newly compiled first source. Proof sources and `source-freeze.json` are frozen.
* Main APIs in namespace `Poincare4D.StandardSliceCut`: `fold`, `isQuotientMap_fold`, `fold_eq_iff`, `feet`, `tubeBody_value`, `tubeLift`, `fold_tubeLift`; `ballCoordinates`, `ballFeet_mem_sphere`, `ballTube_mem_sphere`, `ballTube_endpoint`, `ballFold`, `isQuotientMap_ballFold`, `ballFold_tube`, `ballFold_eq_iff`.
* The same whole ball coordinates are used throughout. The folded tube phase is exactly the positive cut time and the full normal parameter is unchanged.
* Independent review: assigned to root in `research/standard_slice_cut_ball_peer_review`; its status is recorded separately, not claimed by this author handoff.
* Still absent here: a marked ball comparison to the original parent's standard quotient; independent Kirby zero-framing/outer-pair identification; original four-dimensional endpoint.
