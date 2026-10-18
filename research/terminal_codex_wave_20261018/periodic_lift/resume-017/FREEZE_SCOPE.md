# Fixed independent evidence envelope

FINAL_REVIEW_FREEZE.json authenticates all static files produced by this review: REPORT/HANDOFF, source reading/semantic notes, scripts, all complete source-build/native logs (including the initial auxiliary PATH failure), six fresh objects, ownership/census/signature evidence, selected accepted-source/object provenance, before/after locks and verification. It also binds source-sha256.json and artifact-sha256.json. The final manifest excludes itself to avoid a circular hash.

Target sources stay physically in the read-only author directory; their exact hashes are bound, together with the complete75-entry author artifact manifest and the manifest's own hash. Only selected accepted physical source/object/artifact families and small receipt controls are checked, without rebuilding or recensusing any old proof closure. Presence/hash of associated cache artifacts is distinguished from actual native object loading.

Exclude root-owned live orchestration: RESUME.md, STEERING.md, process.json, previous-process.json, events.jsonl, stderr.log, stdout.log, exit.json, FINAL.txt and any future root-acceptance.json. Their captured scope is in steering-observation.json, rather than a claim of immutable live contents. No prior completed source/evidence tree is written.

This freezes a bounded nonauthor source-normalization review. It neither asserts root acceptance nor completes the absent simultaneous mixedBand comparison, K descent, final framing, generator seam/filling recognition or the original Poincare theorem.
