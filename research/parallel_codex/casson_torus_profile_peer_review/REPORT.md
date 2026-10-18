# Independent review: whole actual torus normal profile

FINAL INDEPENDENT PASS. No source change or mathematical repair requested.

Read all 301 source lines of `casson_torus_profile/TorusNormalProfile.lean`, including both public declarations and all 21 private helpers, plus the necessary literal accepted `TorusWholeChart` interface/proof and sphere/radial-coordinate definitions. The frozen source SHA is `9df5ea3657eb730b235873cc4108e45d3ae12ca1786005fca4cc1876c35fb78e`. The author FINAL PASS and source freeze were verified before any independent compilation. Detailed block-by-block reasoning is in `SEMANTIC_REVIEW.md`.

The proof correctly distinguishes the total radial inverse formula from partial inverse identities and global continuity. Continuous ρ/Q are projections of the actual sphere embedding. A zero ρ collapses two genuinely different longitudes of the actual corrected torus; full injectivity excludes it. Preconnectedness of the whole closed normal disk plus the explicitly computed positive value at normal zero gives positivity throughout, including the entire normal rim. The actual sphere equation then identifies ρ with positive height, proves the strict norm bound and injectivity of Q. All intermediate helper assumptions are explicitly discharged; the public existence theorem has only the actual sign parameter as input.

## Independent mechanical check

Official Lean 4.35.0, session 28579, exited 0. Fresh target objects began empty. Author `objects/` and `evidence/objects/` were absent from all fallback paths; the target whole source was rebuilt independently. Its diagnostic log is empty. The compiled module census is exactly the same two public declarations as the source inventory and author snapshot, with no extra generated public declaration. Both transitive axiom queries contain only `propext`, `Classical.choice`, and `Quot.sound`.

The verifier resolved 6,320 actual source headers including implicit Init and recorded 6,319 reused old modules. 54,870 actual source, selected object/loader-sidecar, configuration, tool and provenance hashes remained identical before/after. Old research objects are checked against accepted independent review histories, especially our accepted `casson_torus_cell_peer_review`; they are reused read-only and not claimed freshly rebuilt. Module-by-module origins appear in `evidence/cache-reuse.json`; actual selected sources in `evidence/resolved-real-headers.json`.

Machine result: `evidence/verification.json`. Independent object: `evidence/objects/TorusNormalProfile.olean`. Source and author-control snapshot: `REVIEW_FREEZE.json`.

## Exact scope

The highest result is an actual ambient same-S3 homeomorphism G and a continuous injective Q on the entire original closed normal disk, with `‖Q w‖<1`, such that every original corrected outer-torus parameter maps to `(height(Q w) * originalLongitude, Q w)`. The full normal parameter and actual finite longitude are retained; Q is independent of longitude. Q(0) is allowed to be nonzero.

This is a genuine whole-torus profile, not merely a core-circle calculation. It is not yet an ambient centering/straightening of the profile disk, the standard attaching-pair theorem, a separate preferred-framing identification, or the original recognition result. No such stronger conclusion is entered in the machine evidence. The author scope statements are honest. Old source/library/cache and author controls were never modified.
