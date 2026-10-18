# Actual global exterior collar — author report

The two proof sources construct a global exterior collar of the same actual marked dumbbell ball. This fills the one-sided global product gap; it does not assert ambient standardness or a standard complementary ball.

`CollarBoundaryTransport` proves the coordinate bridge needed to use the compact Connelly theorem with an original boundary parameterization. For an actual closed embedding j, its original domain is homeomorphic to its literal range. That homeomorphism carries every closure U onto the closure of its image. The proof transports the complete closed patch × I, retains all original zero-section values, and proves that the complete initial-strip image is literally unchanged. Thus local maps supplied in original frontier parameters satisfy Connelly's literal-subset interface without adding a global-collar hypothesis.

`DumbbellExteriorGlobalCollar` applies that construction to `DumbbellExteriorLocalCollar.exists_exterior_local_collar`. It defines a collar over the entire literal frontier and then uses the same original `CutDumbbell.boundaryHomeomorph` to return to the sphere parameters of the original closed ball.

The resulting `exteriorTube : C((sphere (0:CocoreBall.E3) 1) × I,S3)` is a genuine closed embedding. Its zero section equals the original `sphereBoundary` point by point. Every point of the full closed parameter cylinder lies in the original marked frontier exactly at time zero. It lies in the entire original closed ball exactly at time zero, so all positive times are strictly outside that ball. Its full initial strip has open image relative to the actual whole compact exterior, not merely relative to the tube image.

## Validation and freeze

The final source imports use canonical507 and the two new local sources only. There are no raw proof dependencies. The final import migration changed only the import of the local exterior module; the mathematical proof bodies are unchanged from the successful development checks.

| Source | Public declarations | Final SHA256 |
|---|---:|---|
| CollarBoundaryTransport | 11 | d939e60335d72603f5a735a4977a6c8095e5b2edf82957b0b650f7a744c20fb1 |
| DumbbellExteriorGlobalCollar | 21 | 4f9194c8d56b2bb4024499ca5e41e8d22ee634505d1de1fe09062b89ceefdb6a |

`source-freeze.json` records these exact sources; `verify.py` freshly compiles both complete sources in dependency order, then checks all 32 public declarations with `#print axioms`. The final status, recursive actual import-header hashes, package/toolchain configuration hashes, diagnostic sizes and axiom lists are recorded in `evidence/verification.json`. A declaration is not accepted on the basis of an earlier development object.

No canonical, reference, synced source, configuration, or frozen dependency was edited. The permitted axiom set is only `propext`, `Classical.choice`, and `Quot.sound`; forbidden proof tokens and unresolved imports are rejected. The author gate completed FINAL PASS: fresh2 complete sources with zero diagnostics, all32 queries with only the standard three axioms, and 5773 actual header / 5810 tracked hashes unchanged. The separate independent peer gate also completed FINAL PASS at `../dumbbell_exterior_global_collar_peer_review/REPORT.md` and its verification JSON, with fresh2/all32, zero diagnostics, and 5811 tracked hashes unchanged.

## Next gluing obligation

The parent thread owns the separate two-sided closed-cover gluing theorem. The actual inner radial collar has the same sphere boundary marking after t ↦ t/2. The strict-side results above provide the full cross-side collision exclusion. The two relative-open initial-strip images must still be assembled into an ambient-open neighborhood using their actual closed cover of S3. This source does not silently replace that remaining argument by an intrinsic ball or closed-embedding claim.
