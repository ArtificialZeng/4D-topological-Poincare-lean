# Official Lean 4.35.0: isolated End-wrapper port

All five assigned files and direct downstream consumers now compile in the isolated `stable435` copy. Only underlying-morphism projections and their API names changed. The original reference and rc3 files remain byte-for-byte unchanged.

Official toolchain: Lean `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Official Mathlib revision: `56a005855ea17e0b0958f73ec801ae140b0a1679`.

Changed files under `stable435/differential-geometry/DifferentialGeometry/`:

* `Topology/Homology/Algebra/LocallyNilpotent.lean`
* `Topology/Homology/Algebra/EventualImage.lean`
* `Topology/Homology/Subdivision/MeshChains.lean`
* `Topology/Homology/Subdivision/SimplexSmallness.lean`
* `Topology/Homology/Subdivision/EventualSmallness.lean`

In official Mathlib, `CategoryTheory.End K` is a one-field structure with `asHom : K ⟶ K`. A chain homotopy, component map `.f`, induced homology map, or categorical composite therefore receives `B.asHom` or `(B^N).asHom`. Powers and endomorphism multiplication stay in `End K`. The proof rewrite names are `End.mul_asHom` and `End.one_asHom`; the old `mul_def` and `one_def` aliases are deprecated. The reversed categorical composition convention for endomorphism multiplication is unchanged, and no proof has been replaced or weakened.

Validation:

| Build target | Result |
| --- | --- |
| LocallyNilpotent | exit 0, 1640 jobs |
| MeshChains | exit 0, 2246 jobs |
| EventualImage, including CokernelHomotopy | exit 0, 1650 jobs |
| EventualSmallness, including SimplexSmallness | exit 0, 2250 jobs |

Fresh direct elaboration of **each of the five complete source files** exited 0 with an empty diagnostic log. All 19 public declarations were also queried for axioms in the official stable environment: only `propext`, `Classical.choice`, and `Quot.sound` occur, with no `sorryAx`.

The Lake build logs contain legacy-import advice from Mathlib's newer module system, including replayed messages from unchanged dependencies. All warnings in these four logs have precisely that form; there are no other warnings or errors. Module visibility was deliberately left unchanged rather than altering the legacy library's exports during this API-only port.

`stable-end-wrappers.patch` is the exact five-file unified diff against preserved pre-edit copies in `before/`. `before-hashes.json` and `after-hashes.json` record both the isolated copies and unchanged rc3 reference files. `verification.json` records toolchain, dependency revision, build results, warning classification, direct-source results, and the public axiom count. `AxiomAudit.lean`, `declarations.json`, and `axioms.log` preserve the full query evidence.

No files in FundamentalGroup, VanKampen, SmallHomology, TangentSpace, ClosedCell, original `differential-geometry/`, `formal435/`, or synced `sources/` were edited by this port.
