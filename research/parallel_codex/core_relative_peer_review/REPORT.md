# Independent review: actual compact-core relative equivalence

**FINAL PASS — official Lean 4.35.0, three fresh sources and all five public declarations.**

This review covers only the three sources below. The two `ProperCoreExtension` / `CoreBoundaryMaps` sources were already independently reviewed in `../proper_recognition_peer_review/`; their recorded output objects are reused as explicit prerequisites. No author object for any of these three new modules is available on the checking search path.

| New source | SHA-256 | Public declarations |
|---|---|---:|
| `../core_collar_absorption/CoreCollarAbsorption.lean` | `4d446f604e46a7a147a6e9461b293f3d12c43448eeacc441e5e0e2a35ee822e6` | 1 |
| `../core_relative_homotopy/MappingCylinderRelative.lean` | `bd26d0efd906d74cd7f9cd1d67d247b6e3a417e1708dc9cd54b22acf02c62fd5` | 3 |
| `../core_relative_homotopy/ActualCoreRelative.lean` | `3dc012cc020ee991c62fb2bb5fec790a703276eda7b82234d3d4257d80abd135` | 1 |

## Mathematical review

All three complete proof bodies, including their local constructions, were read. The relevant canonical `MappingCylinderFreeEndHEP` proof, the reference collar-attachment statement and its free-end formula, and the exact `HomotopyEquivUnder` record fields were also checked. No mathematical correction is requested.

`CoreCollarAbsorption.exists_centered_absorption` (lines 19–143) constructs an actual smaller concentric chart disk centered at the prescribed point. If the original chart radius is `R`, its smaller radius is `r = R/2`, and its collar has the literal chart coordinates

`c + (r * (1 + t)) • a`, with `a ∈ S³` and `0 ≤ t ≤ 1`.

The proof verifies target membership, membership in the smaller disk's actual exterior, continuity, and closed embedding. Its injectivity recovers `t` by the norm and then `a` by cancellation of a positive scalar. Crucially, lines 81–131 prove that the entire initial strip is open **in the whole core**, by equality with the preimage of the actual chart image of `ball c R`; openness is not confined to the collar's image. The reference collar theorem is thus applied with its real hypotheses discharged. Its product-end formula at `t = 1` gives absorption fixing the same complete boundary sphere pointwise. The theorem chooses a smaller disk; it does not claim absorption for an arbitrary previously selected disk.

`MappingCylinderRelative.contractible_continuousMap` (lines 19–35) uses a genuine target contraction and the compact-open topology. The locally compact source hypothesis is present for evaluation and currying continuity.

`homotopicRel_mappingCylinder_freeEnd` (lines 42–118) does not replace a relative homotopy by an ordinary one. It first takes an ordinary homotopy `F`, regards its boundary restriction as a loop in `C(A,Y)`, and contracts this loop **relative to its endpoints**. The already proved free-end HEP is applied with target `C(I,Y)`. For its extension `E(s,x)(t)`, lines 78–89 establish both endpoint identities and the final constant boundary path. The three sides `L`, `C`, and `R.symm` then give the original endpoint maps `f` and `g`, with every boundary point fixed throughout. This also checks the potentially delicate `g` endpoint: its boundary value is obtained using the stated pointwise agreement `hfg`, not an omitted endpoint condition.

`homotopicRel_of_freeEnd_absorption` (lines 123–150) transports that construction through the actual absorption homeomorphism. It explicitly proves `e.symm (j a) = freeEnd j a`; no absorption or relative extension is inferred merely from contractibility.

`exists_actual_core_equivUnder` (lines 21–49) uses only the original `h : M ≃ₕ Sphere4` and `p : M` beyond its ambient topological/charted-space instances. It obtains the disk from the actual collar theorem and constructs both boundary maps for **that same disk**. It proves:

- `g ∘ f ~ id(Core d)` relative to the entire actual chart-sphere image, using the new absorption theorem and the previously proved contractibility of this actual core;
- `f ∘ g ~ id(Disk4)` relative to the entire sphere inclusion, using the previously reviewed disk-side relative homotopy;
- both strict pointwise boundary-map equalities required by `HomotopyEquivUnder`.

The reference record's `leftInv` and `rightInv` fields are both `HomotopyRel` on their respective full boundary ranges. The final proof supplies exactly those fields. It has no added collar, relative-homotopy, or recognition certificate premise.

## Independent kernel and provenance checks

Reproduction: `python3 research/parallel_codex/core_relative_peer_review/verify.py` from the repository root, with a new empty `evidence/objects` directory. The checker deliberately refuses to overwrite a completed object prefix. The observed run was session `44501`, exit `0`.

- All three entire sources were freshly compiled into the independent object prefix; each returned exit `0`, **zero diagnostic bytes**, and no warning.
- The public inventory is exactly `1 + 3 + 1 = 5`, with no private declarations or additional named instances in the new sources. Every public declaration was separately queried.
- Each query reports exactly `Classical.choice`, `Quot.sound`, and `propext`. No `sorry`, `admit`, new `axiom`, `sorryAx`, `implemented_by`, or `unsafe` token occurs in the comment-stripped new bodies.
- Actual recursive import-source resolution records **5420 source headers**; there are no unresolved imports or missing reused objects.
- **5417 selected dependency objects** are reused read-only: exactly two are the prior independent-review objects, and the remainder are existing package/reference/canonical/toolchain caches. The transitive dependencies are not claimed to have been freshly rebuilt.
- The two prerequisite sources retain their reviewed hashes `f0c913a0…c32a8` and `f435ae09…b012f`; their output paths and successful prior compilation provenance are checked. Their actual selected object bytes are included in this run's before/after hashing.
- **10885** actual source, selected dependency-object, package/project configuration, toolchain and review-control hashes are unchanged. The frozen three source hashes match before and after. All author research-object paths are removed; the only permitted research cache is the explicitly reviewed predecessor object directory. There is no new-module fallback.

Machine evidence: `evidence/verification.json`, `evidence/inventory.json`, `evidence/axioms-by-declaration.json`, `evidence/cache-reuse.json`, `evidence/resolved-header-sources.json`, `evidence/hashes-before.json`, `evidence/hashes-after.json`, and the four compilation/query logs. `evidence/freeze-input.json` records the exact new-source and prerequisite scopes.

## Scope limit

This closes the previously missing **compact-core, full-boundary-relative homotopy equivalence** for an actual centered chart disk of the original manifold. It does not construct a proper homotopy equivalence of the entire puncture, identify the puncture with an open cell, or prove a recognition/Poincaré endpoint. The earlier proper-extension theorem can now consume the relative core homotopies, but that further construction is outside this independent review.

Only this review directory was written. No author, canonical, reference, package, or project-configuration source was edited. No additional agent was started.
