# Independent review: the actual global exterior collar

**PASS.** Reviewer: `geometry_replacement`, independent of the author. The complete final two source bodies, their freeze and author-gate records, and the relevant canonical local-collar, actual boundary-marking and Connelly endpoints were read. No mathematical defect or required repair was found. No author, canonical, reference, configuration, or prior frozen proof source was edited.

| Source | Public declarations | SHA256 |
| --- | ---: | --- |
| `CollarBoundaryTransport.lean` | 11 | `d939e60335d72603f5a735a4977a6c8095e5b2edf82957b0b650f7a744c20fb1` |
| `DumbbellExteriorGlobalCollar.lean` | 21 | `4f9194c8d56b2bb4024499ca5e41e8d22ee634505d1de1fe09062b89ceefdb6a` |

The final actual source imports the normal canonical local-collar module. The earlier short raw development import is not used by this gate or reported as final evidence.

## Whole-boundary transport

A boundary homeomorphism transports the **entire closure** of each local patch using the actual homeomorphism image-of-closure equality. The inverse closure coordinate recovers every base point; time remains unchanged on the whole interval. Membership in the open patch and the complete initial-strip image are proved in both directions, including the closed-base edges. Thus no closure point or chart-edge point is dropped when changing from the original boundary parameter type to Connelly's literal subset-of-the-ambient convention.

For an actual closed boundary embedding `j`, this converts every parameterized local collar into a genuine `HasLocalCollar (range j)` witness. The open local initial image is exactly unchanged, the full zero marking becomes literal subset inclusion, and the full time-zero boundary test is retained. Compactness of the original boundary supplies compactness of its actual range. The proved compact Connelly theorem then constructs a global collar of that literal range. Precomposition by the boundary homeomorphism returns it to the original boundary parameter type; an explicit full-image equality retains openness in the whole ambient space.

The generic transport theorem does not assume a global collar or an extension of a boundary map. Its actual local hypotheses are subsequently supplied by the already proved half-space local collars.

## Actual global exterior result

The actual consumer applies this to the literal frontier of the same original `sphereBall`, embedded into the compact exterior `(interior ballImage)^c`. Every local witness is taken from `exists_exterior_local_collar`; no chart, local-flatness, global-collar, coverage or standardness premise is added to `exists_boundary_collar`.

The selected collar is then expressed in the original unit-S2 parameters through the same `CutDumbbell.boundaryHomeomorph`. Its complete zero slice is exactly the original `sphereBoundary`, point by point. The collar is closedly embedded both into the actual exterior and into the original ambient S3. The full preimage of the original marked boundary is exactly time zero. Its initial half-open strip is open relative to the **whole actual exterior**, not merely its own image.

For every closed-cylinder parameter, the codomain condition excludes the original ball interior. Since the ball image is actually closed, membership in that closed ball is then equivalent to membership in its frontier; the proved boundary criterion gives membership iff time zero. Consequently every positive exterior time is outside the entire original closed ball. No exterior filling or standard complementary ball is inferred from this fact.

This is a genuine global one-sided exterior collar with the original marking. Combining it with the separate inward collar into an ambient-open bicollar, and any subsequent ambient standardness or Kirby/framing comparison, remain distinct consumers; they are not asserted by this batch.

## Independent fresh gate

Both complete final sources were freshly rebuilt in order into this review directory's clean independent `objects/`, using official Lean 4.35.0 and canonical 507 dependencies. No author object, earlier peer object or raw research dependency overlay was reused. Both source logs are empty. All 32 public declarations were independently enumerated with leading whitespace stripped and queried; their combined axiom set is only `propext`, `Classical.choice`, and `Quot.sound`.

All 5,773 actual recursive import-header source hashes and 5,811 tracked source/configuration/freeze/checker/read-provenance hashes are unchanged before and after. Both proof hashes match the final freeze. Forbidden-token and unresolved-import checks are empty. See `evidence/verification.json` and the complete queries in `evidence/AxiomAudit.lean`.

Reproduce from the workspace root with `python3 research/dumbbell_exterior_global_collar_peer_review/verify.py`.
