# Formal compact-convex restriction: bounded nonauthor milestone review

PASS for these four exact root-authored sources. Each whole body was read; the current hash matches its listed successful official Lean 4.35.0 record. No compilation or old-library audit was repeated, and no mathematical source was changed.

The reviewer is not author of these four targets. The reviewer IS author of the consumed `NormalizedFormalExtension`, `NormalizedExtensionPoint`, `FormalDiskNeighborhood`, and `WholeDomainContractionEndpoints` prerequisites, and of the earlier `KanHomotopyJoin` tool. None is self-reviewed here; root handles their separate review. This is an internal scoped semantic/source-receipt review, not an independent fresh compile, native all-owned audit, or opposite-Claude acceptance of the inherited closure.

| Exact source | SHA256 | Successful receipt |
| --- | --- | --- |
| `WholeDomainContraction.lean` (96 lines) | `8da15c67e6701e3541e592c797569718d98bdab820ea29a40a7e79dd50d86a20` | `build/whole-02.json` |
| `WholeDomainDescent.lean` (74 lines) | `44c049d89a1df54dd232510af54a778eb59076af8c5cc6e0f70bf6d4d3254434` | `build/descent-02.json` |
| `WholeDomainNaturality.lean` (42 lines) | `30318533c27ddfa568d0b7d178ab98e15463965a365e8926cf57b4e24d3d2c15` | `build/naturality-01.json` |
| `FormalCompactConvexEquivalence.lean` (97 lines) | `f5fbdea34226f8400e1b614f98e07748f24ee46b1ae1da0adc8b71410b8e3800` | `build/equiv-03.json` |

## Exact result and retained assumptions

For the ORIGINAL formal spatial germ SSet, with source the real normed model E and arbitrary original same-model charted target Q, spatial restriction from an actual compact convex `K ⊆ E` containing zero to `{0}` has an actual reverse simplicial map and genuine `SSet.Homotopy` witnesses for both composites with the identity. The reverse map is the previously constructed literal normalized `extensionMap K`; it is not supplied as an input. There is no added inverse, realization, Kan, filler, compatibility, or homotopy-equivalence premise.

The unit-disk specialization uses exactly `Metric.closedBall (0:E) 1`. `ProperSpace E` supplies the real spatial compactness; convexity and zero membership are instantiated by actual library theorems. No fitted disk representative or smaller disk is input. The generic result does not require finite dimensionality once actual compactness of K is given. Parameters are arbitrary topological spaces for the representative and quotient constructions; no compactness/Hausdorff condition on parameters or on continuous reparametrization maps is introduced. Q does not acquire a metric, Hausdorff condition, or common target chart.

## WholeDomainContraction

`contract h0K R hR` keeps R.domain and its ORIGINAL `contains : K ⊆ R.domain` unchanged. The base moves inside this actual convex domain toward zero, while the fibre map uses the actual ambient translated pair from the previous contraction map. The original formal bundle map is genuinely composed with that map; there is no new germ carrier or desired extension certificate. `source_iff` is the actual composite-source condition. Time zero uses the exact actual source/value identities and agrees near all K, not only at the center.

`agrees_on_convex_neighborhood` explicitly requires a common original agreement domain W and a real convex V with `K ⊆ V ≤ W`. Since zero belongs to K, the contracting base of every x in V stays in V at every time. The continuous actual map J into the old agreement total space pulls back the true open source T. Its preimage is open and contains the WHOLE time-parameter section. The two inclusion/shift identities give both original source memberships and complete ambient output equality. The unused `_hKW` binder does not conceal a missing condition: actual `K ⊆ V` and `V ≤ W` are present and used.

## Descent and arbitrary parameter naturality

`WholeDomainDescent.contract_agrees` actually obtains a convex V containing the WHOLE K from the original `UniformlyAgree` witness and the compact-convex neighborhood producer. It does not invoke the point-only small-ball producer. This is precisely the domain needed by the preceding representative theorem. Quotient equality then gives contraction independence.

The private convex-representative existence argument starts from the ORIGINAL K-germ and the actual all-K neighborhood producer, shrinking its actual representative only to a domain still containing K. `contractGerm` chooses such a real representative; `contractGerm_eq` proves independence from that choice using the previous whole-K agreement theorem. The explicit `include hK hconv` retains the genuine spatial hypotheses. `contractGerm_zero` follows from true whole-K time-zero agreement.

`WholeDomainNaturality` takes a real convex representative of the same original K-germ. Reparametrizing it preserves its actual domain and K membership. The representative-level continuous-parameter theorem is then consumed through `Quotient.sound`, so no choice-naturality assumption or parameter compactness is used. At time one the actual all-K endpoint theorem identifies the result with normalized extension of the ORIGINAL germ's actual restriction to zero. It is not merely an equality at zero or a change of the spatial germ index.

## Actual simplicial cylinder and both homotopies

`FormalCompactConvexEquivalence.cylinderMap` uses the actual whole-time contraction germ and the existing affine time graph of an interval simplex. Its naturality is proved for every simplex-category arrow by the actual arbitrary-parameter contraction naturality and time-graph identity; this includes degeneracies. The original carrier is unchanged.

`contractionHomotopy` is a genuine morphism out of the simplicial cylinder. Its literal time-zero endpoint is the identity on formal K-germs; its time-one endpoint is the actual composition `restriction K→{0} ≫ extensionMap K`. Thus the homotopy concerns ALL original K.

The final theorem returns that same extensionMap for both inverse identities. For the K-side composite, the actual existing formal Kan instance and `KanHomotopyJoin` reverse the already constructed identity-to-composite homotopy by joining it with the genuine reflexive homotopy. For the point-side composite, the proved equality `extension_restriction = existing point normalizer` and its actual contraction supply the second join. There is no assumed interval reversal, separate unrelated inverse, or homotopy-category-only conclusion; both outputs have the literal `SSet.Homotopy` types required in the statement. The existing formal Kan instance is consumed, not introduced as a hypothesis.

## Evidence and scope boundary

The four matched receipts are whole-02, descent-02, naturality-01, and equiv-03. Their logs have respectively 3, 3, 2, and 3 terminal transitive axiom queries, each exactly `[propext, Classical.choice, Quot.sound]`, and no source diagnostics. These are reused recorded author builds, not a newly run independent kernel gate.

The earlier equiv-02 exited 1 because a doc comment preceded an `include ... in` command at the wrong syntactic position. Its subsequent standard-axiom text was NOT treated as a successful build. The final equiv-03 exit-0 source is the exact hash in the table. Earlier failed records are preserved and excluded from acceptance. No mathematical defect or required correction remains in these final four target sources.

This closes this FORMAL compact-convex spatial-restriction homotopy-equivalence module. It does not by itself close the corresponding regular-family whole-cell comparison, global S2, DET, Casson-handle standardness, a product theorem, or unconditional Poincaré formalization.
