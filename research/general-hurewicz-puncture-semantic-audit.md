# Independent audit: general Hurewicz port and benchmark punctures

**PASS. No source changes or repair requests.** The independent review covers the frozen minimal closure of 35 port sources (34 upstream modules plus one explicit coordinate compatibility module) and its actual `GeneralPunctureHomotopy.lean` consumer. It does not assert compilation of the entire three-dimensional project.

Official Lean **4.35.0** independently rechecked every one of the 35 complete source bodies, then the complete consumer, then its complete body with **all 138 explicit public declarations** queried. All 37 checks returned exit 0, no diagnostics/warnings; the 138 axiom queries report only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. The 36 proof sources, seven exact dependencies/configurations, and frozen manifest—**44 hashes**—were unchanged. The checks use the recorded study/port import directories and do not overwrite the author's `.olean` files.

Evidence: [`general_hurewicz_puncture_semantic/verification.json`](general_hurewicz_puncture_semantic/verification.json), per-source `kernel/` logs, `consumer.log`, `all-public-axioms.log`, before/after hash manifests, independently parsed public declarations/contracts, and reproducible `run_review.py`. `review_contracts.py` additionally compares all **123 public contracts** inherited from the original 34-module snapshot: all 123 match after exactly the explicit finite-coordinate / legacy-equivalence spelling transport. These are not weakened replacement conclusions. The ten compatibility declarations and five new consumer statements are separately audited.

Frozen provenance:

| Item | SHA256 |
|---|---|
| `source-freeze.json` | `6e30ae066bbd5f8442e709cd3cadc814d73b6b88bf69e5c6ae7f0941abb63161` |
| `GeneralPunctureHomotopy.lean` | `a3add00538b8ecf9ea28530438ca2cacae6e416b1debe23146f3e0591367dbd8` |
| `LegacySingularInterface.lean` | `0320ea5d4b243a02a878655d3e87f1b945d95e642ce6e137a5904d5149ad100e` |
| `HurewiczInjectivity.lean` | `cb00154fd66c9f13886eb860d6b6bcad47986ed051552be22560fbca0979e187` |

The original snapshot is `62db01af9388dc1d9b56b66d6674f4c09b2318a2`. Exact original/port signatures, source paths and line numbers are recorded in `migration-contract-comparison.json`. The existing qinz simplex-coordinate homeomorphism and the benchmark topology/acyclicity theorems remain actual dependencies.

## Finite-coordinate migration preserves the actual objects

The reference `DifferentialGeometry/Topology/Simplex/Coordinates.lean` constructs `coordinateSet` as the actual nonnegative finite vectors of total weight one, with the inherited function-space topology. Its `coordinateHomeomorph` has an explicit inverse built from the actual finitely supported weights. Its `coordinateEquiv_map` identifies pushforward of weights with `coordinateMap`.

`LegacySingularInterface.lean:46–59` consequently defines an **equivalence of representatives**, by precomposition with that actual homeomorphism and its inverse. Its source is still `(TopCat.toSSet.obj X).obj n`. It does not redefine the singular simplicial set, its topology, its chain complex, or the homotopy-group quotient. Both representative inverse identities are proved by the homeomorphism's actual inverse equations. The compatibility equations `:33–40,62–93` apply to every simplex-category morphism, and explicitly cover faces and degeneracies. Thus the old finite-coordinate geometric constructions are conjugated into the real current singular object.

Dimension-zero coordinate uniqueness is obtained from the genuine coordinate equivalence, under an actual unique index type. No simplex of positive dimension is made artificially subsingleton.

The most substantive additional migration proof is `SingularHomologyClass.lean:131–159`. A homotopy of finite-coordinate simplex maps is pulled back through `coordinateHomeomorph` on the actual topological standard simplex; the endpoint casts are proved pointwise. Its face-cylinder condition reduces using `coordinateHomeomorph ∘ coordinateHomeomorph.symm = id`, and the actual singular-prism homology theorem then applies to the original singular simplices. This resolves the change in geometric domain without changing the homology target or declaring homotopy invariance as a field.

The remaining port changes retain the same public contracts under this conjugation. Their visible nongeometric changes are elaboration/namespace adjustments and current names for conditional and coproduct equations; obsolete `rfl` tactic branches were removed where the current simplifier already closes the goals. No proof-source axiom, opaque declaration, supplied injectivity, or supplied final puncture conclusion appears in this closure.

## General Hurewicz injectivity is actually constructed

The construction uses actual based cubes and the current `HomotopyGroup` quotient (`Groups/HomotopyMap.lean` and `Hurewicz/HurewiczMap.lean`). Pair homeomorphisms between a geometric simplex and cube preserve their **entire boundary**. A based cube therefore gives an actual singular simplex with constant faces, and subtraction of the actual constant simplex gives a genuine cycle in the **unnormalized** singular chain complex. The constant correction is preserved rather than silently discarding degenerate simplices. `SingularPrism.lean` supplies an actual bounding chain, with the chain-homotopy sign convention, for relative face-constant homotopies.

`SimplexCompression.lean` constructs coherent nullhomotopies through the finite degree specified by the lower-group vanishing premise. Its boundary traces agree at the same original time parameter, and its normalized version fixes simplices whose faces are already constant. These are proved extensions, not input normalization/filling fields. The normalization is not asserted to be a simplicial map compatible with all degeneracies; the subsequent proof only uses its actual face traces and next-degree filling, which are supplied explicitly.

`SingularKan.lean` constructs the Kan property of the actual singular set from continuous geometric horn retractions/fillers and actual face intersection identities. `PointedHorn`, `KanMultiplication`, and `Groups/HomotopyAddition` derive the required pointed relations and alternating-face identity; their Kan assumptions are instantiated by this proved singular Kan theorem. The comparison with cube concatenation uses the explicit three-face fold, yielding actual multiplication in degrees at least two.

`SimplicialHomologyDetection.lean` sends the resulting additive cocycle through the actual integral homology cokernel. `SingularHomologyDetection.lean` uses the normalized pointed-simplex values in the actual higher homotopy group and obtains equality of their classes from equality of the actual homology classes. The auxiliary normalization hypotheses there are genuinely constructed in the terminal proof.

The endpoint `HurewiczInjectivity.lean:20–25` assumes only path connectivity and vanishing of homotopy groups in degrees `1 … n+1`, and proves injectivity in degree **n+2**. It constructs the normalization, next-degree filling and representative comparison from those lower-degree assumptions, then pulls the final relative homotopy back to the original based cubes (`:110–130`). It does not assume injectivity, current-degree vanishing, CW type, or any manifold statement.

## Exact puncture consumer and induction

`GeneralPunctureHomotopy.lean:27–33` proves by **rfl** that its coefficient object is exactly `SingularPair.integerCoefficients` and its homology object is exactly the singular simplicial-set homology already used in the benchmark. Hence the acyclicity hypothesis applies to this same target, without an unproved comparison isomorphism.

The strong induction `:36–53` treats π₁ by the genuine fundamental-group equivalence and simple connectivity. In the other positive-degree case, `n = m+2`; the induction hypotheses supply only `1 ≤ k ≤ m+1`, all strictly smaller degrees. General Hurewicz injectivity in degree `m+2` then turns the zero positive homology target into equality of every pair of actual homotopy classes. There is no circular use of the current group vanishing.

The benchmark specialization `:56–65` has precisely `TopologicalSpace M`, `T2Space M`, `ChartedSpace Euclidean4 M`, and `h : M ≃ₕ Sphere4`. Simple connectivity and integral acyclicity of the literal subtype `({p}ᶜ : Set M)` come from the existing proved `BasicTopology` results. The conclusion holds for **every puncture, every actual basepoint, and every degree n ≥ 1**. The sphere-map corollary `:69–79` uses the already proved free-sphere/based-group comparison and produces a genuine nullhomotopy for every standard sphere of positive dimension.

## Scope of acceptance

The checked result is vanishing of all positive homotopy groups, and nullhomotopy of all positive-dimensional standard-sphere maps, for each punctured manifold under the original benchmark hypotheses. The source adds **no** smoothness, triangulation, CW, ANR, or global contraction assumption. It also supplies no map from the puncture's identity to a constant, so it does **not** yet prove `ContractibleSpace`, a Euclidean puncture, an infinite Casson handle, or the final topological four-dimensional Poincaré statement. The separate CW/ANR/actual-domination bridge remains as recorded in `puncture_cw_bridge/README.md`.

No author source, frozen main157 source, original reference source, or historical RC3 source was edited in this independent review. The minimal closure is acceptable for integration at the stated scope.
