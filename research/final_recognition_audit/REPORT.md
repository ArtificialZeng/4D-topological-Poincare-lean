# Final recognition dependency audit after the 196-module stage

This is a read-only source and mathematical-contract audit. No canonical proof, frozen research source, or reference source was edited, and no new kernel build is asserted here. The accompanying `source-manifest.json` records the read inputs, the observed 196 canonical modules, and the source hashes.

## Decision

The missing step is genuinely four-dimensional **geometric recognition**, not puncture contractibility or a CW-type bridge. The present single-kink linear tower is useful actual geometry, but it is not sufficient to instantiate the general Casson-handle theorem used by Freedman's recognition proof. There are two independent reasons: arbitrary finite branching is absent, and the required zero-framing comparison is absent even in the unramified case. Building the infinite linear limit does not remove either obligation.

The shortest honest outer target remains an actual homeomorphism of the original puncture with ℝ⁴. A Brown open-cell-union argument can simplify the last step **after an actual engulfing/exhaustion construction**; it cannot supply that construction from contractibility and simple connectivity at infinity.

## Exact primary-source dependency chain

Primary source: [Freedman, JDG 17 (1982), 357–453](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf). The local PDF/text were read; PDF SHA256 is recorded in `source-manifest.json`. Page numbers below are printed journal pages.

| Endpoint | Actual dependence and obligation |
|---|---|
| Corollary 1.2, p.366 | Recognition of a topological four-manifold properly homotopy equivalent to ℝ⁴. The proof first smooths the contractible noncompact manifold using the tangent-microbundle lifting/smoothing theorem, constructs a proper smooth five-dimensional h-cobordism to ℝ⁴, and applies the proper h-cobordism product theorem. The text's reference to “10.4” is the displayed Theorem **10.3** at p.435, not a new elementary recognition lemma. |
| Theorem 1.6, p.371 | The topological Poincaré theorem is obtained from the classification with trivial intersection form; its extra reduction is that the puncture is contractible and therefore admits the required smoothing. It is not a proof that contractibility by itself forces a Euclidean puncture. Using this theorem as an input would simply import the target theorem. |
| Theorem 10.3, p.435; proof pp.440–451 | Requires a simply connected smooth proper five-dimensional h-cobordism, simply connected at infinity, with relative side-product control. The proof creates controlled Whitney towers and, at pp.450–451, replaces them by actual topological two-handles using **both** Theorem 5.1 and marked standardness Theorem 1.1. Thus abstract homotopy equivalences of successive compact stages cannot substitute for this geometric product theorem. |
| Theorem 5.1, pp.393–394 | Starts with a genuine six-stage tower and reembeds a controlled Shapiro–Bing handle, retaining earlier spines and the actual attaching region. This is controlled ambient geometry, not a property of an arbitrary abstract tower quotient. |
| Theorem 1.1, p.361 and proof pp.412–413 | Standardizes a Casson handle **as an attaching-region pair**. Its proof uses the design/gap construction, the near-homeomorphism results of §§8–9, and the absolute interior theorem. The collar disjoint from the gap decomposition is used to recover the relative pair map. |
| Theorem 2.1, p.381 | Only identifies the interior after deleting the attaching region. Finite stages have actual one-handlebody normal forms; trimmed inclusions kill graph generators; smooth engulfing gives nested four-balls. This does not identify the attaching pair or the peripheral framing. |

Consequently the deep chain needed by Corollary 1.2 is:

```text
smoothability of the actual contractible puncture
 + actual proper h-cobordism to ℝ⁴
 + controlled Whitney/Casson tower insertion in its middle levels
 + general marked Casson standardness (and six-stage geometric control)
 -> proper product -> actual puncture homeomorphism -> existing compactification endpoint.
```

The exact smoothing and proper-homotopy constructions are still proof obligations if this particular outer route is chosen. `SimplyConnectedAtInfinity` in `EndNeighborhoods.lean` is genuine end control, but is not already a supplied proper homotopy equivalence or a proper smooth h-cobordism. Also, Casson's embedding theorem (Theorems 3.1/3.2, pp.381–384) requires actual immersed disks and suitable spherical algebraic duals / complement π₁ improvement. The internal nullity of an abstract tower's step does not prove that such a tower embeds into the original puncture. In the usual application the required duals occur in modified h-cobordism middle levels, not for free from the puncture's vanishing H₂.

## Linear versus finite-branching: the exact obstruction

Freedman defines towers on pp.378–381 by adding a child at **every** terminal kink's standard linking circle with zero framing. On pp.393–394 each node of the signed rooted tree corresponds to a kinky handle; its number of kinks is the number of outgoing edges. A node can have any finite positive number of children. The π₁-improvement construction on pp.382–384 creates additional double-point pairs and then lists all linking circles `l₁,…,l_k`; it offers no reduction to `k=1`.

The current `FiniteActualPlumbingTower.lean` recursively adds exactly one one-kink block to the previous last block. Its actual `lastEquiv` identifies **every finite stage** with one `Space (sign n)`, and `coreCircleEquiv` makes that stage homotopy equivalent to S¹. A general finite Casson tower with m terminal kinks instead has the corresponding rank-m one-handlebody homotopy type (p.381). Thus this is not merely a missing reindexing of the same finite stages.

No unramified-universality or ambient unramified-subtower theorem was found in the cited proof. To use only linear towers one would have to prove such an actual framed ambient reduction separately; marked Casson standardness cannot be used to justify that reduction before standardness has itself been proved. The existing linear infinite quotient may honestly remain an actual framework instance with inherited topology/atlas and compact-stage nullity, without being called a general Casson handle or its standardization.

A second tree must not be confused with this one: the design tree `S(Q)` in §5, p.398, is dyadic and organizes the Cantor family of reembeddings. Even if the original kink tree Q is unramified, the proof's design branching does not disappear.

Attaching two children along two **parallel copies of the same** one-kink generator is a legitimate finite adjunction, but does not produce two independent parent kinks. At the elementary presentation level, the two old-loop relations have boundary matrix `[1 1]`; its nontrivial kernel is the redundant-relation warning (an extra degree-two class in that model). This is a diagnostic calculation, not a new audited Lean theorem. A generic finite-Σ-child quotient should therefore be labeled as such until the actual parent has the required independent generators and all trace geometry has been proved.

## Framing is still a separate missing theorem

At pp.376–377 the preferred attaching marking is specified by zero linking of the core-boundary circle and its normal parallel. Freedman explicitly warns that the raw self-plumbing marking generally differs by **twice the signed kink count**. At p.381 he explains that zero stage framings are essential for the correct stable peripheral end group.

`BoundaryTubeMarking.lean` correctly states that no zero-framing comparison is claimed. A genuine product solid-torus tube supplies a framing, but does not prove it is this preferred zero framing. Normal-disk scaling, the exact central generator formula, and avoidance of the old collar do not compute its twisting integer. The current C⁰ charts also do not themselves supply the smooth handle/framing data used in Freedman's §§2–6. These are honest missing outputs, not permitted fields of a “Casson handle” definition.

## What can be finished more directly with Brown

Brown's theorem says that an increasing union of open n-cells is an open n-cell. A short independent proof is [Uspenskij, *A short proof of a theorem of Morton Brown on chains of cells*, arXiv:math/0404372, Theorem 1.1 and §2](https://arxiv.org/abs/math/0404372). It uses one-point compactifications, an inverse sequence of spheres with at most one nontrivial fiber in each bonding map, cellular shrinking, and Brown's inverse-limit approximation theorem. This avoids choosing compatible ball coordinates or proving a smooth annulus theorem. None of its hypotheses says merely “contractible and simply connected at infinity.”

For the actual puncture P, a sufficient geometric target is:

```text
for every actual compact K ⊆ P,
construct an actual open embedding φ:ℝ⁴→P with K ⊆ range φ.
```

With an actual compact exhaustion one can inductively include the preceding compact chart ball and obtain the increasing open-cell cover required by Brown. This is an exact, useful specification of the **missing engulfing theorem**; it must be proved from original inputs, not stored as a field and then advertised as recognition. The present countable chart-ball cover does not imply this property: finitely many chart balls covering a compact set need not fit into one chart.

The available dimension-four Newman theorem handles finite **one-complexes** because `1+3≤4`. It cannot engulf an arbitrary compact four-dimensional core merely from a nullhomotopy. Nor does a homotopy equivalence with a graph supply the invertible regular-neighborhood compression used in Theorem 2.1. The genuine one-handlebody normal form and its compact-thickening geometry are still required. Current pinched-disk cores are two-dimensional; directly using `p=2,n=4` violates the proved codimension bound.

The existing Brown/Schoenflies tools also do not apply directly to the contractible compact disk exterior: they require an actual embedded sphere in a known standard ambient sphere or an actual sphere-to-sphere surjection. Neither the homotopy equivalence M≃ₕS⁴ nor the new retraction M→Core supplies that missing ambient homeomorphism.

For comparison, [Calegari's 2019 notes, §§4.8–4.9, pp.55–57](https://math.uchicago.edu/~dannyc/courses/poincare_2018/4d_poincare_conjecture_notes.pdf) still pass through framed embedded Whitney disks and controlled proper h-cobordism for the nonsmooth original case. They are an alternate exposition, not a short theorem bypassing the geometric core; the notes' unqualified proper-product display must not silently replace Freedman's explicit end hypotheses.

## Recommended next concrete geometric increment

Do not spend the next pass on more linear-stage homotopy wrappers. To move toward the actual finite-branching input, construct the **two-kink block** first, with two independent core generators. This is already source-faithful: p.378 describes building a multi-kink handle from one-kink pieces by boundary connected sums in the attaching region. An alternative using the current explicit plumbing coordinates is equally concrete:

- Use one outside base disk of radius 5 with four pairwise disjoint radius-1/4 holes centered on the real axis at −3,−1,1,3, crossed with the existing normal radius-1/8 disk.
- Glue two actual signed local crossing patches to the two prescribed pairs of holes using the actual port maps, with two independent sign choices. This is a quotient definition by explicit coordinates, not a manifold or homotopy-type field.
- The first bounded endpoint should prove compactness/Hausdorff separation, the actual outer solid-torus marking/collar, and a continuous core from the radius-5 disk with **exactly** the two prescribed double-point pairs and no other identifications. The first pair must not be glued to the second pair.

That exact two-pair core is a falsifiable geometric lemma that the present linear construction cannot supply. The next consumers can prove its rank-two graph homotopy type and construct two genuinely disjoint generator tubes, then use the generic finite-Σ attachment machinery to kill the two independent generators. This is still not a framing or standardness theorem; the preferred zero-framing comparison must be added before identifying the resulting tree model with Freedman's framed towers.

For the final outer proof, Brown's open-cell-union theorem is worth formalizing as a separate general theorem once actual compact engulfing is in reach. It is not a substitute for the two-kink/framing/ambient-insertion/controlled-standardness work above. The current general shrinking and marked-collar tools are reusable in that later standardness proof, but no code contract currently turns arbitrary finite branching and its controlled design into the required near-homeomorphism data.

## Corrections to the old blueprint

The old blueprint is historical and was not edited. Its CW-type-to-contractibility work package is now obsolete: `PunctureContractibility.lean` has directly proved every original puncture contractible. Its remaining recognition interface remains genuinely unproved. Its source warning that Theorem 2.1 is absolute whereas Theorem 1.1 is a relative attaching-pair theorem remains correct. Any future status summary should separately state (i) original puncture contractibility/end control, (ii) actual linear finite/infinite model construction, and (iii) still missing general framed Casson standardness and ambient four-dimensional recognition.
