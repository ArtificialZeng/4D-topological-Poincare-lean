# Nonauthor mathematical review: same original whole-ball compression

The complete 109-line `LocalOriginalBallCompression.lean` and 155-line `OriginalHoleFamilyCompression.lean` were read with the complete 176-line original `RadialCompression` reference, the actual compact-support-extension and closed-cover APIs, and the frozen `SignatureChecks.lean` contract. No semantic defect was found in the exact terminal claim. All author files and prior banks remained read-only.

## Literal contract

For an arbitrary index type `ι`, a Hausdorff topological space `M`, and ORIGINAL partial charts `c i : OpenPartialHomeomorph E4 M`, assume each source contains the full closed radius2 ball, the original radius2 image carriers are pairwise disjoint and locally finite, and each given ambient open `W i` contains `c i 0`. Then `exists_locallyFinite_original_ball_compression` constructs ONE `H : M ≃ₜ M` satisfying all four clauses:

1. `H '' (c i '' closedBall 0 1) ⊆ W i` for every i;
2. `H (c i 0) = c i 0` for every i;
3. `H '' (c i '' closedBall 0 2) = c i '' closedBall 0 2` for every i;
4. `H x = x` outside the union of those same original radius2 carriers.

These are the exact original input sets throughout. No smaller substitute holes, changed centers, reselected charts or desired H enter the terminal assumptions. It is a chart-ball theorem with explicit collar data; it does not say arbitrary sets merely equipped with centers admit these charts. There is no global PL structure, metric/manifold structure on M, chart source=univ or properness of an arbitrary open chart in the hypotheses.

## Local construction

The open set used at the original zero is `c.source ∩ c ⁻¹' W`; zero belongs because the source contains closedBall2 and the given center belongs to W. A positive radius r is obtained from its openness. The proof then actually chooses `ε = min (r/2) (1/2)`, giving `0 < ε < 1` and `ε < r`.

The unchanged original supported radial-compression theorem is applied with δ=ε/2, R=1 and S=3/2. It gives an actual Euclidean homeomorphism e, identity near zero and whenever the norm is at least3/2, carrying the ENTIRE closed unit ball into the ε-ball. Its underlying original proof constructs three radial stretches and genuine inverses; it does not assume a fitted map.

Since the actual source contains closedBall2, every point outside the source lies outside the support radius. Thus e fixes the source exterior. Injectivity prevents a point in the source from escaping, and the converse implication follows from exterior fixation. Consequently e is legitimately restricted to a homeomorphism of the original source subtype, even for a partial chart with a nontrivial source.

The compact K is the preimage of the closed radius3/2 ball in that subtype. Its image under subtype inclusion is exactly that compact ball, using the given source inclusion. The map from the source subtype to M is genuinely an open embedding from the partial-chart source-target homeomorphism. The accepted extension theorem therefore constructs H, agrees with c∘e on chart points and is identity off the image of K. It does not infer global chart properness. The image of K lies in the original open radius2 image, so the asserted exterior fixation follows.

Every point of the original closed unit image is inside the actual source and its e-image lies in the selected preimage neighborhood. This proves whole-ball inclusion in W. Zero is fixed by the δ clause. Exterior fixation and injectivity/surjectivity give exact preservation of the original closed radius2 carrier, not only inclusion.

## Global construction and inverse

The helper `exists_paste_disjoint_carriers` explicitly takes local maps, but the public terminal constructs every such local map by the local producer; no desired local-homeomorphism certificate remains as a terminal premise.

For `C i = c i '' closedBall 0 2` and `O i = c i '' ball 0 2`, each C is closed by compactness plus Hausdorffness, each O is ambient open by the partial chart's open-image property on its source, and O⊆C. The original LF hypothesis is on the same C family. Each local map is identity outside O and preserves C; its inverse is also identity there by injectivity.

The closed cover indexed by `Option ι` consists of all C i and the single complement of the union of the O i. It covers M and is locally finite. Distinct carriers have no intersections. A carrier/exterior intersection is outside its O i, so both the forward map and inverse agree with identity there. The proof separately supplies both compatibility equations before invoking the actual reference `Homeomorph.liftClosedCover`. The reference constructs mutually inverse global continuous maps, so there is no unproved infinite-composition convergence or one-sided pasting step.

The resulting H agrees with each constructed local map on its original carrier. The terminal derives all four output clauses from that agreement, including carrier equality rather than mere preservation in one direction. Arbitrary labels, including the empty case, are handled without choosing a label or assuming nonemptiness.

## Calibration and consumer boundary

The actual singleton fixture takes physical E4, the identity partial chart, original closedBall1 and target ball(0,1/4). It supplies a map fixing zero and every point with norm>2 while compressing the entire original closed unit ball. The independent reader retains all these clauses and proves H≠id using the original unit coordinate vector: identity would imply 1<1/4. This excludes an identity-map placeholder. The independent Empty-label consumer invokes the full generic terminal and concludes identity everywhere from exterior fixation. The generic reader reproduces all four original contract clauses literally.

This theorem supplies whole-original-ball fitting into given center neighborhoods. It does not itself construct an anchored tube family or omit a nonempty set (H is surjective). Using it with neighborhoods inside the separately produced family's derived disks still requires the literal conjugation/derived-disk-preimage consumer. An eventual application must supply the original collar charts and pairwise disjoint LF larger carriers rather than silently replace the holes. Relative protected-set control additionally requires appropriate carrier-disjointness; center avoidance alone is insufficient. No global compact-support conclusion for an infinite family, whole-hole omission, S2 or full original theorem is claimed.

## Attribution and independence

The two new local/global proof sources are authored by the separate Codex `supported_avoidance` agent. This reviewer did not author either source or the original radial-compression reference. The reference was copied verbatim and independently freshly compiled, with original authorship retained. The compact-support extension, closed-cover API and other old dependencies were reused only through the accepted frozen centered source/object/native bank. This review does not relabel reused library compilation as new mathematics or a fresh safety audit of the complete old library. It is an internal scoped nonauthor mathematical/kernel review, not a native opposite-owner or human-expert seal.
