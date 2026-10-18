# Center compression removes the finite-exception obstacle for a center-family construction

The proposed reduction is sound at the level of original **centers**, with two small but genuine formal producers still to implement. It can put all centers into one chosen small end by a single compactly supported homeomorphism, after which a pure-end tube family can be pulled back. It need not keep a finite family of exceptional holes as obstacles during that family construction. It does not solve containment of already fixed whole holes or the S2 realization problem.

The important repair is compact support of the finite point moves. AmbientPointMove on all of E4 minus a finite set only supplies fixing on that finite set, not compact support or continuity across the boundary of a chart. Use a **bounded ball minus the finite protected set**, and then the existing compact-support extension theorem. No global PL structure is needed.

## The relatively compact cell is a consequence, not an extra assumption

Fix a smaller puncture end E₀ inside the desired end, leaving the coordinate-radius margin used by the pure-end plan. Compactness of the original M and local finiteness in P imply that I₀={i | bᵢ∉E₀} is finite. This uses the compact set M minus the corresponding neighborhood of p, viewed in P, and `LocallyFinite.finite_nonempty_inter_compact` (Mathlib line26). It is local finiteness in P, not in compact M.

Choose one anchor a∈E₀. The primitive source `exists_point_chart` constructs an actual full E4 open embedding centered at a from the atlas. DS005's public theorem takes any such cell u and any original open embedding j, and engulfs j's finite 1-complex into H''range(u), while fixing a compact subset already in the cell. There is no hconn/hnewman or fitted-cell hypothesis. Thus no regular-ray seed adapter is needed for this particular cell argument.

For each of the finitely many ORIGINAL points bᵢ with i∈I₀, choose its local point chart jᵢ with jᵢ(0)=bᵢ and the actual singleton simplex complex at 0. `simplexComplex` has finite faces, space {0}, and all face cardinalities at most1, so it satisfies DS005's card≤2 bound. Protect the finite set consisting of a and all already engulfed original points. Updating u to H∘u retains those fixed points and adds the next original bᵢ. The new target is not assumed to lie in the old cell. This is precisely the retained-original-target mechanism checked in DS007 OneStep/TwoStep.

The accepted DS007 package proves one and two steps; it does not by itself supply a formal arbitrary-finite induction. That induction is a real missing implementation, albeit with no new geometric premise. It produces one actual open cell containing a and the finite bad-center set. The DS005 homeomorphisms here are used to construct that cell; the original center family is not silently replaced by its image under those auxiliary maps.

Take the finitely many preimages of a and the bad centers in the final E4 cell. Choose R>0 larger than all their norms. Let U be the image of ball(0,R). U is an open E4 cell via the actual ball homeomorphism, contains those ORIGINAL points, and its closure is contained in the image of closedBall(0,R). That latter image is compact and closed in the Hausdorff P. Hence closure(U) is compact. This is finite-point engulfing followed by shrinking; no theorem engulfing an arbitrary compact set into an E4 cell is invoked.

## Finite configuration inside U, using only Euclidean point moves

Since closure(U) is compact in P, J={i | bᵢ∈U} is finite. Boundary centers are also finite and are fixed by the eventual map. Every original center outside U is already in E₀, because all bad centers were included in U. The overlap W=U∩E₀ is a nonempty open set containing a.

There are enough new destinations in W: in a Euclidean chart, a nonempty open set contains arbitrarily many distinct points avoiding any given finite set. Choose distinct destinations for the finitely many bad centers, all in W and outside the finite set {bᵢ:i∈J}. It is unnecessary to move the original good centers in U; keep them fixed. Good centers outside U will be fixed automatically.

Use a homeomorphism j:E4≃U to read these finite configurations in Euclidean coordinates. Choose one coordinate ball ball(0,L), L>0, containing all the current bad points and chosen destinations. At the k-th move protect the finite set consisting of all good original centers in U, all not-yet-moved bad centers except the current one, and all previously reached destinations. The current source and its destination avoid this set by injectivity and the choice of destinations.

The open set V=ball(0,L) minus that finite protected set is path connected in dimension4. The precise existing Mathlib result is `Set.Countable.isPathConnected_compl_of_one_lt_rank` in Analysis/Normed/Module/Connected.lean:45. Apply it to the finite preimage of the protected set under a whole-space-to-ball homeomorphism, then transport the result to V. This supplies the required `IsPreconnected V`; no unproved finite-configuration transitivity theorem is assumed.

Apply `DifferentialGeometry.Topology.PiecewiseLinear.exists_isPLHomeomorphOn_map_point_eqOn_compl` (AmbientPointMove.lean:35) to V and the two actual coordinate points. It produces an actual Euclidean homeomorphism moving the point and fixing Vᶜ. In particular it fixes all protected points and all points outside ball(0,L). Discard its additional PL conclusion. Its hypotheses concern the ordinary Euclidean space; no `HasGroupoid P (plGroupoid 4)` is introduced.

Compose the finitely many moves. The total Euclidean homeomorphism fixes the complement of the same ball, hence outside compact closedBall(0,L), and maps the entire required finite configuration correctly. The source proof for AmbientPointMove is reference material whose dependency gate must be checked before a formal consumer is accepted; this review does not freshly audit it.

Now use `exists_homeomorph_extension_of_isOpenEmbedding` from CompactSupportExtension.lean:83 with the actual chart embedding j and compact K=closedBall(0,L). It produces a genuine H:P≃P and proves its value on every j(y) plus fixing outside j''K. Because j''K is a compact subset of U, the moved closure is compact and lies inside U. The exact reference was freshly checked in the frozen corridor peer, source SHA `8e5e765603ecf434f74a91729947e95353639a994e5ae923a805d41d3ae58c00`; this source still matches. Merely extending an arbitrary whole-space homeomorphism by identity would not justify this step.

For i∈I₀, H(bᵢ) is its chosen point in W⊂E₀. Every original good center in U is fixed, and all centers outside U are fixed and already in E₀. Therefore the entire original center family maps into E₀. If I₀ is nonempty, H cannot be identity. The proof only moves finitely many center labels, even though the original family can be infinite.

## What this buys for the actual family consumer

The family H(bᵢ) remains injective and locally finite because H is a homeomorphism. Compact support in P means H is identity on some neighborhood of the deleted point in the original compact Hausdorff M: its compact support has closed image in M avoiding p. Thus the original tail is unchanged sufficiently near p; alternatively the finite-exception compactness argument again proves the needed coordinate-norm threshold finiteness.

Apply the pure-end producer, when actually proved, to these centers in E₀, with its outer coordinate margin inside E. Pull every resulting `RegularRayChart` back by the SAME H⁻¹. Centers are exactly the original bᵢ; full open embedding, whole-halfspace properness, tube/domain disjointness and local finiteness are preserved by that ambient homeomorphism. The pulled-back tubes may leave E, which is allowed for the absolute original-center family consumer. No assumption that all original centers were in E has entered the theorem.

This is a genuine way to avoid a separate finite-exception relative-obstacle bridge for the **center-family** target. If one uses the simultaneous tube omission, conjugating it by fixed H gives a family starting at identity; an isotopy from identity to H is not needed merely for this conjugation. Stronger later regularity or formal-differential comparisons must still be checked at their own consumer.

The currently fixed original holes Dᵢ need not lie in the derived disks of the pulled-back charts. H(Dᵢ) can be much larger than the small disk about H(bᵢ), and this finite-point argument has not engulfed those whole compact holes. Choosing smaller omitted holes requires a chartwise extension theorem licensed to make that choice; shrinking a fixed hole enlarges the partial map's domain by an annulus. None of those obligations is discharged here.

## Concrete nonvacuity and missing implementation boundary

For the center-compression statement alone take P=E4, E₀={x | 3/2<‖x‖}, and bₙ=(n+1)e₀ for a unit coordinate vector e₀. The family is injective and locally finite; only b₀=e₀ is outside E₀. A destination 2e₁ lies in E₀ and differs from every original bₙ. A point move in ball(0,5/2) minus {2e₀} fixes every other original center, has compact support, and moves b₀ to 2e₁. This is a concrete mathematical calibration, not a compiled extra theorem or an identification of an arbitrary original puncture with E4.

The exact proposed statements are in TARGET.md. The first missing producer is the finite-set-containing relatively compact cell, derived from DS005 and singleton complexes. The next is the bounded Euclidean finite-configuration move plus the existing compact-support extension. The full end-family geometry remains its own task. No new Lean file, compilation, Git mutation, global PL/smooth assumption or new acceptance result was introduced. The reviewer authored the earlier contractible core used by DS005; this downstream source review is not an independent review of that core, which has a separate frozen peer audit.
