# Independent review — whole original corrected torus in the same ambient cell

**INDEPENDENT FINAL PASS.** Session **52278** finished exit 0: one fresh whole source with an empty diagnostic log, compiled census exactly six public declarations, all six axiom queries using only propext/Classical.choice/Quot.sound, **6,319** actual recursive source headers, **6,318** reused old modules, and **54,862** before/after hashes unchanged.

The complete frozen `TorusWholeChart.lean` (128 lines, six public declarations and one private continuity helper) has been read, together with the full actual `NormalWholeChart` and `CorrectedTorusCoordinates` dependency proofs needed to check the quantifier order and marking formulas. No mathematical defect or repair suggestion was found. The independent mechanical gate and final status are recorded in `evidence/verification.json`; the source remains exactly SHA256 `a2249e416bad2ae67e0f98e437aeb2c979106bca7b5583d1746860b54e73b5fa`.

## Exact output

`Poincare4D.CassonTorusCell.exists_actual_whole_torus_in_cell sign` starts with the actual sign alone and constructs positive τ and R, a continuous injective map C of the **entire original closed normal disk** into the complex plane with C(0)=0, strict unit-ball bounds for every original longitude/normal parameter, and an actual same-S3 homeomorphism G. For EVERY `p : FiniteKinkPorts.OuterTorus 1`,

```
G(finiteOuter sign (outerCoordinates (markingTwist sign p)))
  = lowerHemisphere 2 (torusCellCoordinates τ R
      (outerCoordinates p).1 (C p.2)).
```

The right-hand closed-ball subtype is constructed from a derived strict norm bound, not assumed to lie in the chart. The longitude is the original one after the known actual outerCoordinates rescaling. C depends only on the original normal parameter, not on longitude. The original corrected integer phase is retained through the full `markingTwist`, with the actual one-kink ±2 correction supplied by the already independently reviewed producer.

## Quantifier and coordinate audit

1. `exists_corrected_torus_normal_coordinates` provides ONE N, its actual open-embedding proof, and its whole-old-disk zero formula **before** the `∀ V` torus localization clause. N is not reselected to match a subsequently chosen neighborhood.
2. For that SAME N, `exists_straightening_of_normal_neighborhood` chooses τ, then R from a compact bound on the whole old disk coordinates, and the ambient sphere homeomorphism H that straightens the entire selected unit cell. Thus N/τ/R/H are fixed before the transverse image C or the shrink scale k is chosen.
3. `exists_torus_cell_neighborhood` now constructs an actual open V containing zero. It uses the open image O of the chosen unit ball under `F=normalBoxMap τ ∘ (R • ·)`, and pulls O back by the continuous explicit raw torus coordinates. The complete longitude circle at normal zero is in that pullback: its raw coordinate is the corresponding old boundary-disk coordinate. The whole-disk strict compact bound already obtained for this fixed cell proves that membership. The generalized compact tube lemma then gives ONE V valid for every longitude.
4. Only after V is fixed is the producer's `hmark V hV h0` invoked. It constructs k/C/L/A with all values C(w) lying in V, covering the full original normal closed disk including its rim. There is no cycle in which H or R depends on a torus containment that was assumed in order to choose C.
5. `normalBoxInverse_map` is a LEFT inverse on genuine images of `normalBoxMap`. The later inverse computation correctly first obtains a witness `x ∈ ball 0 1` with `F x = torusRawCoordinates z c` from actual membership in O. It then uses the LEFT inverse to identify that x with the displayed `torusCellCoordinates`. It does not apply a right-inverse formula to arbitrary points outside the coordinate image. This yields both the strict bound and the exact forward formula on every `(z,c)` under consideration.
6. The final map is `A.trans H`, i.e. H after A. The actual prior whole-torus formula gives `A(original corrected point)=N(L p)`. The pointwise coordinate equality of L and the newly derived forward identity show `L p = normalBoxEmbedding hτ hsub (R*x)`. Applying H's already fixed whole-cell formula gives precisely the stated lower-hemisphere value. The use of `Subtype.ext` only removes proof fields; it does not change the disk or normal parameters.

The generic helper allows arbitrary τ because the underlying Mathlib univBall partial homeomorphism has its canonical globally defined source convention; the actual terminal obtains **τ>0** and the actual normalTimeRegion inclusion from its preceding producer before using the physical neighborhood. No positivity or physical containment is silently inferred from the generic inverse formula.

## Fresh independent scope / provenance

Only `casson_torus_cell_peer_review/` was written. The author target object is excluded from every fallback prefix; the whole frozen module is compiled from scratch in a new empty `evidence/objects/`. A compiled module-ownership census checks every public declaration, in addition to the textual source inventory. The six source/public declarations are normalBoxInverse, normalBoxInverse_map, torusRawCoordinates, torusCellCoordinates, exists_torus_cell_neighborhood, and exists_actual_whole_torus_in_cell. The private helper continuous_torusRawCoordinates was also read.

All actually selected research prerequisites come from accepted independent review objects, including the corrected-torus-coordinate producer, the normal-cell producer, the original-disk normal product, the enlarged-base normal neighborhood, the expanded disk, and the accepted outer shrink. Exact source and object/sidecar hashes are matched to those prior records. The identified historical old reference/package/canonical caches and the older twelve-research-prerequisite whitelist are reused read-only, not newly rebuilt or silently promoted into the scope of this one-source review. Actual recursive headers include implicit Init. `cache-reuse.json`, `resolved-real-headers.json`, `hashes-before/after.json`, and `REVIEW_FREEZE.json` record the complete actual selection.

## Precise remaining scope

This is a full closed original corrected-torus transport formula under a real ambient S3 homeomorphism, not only a center-circle or boundary-rim formula. The target is the displayed explicit cell-coordinate torus with its longitude-independent C normal parameter. This source does NOT identify that torus with the independent canonical StandardKirbyReference attaching tube; it does not supply a standard attaching-pair comparison, an orientation/framing conclusion beyond its literal whole-parameter equality, arbitrary Casson standardness, or the original four-dimensional endpoint. The author HANDOFF describes that boundary accurately.
