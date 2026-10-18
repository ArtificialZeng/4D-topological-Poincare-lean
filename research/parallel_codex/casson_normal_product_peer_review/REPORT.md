# Independent review — original whole-disk normal product

**FINAL PASS.** I read the complete ten frozen sources, including all 33 private helpers (1,864 lines total), the author HANDOFF/report, the exact original finite-disk definitions, and the needed previously reviewed radius/cap/outer-strip interfaces. I found no mathematical or scope defect. The independent fresh gate session **56804** finished exit 0: all ten whole-source logs empty, all **100** compiled public declarations queried, and only `propext`, `Classical.choice`, and `Quot.sound` used.

This is a genuine whole-source product construction around the **same original** `GeneratorFiniteSpanningDisk.finiteSpanningDisk sign` in the **same actual** cancelled S3. It is not merely a pointwise collection of local product charts. The final theorem assumes only the actual `sign : Fin 1 → Bool`; its supported radius family, all strict radius margins, and a positive real normal interval are constructed within the proof.

## Exact terminal

`FiniteCompressionProduct.lean:154`, namespace `Poincare4D.CassonNormalProduct`:

```
exists_finiteIntervalProduct (sign : Fin 1 → Bool) :
  ∃ η : ℝ, 0 < η ∧
    ∃ N : C(Icc (-η) η × HandleDisk, sphere (0:E4) 1),
      IsClosedEmbedding N ∧
        ∀ a : Icc (-η) η, (a:ℝ)=0 →
          ∀ d, N(a,d)=finiteSpanningDisk sign d
```

The `HandleDisk` is the original closed disk parameter, not a newly chosen unidentified disk. The zero-slice equality holds pointwise for every parameter. The earlier terminal `exists_finiteNormalProduct` at line 102 first constructs the same product on the concrete compact `ProductTime` parameter set.

## Full read and census

| Frozen source | Lines read | Text publics | Private helpers | Compiled publics |
|---|---:|---:|---:|---:|
| ParentNormalAction | 248 | 27 | 5 | 27 |
| ParentPhaseAction | 129 | 9 | 2 | 9 |
| PeriodicNormalAction | 114 | 7 | 0 | 7 |
| BoundaryRadiusFamily | 189 | 10 | 4 | 10 |
| RotatedRadiusPage | 154 | 6 | 1 | 6 |
| MatchedPageProduct | 121 | 6 | 0 | 7 |
| OuterMatchedStrip | 148 | 10 | 0 | 10 |
| CompressionNormalStrip | 276 | 11 | 8 | 12 |
| CompressionStripFibers | 310 | 8 | 5 | 8 |
| FiniteCompressionProduct | 175 | 4 | 8 | 4 |
| Total | 1,864 | 98 | 33 | 100 |

The compiled census detects and audits both additional public simp congruence declarations: `chordParameter.congr_simp` and the generated `GeneratorCompression.endNormal.congr_simp`. The latter is declared in an older namespace but belongs to a newly compiled target module; it is correctly included. None of the ten bodies contains `sorry`, `admit`, a new axiom, or an unsafe implementation bypass.

## Geometric proof review

1. **One actual parent action and all ports.** `ParentNormalAction` rotates the two physical coordinates with the literal norm-dependent local weight. It preserves both norms and hence the closed cross; radial difference is fixed, so addition and inverse laws follow. The two full port faces are checked separately, including signed swap/conjugation. `representativeAction_rel` checks both orientations of the actual adjunction relation, then `Quot.lift` constructs the action on the original entire parent. Joint continuity is proved through the quotient, not postulated on its image.

2. **Page phase detects the normal parameter.** `ParentPhaseAction` proves boundary preservation for every quotient representative and rotates the Hopf product by the signed phase. Nonzero physical radii on the page allow cancellation of the complex factor. Thus an acted page point is back on the original page exactly when `Circle.exp s = 1`. Restricted small phases give actual cross-time page injectivity. Both sign choices are covered. `PeriodicNormalAction` proves covariance on the complete local and outside families and the circle pasting seam: the literal transverse imaginary parameter becomes `v+s`, with its real parameter unchanged.

3. **The supported radius family is constructed.** `BoundaryRadiusFamily:90` invokes the actual compact-support homeomorphism-extension-family theorem on the genuine open protected tube. The support is the entire closed normal S-disk, strictly inside the original protected tube. Both forward and inverse families are jointly continuous and fix its complement. Preservation of the old page is proved by the real-normal-coordinate iff and the actual whole tube/page intersection equation; it is not a preferred-page preservation hypothesis of the final theorem.

4. **Original attaching circle and real S3 boundary.** For `|v|≤r/2`, `halfChord=sqrt(r²-v²)` is strictly positive and lies below support radius S. The radius change moves old endpoint ±r to ±halfChord; the common action adds the exact imaginary coordinate v. `rotatedRadius_keptAttach` therefore gives the original cap chord endpoints with the entire circle parameter unchanged. `rotatedRadius_page_not_openTube` proves that every retained page point remains outside the removed ORIGINAL open attaching tube: undoing the phase and radius would otherwise put the old retained point inside that open tube. This is a derived geometric fact and is then consumed by the real cancellation-ball sphere criterion.

5. **The whole outer annulus does not collapse.** The previously independently verified Möbius strip is `(t+i*a)/(1-i*a*t)`. `OuterMatchedStrip` reads it on the entire original annulus `0≤t≤1`. At time zero it is exactly the old radial annulus; at t=1 its phase is `exp(i*2*atan a)`, matching the page action. In particular t=0 does not collapse the normal parameter. Full two-parameter injectivity uses `|a|<1`. The radius family fixes every full old outer-torus point by genuine protected-tube/collar disjointness, not just the central circle.

6. **Whole compression quotient and cross-time fibers.** `CompressionNormalStrip` covers the ORIGINAL compression source by caps, kept page, and outer annulus; surjectivity is proved by actual quotient induction. Both whole seam compatibilities and the absent cap/outer intersections are proved before quotient descent. Compact-to-Hausdorff quotient continuity supplies a jointly continuous map on the whole original source. `CompressionStripFibers` then handles all nine ordered branch pairs with possibly DIFFERENT normal parameters. Cap/page collisions recover common time from the original tube's imaginary normal coordinate, then recover the original cap attachment class. Page/outer collisions first force radial t=1 from the norm equation, then recover common time from the page phase. Cap/outer collisions are excluded by original tube/collar disjointness. The result is the exact fiber iff, not only a single-slice injection.

7. **Same old disk and a nondegenerate interval.** `FiniteCompressionProduct` uses the actual old `finiteCompressionHomeomorph sign` in reverse to parameterize the product. Its `compressionStrip_zero` computes all three representative branches back to the old `compressionMap`; at zero the supported radius family is the identity. Comparison with `GeneratorFiniteSpanningDisk.lean:54` is then literal: the old disk is `finiteSphereCompression` composed with that same inverse homeomorphism. Here `r` is the actual old small radius and S is explicitly `7*r/4`; `r>0`, `3*r/2<S`, S below the original protected radius, and S below the ribbon radius are all proved from the actual finite model. An open arctan neighborhood of zero gives η>0 and the closed real interval inclusion. No desired product, collar, target framing, or radius choice is supplied by a caller.

## Independent rebuild and provenance

All outputs are confined to `casson_normal_product_peer_review/`; author sources, freezes, old caches and configuration were not modified. `REVIEW_FREEZE.json` fixes all ten exact author SHA256 values and the author evidence/report snapshots. The verifier rebuilds the ten in dependency order into a new empty `evidence/objects/`, removes the author target directory, and asserts that no ten-target object can be selected from any remaining prefix. The compiled inventory and all public axiom queries use these new objects.

Actual recursive import resolution includes implicit `Init`: **6,305** source headers, **6,295** reused old modules, **54,805** tracked hashes unchanged before/after. The selected sources, objects and loader-sidecar artifacts are explicitly recorded in `evidence/cache-reuse.json`, `resolved-real-headers.json`, and `hashes-before/after.json`. Accepted independent Port4, the three actually imported A7 modules, and the independent Möbius module are checked against their own successful fresh-object records. The historical shared closure reuses A6 peer4, older-compression peer39, and its precisely identified twelve prerequisite research objects, as fixed in accepted prior histories. Those twelve older prerequisite objects and all old library caches are reused with exact source/artifact hashes; they are NOT newly rebuilt or promoted into this ten-source independent proof scope. The two extra arctan Mathlib cache modules likewise have accepted historical source/artifact matches. No broad repository rebuild is claimed.

The current extra files `NegativeNormalStrip`, `ExpandedCompressionStrip`, and any other developing extension in the author directory are outside `source-freeze.json`, outside the actual resolved import graph, outside this compilation and outside this semantic review.

## Exact remaining boundary

The proof gives an actual closed embedding of the **unextended** closed disk times a positive closed interval. It does not assert that its image is an ambient neighborhood at the old disk's own edge. Extending the BASE across that edge using the independently constructed negative outer annulus is still a separate producer. This batch does not prove the complete retained outer solid-torus parameter equality, a prescribed normal framing comparison, a Kirby pair homeomorphism, Casson-handle standardness, or the original four-dimensional theorem. The author HANDOFF/report state those limitations honestly.

Evidence: `evidence/verification.json` has `pass=true`; all 100 queried public declarations use only the standard three axioms. No repair suggestion and no source edit were required.
