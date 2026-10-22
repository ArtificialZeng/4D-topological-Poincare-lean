# Finite marked plumbing assembly — independent scoped semantic review

**Verdict: PASS for the conditional finite marked assembly.** No branch/sign swap, χ/ψ mismatch, source replacement, setwise-for-pointwise substitution, or circular final-comparison premise was found in the reviewed construction. This is not an unconditional actual disk standardness theorem and does not discharge Casson standardness, Whitney framing, DET or Poincare.

Reviewed immutable producer commits: outside transport `45502178f0e58321a66016022b0021566f539ab4`, original outer marking `c22a88f91` (full SHA in REVIEW.json), whole finite cut `950314ad4c17e3d572e64d73dd10bd9c27f01877`. Exact current files and their successful source/object/log receipts are pinned in SOURCE_PINS.json. This is one scoped mathematical milestone review; no transitive library census/rebuild was performed.

## Interface verdicts

| Interface | Verdict | Actual proof and scope | Conditions that remain visible |
|---|---|---|---|
| Same actual outside O and trace T, every source sphere and closed normal parameter | PASS conditional | `ActualOriginalOutsideTransport.outsideTransportTarget_holds`, `actual_original_outside_transport/OutsideTransport.lean:64`; expanded raw consumer | Original h, B, pointwise B=h, actual χ two-disk images, reflected sphere and room laws |
| Finite local signed piece and both entire ports | PASS conditional | `ActualLocalSignedQuotient.finiteLocalSignedTarget_holds`, C1 `actual_local_signed_quotient/source/LocalSignedFinite.lean:14`; lower local proof reused | Same G, a,r, CutRadius, 0<r, r/2<a, canonical transition=`signedSwap(sign(κ i))`, one χ in BOTH factors, χ0=0 and conjugation compatibility |
| Both components glued by the SAME full trace | PASS | `ActualWholeFiniteCutComparison.comparisonOfComponents`, `.../source/WholeFiniteCutCore.lean:21`; `transportedWholeFiniteCutTarget_holds` derives both squares | Genuine component/geometry inputs remain; no whole-cut equivalence is assumed |
| Standard space realized as an actual closed subset of original X | PASS conditional | `WholeFiniteCutComparison.realization_closed`; J is literally `R.realization ∘ R.cut ∘ E.symm` | R is the SAME `RealizedCut G a r ha`; its producer and successful instance binding are separate inputs |
| Every original compact parameter and original zero d | PASS | `all_original_parameters_realized`, `all_original_zero_parameters` in `WholeFiniteCutConsumers.lean` | Same p:CompactParameters S r; zero specialization has literal p.val.2=0 |
| Every physical source-frontier parameter | PASS | `WholeFiniteCutComparison.frontier`, `whole_source_frontier_square` | Literal frontier S, not an arbitrary replacement boundary |
| Entire original outer mark with SAME selected e | PASS conditional | `ActualOriginalOuterMark.originalOuterMarkTarget_holds`, `OuterMark.lean:64` | Original two branch laws for h and `BoundaryComparison e`; no new e chosen |
| Outer mark inside J, eliminating a successful hmark input | PASS, compiled during this review | `ActualFiniteMarkedAssemblyReview.combined_original_outer_mark` in this scope | Uses same C,R,G,h,e,χ and actual O pointwise formulas; the hmark equation is DERIVED |
| Producing and instantiating all remaining actual h/B/room/canonical data simultaneously | MISSING from this reviewed assembly | Visible in `transportedWholeFiniteCutTarget` and original outer target | Must bind actual supplier outputs at the SAME radii/source/G; upstream progress is not inferred here |
| Infinite Casson / framing correction / DET / final recognition | NOT ESTABLISHED by this milestone | No such conclusion is claimed | Remain their distinct original theorem obligations |

No BLOCKED mathematical defect was found in the conditional assembly. “MISSING” denotes uneliminated inputs here, not a claim that the associated upstream worker has no proof.

## Exact semantic checks

**Trace and signs.** Outside T maps `(i,side,u,w)` to `(κ i,side,χ u,χ w)` through actual subtype homeomorphisms. The Bool is preserved. The local finite theorem uses exactly `sign(κ i)`, with false=left and true=right. Its `radialPlumbingHomeomorph` transports both factors by the same map; conjugation compatibility proves commutation with `signedSwap`, including the negative case where BOTH coordinates are conjugated. In the stronger whole theorem the variable named χ is passed directly as the local theorem's ψ, so there are not two unrelated maps. The common port equation is obtained by rewriting both explicit outputs hL and hT, over all u on the source sphere and all w in the CLOSED normal disk, including its rim.

The upstream helper `reflected ψ = ψ ∘ conjugation` is consistent: it preserves the two centered closed disks, fixes zero when ψ does, commutes with conjugation when ψ does, and turns the outer sphere scaling into the required reflected source law. The assembled theorem itself still visibly requires its χ assumptions; it does not silently claim to have selected ψ or an actual reflected source h.

**Gluing and inverse.** `adjunctionHomeomorph` consumes T,L,O and both literal commuting squares. Its component equations are definitional and retain the whole components. R.cut maps the original cut adjunction to the original prescribed plumbing quotient; consequently its direction in `J=R.realization ∘ R.cut ∘ E.symm` is correct. Closed embedding is composition of `R.cut_closed` and E.symm's closed embedding. The displayed values reduce by `E.symm_apply_apply` and R's original inclusion equations, not by choosing a new realization or a homeomorphic replacement source.

**Every original p.** The coordinate in standard space is explicitly `E(R.cut.symm(Quotient.mk p))`. The equation at that coordinate is the actual old `G.H p.val`; if p's normal parameter is zero it is the actual old `d p.val.1`. This does not assert that every original p is distinct: the original prescribed quotient deliberately identifies the actual double-point/plumbing relations. Local/outside pointwise formulas provide the separate component interpretation.

**Whole outer mark and e.** `sourcePoint e θ` is the inverse of `sourceLensHomeo.trans e` at the unit-circle boundary point. `sourcePoint_frontier` DERIVES membership in frontier complexLens from BoundaryComparison e. `whole_frontier_law` covers the entire frontier by the actual lower and upper lens branches, then uses the exact `boundary_lower_exact` / `boundary_upper_exact` identities. It does not replace the selected e with some other disk comparison. Both endpoints/corners are included in unitInterval. `originalOuterMarkTarget_holds` compares actual subtype values in both product coordinates, not merely their ranges.

The successful review consumer states, for every θ:Circle and every w in the original closed normal disk,

```
J (FiniteKinkPlumbing.outerMark sign (standardOuter n χ hB θ w))
  = G.H (boundaryParameter e θ w).val.
```

It obtains the actual frontier proof and component mark equation from `originalOuterMarkTarget_holds`, rewrites that equation, and invokes C.frontier. Thus its final mark equality is not an extra input. `standardOuter` records both the radius-scaled θ and the actual χ(w), rather than dropping or identifying the normal parameter. No separate all-OuterTorus surjectivity theorem was added in this review; the exact checked statement is this full original Circle × closed-normal parameter identity.

**No circular conclusion.** The basic theorem is deliberately a general component-gluing lemma, taking component maps and their squares. The stronger theorem removes those square and component choices by calling actual local/outside producers. R is a genuine earlier realized-cut structure whose separate producer uses the actual H collision classification and quotient map. None of these suppliers imports or takes the resulting WholeFiniteCutComparison or J as its input. An arbitrary compact S is never asserted to be a disk: the standard-disk homeomorphism h is explicit. Exact actual h/B/canonical normalization supplier instantiation still needs to be completed.

## Actual compilation and audit evidence

Prior successful author gates examined: outside ALL14, outer ALL13, whole ALL45; they enumerate module ownership including private/internal/generated declarations, reject axiom/unsafe/partial/implementedBy and accept only propext, Classical.choice, Quot.sound. Whole raw consumers are checked against both frozen targets by Meta.isDefEq. Current reviewed source/snapshot/object/log bytes match the selected actual successful receipts; this check was restricted to these twelve directly reviewed module receipts.

One combined consumer was compiled on official Lean4.35.0, `build/CombinedMarkedConsumer-002.json`, exit0. It prints axioms of six critical declarations and checks every newly introduced review declaration by actual module ownership; the one new declaration passes std3/safety. There were two real attempts of that ONE validation: the first import failed because the merged environment placed a partial Mathlib namespace before the actual CrossProduct supplier. It produced no accepted object. Restoring the successful OuterMark dependency precedence fixed resolution, with no dependency rebuild or source proof changes. The failed log and source snapshot remain preserved. The successful compiler run has no warning or error; finite RSS/time guards remained enabled.

No human expert semantic signoff is claimed. The semantic review only certifies the stated conditional finite assembly and this exact combined marking consumer. Original infinite Casson standardness, prescribed boundary framing correction, embedded Whitney disks, DET and the four-dimensional topological Poincare theorem do not follow merely from this result.
