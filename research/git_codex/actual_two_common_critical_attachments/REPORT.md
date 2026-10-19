# Two adjacent original all-strata critical-value attachments

Author: Codex. This is a finite two-value consumer of the actual relative one-value proof `e6efa5b27c65d39e3b026e10366aa2b38e5e4e75`. It is not a proper countable handle decomposition or handle cancellation.

## Existing machinery reused

The old `OrderedInteriorSlabs` recursion in proper_joint_handles/resume-012 is restricted to interior critical clusters and explicitly assumes that f₀ and f₁ have no critical points on the whole interval. Its `RealizedStage.ends` consequently has only an initial-lower term. That is not a valid end-trace specification for arbitrary new bottom/top critical cells.

This scope reuses its genuinely proved `RegularTransport` and the library's `adjunctionHomeoOfLowerEquiv`; it does not rewrite flows, regular transport or the generic quotient equivalence. DS064's proved `exact_membership_checkpoint` supplies the actual three-stratum meaning of `allCriticalValues`.

## New verified mathematics

* `TwoCommonCriticalModel` takes two actual original A cut adjunction realizations and a genuine regular-gap transport R. It constructs the literal second adjunction over the entire first quotient. The second attaching map is exactly the inverse previous realization applied to the original `A₂.cut.attaching`. It proves original attaching points, the literal quotient seam, and both lower/cell point formulas.
* `TwoCommonCriticalTraces` proves complete two-step traces for arbitrary original W subsets preserved by R. At either original end, three terms remain: the original first lower copy, all first critical-value cells, and all second critical-value cells. No new end cells are discarded.
* `TwoCommonCriticalDeep` proves that the original first lower copy remains fixed below `min (c₁-A₁.b) (min R.depth (c₂-A₂.b))`; the genuine inverse lands in that same original lower copy. This uses the two actual one-value deep properties and the existing actual regular flow's fixed cut.
* `AllStrataRegularGap` proves that adjacency in ALL THREE original critical-value sets implies absence of g, f₀ and f₁ critical points throughout any closed gap strictly inside the adjacent values. It instantiates the existing regular-product supplier on exactly that newly proved gap and constructs R as an output. It does not assume the old whole-interval f₀/f₁ regularity.
* `ActualTwoCommonCriticalAttachments` invokes the original one-value producer twice at positive width `min η ((c₂-c₁)/8)`, proves strict disjointness of their actual cut bands, produces the intervening R, and constructs the complete two-step upper realization, original deep fixing/inverse and both original end traces. It also proves the actual two-step model nonempty from the realized second critical value, with all three possible critical strata handled using original baseline equalities.

## Exact remaining dependency

The final theorem `exists_actual_two_common_critical_attachments` explicitly retains `hproducts : HasAllNativeRegularSlabProducts U g f₀ f₁`, the already established generic whole-slab regular-product supplier. Its construction is not an input R or desired new quotient homeomorphism. All one-value maps, scales, actual gap regularity, R, the two-step quotient and realization are produced internally.

The actual global Morse project already has suppliers for `HasAllNativeRegularSlabProducts`. Specializing that original global producer to the final Freedman data and connecting the finite all-value sequence remains separate work; this report does not claim a theorem from bare arbitrary F alone. No unproved geometric input is concealed or relabelled as discharged.

## Scope audit

| Interface | Status |
|---|---|
| Two original complete all-strata cut quotients plus real R → literal recursive quotient | PASS |
| Original full second attaching map and seam point formulas | PASS |
| Both original end traces including cells at BOTH values | PASS |
| Original first lower copy, actual minimum deep cut and true inverse | PASS |
| Adjacent allCriticalValues → no g/f₀/f₁ critical points inside the actual gap | PASS |
| Existing global regular-product supplier → actual R on that proved gap | PASS |
| Original F + explicit existing hproducts supplier → both actual one-value maps, R and two-step realization | PASS |
| hproducts specialized from the original global Morse producer in this theorem | MISSING here |
| All finite values / proper infinite compatible iteration | MISSING here |
| Geometric 2/3 cancellation, product, DET, smoothing, Poincaré | MISSING here |

## Validation

`environment.json`, `compile.py`, `verification.json` and final build logs record the actual official Lean 4.35.0 commands, source hashes and compilation results. `Audit.lean` checks all declarations owned by these five mathematical modules, including private/generated, and rejects transitive nonstandard axioms and unsafe/partial/implementedBy/owned axioms. Exact public types and key `#print axioms` output are retained.

No prior source, prior map, prior architecture file or another author's scope is modified. All newly authored proof modules are attributed to Codex; DS064 and the reference/earlier Codex library are dependencies, not rewritten output.
