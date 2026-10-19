# Independent bounded review: refined actual original geometry

Reviewer: Codex subagent progress_deepseek, not external DeepSeek. None of these19 new mathematical sources is authored by the reviewer. Earlier tangent3 sources by the reviewer are excluded; they receive a separate independent review. This is a new assembly milestone review, not a repeated gate of prior23/324,305,175 or the full repository.

**Actual result: bounded independent semantic/KERNEL PASS. All19 frozen mathematical sources compiled successfully on the first fresh attempt with official Lean4.35.0 and zero warnings; the joint gate checks all239 owned declarations including private/generated, standard three axioms only, no owned axioms/unsafe/partial/implementedBy.**

## Frozen scope and dependency map

The exact five frozen groups,19 mathematics sources and Git SHA256 bytes are in FROZEN_SCOPE.json and manifest.json. No post-freeze WIP is imported as reviewed mathematics.

```
OriginalMorseData (same original g/f0/f1/W)
  -> locally finite three-stratum badValues
  -> genuine punctured regular gap around original critical value
  -> smaller actual Morse chart (same chi/center, genuinely smaller closed handle)
  -> globally regular upper belt and lower attaching energies
  -> same-side actual regular collars

true closed-handle range inclusion + original JointFamily
  -> refinedInteriorFamily (all fields rebuilt)
  -> refinedJointFamily (same physical-end families)
  -> refinedMorseInputs (same levels/buffers/control)
  -> actualCountableHomeomorph on NEW literal refined colimit
  -> refinedOriginalRealization

Original Type0 M / topology / T2 / Euclidean4 charts / h:M≃hSphere4 / p:M
  -> existing original realization internally
  -> refined actual realization with true global sphere-level regularity

original JointFamily finite closed handles/full end boxes
  -> closed actual obstacle + zero-section disjointness
  -> uniform normal radius and real restricted normal product

original signed RF filling / full coface / corrected outer marking
  -> whole filled quotient radius homeomorphism
  -> whole filled boundary homeomorphism
  -> ALL coface parameters and corrected outer marking formulas at small radius
```

## Interface table

| Interface | Bounded verdict | Actual proof / precise boundary |
|---|---|---|
| Original critical value → real punctured regular gap | PASS | `exists_original_native_punctured_gap` derives local finiteness from actual original data, removes only the center, and certifies all nearby noncentral levels for native g and both literal end restrictions. It works whether the center is critical or regular; singleton/empty real examples are supplied. Entire closed bands on one punctured side are certified, not merely their endpoints. |
| Original chart → genuine smaller handle | PASS | `shrink` retains chi and p while shrinking BOTH geometric radii and epsilon consistently. Positive scale bounds and normal-form/source/smoothness restrictions are proved. `shrink_closedHandle_range_subset` uses the independent original model-handle range inequalities monotone in height AND radius. It never replaces true handle inclusion by equality of chi. |
| Sphere levels → actual global regularity and smooth full levels | PASS for each actual chart | `gapChart_sphere_levels`/`gapChart_half_gap` prove exact true belt and attaching energies lie strictly on opposite punctured sides. `regularSphereChart_upper_regular/lower_regular` consume a produced global three-stratum gap, and `exists_original_smooth_sphere_levels` internally supplies the previously verified real4D smooth atlas. Not just local Morse-chart regularity. |
| Same-side regular collars and anchors | PASS | `exists_original_sphere_regular_collars` internally produces both true NativeCollarData from whole-band regularity, original smoothness/compact sublevels and literal restrictions. Upper/lower anchors use the SAME product in each collar and never cross the critical value. Closed sphere embeddings and both physical-end membership formulas survive. |
| Real refinement of all original JointFamily fields | PASS | `refinedInteriorFamily` keeps the actual critical point indexing/index/finite set. It supplies center, actual closed embedding, band by true closed-handle range inclusion, chart-target interior/avoidance by SAME chi, exact NEW-handle lower formula, and separation by true smaller ranges. Bottom/top families and their opposite separation remain literal originals. No unchanged old/new closed-handle image is asserted. |
| Refined family → actual source used by original realization | PASS | `refinedMorseInputs` really substitutes the new family into each stage. `refinedOriginalRealization` actually updates inputs and reconstructs `actualCountableHomeomorph`, point formulas, literal end-trace statements and closed-stage maps. It preserves g, both ends, levels/buffers, exhaustion, retractions and proper controls because those fields are unchanged. New source/old source equality is NOT asserted; no next-map inverse defines a transition. |
| Original M/h/p → refined actual source with regular sphere energies | PASS for exact Type0 terminal | `exists_original_refined_realization` takes only original topology/T2/Euclidean4 charts/h/p, internally obtains the actual puncture smoothing/Morse realization and applies the real refinement above. No S/D/gap/regularity/family/desired source or map is an external premise. Each final sphere regularity assertion concerns the actual chart IN the returned R.inputs.family n, repairing the earlier parallel-certificate mismatch. |
| Actual obstacles and uniform smaller tubes | PASS with exact obstacle target | `actualHandleObstacle` is ALL OTHER original interior closed handles plus ALL complete original end boxes. Its closedness follows from the actual finite indexing and already supplied real closed embeddings; zero-section disjointness follows from original closed-handle separation and chart-target end avoidance. Compact sphere parameters and a genuine tube lemma produce one positive epsilon protecting a closed normal subball, then an independently coordinate-defined open restricted normal target with two-sided homeomorphism and unchanged old zero section. No obstacle closedness/avoidance/radius is a caller input in the original JointFamily producer. |
| Simultaneous normal-tube pairwise separation | MISSING from these19 sources | Protection avoids other original CLOSED HANDLES, not other expanded normal tubes. Each tube independently avoiding a different closed obstacle does not prove all such expanded tubes mutually disjoint. The inspected code does not assert that stronger implication. |
| Complete original coface and filling radius transport | PASS | `actualSmallFilledHomeomorph` is a true whole original RF quotient homeomorphism, not a center-circle or coface-only map. Every a=(theta,zeta) with zeta in the CLOSED parameter disk is transported by exact radial scaling: zeta/2 fixed and old delta·exp(i theta) → rho·exp(i theta). Source type and quotient relation are retained, with a genuine different small-radius target. |
| Whole filled boundary and corrected parent outer marking | PASS with precise meaning of fixed | `smallFilledHomeomorph_boundary_iff` uses actual existing cancellation-to-bidisks and proved arbitrary bidisk boundary invariance. The actual restricted boundary homeomorphism retains both entire coface and corrected outer marking formulas. ALL corrected parent OUTER-MARKING parameters are fixed in the parent factor, including rim/normal data. The ENTIRE4D parent space is NOT claimed pointwise fixed: its genuine parent homeomorphism changes the local tube radius. |
| Ribbon-width comparison / phase | PASS as actually stated | `rho=min(old delta,ribbon radius)/2` gives rho<old delta AND rho<ribbon radius; `smallCoface_normal_re_abs_lt_ribbon` uses |Re z|≤norm z. No unsupported relation between the two OLD independent radii is introduced. The original angular phase and actual integer normal twist persist; this does not trivialize a coface framing or assert a Whitehead-standard pair. |
| Final refined R → collars explicitly bound to the SAME current handle | NOT PACKAGED in final Type0 terminal | The final terminal proves exact returned-R handle energies RegularAt. It does not also return selectedSphereChart/gap/collar data tied to those same chart values. The earlier all-collars convenience theorem selects a further smaller S from an arbitrary D; that S must not be identified with the current R handle. Exact returned-R level smoothness can consume its RegularAt directly; a same-handle collar API must retain the right gap witness or construct an actual local regular band without silently refining the source again. |
| A common middle level carrying all attaching/belt families | MISSING from these19 sources | Every actual chart has globally regular individual energies and its own same-side anchors; these may depend on critical value and chart. Neither critical reordering nor common-middle-level positioning, global disjoint transported families, level fundamental group, dual/intersection data follows merely from the individual statements. |
| Whitney disks/moves, DET,2/3 cancellation, proper product, Poincare | MISSING from this bounded milestone | No such final geometric conclusion is proved by the19 sources; returned OriginalRealization is a genuine new Morse source colimit homeomorphic to the same W, not a product interval or cancellation theorem. Formal scoped validation is separate from human-expert certification of all original Freedman correspondences. |

## Source and semantic checks

Every reviewed source is copied from its exact frozen Git blob, with identity checked again before freeze. Original source proofs are never edited. The actual original OriginalRealization record was read to check unchanged exhaustion/control fields and genuinely dependent realization/point/ends/closed_stages fields. The original existing GeneratorRadiusChange/GeneratorFilledRadiusChange contracts were read to verify that parent OUTER marking is truly fixed and the shrink is an actual quotient comparison. The finite one-kink comparison/bidisk boundary result is an existing predecessor, not a new desired pair premise or a cyclic call to this coface transport.

Empty critical-point families remain valid actual finite source cases; no index2/index3 critical-point existence is fabricated by universal quantification. The actual M/p terminal has a real original point and nonempty cap in OriginalRealization. Normal-product nonvacuity at existing index2/index3 spheres is retained by explicit zero-section residents, not extrapolated to all dimensions/empty sphere types.

## Validation protocol

A fresh bank compiles exactly these19 new mathematics sources and one joint all-owned gate, reusing the already verified23/324 dependency bank and existing complete namespace union. All five author object prefixes are excluded and all remaining dependency prefixes are checked not to contain a fallback object for any of the19 new module names. No old predecessor/reference/Mathlib source is rebuilt. The gate caches moduleNames, checks all private/generated declarations and all transitive axioms, and rejects owned mathematical axioms, unsafe/partial/implementedBy. Actual commands, source/log SHA256, exit statuses, warnings, declaration count and exact terminal types are bound in verification.json after the run.

All verdicts are bounded to these exact frozen sources. Subsequent author work is neither silently certified nor rejected. No source architecture, project completion percentage, external worker, GUI, account, task queue or public remote is modified by this review.

Actual successful new mathematics source compilation: 72.527s; final combined Audit: 6.74s. No source/build failure occurred in this19-source gate; existing dependency namespace order was retained correctly, and no old source was rebuilt.
