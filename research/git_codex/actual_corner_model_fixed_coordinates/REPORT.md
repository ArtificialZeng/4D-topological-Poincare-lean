# Actual corner models in fixed coordinates

**Author-compiled: 3 mathematical modules / ALL56 standard-three/safety PASS.** These are actual global coordinate homeomorphisms and chart precompositions, not a cardinality argument, a desired-equivalence assumption, smooth rounding, a global collar or handle exchange.

## The real actual partition and coordinate maps

Namespace `Poincare4D.ActualCornerModelFixedCoordinates`. `slotPartition f hf` constructs a real bijection `Active ⊕ Inactive f ≃ S`, using the given injective slot map and its actual complement, with explicit inl/inr equations. In the original geometry, `S=Fin4`, `f=activeSlot r z₀`, and the already proved `ActiveFoot.active_slot_injective r hr z₀` supplies injectivity from the positive actual radius. No equation of dimensions or unproved finite-equivalence input substitutes for that bijection.

`slotPack` is the actual continuous reindexing homeomorphism constructed by sumArrowHomeomorphProdArrow and piCongrLeft. Its active and inactive value equations are proved. There is no reimplementation of signed affine coordinates or finite min/max straightening.

`cornerToFixed` maps the ACTUAL `CornerParameters r z₀ = (ℝ×(Active→ℝ))×(InactiveSlots→ℝ)` to `FixedRealModel = ℝ×(Fin4→ℝ)`. The pre-existing cut is still the exact first scalar. If the roof is inactive, its coordinate3 equals the true inactiveClock value, in both directions. All other actual slot labels are transported by the actual partition.

`boundaryCornerToFixed` restricts that genuine map to the physical-clock-nonnegative subtype and uses the already proved boundaryPackHomeomorph inverse. Its actual target is `FixedBoundaryModel = (ℝ×(Fin3→ℝ))×Ici0`. It preserves BOTH the cut value and true physical clock value exactly, in both directions. This is not an identification of a native interval with ℝ, and it does not call the closed-halfspace subtype an open set in Real5.

## Free-face actual selected cut

`swapAxis i` is an explicit self-inverse continuous coordinate swap on ℝ×(Fin4→ℝ): the chosen normal slot becomes the first scalar, while the old axis is written into that normal slot and every other normal slot is unchanged. Its left/right inverse and forward/inverse continuity are fields of the actual homeomorphism.

For ANY actual selected `a : Active r z₀`, `freeFaceToFixed` first reindexes the actual active/inactive data, then swaps the cut at that VERY a into the first scalar. It does not replace the selected a by an unrelated reference element or rerun a convex straightening map. If the roof is inactive, `activeSlot a ≠3` is derived from the existing clock_not_in_range theorem. Hence the real clock slot is untouched. `boundaryFreeFaceToFixed` therefore restricts to the true physical nonnegative-clock subtype and produces the same fixed boundary model, with proved forward/inverse cut and clock equations.

All four main maps are actual Homeomorph values with certified double inverses and continuity. Positive radius is the original slot-injectivity premise; no Nonempty Active instance is added for corners, and a free-face map receives the actual a already produced by its geometric chart. The boundary maps take the actual roof-inactive proof required by the existing source model. These are geometric source conditions, not desired equivalence certificates.

## Real chart consumers

`changeSource h φ = h.symm.toOpenPartialHomeomorph.trans φ` genuinely precomposes the chart with the produced inverse homeomorphism. Its actual forward map, inverse, source membership and exact unchanged target are proved.

The four consumers `fixedCornerChart_cut`, `fixedBoundaryCornerChart_laws`, `fixedFreeFaceChart_cut` and `fixedBoundaryFreeFaceChart_laws` preserve the complete existing set-membership cut law on the entire chart source, while expressing it in the fixed first coordinate. The boundary consumers ALSO preserve the complete physical-boundary iff in the true nonnegative factor. Their set/physical predicates and proofs are the existing actual geometric chart contracts, not newly assumed Freedman conclusions. Generic target equality preserves each original center point; changeSource_source/apply also transports original opposite-end avoidance or other source laws without choosing a different chart. Root can instantiate X with the SAME actual W.

The source corner/free-face model still has its actual geometric region cut by ≤0; this packet does not assert that quarter-space corners have been smoothly rounded or that all actual frontier points have been classified and covered.

## Attribution and verification

Author: internal Codex `/root/actual_physical_stage_terminal`, exclusive scope. External Claude and DeepSeek authored none of these new mathematical sources. Fixed imported geometry pins: foot/corner pullback a3742dfdd93bc73a666ac45709f61f4c2feb816a; free-face charts b2237cf80effcc3399c815d20d5e55e67d322c59; actual slot coordinates863428b0eab3100828aaa2afd180910ae8e0df22; immediate original-D physical-stage checkpoint b2baf105a377d3e395aa5183997a275a05007c68. Original mathematical context is Freedman1982 pp440–441, finite tail modification corner charts; topology of reindexing uses existing Mathlib homeomorphism constructions.

Official Lean4.35 successful mathematical receipts: ActualSlotReindexing-002, FreeFaceFixedCoordinates-002, FixedCornerChartConsumers-001. All logs are empty. ONE Audit-001 imports the final three mathematical modules, audits ALL56 declarations, including generated/private names, and passes the standard-three/safety gate with27 critical #print axioms reports. Module counts are22/18/16. There are0 private declarations, 8 internal-flagged declarations and4 extra public-flagged generated congr_simp declarations; the source itself contains44 explicitly named declarations. Do not confuse these different counts.

Only propext, Classical.choice and Quot.sound are permitted transitively. Owned axioms, unsafe, partial and implementedBy are rejected. Final source, log, object and environment hashes match all four successful receipts. No dependency source/object or reference library was rebuilt. Earlier first-attempt diagnostics remain preserved outside the successful manifest: piCongrLeft's constant-family argument required explicit annotation, and the update continuity proof required unfolding function composition. These repairs did not introduce any new mathematical premise.

No Git/Engine mutation or other-scope source edit was performed. This is an author checkpoint; independent milestone semantic acceptance and human-expert original theorem confirmation are not asserted. No original Poincaré completion, actual-W proper product, DET, Whitney move, smooth rounding, global collar or exchange follows from these coordinate maps alone.
