# Actual fixed-sphere mixed-triple Sard step

Status: **local proof compiled; finite/global successor remains open**. This packet proves the frozen `fixedMixedTriplePatchTarget`, not the frozen `fixedSheetMixedTripleExclusionTarget` or the original `originalRelativeMixedPositionTarget`.

The same smooth disk `d : ℂ → X` is perturbed and the same smooth sphere `g : CellBoundary 3 → X` is fixed. The ambient space is the original native smooth four-manifold, with `T2Space` and `IsManifold JFour ∞ X`; no `Boundaryless` instance is introduced. The source is the actual product `ℂ × ℂ × CellBoundary 3`, with tangent model `ℂ × ℂ × EuclideanSpace ℝ (Fin 2)`. The new difference map is literally

```
q ↦ ![e (d q.1) - e (g q.2.2), e (d q.2.1) - e (g q.2.2)]
```

Its derivative has real source dimension 6 and target dimension 8. The existing genuine Sard theorem supplies arbitrarily small regular values on a genuine partial chart of this mixed source. Such a regular value has no preimage. This does not identify the sphere with a third copy of the disk.

## Compiled API

- `import MixedTripleSard`: `Poincare4D.ActualMixedTripleExclusion.exists_small_avoiding_mixed_triple_difference`.
- `import MixedTripleCompact`: `exists_old_no_mixed_triples_parameter_neighborhood`.
- `import MixedTriplePatch`: `fixedMixedTriplePatchTarget_holds`.
- `import MixedTripleConsumer`: literal expanded `actual_fixed_mixed_triple_patch` and `unique_disk_preimage_at_fixed_sheet`.

The local target takes an actual ambient chart `e`, mixed-source chart `a`, actual smooth compact bumps `ρ,η` with disjoint support inside the allowed region, the four plateau equalities at the two disk parameters, and membership of both disk values and the fixed sphere value in `e.source` on an open region `W`. It also takes an old compact mixed-triple-free region `L` and any open parameter gate `G` containing zero. Its conclusion constructs `p ∈ G` of arbitrarily small norm and the literal sum patch

```
β z = e.patchMap d (fun z => e (d z) - ρ z • p 0 - η z • p 1) z
```

with global smoothness, actual compact relative radial homotopy/source germs (`RelativeReplacement d β U`), and no mixed triples on `L ∪ (W ∩ a.source)`. The old-region property is retained through the closed threefold diagonal in the same `X³` and a compact parameter tube. The gate is not a successful-parameter premise: the local theorem constructs a parameter in every such gate. Its current-map hypotheses do not require the center to remain a coincidence after previous steps.

`unique_disk_preimage_at_fixed_sheet` supplies exactly the uniqueness clause needed by `originalInteriorSheetPosition` once global mixed-triple absence is proved. Self-transversality and disk–sphere transversality alone do not give that clause.

## Exact original consumer and interface boundary

The original full target is unchanged at
`../actual_native_dual_clearing_next_spec/source/OriginalMixedPositionTarget.lean`.
It fixes original `A,E,W,F,N,B`, the selected first sphere `normalSlice O T a`, and both matched arcs. It asks for a new complete `ProtectedGenericDisk` preserving the prescribed whole collar, with finite interior mixed intersections, actual complementary native tangent ranges, and uniqueness of the disk preimage at every mixed hit. This packet does not construct that disk.

The frozen finite successor in `source/MixedTripleTarget.lean` has actual original `d,g,S,C,U`, original rank/interiority/self-transversality, old no-self-triples, old mixed transversality on `C × sphere`, and the geometric condition that both disk parameters of every OLD mixed triple belong to `U`. It asks for a relative smooth replacement retaining these old properties and removing ALL mixed triples on `S`. This is a precise **unproved intermediate goal**, not an original `B` producer and not an audit substitute. The old movability condition is not final avoidance; it must be derived for the actual disk being perturbed.

The compiled `fixedSheetPreparationTarget_holds` in `../actual_fixed_sheet_finite_preparation/source/FixedSheetPreparationMain.lean` does not itself output `boundary_clean`, no self-triples, or a new `ProtectedGenericDisk`. Therefore one cannot apply that theorem and silently reuse the original `B.boundary_clean` for its new map. Original collar isolation plus retained boundary cleanliness can give two-disk movability; the boundary-clean retention bridge/common parameter ball remains the responsibility of the full assembly. An alternative order must explicitly retain no mixed triples through subsequent mixed-transversality perturbations.

## Minimal remaining finite construction

1. From actual old mixed triples, build genuine two-disk bump packets. At `d x=d y=g q`, `x≠y`, both `x,y∈U`, choose disjoint compact source neighborhoods and the native interior chart at `d x`. Choose an actual mixed-source chart at `(x,y,q)`, shrink to precompact open buffers and compact cores, and keep fixed `g` in the same ambient chart. Use a compact source buffer containing both bump supports and both disk projections of the closed mixed buffer. The old self-pair compactness times the compact sphere, intersected with the closed disk–sphere equality, gives compactness of the old mixed triple set; its finiteness is neither needed nor assumed.
2. Fix all `2n` actual chart/bump coordinates BEFORE selecting a common parameter ball and uniform disk near-diagonal separation `ε`. The existing `ActualGenericMasterStability.genericMasterStabilityTarget_holds` retains rank, interiority, all self-transversality, no self-triples, and future charts. Retention of mixed transversality on the compact `C × sphere` and actual boundary cleanliness must be included in that common gate through proved stability, not asserted.
3. The separated mixed region is `(S × S × sphere) ∩ {dist x y ≥ ε}`. It is compact. Remove the union of interiors of the finitely many cores; the resulting compact residual has no OLD mixed triple because the old triples are covered. Use the mixed compact-tube lemma here. Only the two disk parameters need a near-diagonal exclusion; the sphere parameter is a different source.
4. Run the finite two-coordinate chooser with the SAME fixed master family. At each step use `fixedMixedTriplePatchTarget_holds` with old compact residual plus already processed compact cores and the inverse image of the common parameter ball as `G`. Future sphere chart membership comes from the fixed `g`, while future disk chart membership comes from source buffers. This yields no new mixed triples on every processed core and the residual.
5. For a final actual coincidence with distinct disk parameters, the common near-diagonal lemma puts it in the separated region. The cores/residual partition then rules it out. Use the real master radial homotopy. Derive the original unique-preimage clause with `unique_disk_preimage_at_fixed_sheet`, then construct every remaining field of the same prescribed-collar `ProtectedGenericDisk`.

Empty coincidence sets and `n=0` must remain allowed. They require residual stability against newly appearing coincidences; an empty original set alone is not a final avoidance proof.

## Reuse verified by exact source inspection

- `actual_local_triple_exclusion/source/ActualTriplePatchFamily.lean:17,89`: genuine two-bump sum family and relative radial homotopy are directly reused.
- `actual_local_triple_exclusion/source/TripleDifferenceSard.lean:39`: the old Sard idea applies to a third **disk** parameter; its theorem does not have the new mixed-source type. The mixed derivative/dimension proof here is new.
- C2 `actual_triple_patch_step/source/FixedTriplePatchStep.lean:14`: old compact preservation and arbitrary-open-gate construction provided the proof pattern; it cannot be called with a sphere as its third disk parameter.
- `finite_native_patch_family/source/CompactParameterTube.lean:12`: directly reused compact tube theorem, generic in source/target spaces.
- `actual_finite_triple_exclusion/source/TripleMasterAlgebra.lean:13–28,54–87`: `leftIndex`, `rightIndex`, `updateTwo`, tail-zero and prefix algebra, and `two_patch_eq_sum` are reusable. `master_after_two_updates` is tied to old `TripleCoverData` and needs a mixed-packet adapter; no reproof of patch algebra is needed.
- `actual_finite_triple_exclusion/source/FiniteTripleChoice.lean:22`: the old chooser is tied to `Triple`/`TripleCoverData`, so it does not already prove mixed avoidance. Its induction/open-gate construction should be adapted, not replaced by an assumed successful parameter.
- `actual_generic_master_stability/source/GenericMasterStabilityTarget.lean`: already-proved common-ball no-self-triple preservation exists; do not rebuild it.
- DG `Topology/Manifold/TransversePerturbation.lean:97`: genuine chart Sard regular-value supplier.

## Verification and limits

All proof modules, the literal consumer and the exact frozen-type/std3/safety gate use the official Lean 4.35.0 compiler and source-bound receipts. `VERIFICATION.json` records exact counts, warnings, source/object/log hashes and all attempts; `SOURCE_PINS.json` binds only selected actual suppliers, not the whole dependency bank. The single accepted unused-section-variable warning in `MixedTripleSard` is retained. No dependency is rebuilt or modified. Git staging is not authorized yet.

This is an actual local mixed-triple avoidance proof plus a finite successor specification. It proves neither full mixed position, a clean or embedded Whitney disk, algebraic cancellation, framing preservation for a new complete disk, infinite Casson standardness, nor DET. Human semantic certification of the original Freedman theorem is not part of this packet.
