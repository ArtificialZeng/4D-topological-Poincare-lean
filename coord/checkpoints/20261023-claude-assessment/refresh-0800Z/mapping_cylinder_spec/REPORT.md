# CX-ACTUAL-REEMBEDDING-CONTRACT

Status: a source-faithful **necessary topological first-leaf target is frozen and compiled**. Its existence statement is NOT proved. Six elementary consistency facts are proved. This is neither a proof nor a complete Lean specification of Freedman Theorems 4.4 or 5.1. No project completion percentage changes follow from this packet.

## Original source and the corner convention

Source: `research/sources/freedman1982.pdf`, printed p.379, PDF page 23. The original page was rendered and visually read, because its extracted text drops the overline. The displayed source pair is

`p : (overline(∂k − ∂⁻k), ∂(∂⁻k)) → (C, ∂C)`.

The bar covers the boundary difference. This packet therefore defines the positive boundary **literally** as

`closure (FiniteKinkBoundary.boundarySet sign \ range (FiniteCorrectedOuterMark.correctedMark sign))`.

It does not silently substitute “boundary minus relative interior”. The closure is taken in the actual quotient block; the already proved physical boundary is closed, and the new `positiveBoundary_subset_boundary` verifies containment. The attaching corner identity

`positiveBoundary sign ∩ negativeFace sign = correctedMark sign '' torusBoundary n`

is an explicit output in the still-unproved presentation. It has NOT been inferred merely from the informal phrase “relative boundary”. This preserves the full torus edge, rather than deleting it.

The same paragraph says that attaching another kinky handle gives `J = C ∪ C₁ ∪ mapping cylinder of ∂C₁`. The multi-stage spines on p.385 explicitly include those connecting cylinders. Just taking the union of the immersed core images is not that construction.

## Exact Lean objects and frozen target

`source/ReembeddingCoreTarget.lean`:

- `Block sign` is the existing `FiniteKinkPlumbing.Space sign`.
- `ActualCore sign` is the range subtype of the existing actual `FiniteKinkCore.coreDisk sign`.
- `negativeFace sign` is the entire existing corrected solid-torus image.
- `positiveBoundary sign` is the literal closure above.
- `coreBoundary sign` is the actual marked core circle with normal coordinate zero.
- `BlockMappingCylinderPresentation sign` asks for a continuous projection `p` and a homeomorphism `MappingCylinder p ≃ₜ Block sign`.
- Both the entire core and entire positive boundary are fixed **pointwise** by that homeomorphism, through the actual mapping-cylinder inclusions.
- The common edge maps into the actual core boundary.
- The whole mapping-cylinder portion over the common edge, including its zero end, maps onto the **entire** original negative face.

The unproved proposition is

`Poincare4D.ActualReembeddingContract.actualBlockMappingCylinderTarget`.

There are no geometric existence premises: it quantifies over every finite signed kink block, including zero kinks. No capped window, abstract ball, recognition result, or successful reembedding is supplied as an input. The presentation is an **output type**. The raw consumer visibly retains this unproved proposition as its first premise; the gate checks that fact mechanically.

The target is only the topological part of the p.379 assertion. It does not encode piecewise smoothness, nor assert that any current smooth structure realizes the requested presentation.

## Actually proved in this packet

In `ReembeddingCoreConsistency.lean`, the following declarations compile without new premises:

1. `negativeFace_eq_raw`: the corrected and raw entire attaching-face images coincide.
2. `negativeFace_subset_boundary`: that entire face lies in the original physical boundary.
3. `positiveBoundary_subset_boundary`: the literal positive-boundary closure remains in that boundary.
4. `coreBoundary_subset_core`: the corrected marked core circle lies in the same actual core-disk image.
5. `isCompact_negativeFace`.
6. `isCompact_positiveBoundary`.

These calibrate the target's real objects. They do not supply the missing mapping-cylinder homeomorphism. The existing `FiniteKinkRetraction.strongDeformationRetractActualCore` is an earlier supplier, not a new result here and not a replacement for this homeomorphism.

## Actual consumer / first remaining proof obligation

B's separate `actual_corrected_infinite_casson/CorrectedFiniteStagesTarget.lean` now defines `Stage T n` from original corrected edge relations restricted to levels `0..n`. Its `stageBlock` maps each original block into the real uncapped finite tower. Thus printed six stages correspond to `Stage T 5`, seven to `Stage T 6`, thirteen to `Stage T 12`.

This packet does not redefine that carrier or duplicate its relation/embedding proofs. The next geometric producer must first prove `actualBlockMappingCylinderTarget` on the original blocks. Then it must use the actual parent attaching-circle coordinates on each positive boundary and the **same** projection/cylinder realization to place each connecting mapping cylinder inside the parent. That is the missing literal `C_{a-b}` construction consumed by 4.4's low-spine preservation and complement map.

Potential proof material already available, not a claim of success: `FiniteKinkRetraction.homotopyFun` is continuous and descends through all original ports; its zero and one-time laws, `homotopyFun_outerMark`, and the local/outside formulas are proved. Its time-one restriction gives a candidate core projection, and time reversal gives a candidate cylinder realization. **Its induced cylinder map has not been proved injective, surjective or compatible with the exact positive-face corner**, so one may not call that candidate a homeomorphism.

Existing `FiniteChildrenCylinderComparison` compares an attachment mapping cylinder with a child adjunction; it is useful infrastructure but does not prove this physical-boundary-to-core presentation.

## Reembedding/control DAG and unclosed leaves

1. **Actual uncapped finite quotient**: B's separate current producer. No terminal filled windows.
2. **Actual single-block relative mapping cylinder**: the newly frozen first leaf; existence open in the library.
3. **Actual multi-stage connecting spine and physical boundary**: build from 1 and 2, retaining zero-framed full attachments. The prior raw-tube contract alone does not certify zero framing.
4. **Smooth/piecewise-smooth geometric realization on those same carriers**: required by the paper, not supplied by a mere TOP atlas or an SDR.
5. **4.4** (p.386; proof pp.391–392): for each original six-stage tower, an embedded seven-stage tower inside it, same full negative face, exact old/new boundary intersection, same first-three spine, actual complement-inclusion π₁ isomorphism. The new tree's branching must be allowed to differ. Not the existing external successor inclusion.
6. **4.5** (pp.392–393): the corresponding thirteen-stage tower. Its proof iterates the relevant shifted six-to-seven step seven times; the stage count is not twelve.
7. **5.1 controlled iteration** (pp.393–397): actual Shapiro–Bing compactification from the ramified Whitehead/ends construction, first **four** spines retained, relative smooth embedding. First-four preservation is not a logical consequence of only the printed first-three clauses. The proof puts upper six-stage components in pairwise disjoint closed four-balls of diameter below the successive bounds, using ambient diffeomorphisms fixed on the entire boundary.
8. **Limit/compactification and actual Casson standardness**: the finite control must produce the exact limit and its map. Existing finite boundary depth-design does not supply it.

The corresponding exact pages, extracted text ranges, existing modules and non-equivalences are in `SOURCE_MAP.md`. No result here closes arbitrary Casson standardness, DET, Whitney embedding, or actual 2/3 handle cancellation.

## Validation scope

Only the new owned modules are compiled. Supplier source is not changed or rebuilt. Failed attempts remain in `build/`. The owned audit checks transitive axioms, generated/private declarations, unsafe/partial/implementedBy declarations, and that the raw consumer still assumes the explicitly unproved target. See `VERIFICATION.json` for actual receipts. Compilation of a proposition definition is not a proof of that proposition.
