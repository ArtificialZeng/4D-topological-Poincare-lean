# Actual all-stratum common-cut simultaneous attachment

This closes the local finite geometric producer after `common_end_cut_producer`
(commit f4ec49bc), on the **original** `JointFamily F`, capped cylinder, functions,
selected charts and boxes. It does not establish the entire-upper comparison.

## Proved results

1. `exists_cutFamily F c ε hε` constructs, without additional hypotheses, one
   positive δ < ε for **every** original interior/bottom/top critical point at c.
   A dummy ε bound also handles an empty c-fiber. All varying indices, repeated
   values and full disk/time parameters are kept. There is no equality assumed
   between old individual chart heights.
2. `InteriorCommonCut` takes the zero-time slice of the explicitly proved old-box
   reparameterization. It proves closed embedding, the exact original g formula,
   arbitrary prescribed band control and complete attaching-face lower preimage.
   Thus interior cells are genuinely normalized to the same δ as both end strata.
3. `AllStrataCells` realizes every reparameterized whole cell in its original box
   and proves `g(cell) ≤ c−δ ↔ onFace cell`. All cell images stay in (c−ε,c+ε).
4. `AllStrataAdjunction` uses the actual `JointFamily` separation: within each
   stratum and across all three strata. It proves injectivity and continuity of
   the full finite dependent-sigma cell map, and constructs the simultaneous
   full-face quotient homeomorphism **onto the literal original lower-plus-cells
   union**. The original lower and every cell have their exact point formulas.
5. `AllStrataEndTrace` proves every original critical center retained, interior
   cell images disjoint from both ends, bottom cell membership in the original
   bottom iff source inward time is zero, the analogous top fact, and exclusion
   from the opposite end. The quotient's exact bottom/top traces each include
   the original lower trace **and the corresponding new zero-time half-cell
   faces**. In particular no old false “all end points were already lower”
   condition is introduced.
6. `AllStrataCriticalComplement` proves the total cell map is a closed embedding,
   hence has open image complement. From the explicit `IsolatedBand` data, it
   proves every original critical point on all three strata in the band lies in
   the actual constructed cell union, and therefore all three restrictions are
   regular off these cells. This is a concrete first input for the next native
   rounding/flow construction; it does not assume a removed critical neighborhood.

`IsolatedBand` is the actual same-value isolation premise for the complement
result; construction of such ordered bands is the separate DS067 task. It is
not needed for the unconditional common-cut family and literal-union quotient.
This scope does not re-prove ordered bands or distinct-value recursion.

## Exact remaining comparison and source consumption

`WholeUpperComparisonContract.lean` states `T.WholeUpperComparison η`, a
**presently unproduced** homeomorphism from that exact literal union to the
**entire original** `{z | g z ≤ c+η}`, preserving each actual end in both
directions and fixing a whole deep original sublevel below c−δ. The module proves
its conditional consumer: compose with the actual quotient homeomorphism to
obtain the exact entire-upper attachment, full new end traces, deep fixedness
and inverse-deep formula. Typechecking this contract is not counted as proving
that comparison exists.

The old actual source `proper_joint_handles/resume-011/ClusterEntireUpperAttachment`
requires the `resume-010/ActualClusterScales` bottom/top regularity across the
whole critical band. It cannot be consumed at an end-critical value. Its
`NativeClusterSuspension` and `ClusterCompleteFlow` do provide the downstream
native compact suspension/ODE machinery: once a correct end-aware rounded
family and its normalized tangent-ends field are proved, do **not** rebuild that
integration theory.

The next genuinely missing producer is local end rounding, not global ODE:
construct a smooth rounded function/family in the originally selected bottom
and top boxes (four-dimensional Morse rounding plus the inward normal), equal
to the original comparison function off those boxes; prove for the full
parameter interval that its zero strip is regular for both the ambient function
and each end restriction, while retaining a deep fixed region. Then identify
the rounded sublevel with the simultaneous half-cell quotient and use the
existing compact suspension machine. The new `regular_off_cells` theorem covers
the original complement; it **does not** prove this new family's regularity
inside the rounded boxes. A generic unit-descent field on the original whole
critical band would be false; the critical cells must first be absorbed by the
new rounded geometry.

Mathematical provenance: explicit original normal forms in
`ClosedHandleRealization.lean` and `BentHalfHandle.lean`; actual three-stratum
separation in `JointHandleSeparation.lean`; literal quotient realization via
`DifferentialGeometry.Topology.Attachment.Union`. The final target is Freedman
(1982), §10/Theorem 10.3, printed pp.435–439. No claim is made that that paper
states the exact new parameter formula as a standalone lemma.

## Validation

Official Lean 4.35.0 compiled seven new mathematical modules and Audit with exit
0 and zero warnings. Audit enumerates every declaration owned by those seven
modules (160 total, including private/generated names and instances), rejects
nonstandard axioms, unsafe/partial definitions, `implementedBy` substitutions
and custom axioms, and passes. Only `propext`, `Classical.choice`, `Quot.sound`
occur. `verification.json` binds final source hashes and actual command logs.
All previous failed local attempts are retained; only the latest receipt for
the final source is the success receipt. No old library was rebuilt or changed.
Independent semantic acceptance, global proper cancellation, DET and original
Poincaré remain distinct outstanding obligations.

Reproduce the scoped build:

```
python3 research/git_codex/all_strata_common_cut_attachment/compile.py InteriorCommonCut AllStrataCutFamily AllStrataCells AllStrataAdjunction AllStrataEndTrace AllStrataCriticalComplement WholeUpperComparisonContract Audit
```
