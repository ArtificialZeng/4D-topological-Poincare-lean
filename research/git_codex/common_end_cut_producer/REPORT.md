# Common original end cut — actual producer

`SharedCommonCut.lean` proves the unaltered
`Poincare4D.HCCommonEndCutContract.CommonEndCutCheckpoint F c` from the
original `JointFamily F`, with no added hypotheses and no changed chart.
The contract is frozen by dependency commit `0a9f69c2446ac4befe7246a6a36cb356064492b8`.

The theorem keeps every same-value original bottom and top critical point,
including repeated values and index extremes. For any prescribed positive ε,
it returns a shared positive δ < ε and actual closed embeddings of the full
standard half-cells inside each originally chosen inward box. The critical
center is in every appropriate image; inward time is zero iff the source time
is zero; the whole image lies in the original g-band (c−ε,c+ε); and the full
preimage of the original lower sublevel at c−δ is exactly the entire attaching
face. No function, chart, half-box or ambient capped cylinder was replaced.

## Actual construction

Put E = the old chart's `handleHeight`, R = its `handleRadius`, e = the
original positive inward extent. A finite minimum over the nonempty sum of
the original bottom/top c-fibers gives one δ smaller than every E/2 and ε.
For each old chart choose independently a positive s ≤ 1 small enough that
`e*s ≤ E` and `R²*s² + e*s < ε`.

The old normal disk and inward time are scaled by s. Multiply the old negative
disk coordinate by

`sqrt ((2*δ + R²*‖s•v‖² + e*s*t) / (2*E + R²*‖s•v‖²))`.

This factor is strictly positive and at most one, so the entire map stays in
the same old parameter box. The normal and time coordinates recover their
inputs; the positive negative-coordinate multiplier then recovers the negative
coordinate. Compactness of the original standard cell yields a closed
embedding into its original parameter space.

The exact original function evaluation is

`c − δ + (δ + (R²*‖s•v‖² + e*s*t)/2) * (1 − ‖u‖²)`.

The coefficient is strictly positive. Thus the full lower preimage is precisely
`‖u‖ = 1`. This works also when index zero makes that face empty. The same
formula gives the band bound and the original center is retained by evaluating
at u=v=t=0.

This is an explicit extension of the already formalized formula in
`BentHalfHandle.lean` (lines 62 and 117), not an invocation of an unproved
boundary handle theorem. The ultimate consumer is the original proper
h-cobordism product input associated with Freedman (1982), §10, Theorem 10.3,
printed pp.435–439; the elementary chart formula is not attributed to a named
unwritten lemma in that paper.

## Verification and exact remaining boundary

Official Lean 4.35.0 compiled all four new modules with zero warnings.
`Audit.lean` queries all 18 explicit owned declarations and reports only
`propext`, `Classical.choice`, `Quot.sound`. Exact source hashes and command
receipts are in `verification.json` and `build/`. Historical failed attempts
are retained; the latest per-module receipt is authoritative for the final
source. Existing object banks were imported read-only, with no old-library
rebuild. Independent semantic acceptance is pending.

The next actual geometric obligation remains a boundary-compatible rounded
comparison from the original whole lower sublevel with the simultaneous actual
end half-cells adjoined, to the **entire original upper** sublevel. It must
include the new end traces (not claim all upper end points already belong to
the lower), original deep fixedness, and comparison on the same g/cylinder.
At values shared also with interior critical points, those interior cells must
be put at the same lower cut and included in that comparison. The theorem here
provides the end geometry and common-cut parameter maps; it does not assert
that this local union is already the whole upper, does not prove global
proper assembly/cancellation, and does not establish DET or original Poincaré.

Reproduce locally:

```
python3 research/git_codex/common_end_cut_producer/compile.py CommonCutParameters LocalCommonCut SharedCommonCut Audit
```
