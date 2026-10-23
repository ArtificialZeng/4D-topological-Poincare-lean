# Actual cleared normal data in the original manifold

Task: `CX-ACTUAL-CLEARING-NORMAL-DATA-PUSHFORWARD` (integration task `b5fe57a28`). This is **author work** by `/root/original_clearing_milestone_review` after its earlier, separately committed independent review ended. It is not an independent review of this new code.

## Proved result

The same map `g` supplied by the original single-disk regular clearing now additionally carries

```lean
∃ A : Set Z, A.Finite ∧
  (∀ x ∉ A, ∀ y, g y = g x → y = x) ∧
  ∀ x ∈ A, DoubleDifferentialData g (g x)
```

All old clearing conclusions are retained for that very same `g`: disjointness from the actual prepared disk interior, relative homotopy, all original boundary preimages fixed, complete boundary fibers and source germs, and a compactly supported proper regular homotopy. No `normalData g` or successful replacement output is introduced as a premise.

Main declarations, namespace `Poincare4D.ActualClearingNormalDataPushforward`:

- `doubleDataPushforwardTarget_holds`: actual double differential data transports along any open embedding.
- `regularDataPushforwardTarget_holds`: actual regular differential data transports along the same open embedding.
- `normalData_openEmbedding`: the very same finite source exceptional set is retained.
- `nativePreparedNormalClearingTarget_holds`: the actual native working-region clearing returns the strengthened conclusion.
- `originalSingleDiskNormalClearingTarget_holds`: the whole original geometric telescope yields that strengthened result for the same producer's `Bnew`, `α`, `δ`, and original sphere.

Four literal expanded raw consumers are in `NormalClearingRaw.lean`.

## Actual mathematical mechanism

For an open embedding `e : Y → X`, compose the existing ambient chart `c` with `he.toOpenPartialHomeomorph e`. Its source is all of `Y`. At every branch parameter, the inverse is applied to the actual point `e (f (a z))`; the library's all-source left-inverse law gives

```lean
branchCoordinates g a (c.trans (he.toOpenPartialHomeomorph e)) =
  branchCoordinates f a c
```

This is a proved global equality, not an unjustified inverse formula off the target. Hence the actual coordinate derivatives and smoothness are identical. Source charts, central values and complete central fibers are preserved by inclusion injectivity. No smoothness of `e`, global homeomorphism or properness of `e` is assumed by this coordinate-data theorem.

The actual clearing proof is replayed with the same inputs and actual finite working region. Unlike its predecessor, it retains `hgp : Position ... gV ...` from `singleDiskRegularClearingTarget_holds`. It then uses `hgp.normal` and the actual open inclusion `V → X` to prove normal data of the exact `g` returned by `original_clearing_pushforward`. It does not infer normal crossings from regular homotopy alone or redo genericity.

The strengthened whole-original main uses the existing original Position producer and genuine original interior maps. The old frozen files are unchanged.

## Validation

`NormalClearingTarget-001` was compiled and frozen before Core. The four raw target comparisons, all owned declarations, transitive standard-three-axiom checks and owned safety checks are in `AuditNormalClearing.lean`. `VERIFICATION.json` gives the actual current successful receipt bindings and counts; `verify_recorded_evidence.py` checks these records without rebuilding old dependencies.

The first audit attempt exposed an audit-comparison issue with independently named universe parameters in the new generic transport declarations. The current gate instantiates both declarations using fresh universe metavariables before comparing inferred types. This changes only the audit comparison, not any theorem or frozen target. The failed audit receipt is preserved. Initial Core compilation had two style warnings for proposition-valued `letI`; using ordinary `let` removed them, and the earlier successful warning receipt is preserved.

## Remaining gaps and exact scope

This theorem carries finite genuine double-point data of the new cleared immersion, not an embedding. It does not assert global preservation of intersections with the second sphere, a geometric dual sphere, the full complement-group conclusion, prescribed framing transport, embedded Whitney disks, DET, Casson standardness, actual handle cancellation or full Poincaré.

`RichBoundaryGeometry` and `ProtectedGenericDisk` remain the original explicit geometric premises. The cleared disk is the same `Bnew` returned by preparation, not a claim that the whole initial `B.beta` remained unchanged. Existing differential-normal-complement consumers can now use the actual new map's finite double-point data; their additional regular-point and geometric-dual hypotheses remain separate obligations.

Final author gate: `AuditNormalClearing-002.json`, exit 0, ALL 18 / PRIVATE 0 / GENERATED 2 / std3 / owned safety. All six current modules compiled with zero final warnings. Recorded-evidence verifier passed 74 checks. Four raw consumers compiled in `NormalClearingRaw-001.json`. Independent semantic review of this strengthened module remains pending.
