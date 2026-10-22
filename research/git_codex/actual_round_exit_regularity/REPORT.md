# Actual round exit regularity

Author proof candidate; independent semantic review pending.

`roundExitRegularityTarget_holds` proves the frozen target, and
`actual_fixed_round_exit_regularity` is its literal expanded raw consumer.
For the SAME original ProtectedGenericDisk B and SAME actual round source alpha,
q = -Complex.I lies on the unit sphere, is outside
`roundCorners ∪ Prod.fst '' selfPairs δ (closedBall 0 1)`, has injective
`mfderiv IPlane JFour δ q`, and satisfies
`∀ w ∈ closedBall 0 1, δ w = δ q → w = q`, where δ is exactly
`roundDiskMap B.beta alpha`. No replacement disk or new source is produced.

The stronger actual-B theorem `actual_round_boundary_regularity` proves all
three conclusions at every noncorner point of the unit sphere.
`source_sphere_frontier` uses the actual round-lens homeomorphism and its
interior iff to prove that EVERY sphere point maps to the original lens
frontier. Membership in the lens implies membership in its closure directly,
so no additional closedness premise is needed. `round_boundary_unique` then
uses B.boundary_clean and the source's genuine injectivity on the entire
closed disk. Actual self-pair projection membership contradicts this whole-disk
uniqueness, proving avoidance of the exception set. Native rank follows by
`round_disk_derivative`, B.rank at the actual source point and
`round_source_rank`. The fixed q facts are reused from the proved exit-germ
`lower_exit_sphere` and `lower_exit_not_corner`.

The raw inputs are the original B and alpha's actual smoothness away from
corners, equality with the literal formula on the closed disk and native
source rank there. Successful q-cleanliness, whole-disk uniqueness, exit
transversality, StartData, ExitData and an embedded disk are not input premises.
The actual round-lens homeomorphism is supplied internally by its existing
producer. The final result leaves no additional q regularity or q exception
avoidance obligation beyond those original source hypotheses.

Official Lean 4.35 Target001/Core001/Main001/Raw001/Audit001 all succeeded,
with zero warnings and zero failed attempts in this scope. The all-owned
audit passed ALL8/std3/safety, private0/generated1. Exact receipts are recorded
in VERIFICATION.json. The frozen target is
unchanged. All local build attempts, source snapshots and output logs are
retained; SOURCE_PINS.json identifies the reused geometry, differential,
original preparation and exit-germ modules. No dependency bank was rebuilt.

This supplies the fixed q nonexception/rank/unique-preimage facts for the
surrounding Position/finite-clearing assembly. It does not construct ExitData,
perform clearing, establish an embedded disk or geometric dual, prove DET,
or complete the original Freedman theorem. No Git index change is made during
author proof development.
