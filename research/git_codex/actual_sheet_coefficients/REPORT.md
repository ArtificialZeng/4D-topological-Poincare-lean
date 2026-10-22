# Actual original-sheet local coefficients

Dispatch: `CX-CODEX4-ACTUAL-SHEET-COEFFICIENTS`, reported root contract
`851e6cb19`. All new work is confined to this exclusive scope. No Git,
model dispatch, push, or foreign-scope write was used. The preceding signed
boundary packet and root sign packet are imported as supplied, with their
source/object/receipt hashes recorded. Host commit identifiers are dispatch
provenance, not claims of a Git check by this author.

## Proved interface

`ActualSheetCoefficientConsumers.lean` exports
`Poincare4D.ActualSheetCoefficients.actualSheetCoefficientFinal`, the conjunction
of the three unchanged frozen targets. Each target also has a separately
compiled consumer spelling its raw quantified type in full.

For the original smooth injective immersions `f g : C(SphereTwo,X)` into the
same actual model `𝓡∂ 4`, CP1 constructs the coefficient at every actual common
image point. The coordinate convention is explicit: choose the actual source
preimages, use their source extended charts, use the ambient extended chart at
the first sheet's actual value, and use root's fixed `EuclideanSpace.equiv`
maps to ordered `Fin 2`/`Fin 4` real coordinates. The second derivative is
equality-transported into the first sheet's actual tangent fiber before taking
the common ambient chart coordinates. `secondSheetDerivative_eq_first` proves
that this is the genuine second chart derivative at the same meeting.

`meeting_difference_invertible` transports the original injective derivatives
and complementary ranges through actual continuous linear equivalences. It
then uses DS089's paired derivative equivalence to prove invertibility of
`A.coprod (-B)`. Neither invertibility nor a desired sign is an extra raw
assumption. No norm or manifold structure is invented on a working component.

`originalSheetGerm_hasFDerivAt` identifies the represented derivative with the
ordinary derivative of the original sheet written in its actual extended
charts. The standard source sphere model is boundaryless; the ambient model
remains `𝓡∂ 4`, with no ambient `Boundaryless` input or instance. Root's
`actualEuclideanMeetingCoefficient` and
`euclideanSheetDifferenceTarget_holds` are applied to these genuine sheet
germs. This proves the actual difference map vanishes at the actual meeting,
its derivative matrix is `[A,-B]`, its determinant sign equals the computed
coefficient, and that coefficient is `1` or `-1`. Injectivity proves independence
of the chosen source preimage witnesses. An explicit additional theorem,
`originalMeeting_difference_determinant`, uses root's
`jointMatrix_neg_second_det` to identify the actual difference determinant
with the `[A,B]` determinant.

## Coordinate changes and boundary construction

`actualCoordinateChangeTarget_holds` uses actual smooth maps `s`, `t`, and `c`
at their actual source/ambient points, actual source-point agreements, and
their actual `fderiv` Jacobians. The chain rule proves both transformed sheet
derivatives. Continuous linear coordinate conversions and matrix composition
identify those matrices with `C*A*P` and `C*B*Q`. Root's
`localSign_ambient_pos` and `localSign_sources_pos` give invariance under the
explicit positive determinant hypotheses. No determinant algebra is reproved.
This is a law for actual local germs; it does not construct a global oriented
atlas, prove that arbitrary chart changes have positive determinant, or identify
the resulting coefficient with a global geometric intersection convention.

`computedCoefficientBoundaryTarget_holds` derives the ±1 property internally
from the original-sheet theorem and calls the SAME previous
`transverseSmoothSignedBoundaryTarget_holds`. Its raw hypothesis is exactly
the zero finite sum of `Finsupp.single (actualIntersectionLabel W x)` weighted
by `actualSheetCoefficient f g x`. There is no arbitrary sign-function or
matching argument in this new consumer. The actual whiskered labels and fixed
original sheet whiskers are retained. The finite sum's `Fintype` is supplied
locally by the actual finite common image, so the empty case is included.

The resulting matching preserves actual labels and reverses computed
coefficients. The conclusion retains unique positive representatives, the
same lifted regular smooth constituent arcs, exact continuous disk fillings,
disjoint whole boundary-circle ranges, and independent corner velocities in
the equality-certified actual endpoint tangent fibers. It does not turn those
continuous disks into smooth, immersed, framed, embedded, or disjoint disks.

## Verification and preservation

`CP1.json`, `CP2.json`, and `CP3.json` record consecutive real compiled
checkpoints. CP1 audits ALL44, CP2 audits ALL56, and CP3 audits ALL63, including 17
generated declarations (zero private declarations). `verification.json` records
the counts directly from the final gate log. There are 14 successful final
module builds and three preserved failed attempts, with no watchdog kill. All three frozen
targets were compiled before their corresponding implementation and remain
byte-identical to their freeze records.

The official Lean 4.35.0 Release binary is pinned in
`environment/toolchain.json`. Every attempt has a source snapshot, streaming
log, environment snapshot, SHA-bound receipt, and watchdog result. Failed
attempts are retained, including the explicit extensionality correction,
continuous-linear/linear-map composition correction, and final `let`
reduction correction. The final gate includes every owned logical module,
private/generated declarations, and both earlier audit modules. It rejects
owned axioms, unsafe/partial/implementedBy declarations, and transitive axioms
outside `propext`, `Classical.choice`, and `Quot.sound`. Audit command modules
have zero logical declarations.

`environment/verify_delivery.py` verifies all attempts and final objects,
dependency build order, actual import resolution, literal expanded raw types,
freeze chronology, checkpoints, named imported APIs, the official binary,
and all 77 files in the previous signed-boundary manifest. `MANIFEST.json`
and `MANIFEST.sha256` seal sources, successful and failed build evidence,
objects, environment records, checkpoints, report and handoff. This is author
verification; no independent mathematical review is claimed.

## Honest remaining DAG

1. Compare the chosen local charts with actual global source/ambient
   orientations and the geometric intersection-sign convention.
2. Compare the computed coefficients and actual whiskered labels with the
   original geometric group-ring intersection invariant, and produce its
   actual vanishing in the original working component. The zero sum used here
   remains an explicit substantive hypothesis.
3. Supply whole two-corner collar/rounding (C3's scope) and manifold-relative
   immersion (C2's scope). Neither is duplicated or claimed here.
4. Construct smooth immersed/framed/embedded Whitney disks with the required
   relative framing and disk disjointness; establish the remaining DET and
   Whitney-move geometry.
5. Prove actual geometric cancellation, the same-W product conclusion, and
   the original Freedman/Poincare theorem.

There is no hidden temporary Core input in this packet. The explicit geometric
inputs above are not discharged by naming the local coefficient geometric.
