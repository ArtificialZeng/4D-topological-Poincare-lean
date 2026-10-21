# Actual signed q-axis velocity

Owned scope: `native_cancel_qaxis_signed_velocity`.

The public raw target is `NativeQAxisSignedVelocityTargets.nativeQAxisSignedVelocityTarget`.
It fixes the original capped five-model W, original D/F, smooth g, original chart/radius/gap conditions and the same canonical full constants C. For every y with N(y)^2 < 3ε, positive part zero and actual lo₂ ≤ g(χq y), it concludes σ * qAxialRate(k,y) < 0 for the literal ORIGINAL DS196 qAxialRate. There is no Good, Boundaryless, nonzero, desired-sign, stay, or escape input. In particular, no axis point is removed by a nonzero premise.

Proof: `NativeQAxisSignedVelocity.nativeQAxisSignedVelocityTarget_holds`.

Provenance: source-port of the signed-axis argument in stable435 `Cancellation/Flow/CancelFlowQ.lean` 994–1061. The Boundaryless reference theorem is not imported or instantiated. The actual orientation/stay and selected-axis zero-transverse ingredients reuse the existing native q-axis geometry and the signed subproof already used in `native_qaxis_nonzero`. The rate definition is imported unchanged from original DS196 Target through the independently completed same-field three-rate recovery. The failed DeepSeek DS196 main is excluded by the audit.

The proof explicitly eliminates the transverse contribution using posPart=0, including at the origin. It derives strict negativity separately for negative, zero and positive signed axial coordinate. On the positive branch the geometric level premise yields ψq + middle ψ = 1; actual orientation and ζ=0 yield the correct middle reversal weight. The final strict inequality is the existing real `axis_ineq_q`, rather than a deduction of sign from field nonzero.

This scope does not prove qRegion exit, whole q-ball exit, Good, whole-strip escape, cancellation, product, DET, or the original theorem. DS197 strict q-positive coefficient is a separate producer and is not duplicated here.

All actual attempts are preserved under `build/` with compiler commands, cwd, start/finish timestamps, source snapshots and before/after hashes. Only the owned target, proof and audit are compiled; no old library module is rebuilt. `SOURCE_PINS.json` records only the direct source provenance read for this task.
