# CX-GLOBAL-SCALAR-NORMAL-INTERVAL-CONTROL

Author-compiled scalar interval-control candidate on the actual whole relative handle critical path. It is not a claim that the W-valued whole handle, handle exchange, or original Freedman theorem is complete. Root owns Git commits and milestone acceptance.

The terminal theorem is `Poincare4D.GlobalScalarNormalIntervalControl.exists_global_scalar_normal_interval_control`. Its only inputs are a real function h, `ContDiff ℝ ∞ h`, `deriv h 0 < 0`, and `0 < deriv h 1`.

It obtains exactly one k from `exists_global_scalar_normal_monotone_splice` at predecessor proof commit `33655d3cd9c4d9b974b15637e2bdf55114bdda08`, and never modifies k or creates new cutoffs. It internally shrinks only the positive normal width η. The whole zero-normal axis, middle band and off-support identities, positive time derivative, strict fiber monotonicity, and both original endpoint height equations remain valid at this smaller width.

The new conclusions are actual output bounds: for every `t ∈ Icc 0 1` and `ν ∈ Icc 0 η`, `k (t,ν) ∈ Icc 0 1`; for `ν ∈ Ioc 0 η`, the value is in `Ioo 0 1`, including when t is an endpoint. These are not assumed as certificates. The existing signed-height monotonicity producer is imported directly. Continuity and the axis identity keep endpoint outputs inside those height-monotonicity neighborhoods; the exact height equations and the sign of ν yield inward endpoint bounds. The predecessor's strict fiber order propagates these to the whole interval.

`ScalarNormalSquare η` is literally `unitInterval × Icc 0 η`. The defined `squareRetiming hbound` sends `(t,ν)` to `(k(t,ν),ν)` in that same square. The terminal theorem constructs it as an actual `IsClosedEmbedding`, records both coordinate equations, and proves every ν=0 point is fixed. The embedding follows from continuity, strict fiber injectivity and compactness of the true square; no global diffeomorphism is claimed.

Validation: official Lean 4.35.0. Run `python3 build.py GlobalScalarNormalIntervalControl Audit` from this folder. The proof passes warning-free in `build/GlobalScalarNormalIntervalControl-002.json`. `build/Audit-001.json` passes the one all-owned transitive audit: all six declarations, including two generated declarations, use only `propext`, `Classical.choice`, and `Quot.sound`. The audit rejects owned axioms, unsafe/partial declarations and implementedBy. No sorry/admit shortcut is present. The initial failed elaboration attempt is retained. No dependency was rebuilt.

The successful receipt hashes, current source hashes and environment/build-driver bindings are in `successful-receipts.json` and `source-manifest.json`. `host-files.txt` lists exactly the owned host files, excluding objects/caches. An independent read-only semantic check found no gap; it did not repeat a build or assert formal project acceptance.

Remaining parent work includes the actual W-valued whole map and native ambient extension, retained middle avoidance, exact full retained intersection, finite separation and the handle exchange effect. This module closes scalar interval range control and the scalar parameter embedding only.
