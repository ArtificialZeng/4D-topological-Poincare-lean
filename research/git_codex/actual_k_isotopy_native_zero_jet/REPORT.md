# Actual SAME K isotopy native zero jet

Author-verified exact native analytic theorem. Independent major semantic review
and the parent's uniform room/physical/original-ledger specialization are
separate. The full original Freedman4D theorem is not claimed.

## Exact frozen target and real consumer

Raw freeze commit: `1611c2b3b`; source
`source/KIsotopyNativeTarget.lean` SHA256
`68b53b1ed64c1cec38d9b7adb7dab23527dd49da96c8ace544dd513198e0dbe4`.

Namespace: `Poincare4D.ActualKIsotopyNativeZeroJet`.

`kIsotopyNativeZeroJetTarget_holds : kIsotopyNativeZeroJetTarget` produces
`KIsotopyNativeZeroJet E K J` for the actual original `E`, SAME `K`, and actual
`J : KZeroJetData E K`. Its fields are:

- `joint_smooth`: literal `kIsotopy K.K center` jointly C∞ on
  `univ ×ˢ (ball center J.expanded ×ˢ ball 0 K.radius)`.
- `zero`: exact zero trace for ALL real `t` and `z` in the expanded source ball.
- `invertible`: actual slice `fderiv` at `(z,0)` invertible for ALL those `t,z`.
- `horizontal`: actual slice derivative maps `(a,0)` to `(a,0)`.
- `start`: literal identity at time zero for every `p` globally.
- `finish`: literal SAME `K.K` at time one for every `p` globally.

`actual_k_isotopy_native_zero_jet E K` additionally proves
`∃ J : KZeroJetData E K, Nonempty (KIsotopyNativeZeroJet E K J)` by consuming the
parent's actual `produce_k_zero_jet E K`. Thus the real E/K consumer has no free
zero-jet datum or successful isotopy/embedding/GL2-path premise.

## Proof and preserved geometry

The literal frozen `gaugeTime`, `nonlinearTime`, `radialSource`, `kJetPath`, and
`kIsotopy` are used unchanged. Joint smoothness is a global composition of the
smooth plateau functions, the actual J-supplied smooth normal/shear blocks, and
the actual radial-source membership. No piecewise smoothness premise is used.

For `t ≤ 1/2`, the nonlinear plateau is zero. The actual derivative at zero is
`triangularJet (gaugeTime t • kShear K.K z)
  (kNormal K.K (radialSource center t z))`.
This is a REAL continuous linear map `(a,b) ↦ (a+A b,B b)`; the genuine upper
shear remains present. The actual lower block is the continuous linear
equivalence `(centerNormal E).trans (E.normal radial).symm` by J.normal_formula.
The triangular map is explicitly bijective: solve `b = B.symm y` and
`a = x-A b`, then use `ContinuousLinearEquiv.ofBijective`. Coefficient derivatives
are retained in the general chain rule and vanish exactly because they multiply
the zero normal input at `(z,0)`.

For `t ≥ 1/2`, the gauge plateau is one. The literal jet path equals
`nativeLinear K.K 0`, and the literal isotopy equals
`nativeInterpolation K.K 0 (nonlinearTime t,p)`. The proved
`native_interpolation_jet` gives the SAME full derivative `DK(z,0)`, whose actual
invertibility is supplied by J. Both phases include their common boundary.
Horizontal identity follows from the actual joint smoothness and exact zero
trace. Endpoint zero uses J.center_normal, and endpoint one is literally SAME K.

## Validation and handoff

The parent environment/build wrapper is copied from
`actual_original_full_foot_product_isotopy`, with only this unique scope's
`objects/` prefixed. Official source-bound Lean 4.35.0, autoImplicit=false,
bounded RSS/time. Root suppliers `FootIsotopyTarget-001` and `KZeroJetCore-003`
are rehashed against their actual sources and loaded objects without recompiling
unchanged libraries. Own final successful receipts and exact audit totals are
recorded in `VERIFICATION.json`: five final clean builds, ALL 50 owned/private 0/
generated 11, actual E/K proof closure 31,241, STD3, 41 actual required suppliers,
and one exact unchanged literal raw target.

The audit includes every owned declaration, including generated declarations,
checks only the three permitted foundational axioms, rejects owned axioms,
unsafe/partial/implementedBy declarations, rejects unsafe declarations in the
actual transitive E/K consumer closure, checks exact literal frozen target type,
and requires the actual plateau/radial/coefficient/triangular/native-jet and root
zero-jet producer suppliers. Final builds contain no errors or warnings. Failed
development attempts remain preserved and are not counted as final proofs.

The coordinator can import `KIsotopyNativeMain` and obtain the actual J and native
fields using `actual_k_isotopy_native_zero_jet E K`, or use
`produce_k_isotopy_native_zero_jet E K J` with its SAME J. The completed generic
uniform room scope remains unchanged at proof commit `912a2fb1b`; root owns the
application of that theorem, physical transfer, and original ledger closure.

Only `actual_k_isotopy_native_zero_jet` was edited for this successor task. No
external models, sessions, UI, shared integration state, or other authors' scopes
were changed.
