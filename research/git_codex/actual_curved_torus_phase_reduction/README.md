# Actual curved-torus phase reduction

Task: `CX-CURVED-TORUS-PHASE-REDUCTION-20261101`.

This author packet proves three exact frozen targets from the actual root
curved-torus incidence and the existing cutoff/frequency model. The raw source
is immutable at `b2a94e2209ae0479dfb243b881fcc76646711b6f`.

For `chi(v) = ClosedBoundaryTwistPatch.cutoff v`, define
`A = chi(v) Im(z)` and `B = chi(v) (-Im(z)/2 + v (1-Re(z)))`. The actual
rescaled equations are

```
(1 + chi(v) (Re(z)-1),
 2 (Re(beta) A + Im(beta) B) + epsilon v (A^2+B^2)).
```

`actual_curved_phase_physical` states that for the same original chart, room,
insertion data, integer frequency and its actual positive epsilon, the new cap
lies in the curved chart torus on the whole native rectangle exactly when
`v=0` or these rescaled equations vanish at `z=Circle.exp(angle_m m u)`.
The actual root physical incidence theorem is supplied internally.

`actual_curved_phase_unique_zero` proves, for `norm beta=1`, `beta.re=0`, and
`v in [0,2]`, that at epsilon zero the independent unit-circle phase has the
unique root `(Circle.exp(pi/2),1/2)`. The argument includes `v=0`.

`actual_curved_phase_jet` proves the real lift is infinitely smooth and agrees
exactly with the circle-phase equations. At epsilon zero and `(pi/2,1/2)` its
actual Frechet derivative sends `(a,b)` to
`(-a, beta.im*a + 2*beta.im*b)`. Its determinant is `-2*beta.im`, which is
nonzero under the same beta assumptions. `phaseLift_joint_smooth` additionally
provides true joint smoothness in epsilon and the two real variables.

This packet supplies prerequisites for a later parameter implicit-function
and compact-exclusion argument. It does not prove a common small epsilon,
all-frequency physical intersection counts, an independent Whitney framing,
integer zero, DET/Casson, or the original theorem. It does not introduce a
global inverse for the circle exponential or relabel flat added points as
curved-torus intersections.

See `REPORT.md`, `VERIFICATION.json`, and `HANDOFF.md` for actual build,
dependency, failure-history, provenance and release details. Author compilation
and mechanical gates are separate from independent semantic acceptance.
