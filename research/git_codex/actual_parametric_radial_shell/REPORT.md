# Parametric nonrotating radial shells

Exact task: CX-PARAMETRIC-RADIAL-SHELL-20261101. Exclusive new scope:
`actual_parametric_radial_shell`. Parent hosts all Git commits. Historical
checkpoints and previous completed packets were not changed.

The exact raw `parametricRadialShellTarget` was officially compiled and frozen
before Core at `36cb8f0acffc7ef96fa422e2c882d7ee0a66e506`. Its bytes were left
unchanged. The inherited generic normal-rounding environment was extended only
by this scope's own object prefix; all aliases and the 240-second/8-GiB/8M
finite per-invocation guards were preserved.

## Actual mathematical construction

The input B is any topological parameter type, including the empty type.
The input scale k(b,u) is jointly continuous on B times the original Circle,
with actual numeric positive lower/upper bounds m<=k<=M. The only room is
r0>0 and r0*max(1,M)<R. No successful homeomorphism or inverse is an input.

For each direction u, form the actual existing positive radial parameters
`(a,b,outer)=(r0,r0*k(b,u),R)`. Existing one-dimensional positive radial
collar theorems supply the real radial homeomorphism, its literal radius-swap
inverse and continuity at both moving break points. These old suppliers are
reused unchanged, rather than re-proving real shell algebra.

The new genuine complex-plane lift is

```
radialLift p w = radial(p(direction w),norm w) * direction w.
```

Here multiplication by the radial scalar is real scalar multiplication.
`direction w` is the unit normalization for w!=0 and is set to 1 at w=0.
The radius is always nonnegative, and the actual radius map is strictly
positive for positive radius. Therefore the direction after applying the lift
is literally the same u. This proves that the lift with swapped real radii is
a two-sided inverse. No angular rotation occurs.

The zero-fibre continuity proof is not an assertion about polar coordinates
at the origin. It uses actual uniform inner estimates: the forward inner
radius is r0 and its slope is bounded by M; the inverse inner radius is at
least r0*m and its slope is bounded by 1/m. The norm of each lifted map is
squeezed by a constant times norm(w) near zero, uniformly over the arbitrary
parameter B. Off zero, the actual direction normalization is continuous and
the already proved joint real radial continuity composes with it. This gives
joint continuity of both forward and inverse maps, including the origin and
both shell seams.

## Exact output

The output consists of actual `plane b : complex homeomorph complex` with:

- zero fixed in both directions;
- for 0<=r<=r0, the literal value `(r*k(b,u)) * SAME u`;
- for r0<=r<=R, the literal value
  `[r0*k+(r-r0)/(R-r0)*(R-r0*k)] * SAME u`;
- both forward and inverse equal the identity for norm(w)>=R;
- each whole closedBall(0,R) is preserved in both directions;
- if k(b,u)=1 for all u at a parameter b, that whole plane map is exactly Id.

Whole closed-ball preservation follows from the actual injective map and
exterior identity, not from just matching a boundary image. The shell formula
at r=r0 is explicitly handled; the real supplier handles the r=R seam.

## Public interfaces and genuine consumer

`RadialDirectionCore` exposes `direction`, `direction_continuousAt` away from
zero, `direction_smul_circle`, `norm_smul_direction` and `norm_smul_circle`.
They are public, and root's genuine base-phase consumer can reuse them without
repeating unit-direction proofs. The new complex-plane lift, actual swapped
inverse, ray/norm formulas and closed-ball preservation are in this module.

`RadialShellContinuous` proves joint continuity through the actual zero fibre
and constructs the genuine plane homeomorphism. `RadialShellMain` supplies
`Poincare4D.ActualParametricRadialShell.parametricRadialShellTarget_holds`
with exactly the frozen raw type and all literal formulas.

The designated original consumer is root's
CX-SAME-G-MARKED-RADIAL-GAUGE. It will internally supply actual compact bounds
for k(theta,u)=norm(A_actual(theta)u), with genuine time/base cutoffs. At
v=A_actual(theta)^(-1)w, the inner formula gives
`(norm(w)/norm(v))*v`, which is the existing inverse-normal radialization.
This packet supplies the nonrotating compact radial-shell part, not a second
implementation of the earlier direction-rotating `radialRound` map.

## Validation and remaining limits

Final author status: COMPLETE. Target001 / DirectionCore004 / Continuous003 /
Main002 / Audit001 are all official exit-zero and zero-warning. The gate
reports ALL61/private0/generated17/closure16027/std3, fifteen actual suppliers
and one exact frozen raw target supplied. The source-bound verifier passed.
This bounded packet's progress is 0% to 100%, not the whole theorem's progress.

Official source-bound receipts are in `build/`; all-owned std3/safety,
actual-closure/supplier and exact-raw checks are in `AuditRadialShell`.
`environment/verify_receipts.py` verifies this packet's source, snapshots,
logs, objects, environment and wrapper hashes, and the exact raw Git blob.
`VERIFICATION.json` records final counts. The existing real-collar source,
first effective object and legacy successful receipt are pinned separately.
Those legacy receipts record source hash and success; they do not contain
modern object/snapshot hashes, and no retrospective modern binding or fresh
library rebuild is claimed.

No smoothness at the normal origin is claimed. The possible genuine angular
normal-loop obstruction is retained. Root's actual A bounds and base/time
cutoff consumer are separate from this generic packet. This is not specified
Whitney framing zero, relative standard-block recognition, embedded Whitney/
DET, infinite Casson standardness/controlled shrinking, actual handle
cancellation or the original 4D topological Poincare theorem. Author
compilation and owned validation are distinct from independent semantic review.
