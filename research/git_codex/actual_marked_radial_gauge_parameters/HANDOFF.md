# Exact bounded compiler handoff to root

Task CX-MARKED-RADIAL-GAUGE-PARAMETERS is **not complete**. Root requested an
exact relay after three finite compiler cycles; the author has stopped further
whole-Core attempts and released write ownership. No live author compiler
remains. All source, snapshots, failed receipts, counts and attribution remain.

## Accepted author compilation

- Raw `MarkedRadialParametersTarget-001`: exit zero, std3 printed; frozen
  unchanged at `bcb581de1de27dca701ec8f3d5f2fa7146049b4c`.
- `MarkedRadialParametersScalar-001`: actual exit zero, zero warnings. Contains
  clip continuity, clip bounds, clip=t on [0,1], and exact min/max convex scale
  bounds. It uses direct ordered add/multiply calculations, with no nlinarith
  search. Source/object/receipt binding is checked in PARTIAL_VERIFICATION.json.
- Root existing Geometry001 supplies the real base bump and actual normal
  operator bounds, source fixed `31865f7a72347047c34859976aa53e329a230a02`.
  These were reused, not re-proved.

## Exact remaining compiler state

`MarkedRadialParametersCore-001`, `-002`, and `-003` each reached the unchanged
240-second guard and exited124/TIME_LIMIT. None produced an accepted Core
object. This is not an authentication/quota fault and not evidence of a
mathematical obstruction. `objects/` currently contains only Target and Scalar.

Core002 separated scalar work, used targeted zero-product simplification and
preserved its exact source snapshot. A one-second native sample records deep
Meta.isDefEq/whnf expansion; it is preserved losslessly as
`build/Core002.sample.txt.gz`. The exact source-command hotspot was not proven.

Core003 additionally uses a fully typed constant function `(fun _ :
(real*complex)*Circle => (1:real))`, proves the eventual equality first, and
uses typed constant continuity in both the zero and nonzero branches. It also
contains diagnostic command boundaries. This still reached the same finite
limit. Do not report those source formulas as compiled results. Do not launch
an unchanged fourth whole-Core attempt or increase guards.

`MarkedRadialParametersMain.lean` and `AuditMarkedRadialParameters.lean` are
prepared source only; neither has compiled. The full verifier is also draft
until Core/Main/gate exist. No full parameter producer or full owned gate is
claimed. The raw target and inherited environment remain unchanged.

## Mathematical plan already encoded in source

The exact scale is
`1+clippedTime(t)*base.bump(z)*(norm(A_Dov(direction z)u)-1)`.
The actual bump's support excludes zero, so it vanishes in a genuine
neighborhood of zero. There the scale is identically1, avoiding the false
claim that direction normalization is continuous at zero. Off zero, compose
the public direction continuity with the already proved actual norm-family
continuity. Weight clippedTime*bump lies in [0,1], so the scalar module gives
lower=min(1,m), upper=max(1,M). Initial/support-exterior scale1 and the original
circle formula are source-drafted.

## Suggested exact root relay

Prove a separate generic continuity leaf with **no original Dov types**:
arbitrary continuous `N : Circle*Circle -> real`, a continuous bump on complex
numbers that is locally zero at zero, and the literal expression
`F(t,z,u)=1+clip(t)*bump(z)*(N(direction z,u)-1)`.
Use local eventual equality to1 at zero and actual phase continuity off zero.
Then instantiate once with `N(theta,u)=norm(A_Dov(theta)u)`. This is the same
real consumer and assumes no successful scale; it avoids deep dependent Dov
unification. Root may instead isolate the precise elaboration leaf identified
by stronger command-level diagnostics.

The parent root already author-compiled the downstream coordinate-shell and
physical-extension intermediate consumers. Their final Main still must
eliminate this Dov-only parameter producer; successful intermediate Data must
not become an original-theorem assumption.

No smoothness at the normal origin, angular-loop nullhomotopy, prescribed
Whitney framing zero, or full original Poincare completion is claimed.
