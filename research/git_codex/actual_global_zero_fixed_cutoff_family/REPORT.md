# Global zero-fixed cutoff family

Task: CX-GLOBAL-ZERO-FIXED-CUTOFF-FAMILY.

The literal family is

`globalCutoffFamily Phi chi (s,p) = Phi (Real.smoothTransition s * chi p.1,p)`.

`globalZeroFixedCutoffFamilyTarget_holds` proves the exact frozen target from
local native smooth/zero-fixed data for Phi on an OPEN time/source/normal strip,
global time-zero identity, and a globally smooth cutoff with range [0,1] whose
CLOSED topological support is contained in the source open set O.

Raw target compiled with zero warnings/std3, then exact-scope freeze `d593596a3`
preceded all producer source. No root producer or new analytic hypothesis is
imported; minimal Mathlib inputs suffice.

## Proved conclusions

* Joint C-infinity smoothness on the ENTIRE `univ × (univ × ball 0 rho)`.
* All-real-time global fixed zero trace, including sources outside O.
* GLOBAL exact time-zero identity at every normal/source coordinate.
* Every time is exact identity outside tsupport chi, for arbitrary normals.
* A genuine JOINT identity germ at every point whose source is outside tsupport.
* A genuine slice identity germ and literal slice Frechet derivative equal to the
  continuous linear identity outside tsupport, for arbitrary normals.
* `cutoff_fderiv_outside_open` gives the same derivative conclusion outside O.
* At points where chi=1, endpoint1 equals Phi(1,p). `cutoff_finish_eq_K` transfers
  an explicitly supplied local endpoint1=K equality to the SAME literal K value.

## Actual local proof and real exterior germ

Inside O, cutoff time belongs [0,1] and hence the original open time set J.
The joint time/source/normal substitution is smooth; genuine ContDiffAt
composition uses Phi's LOCAL ContDiffOn and openness of its original domain.
Phi is never declared smooth beyond O.

Outside O, support inclusion gives source outside CLOSED tsupport chi.
`notMem_tsupport_iff_eventuallyEq` supplies an actual zero-cutoff neighborhood.
Pulling this neighborhood back along the joint source projection gives a joint
neighborhood where the literal family equals Phi(0,p)=p by GLOBAL time-zero
identity. This proves the real identity germ, supplies exterior joint smoothness,
and, after continuous slice pullback, gives the exact exterior fderiv through
eventual-equality invariance. This is not a pointwise-identity-to-derivative leap.
Inside and outside cases cover every point of the normal-ball strip.

The zero trace similarly uses original local fixed zeros inside O and the actual
global identity outside support. All time parameters in these statements are
arbitrary real numbers; smoothTransition supplies the [0,1] time bound.

## Validation

See VERIFICATION.json and the final AuditGlobalZeroFixedCutoff receipt for exact
counts, frozen-type match and source-bound hashes. All owned/generated/private
declarations receive standard-three-axiom and no-unsafe/partial/implementedBy/new
unproved-axiom checks. The real proof closure explicitly requires cutoff time,
actual support-zero neighborhood theorem, eventual-equality derivative theorem,
local composition and smoothTransition properties. The producer's type is
literally the frozen raw target constant.

Official Lean4.35; current parent environment copied at freeze and only this
scope's unique objects directory prefixed. Provider order/aliases remain intact.
No other scope, synced source, integration state, model/session/UI, or remote Git
state is modified. Core-001 accepted all proofs but emitted one arithmetic lemma
deprecation warning; its exact snapshot/log/receipt remain preserved. Core-002
replaces that lemma with its constituent multiplication bound and has zero
warnings.

Remaining: actual original cutoff existence/support placement, separate interior
zero-jet time-substitution result, and root's uniform-radius/global embedding
consumers. No global embedding, actual original chi, or original theorem
completion is claimed here. Independent semantic review remains pending.
