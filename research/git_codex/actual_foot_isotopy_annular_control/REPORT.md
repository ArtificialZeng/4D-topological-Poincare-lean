# Conditional all-time annular old-residual control

Task: CX-FOOT-ISOTOPY-ANNULAR-CONTROL.

The frozen generic target is proved. Input is an existing actual `CollarBundle B`
and the SAME frozen `FootProductIsotopy B.selected.foot B.selected.product V`.
The latter remains an explicit input; this scope does not construct P or prove the
original Poincare theorem. Root must instantiate this certificate after proving P.

Raw `FootIsotopyAnnularTarget.lean` was frozen by exact-scope commit `0b70221f3`
before the producer was written. Official target compilation returned 0, with zero
warnings and only `propext`, `Classical.choice`, `Quot.sound`. The imported
`FootIsotopyTarget.lean` is byte-identical to original freeze `358bfbc85`.

## Proved room

`produce_foot_isotopy_annular_control` and the literal raw-type theorem
`footIsotopyAnnularControlTarget_holds` produce a certificate A with:

* `0 < A.width < B.selected.overlap.width`;
* `0 < A.radius < P.radius` and `A.radius < B.selected.overlap.radius`;
* the WHOLE `sourceAnnulus B.center B.P.plumbing.radius A.width` times the open
  normal ball of radius A.radius is contained in `P.base` times its radius ball;
* at EVERY `t ∈ Icc 0 1`, the SAME literal
  `kIsotopy B.selected.product.K B.center (t,p)` sends that ENTIRE annular product
  into `B.T.base × ball 0 B.T.radius`.

Existing overlap bounds also give `A.width < B.P.plumbing.radius` and
`A.width < B.selected.annular.width`. Old K/H, source circle/radius, and every
selected packet remain literal parameters.

`actual_source_circle_compact` proves compactness of the actual old source
circle. `actual_circle_zero_in_old` obtains its all-time old tube inclusion from
P.zero, P.foot_inside/P.time_contains, and the selected annular packet's actual
circle_inside/annulus_base fields. No successful all-time source annulus or
whole-foot residual-tube inclusion is an input.

On P's actual open joint domain, P.joint_smooth supplies relative continuity.
Intersecting this domain with the old tube's inverse image gives an open set
containing `Icc 0 1 × sourceCircle × {0}`. Two applications of the generalized
compact tube lemma yield one product neighborhood. Metric thickening and explicit
positive min/half cuts produce the required uniform annular width and normal
radius. The source inclusion is extracted at time 0, and the old tube inclusion
is extracted at every time in the closed interval.

## Literal closed smaller collar

`produce_closed_foot_isotopy_annular_control` additionally gives positive closed
collar cuts below both A's annular room and the old selected collar's cuts. Its
source inclusion and all-time old tube inclusion hold for EVERY original typed
`CollarParameters eps eta` point. Parameter agreement with the original selected
collar through `parameterInclusion` is definitional equality; circle, radial
parameter and normal parameter are unchanged. The distance-to-source-circle proof
uses the existing `footCircle_sphere` and `collar_radial_distance` suppliers.

## Validation and scope

See VERIFICATION.json for exact final source-bound receipts, hashes and gate
counts. Official Lean 4.35.0, inherited validated parent LEAN_PATH with only this
scope's unique objects directory prefixed; no inherited supplier or alias edited.
All owned declarations, including generated/private constants, receive the std3
axiom and declaration-safety audit. The actual proof closure explicitly requires
P.zero/joint_smooth, actual selected annular fields and overlap cuts, compact
sphere/tube/thickening suppliers, and the literal closed collar source suppliers.
The producer's type is checked literally against the frozen raw target constant.

Failed attempts remain as exact source snapshots, logs and receipts: core-001
hit a Lean elaboration heartbeat limit at an insufficiently typed product
application; audit-001 had two uninstantiated example declarations and an
incorrect supplier namespace. Core-002 and the final audit repair those issues.
No failed attempt is counted as a proof. No source under another scope, shared
integration state, external model/session/UI, or remote Git state was modified.

Remaining: root's actual construction of the frozen all-time full-foot P and its
original consumer/branch adapters; independent semantic review remains pending.
This conditional annular consequence has no additional residual-tube premise.
