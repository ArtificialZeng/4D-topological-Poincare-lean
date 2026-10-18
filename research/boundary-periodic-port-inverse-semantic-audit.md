# Independent audit: BoundaryPeriodicPortInverse

Result: pass. No source edits or repair requests.

Frozen source: `formal435/Poincare4D/BoundaryPeriodicPortInverse.lean`.
SHA-256: `fc33aa8b7b7d1b6461cfb75050d0ea4976e2e5dfe05bb0513c7bca0180462034`.

## Actual full-face values and actual first jets

The canonical low base is the actual radial map
`(R+3R*tau) * direction(signedAngle(side,u))`. The high base is the
actual Bezier map at time tau on the left and `1-tau` on the right,
translated by the actual respective hole center.

The actual Bezier longitudinal derivative is computed for every real u,
not only at u=0. Its endpoint values are `3R*direction(u)` at time 0 and
`-3R*direction(-u)` at time 1. The right time reversal cancels the second
minus sign, so both high branches match their corresponding actual radial
low derivative. The quartic correction's longitudinal derivative vanishes
at both ends as required.

`lowBase_face` gives equality of both actual functions on the complete
face tau=0. Differentiating that common face function gives equality of
the actual tangential derivative columns. The actual normal columns are
identified through the just-computed endpoint derivatives. Expanding an
arbitrary real two-vector in the coordinate basis then proves equality
of the two actual Frechet derivatives on every face point.

## Actual differentiability of the pasted base and strict IFT

The shared-jet helper proves differentiability of an actual piecewise
function from differentiability of both branches with the same derivative
and the same point value. It restricts to a set and its complement and
unites the two derivative statements; no regularity of a proposed inverse
is input.

`pastedBase` uses the radial branch for tau<=0 and the Bezier branch for
tau>0. The displayed pasted derivative is its actual derivative at every
point: away from the face a neighborhood remains on one branch; at the
face the shared-jet proof applies. Since both smooth branch derivatives
are continuous and agree on the whole face, their actual pasted derivative
is continuous. The actual strict derivative at the central face follows
from this proved continuous derivative.

At the center, that derivative equals the already proved invertible
Bezier endpoint derivative composed with the actual invertible time
reversal or identity. Thus it is genuinely bijective. The constructed
continuous linear equivalence is the actual derivative, and the strict
inverse function theorem produces `planarPortChart` with the original
`pastedBase` as forward function. Its open source contains the actual
central parameter. No planar or three-dimensional local injectivity is
assumed.

## Actual three-dimensional seam chart

The low normal-phase offset is the actual local endpoint normal angle;
the high offset is the actual cubic-interpolated outside normal angle.
The two agree for every u on the full face, so their piecewise offset is
continuous. Adding that offset to v while preserving the planar coordinates
is a genuine global triangular homeomorphism with an explicit inverse.
Only continuity is needed for this step; an unsupported global smooth
three-dimensional pasting claim is not used.

Restricting the actual planar inverse source to the preimage of the
actual open seam annulus gives an open embedding into that annulus.
Pulling back its product with a short normal-angle window through the
phase homeomorphism gives `portDomain`. Combining the actual planar map,
actual radius-r phase window, and actual boundary seam chart proves
`isOpenEmbedding_actualPortLocalMap`. The domain contains the prescribed
center because the pasted base there is exactly `R*i` and the phase
offset is zero.

## Full transverse bridges to the original family

Both `portCoordinates_low` and `portCoordinates_high` retain the actual
u and v formulas. On the high side, the actual family outside-base
membership implies that its distance from the relevant hole center is
at least R. This justifies use of the actual seam's high quotient formula.
The resulting actual base and normal coordinates equal the original
outside family's coordinates. Right-side time is `1-tau`, as required.

On the low side, the explicit bound `3R*tau>=-gap/2` puts the actual
local base in the correct outer graph segment and its angle weight in
its constant 0 or 1 region. The actual transverse width gives `abs u<gap`.
The additional `tau<=0` bound makes the radial base norm at most R;
the near-port lower bound keeps its radius positive. These are real
domain restrictions, and all remain explicit in the bridge contracts.

`polar_near_port` proves the whole physical formula. On the right it uses
the actual signed swap, including complex conjugation in negative
plumbing, for both the radial base and actual normal phase. The actual
low seam quotient formula, actual closed-plumbing realization, and
physical local boundary map then establish
`actualPortLocalMap_eq_closedBoundaryPoint`.

The final local-family equality further requires the exact actual affine
longitudinal relation. It identifies the resulting closed physical point
with the original family at that time, preserving both transverse
coordinates. This relation is a coordinate compatibility condition to be
proved by a source-chart consumer, not an assumed geometric injectivity
or neighborhood conclusion.

## Independent verification

- Fresh direct Lean 4.35.0-rc3 elaboration of the complete frozen source:
  exit 0, empty diagnostic log, hence no warnings.
- Eight meaningful public endpoint axiom queries: exit 0; only
  `propext`, `Classical.choice`, and `Quot.sound`.
- Target and five actual analytic, family, phase, and seam dependencies
  have unchanged before/after hashes.
- No Lean source or aggregate was edited, and no theory was added.

Evidence: `research/boundary_periodic_port_inverse_semantic/`.

Queried endpoints: `fderiv_face_eq`, `hasStrictFDerivAt_pastedBase`,
`bijective_pastedDerivative`, `isOpenEmbedding_actualPortLocalMap`,
`center_mem_portDomain`, `actualPortLocalMap_eq_outsideFamily`,
`actualPortLocalMap_eq_closedBoundaryPoint`, and
`actualPortLocalMap_eq_localFamily`.

## Scope

The module constructs genuine target charts crossing the two actual
ports, with proved full transverse comparisons to the original local and
outside families on the stated domains. The circle source reparameterization
and its near-port bounds must still be consumed to prove actual periodic
family inverse neighborhoods at both circle seams. A uniform global
periodic disk product and prescribed attaching framing are not asserted
by this module alone.
