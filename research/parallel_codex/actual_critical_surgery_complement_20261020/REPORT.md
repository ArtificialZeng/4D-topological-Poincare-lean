# SAME original q local critical complement crossing

Internal Codex actual_common_level_next, 2026-10-20. This is a substantive
LOCAL crossing result. A global map on the entire incoming-level complement,
or transport of an arbitrary whole earlier belt sphere, remains unproved.
All changes are confined to this new directory. No old source, other worktree,
core, shared task state or Git index was modified. No reference library rebuilt.

## Exact original-data smooth result

Namespace `Poincare4D.ActualCriticalSurgeryComplement`, import
`ActualComplementDiffeomorph`.

```
actualMorseComplementDiffeomorph
  (D₀ : OriginalMorseData U g f₀ f₁)
  (Dq : MorseChart 5 2 two_le_five c fiveModel g)
  (hrL : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) (c-handleHeight Dq))
  (hrU : RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) (c+(handleRadius Dq)^2/2))
  (rho : R)
```

It is a genuine C-infinity Diffeomorph between `incomingActualOpen Dq rho`
and `outgoingActualOpen Dq rho`, OPEN subsets of the literal original
`AttachingLevel Dq` and `BeltLevel Dq`, with their actual canonical EH4 atlases.
Both endpoint three-stratum regularity facts are genuine inputs; no band
regularity THROUGH q is assumed. The two `singleLevelBand` objects contain
one height each and only package these actual endpoint facts. No desired
homeomorphism, replacement chart, rank, normal frame, smooth factor, flow,
crossing certificate or Boundaryless W is supplied by the caller.

The generic topological map `actualMorseComplementHomeomorph Dq rho` and its
algebra work in arbitrary n,k and universe. The C-infinity full-four-level
consumer has the actual Type0 native original scope used by the existing
level-atlas API. The original smooth-P premise remains real. `_toEquiv`,
`_apply_val` and `_symm_apply_val` pin the exact same point map and inverse.

## Independently defined actual regions and asymmetric energies

Write h=handleHeight Dq, r=handleRadius Dq and
L=min(Dq.R,Dq.smoothRadius)/2=2r. The source proves h=r^2. Its incoming energy
is c-h; its outgoing ORIGINAL belt energy is c+h/2. They are asymmetric.

Using only the ORIGINAL inverse-chart coordinates (u,v)=split(Dq.chi.symm x),
the regions are exactly:

* incoming: x in the original full lower level and chi.target,
  rho^2<||v||^2 and original Morse norm squared<L^2;
* outgoing: x in the original full upper level and chi.target,
  rho^2+h/2<||u||^2 and original Morse norm squared<L^2.

These geometric definitions are not images of a desired map. Their openness
is proved from the actual inverse-chart continuity. On the lower level,
||u||^2=2h+||v||^2; on the upper, ||v||^2=h+||u||^2. The forward map is the
following actual expression in the SAME original chart:

```
u' = sqrt(||v||^2+h/2) * (u/||u||)
v' = sqrt(||v||^2+3h/2) * (v/||v||)
x' = Dq.chi(recombine(u',v'))
```

The inverse is explicit, not a chosen inverse: its new negative radius is
sqrt(||u'||^2+3h/2) and positive radius sqrt(||u'||^2-h/2), retaining both
angular directions. True domain conditions prove every denominator/radicand
legal. Forward/backward inverse identities and continuity are proved.

`actualMorseComplement_normal_cutoff` proves EXACTLY
||u'||^2=||v||^2+h/2. Equal cutoff radii on both ends would silently change
the original energies and are not asserted. `actualMorseComplement_morseNorm_sq`
proves total original Morse norm is preserved, keeping the image within the
same genuine chart and its true smooth radius. Smooth forward/inverse maps
are proved from original Dq.chi and chi.symm smoothness, actual split-map
calculus and the established actual full-level factor criterion.

For every 0<=rho<r, `incomingActualRegion_nonempty` constructs an actual point
using the original attaching-tube map with normal norm (rho+r)/2 and an
explicit original S1 direction. The upper resident follows through the real
homeomorphism. This includes the positive rho supplied by the previous actual
thick-tube-clearance theorem; no desired resident is an input.

For SAME actual JointFamily F and actual q with index=2,
`jointComplement_native_interior` supplies native interior membership of both
source and target from F's original chart-interior geometry, including the
true reindexing identity. No arbitrary chart is silently assumed interior.

## Real original-chart crossing path

`actualChartCrossingTrack Dq rho x tau` has joint continuity in actual source
and tau in [0,1], remains inside the same original chart, and obeys:

```
g(track x tau) = c-h+3h*tau/2
track x 0 = x
track x 1 = actualMorseComplementHomeomorph Dq rho x
```

In model coordinates it has squared radii ||u||^2-3h*tau/2 and
||v||^2+3h*tau/2. Both are proved positive throughout [0,1], and total norm
is preserved. This is an explicit actual path through the critical HEIGHT,
avoiding the critical axes. It is not asserted to be an already constructed
global ODE flow or an ambient isotopy between whole levels.

## Exact remaining global obligation

The old whole p-belt cleared by e109a6dae can lie OUTSIDE q.chi.target.
The local regions above do not contain it automatically. Our result therefore
does not transport that whole sphere through q or prove common-level family
assembly. An incoming local annulus is only the portion of such a sphere
inside the actual q chart; the exterior piece must be transported and glued
with genuinely proved equality on an open annular overlap.

A concrete viable next route is an ORIGINAL native, end-tangent, compactly
supported field on the singleton critical slab which, near q's chart shell,
equals the pushforward of

```
W(u,v)=(-u/(2||u||^2), v/(2||v||^2)).
```

Away from the axes this field has dg(W)=1 and preserves total squared norm.
It is the height-parameter version of the explicit track proved here. A
genuine exterior right-inverse field can in principle be patched to it using
convexity of dg(W)=1. Missing work: produce that SAME-Dq shell matching with
real supports/end tangency, prove actual complete protected trajectories,
and prove uniqueness yields the exact local formula and glued inverse.
Those are not extra final hypotheses added to a claimed completed producer.

The existing `exists_original_smooth_native_gradient_dynamics` produces its
OWN GradientLikeStrip charts. Its field is not silently equal to the present
original Dq radial field. Any such chart/field comparison needs proof.

The existing `exists_actual_joint_upper_transport_fixing_deep` constructs an
actual ambient endpoint E of a normalized-family suspension, and E preserves
physical ends. It compares H_0<=0 to g<=c+A.b/4 with A-generated roundings and
scales. It does not currently identify this SAME-Dq c-h complement, its
local chart formula or a matching exterior smooth map on the shell. The
sublevel comparison alone is consequently insufficient for this gluing.

Even after global complement transport, attachment compatibility, finite
common-level family assembly, the working-level fundamental group, algebraic
and geometric duals, Whitney disks/moves, DET, 2/3 cancellation, proper
product and original Poincare remain distinct unproved obligations.

## Build and acceptance

Nine mathematical sources plus Audit. Final official Lean4.35 receipts,
source hashes, zero-warning results and all-owned declaration count are
recorded in verification.json. Audit checks every owned/private/generated
declaration for only propext/Classical.choice/Quot.sound and rejects owned
axioms, unsafe, partial and implementedBy. Independent semantic milestone
review is separate. Only new or actually changed scoped sources compiled.
Earlier failed logs are diagnostics, not success evidence. No Git index used.
