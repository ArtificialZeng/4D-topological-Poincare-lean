# AUTHOR FINAL PASS — genuinely compactly supported model shear

New source `SupportedCornerShear.lean`: **211 lines**, SHA
`25fcf7da8d7b2bfb716138f91bb4415614f7b5e1810787fb461f6f2e5567be7c`. Whole official Lean4.35.0 build exits0
with zero diagnostics. Exact actual source/target identities use the frozen
`LashofPolygonalCorner.E4`, `e0`, `e1` and `positiveShear`.

## Constructed result

`supportedShear : E4 ≃ₜ E4` is an ACTUAL homeomorphism of the same E4,
constructed by a four-coordinate permutation, the reference parametric PL
graph shift, and the inverse permutation. Neither a desired map, inverse,
isotopy, nor support certificate is an input.

It and its inverse fix EVERY x with x0≤0. Its explicit physical box has
membership exactly
0≤x0≤2, |x1|≤4, |x2|≤2, |x3|≤2.
Both directions are identity outside this box. `isCompact_box` and
`isBounded_box` prove genuine compactness/boundedness; both moved-set
closures are compact subsets of this SAME box. Thus `isBounded_box` together
with `supportedShear_fixed_outside` supplies exactly the local support inputs
of the existing `exists_chart_extension_fixed_outside`. No chosen chart or
ambient extension is assumed or separately counted as a new result here.

For EVERY 0≤t≤1, K(t e0)=t e0+t e1. This agrees with the ORIGINAL frozen
positiveShear. More generally exact agreement holds on the full cross-section
x1=0, 0≤x0≤1, |x2|,|x3|≤1. This cross-section is not an open collar: the
scalar PL interpolation generally has different slopes off x1=0. No full
open-neighbourhood equality with positiveShear is claimed.

The concrete base displacement is delta(t,u,v)=tent(t)hat(u)hat(v),
with tent(t)=max(0,min(t,2−t)) and hat(s)=max(0,min(1,2−|s|)). It lies
in [0,1] for ALL base points, strictly between −4 and4; equals t on the
required cross-section; and vanishes outside the bounded base box.
`Homeomorph.graphShift` supplies the actual inverse and joint continuity.
The proof uses its PUBLIC API; no private interval-shift lemma is accessed.

Strict native calibration proves K(e0)=e0+e1 and K≠id, checks both maps at
10e0, and checks forward/inverse identity on the whole incoming halfspace.
These are genuine nonempty examples, not an assumed map or support predicate.

## Fresh source/declaration scope

One new mathematical module AND the unchanged 179-line reference
`DifferentialGeometry.Topology.Homeomorph.Graph` were rebuilt from source
in an empty own prefix. Both full builds have zero diagnostics.

Combined actual native ownership: **72 = target53 + reference19**. Target53
is33 noninternal +20 internal, 0private. Reference19 is6 noninternal +13
internal (including9 private declarations). The standalone reference audit
also sees19, and checks all its private/generated terms. Native collectAxioms
permits only propext/Classical.choice/Quot.sound; all owned constants must be
non-axiom, safe, nonpartial and without implemented_by. All pass. This is
actual module ownership, not a name-prefix census.

Actual final loader count 4851 =2 fresh modules+
4849 old pairs (4848 native + the earlier Corner peer).
9741 actual selected source/main/control hashes remain fixed.
Target/reference source-main pairs and selected physical objects are in
evidence/fresh-source-object-pairs.json; old bindings are in
inherited-source-object-pairs.json. Both new modules are loaded only from
the new formal objects prefix, with NO development/old target fallback.

The first mechanical attempt stopped BEFORE fresh compilation at the strict
old-bank guard: the smaller Corner bank omitted two newly reached native
imports, Canonical.Basic and Real.Lemmas. The entire attempt, runner and raw
failure are preserved under development/formal-attempt01/. Final runner admits
ONLY these two additional exact physical source/main pairs by their existing
ROOT_ACCEPTED resume007 canonical loader and source/hash inventory. It does
not relax arbitrary cache admission or rebuild the old library. Old historical
acceptance limits are unchanged. The successful final gate has no warnings.
Development's two coordinate elaboration errors, unnecessary-simpa warning and
first calibration's ordinary numeric normalization error are likewise retained.

Verification SHA `fd5e55e2547a30a213a39de7b5f7e39be769bf4f491a8c176e0602dad19eb05f`.
Fresh target object SHA `7950188c599f73178b807ffbe6fcb830f210fb5f6417aac06eee02cc510b25d5`.
Fresh reference object SHA `36ffb90af5f85f952d144e72ec7d20601859d1759ce18959be2420d6d1552628`.

## Roles and exact boundary

Codex authored this new model. The existing reference Graph source is reused
unchanged and freshly checked, not presented as new mathematics. The earlier
Corner proof was authored by this engineer; its dependency here is the frozen
internal NONAUTHOR peer object, not its author/development object. This does
not upgrade that package's historical root/opposite-agent acceptance status.

The bounded read-only DS snapshot is recorded in REUSE_SNAPSHOT.json. At that
actual source snapshot, positiveShearAt/shearSeq had time-only cutoffs and no
transverse compact support. We neither import nor modify the active DeepSeek
source, and do not freeze or require that moving file to remain unchanged.
The elementary shear overlaps with concurrent DS work are acknowledged; no
finite sequence is duplicated or counted as a new global geometric result.

This solves one explicit local COMPACT-SUPPORT model gap. It does not match an
arbitrary old TOP frame, specify an arbitrary corridor, construct ray/tube
normal geometry, or prove a global proper ray, S2 or Poincare. Independent
nonauthor review is pending. No Git/shared/frozen/other-worktree edit occurred.
TARGET retains its pre-gate contract; this report and verification give the
actual final status. All source/evidence stops changing at FINAL_FREEZE.
