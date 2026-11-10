# LEAD-CX-HOLE-M report

**Final status: DONE for this leaf.**

`Poincare4D.IdealDesign.idealHoleM_holds : idealHoleMTarget` is officially
compiled in `IdealHoleM-001` (exit **0**). `AuditIdealHoleM-001` also exits **0**
and throws unless the theorem has type exactly `mkConst idealHoleMTarget`,
the target is owned by `IdealStepThreeTarget`, and every owned mathematical
constant is safe on only propext, Classical.choice and Quot.sound. It checked
**698 constants in all 62 own mathematical modules**. The theorem's printed
axioms are exactly those three.

M1 is accepted as specified by the lead's follow-up. Revised M2 and M3 are
complete as recorded below. M4 and its exact audit are complete. Step 3 as a
whole and the original four-dimensional Poincaré theorem remain INCOMPLETE.

All **67 official receipts** have exit 0 and no watchdog kill. There were
**60 failed probe compiles** across the preserved diagnostic history, at most
4 for any module; no strike cap was reached. Current source, snapshot, log
and object hashes agree with every official receipt. The forbidden-code-token
scan passed. Final verification: `python3 dev/verify_delivery.py`.

The chronological entries below preserve the original M1 obstruction and
later route decisions; their earlier BLOCKED/PARTIAL labels are historical.

## M1: officially proved partial results

Module `HoleFibreFormula`, namespace `Poincare4D.IdealDesign.HoleFibre`.
The exact Lean statements are in `source/HoleFibreFormula.lean`.

Put `ν(u) = collarNormal u`, `c(r,n) = (r : ℂ) + (n : ℂ)*Complex.I`, and
`strip3(s,t,n) = ((s : Real.Angle), (c(t,n))*WI s)`. The module defines

- `hookAS σ r = spanB + wtε*(1/4-wtr*r)*cos(φA σ)`;
- `hookBS σ r = spanA - wtε*(1/4-wtr*r)*cos(φB σ)`;
- `hookAT σ r = 4*(1/4-wtr*r)*sin(φA σ)`;
- `hookBT σ r = 4*(1/4-wtr*r)*sin(φB σ)`.

Exact mathematical content of the four global-normal corollaries:

| Theorem | Hypotheses | Conclusion |
|---|---|---|
| `FF_arcI_collar` | `sW4 < σ < sW1`; all real `r,n` | `tubeChart(σ,c(r,n)*ν(σ)) = strip3(ΘI σ,1-wtr*r/‖WI(ΘI σ)‖,-wtr*n/‖WI(ΘI σ)‖)` |
| `FF_arcIII_collar` | `sW2 < σ < sW3`; all real `r,n` | `tubeChart(σ,c(r,n)*ν(σ)) = strip3(ΘIII σ,-1+wtr*r/‖WI(ΘIII σ)‖,-wtr*n/‖WI(ΘIII σ)‖)` |
| `FF_hookA_collar` | `sW1 ≤ σ ≤ sW2`, `r ≤ 3`; all real `n` | `tubeChart(σ,c(r,n)*ν(σ)) = strip3(hookAS σ r,hookAT σ r,-4*wtr*n)` |
| `FF_hookB_collar` | `sW3 ≤ σ ≤ sW4+2*pi`, `r ≤ 3`; all real `n` | `tubeChart(σ,c(r,n)*ν(σ)) = strip3(hookBS σ r,hookBT σ r,-4*wtr*n)` |

Angles in the first coordinate of `tubeChart` are coerced to `Real.Angle`.
There is no lower bound on `r` and no bound on `n` in these statements.

Also proved: `FF_arcI`, `FF_arcIII` in the local arc normals, and the unrestricted
real `r,n` identities `FF_hookA_plateau_frame`, `FF_hookB_plateau_frame`. The latter
two use the constant frames `lq` and `liq` on the right, respectively. They do not
identify those constant frames with `WI(hookAS σ r)` or `WI(hookBS σ r)` without
hypotheses. `FF_hookA` and `FF_hookB` supply exactly this identification under,
respectively, `3/8+1/128 ≤ hookAS σ r` and `hookBS σ r ≤ 3/8-1/128`.
`hookAS_plateau` and `hookBS_plateau` prove these hypotheses when `r ≤ 3`.

Arc I follows the supplied independent-review scratch method. The other proofs
were written in this scope, using only the already compiled October library.

Official command: `python3 environment/build.py HoleFibreFormula`.
Receipt: `build/HoleFibreFormula-001.json`, exit **0**, no watchdog kill.
The receipt binds the actual source, source snapshot, log and object hashes.

## M1 blocker: unrestricted hook identity

The literal extension of the hook collar coordinates to all real `r` fails in the
common `WI` strip. This is distinct from falsity of the frozen target (M), which
has not been established.

Module `HoleFibreObstruction` records the exact counterexample. Its radius is
`badHookRadius = 64 + 8192*spanB`, which is greater than 3. At `σ = cA`,
`φA cA = 0`, `hookAS cA badHookRadius = 0` and `hookAT cA badHookRadius = 0`.
The global normal is `collarNormal (cA : Real.Angle) = -1`.
For normal offset 1, the tube expression has complex coordinate `-wtr*I`,
whereas the common strip expression has complex coordinate `wtr` because
`WI 0 = liq = I/4`. Their imaginary coordinates are unequal.

`hookA_strip_failure`, `not_unrestricted_FF_hookA` and
`hookA_collar_strip_failure` certify this failure in Lean. This refutes the
unrestricted common-strip extension using the collar coordinates above; it does
not exclude a differently formulated extension outside the tube neighbourhood.

Minimal proposed repair for the lead: require the common-strip overlap formula
on `r ≤ 3` (already proved, including all normal offsets), or retain the explicit
plateau hypotheses; keep the constant-frame algebraic identities unrestricted.
This gives a region extending beyond the edge at radius 2. No frozen interface
has been changed and no corrected milestone is claimed without the lead.

Official diagnostic command: `python3 environment/build.py HoleFibreObstruction`.
Receipt: `build/HoleFibreObstruction-001.json`, exit **0**, no watchdog kill.
Final diagnostic probe: `dev/probe/runs/011-HoleFibreObstruction/log.txt`, exit 0.

## Partial-result audit (not M4)

`python3 environment/build.py AuditHoleFibre`, receipt
`build/AuditHoleFibre-001.json`, exit **0**, no watchdog kill.
The throwing gate enumerated all **49** constants from `HoleFibreFormula` and
`HoleFibreObstruction`, including generated/private constants, and rejected any
new axiom, unsafe/partial declaration, implemented-by override, or axiom outside
`propext`, `Classical.choice`, `Quot.sound`. It also checked the provenance of
`idealHoleMTarget` as module `IdealStepThreeTarget`. Output:
`PARTIAL_M1_AND_DIAGNOSTIC_OWNED_STD3_PASS`.
This gate does not claim to prove (M) and is not `AuditIdealHoleM`.

## M2–M4

Not attempted: M1 in its requested unrestricted common-strip form is not proved
and that literal form has the counterexample above. Still missing are the combined
parametrization, its continuity/injectivity and neighbourhood-image theorem,
the compact-base cone coordinates, and the induced quotient star-like chart with
the openness argument. No `idealHoleM_holds` or `AuditIdealHoleM` was created.

## Failures and resource policy

All attempts use the prepared Lean 4.35.0 runner, 240 s / 8 GiB; no dependency,
environment or toolchain was rebuilt or edited. No run was killed. All probe
sources and complete logs are preserved in `dev/probe/runs/`.

| Module | Failed probes | Failed official builds |
|---|---:|---:|
| `HoleFibreFormula` | 4 | 0 |
| `HoleFibreObstruction` | 2 | 0 |
| `AuditHoleFibre` | 0 | 0 |

Failed probes for `HoleFibreFormula`: 002 (complex simp and projection goals),
003 (coefficient in the complex identity), 004 (insufficient numeric bound on pi),
006 (unknown name `Real.pi_gt_three`). All were fixed; final probe 010 exited 0.
Failed probes for `HoleFibreObstruction`: 005 (dependency had not yet produced an
object), 008 (overly broad `unfold` and numeral-cast rewrite). Both were fixed.
No admitted proof is present in delivered sources; failed elaborations are not
proof evidence. Each failure count is below the specified limit.

Frozen source read-only provenance: `IdealStepThreeTarget.lean` sha256 `4674be04933f7e723fe8f6f0cab756401039846c318d01a39b74cb03a0206506`.

## Lead follow-up 1 — 2026-11-11

The lead ACCEPTED M1 as proved: both arcs unrestricted, both hooks for `r ≤ 3`,
and the unrestricted constant-frame identities. The previous all-r common-strip
requirement was stronger than needed. M1 is now the last completed milestone.
The historical diagnostic remains unchanged; it is no longer a blocker.
M2–M4 continue, with guidance replaceable by the weakest sufficient statement.

### Follow-up M2 auxiliaries (2026-11-11)

Officially compiled, each with exit 0 and no watchdog kill:

- `HoleStripLocal-001`: `stripMap H = angleCover ∘ flatShear H` is a local
  homeomorphism for continuous H; every compact subset on which it is injective
  lies in an open set on which its restriction is an open embedding. The
  compact-neighbourhood step uses Mathlib's `Set.InjOn.exists_isOpen_superset`.
- `HoleTubeLift-001`: a continuous real lift of the angular coordinate of the
  entire October tube of radius <3. It agrees on the edge with
  `(innerCircleMap 2 u).1`. Constructed by covering homotopy lifting, starting at
  the disk-edge longitude.
- `HoleTubeStrip-001`: continuous strip coordinates for that entire tube at all
  heights; `stripMap H (tubeStrip H x h)` is exactly the October tube point at
  height h. `tubeStrip_edge` identifies the tube and disk descriptions at the
  edge, and the strip map is injective on the whole lifted tube.

These are auxiliaries, not a completed M2 or a cone chart. The compact union of
model hole and disk is currently being assembled in `dev/probe/HoleRayParam.lean`.
Guidance change: use a continuous real-angle lift and compact injectivity to get
an open neighbourhood, in place of new explicit pairwise estimates. This still
retains the exact tube points and will retain the exact tube rays.

## M2 checkpoint — 2026-11-11

M2 is delivered in a revised form: an open strip neighbourhood of the actual
placed hole and disk inside `coreU`, the continuous tube parametrization, and
the exact boundary-normal-plane agreement. The global disk retraction, planar
collar/radial coordinates and the cone radius are part of M3. This changes only
the guidance decomposition and does not change the frozen target.

`HoleCoreParam.core_neighbourhood` has the original disk-family hypotheses,
`p ∈ P e`, and no extra geometric input. It produces `p = q ++ [st]`, an open
`V ⊆ Strip`, and an open embedding of V by
`lift4 (placeMap q st) ∘ stripMap (H e p)`. Its image contains
`placedDisk p (H e p) ∪ closedHole e p` and lies inside `coreU`. Its source
contains the full compact lift of both sets. `placed_image_liftedCompact` proves
the exact equality of the compact image with that union.

`HoleBoundaryFibre.boundary_fibre_formula` (in namespace `HoleParam`) identifies
the spatial tube boundary normal plane with the strip normal plane, for every
angle and every real normal offset. `tubeAngleLift_boundary` and
`tubeStrip_boundary` prove this for the actual continuous angle lift and
strip coordinates, at every height whenever the point lies in radius <3.
In particular, this is not merely agreement at the zero normal offset.

These facts do not yet construct the decomposition-compatible cone chart. The
exact prescribed `holeRay` lines still need to become normalized radial lines in
M3, and no statement (M), quotient chart, or M4 audit is claimed.

The all-owned audit `AuditHoleRayParam-001` threw no error: **131** mathematical
constants from all 11 own mathematical modules are safe and depend only on the
three standard axioms. The frozen target still comes from IdealStepThreeTarget.

Official receipts (all exit 0, no official watchdog kill):

- `build/HoleStripLocal-001.json`: exit 0.
- `build/HoleTubeLift-001.json`: exit 0.
- `build/HoleTubeStrip-001.json`: exit 0.
- `build/HoleBodyCompact-001.json`: exit 0.
- `build/HoleRayParam-001.json`: exit 0.
- `build/HoleChartTransport-001.json`: exit 0.
- `build/HoleRayParamPlaced-001.json`: exit 0.
- `build/HoleBoundaryFibre-001.json`: exit 0.
- `build/HoleCoreParam-001.json`: exit 0.
- `build/AuditHoleRayParam-001.json`: exit 0.

Follow-up failures are preserved. Probe 024 (`HoleRayParam`) hit the unchanged
240-second cap; the file was split. BodyCompact probes 026 and 027 were manually
terminated after identifying expensive elaboration and changing the proof.
Probe 029 failed at a lowered local heartbeat limit. The fixed explicit
composition proof passed as probe 031 and official BodyCompact-001. Caps were
never raised, and no killed source was rerun unchanged. Further ordinary
elaboration failures and their exact counts are listed in the current handoff.

### M3 ingredients — standard cone and planar collar

The following are ingredients only, not the M3 ambient cone theorem:

- `HoleRoundCone.roundConeHomeomorph`: complement of the standard planar unit
  disk in `ℂ × ℂ` is homeomorphic to a compact gauge-level base times positive
  radius. `HoleRoundGeometry` proves the explicit retraction/flow identities.
- `HoleTubeOpen.open_tubeStrip`: the full lifted tube is open in the unrolled
  strip, using the local-homeomorphism comparison with the tube chart.
- `HoleFibreCoordinates` and `HoleProfileLift`: radius-dependent M1 profiles
  agree with the actual continuous angle lift, with the exact normal coefficient.
- `HolePlanarCollar.open_kappa`: an open embedding of `Angle × (-3,3)` into the
  strip plane, taking radius 2 exactly onto the disk edge. Its openness follows
  by projecting an open lifted tube; no invariance-of-domain theorem is assumed.
- `HoleCollarSides`: the lower collar half is outside the truncated disk and the
  upper half is inside, by connectedness and the exact frontier, with explicit
  sample points proving the side choice.
- `HolePlanarAnchor`: a continuous disk anchor and outward coordinate on an open
  planar neighbourhood of the disk. `HoleCollarScale` proves that the WI norm is
  constant along each fixed tube collar ray.

A direct collar-flow construction is in progress; the standard round-disk
construction is retained as independently compiled groundwork. The direct route
can use an L-infinity gauge in (outward, normal), still equal to the exact ratio
on face rays; no frozen target requires the stronger Euclidean cylinder gauge.
The intended outward cutoff is 9/2, used only to make a global auxiliary flow;
cone coordinates will stay below radius 9/8 so this cutoff is inactive.

- `build/HoleRoundGeometry-001.json`: exit 0.
- `build/HoleRoundCone-001.json`: exit 0.
- `build/HoleTubeOpen-001.json`: exit 0.
- `build/HoleFibreCoordinates-001.json`: exit 0.
- `build/HoleProfileLift-001.json`: exit 0.
- `build/HolePlanarCollar-001.json`: exit 0.
- `build/HoleCollarSides-001.json`: exit 0.
- `build/HolePlanarAnchor-001.json`: exit 0.
- `build/HoleCollarScale-001.json`: exit 0.

### Further M3 ingredients — exact radial geometry

The direct collar route now has official exit-0 receipts for
`HoleAnchorProperties`, `HolePlanarFlow`, `HolePlanarFlowLaws`,
`HoleBundleGauge`, `HoleBundleFlow`, `HoleBundleCone`, `HoleBundleCompact`,
`HoleBundleChart`, `HoleTubeGauge`, `HoleTubeRays`, `HoleRayCoordinates`,
`HoleBundleBody`, `HoleConeAmbient`, `HoleBundleRadial`, and `HoleRadialHeight`
(all run 001). `HoleBundleStar` is the next official build.

`bundleConeHomeomorph` is an actual homeomorphism from the positive gauge band
`0 < N < 9/8` onto the level-one base times `(0,9/8)`. The base is compact
when H is continuous and the gap half-width is positive. The zero set is
exactly the disk graph. `exists_small_radius_in_neighbourhood` proves uniform
approach to that whole disk in every open neighbourhood.

`placed_holeRay` identifies the frozen ray with the actual last-step image of
`rayTube`; `radius_holeRay_model` proves its gauge equals the ratio for all
face points and all nonnegative ratios below 9/8. This is exact equality,
including the gauge/twist conjugation. `ambient_bundle_neighbourhood` supplies
an open bundle source containing both actual compact sets inside coreU, with
gauge below 9/8 and an open embedding. `bundleHole_radial` proves the model
hole is preserved by every contraction ratio in [0,1].

These are still M3 ingredients: the precise upper semicontinuous star
description and ambient cone-coordinate transport are being packaged before
the M3 checkpoint. No quotient cone chart or frozen (M) proof is claimed.

## Revised M3 checkpoint — 2026-11-11

Revised M3 is complete as the collection of the exact statements listed in
HANDOFF.md. `ambient_cone_homeomorph` identifies the actual ambient chart
minus its placed disk with the open `bundleConeRegion` in the compact-base
product and positive radius interval. `bundleHole_iff_height` is the exact
upper-semicontinuous star description of its hole. The normalized face rays
are exactly the frozen `holeRay` lines, by `placed_holeRay` and
`radius_holeRay_model`. Properness at the whole disk is `disk_radius_proper`.
The gauge is the L-infinity variant described above; the used positive band
is (0,9/8), sufficient for the still-to-be-chosen Λ0.

Final M3 receipts (all exit 0): `HoleBundleStar-001`,
`HoleAmbientConeChart-001`, `HolePlacedSets-001`, `HoleStarModel-001`,
`HoleConeTransport-001`, and `AuditHoleConeAmbient-001`.
The all-owned audit checked 516 constants in all 40 own mathematical modules
and passed the safe/std3 and frozen-owner gates. This is not (M): no quotient
star-like chart or exact frozen-target theorem is yet proved.

## M4 construction — ready for official final build

The frozen theorem now passes probe 129. The remaining official build and
exact audit determine delivery status; no final theorem is claimed by a probe.

The M4 route uses the following officially compiled ingredients:
`HoleFaceExtension`, `HoleMGeometry`, `HolePolarLaws`, `HoleSmallLevel`,
`HoleFaceBase`, `HoleDirectionRel`, `HoleQuotientTools`, `HoleFibreRadius`,
`HoleQuotientBase`, `HoleCompactFactor`, `HoleStarResolution`, `HoleChartRadius`,
`HoleModelOpenStar`, `HoleModRadius`, `HoleStarValue`, `HoleApex`, `HoleStarMap`,
`HoleStarSaturated`, `HoleStarOpenImage`, `HoleStarHoleImage`, and
`HoleConeChartAssembly` (all official run 001, exit 0).

`g_kernel` proves the small-level quotient base has exactly the projected
face-class fibres. `quotientHeight_spec` descends the upper semicontinuous
hole radius. `exists_chart_radius` chooses continuous r>q with all lifted
segments in B and with r<lam1 and r<9/8. `value_kernel` identifies the exact
fibres of the compact product resolution. `closedEmbedding_starMap` is the
compact-star injection. `open_quotient_modelStar` and `starMap_open_image`
prove the NOTE 4 openness obligation. `starMap_hole_image` is the exact image
of the hole, and `chart_of_star_embedding` uses the proved subtype and open
embedding chart transports to obtain the requested chart.

Guidance adjustment for M4: rather than construct a global `ConeMap` then
restrict it, the compact resolution sends `(z0,t)` directly to
`Cone.mk (g z0,t)` on `0≤t≤r(g z0)`. Its continuous surjection is a quotient
map by compactness. The exact fibre theorem descends the qm-valued model map
and proves the resulting closed-star map injective. This implements the same
cone-of-base-quotient construction locally, with no extra frozen hypothesis.
The chosen Λ0 is the geometric face-extension bound L, already >1 and <9/8;
the existence of qm is only assumed as in the frozen target.

`build/IdealHoleM-001.json` now records official exit **0** for
`Poincare4D.IdealDesign.idealHoleM_holds : idealHoleMTarget`. Its source and
object hashes verify against the receipt. `AuditIdealHoleM` is running; its
exact frozen-type and complete own-module safety gate is the remaining check.
The code-token scan found none of the forbidden declarations or tactics.

## Final M4 and audit checkpoint — 2026-11-11

- `build/IdealHoleM-001.json`: exit **0**, object `objects/IdealHoleM.olean`.
- `build/AuditIdealHoleM-001.json`: exit **0**, object `objects/AuditIdealHoleM.olean`.
- Gate: `IDEAL_HOLE_M_EXACT_FROZEN_TYPE_OWNED_STD3_PASS`.
- All 62 own mathematical modules are explicitly covered, including retained
  diagnostics and private/generated declarations: 698 constants checked.
- `#print axioms idealHoleM_holds`: propext, Classical.choice, Quot.sound.
- All 67 official source/snapshot/log/object receipts verify; source code has
  none of the prohibited declarations or tactics. Official failures: zero.

The exact frozen (M) leaf is proved. No further proof obligation remains in
this task. This does not assert `idealStepThreeTarget` or the original theorem.
The full per-module failure counts, receipt paths and artifact hashes are in
HANDOFF.md and SHA256SUMS.
