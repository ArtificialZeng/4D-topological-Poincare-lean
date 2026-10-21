# Smooth disjoint sphere arcs — author completion report

Exact task: `CX-CODEX4-SMOOTH-DISJOINT-SPHERE-ARCS`, reported dispatch
`bfa27968d`. All new writes are inside this scope. The preceding continuous/PL
packet is preserved byte-for-byte; no Git, model dispatch, push, or other-scope
edits were used.

## Completed checkpoints

**CP1 — actual smooth point pushing, ALL9.**
`smoothPointMoveTarget_holds` starts with a finite set in the genuine real plane
and two points outside it, and produces an actual C-infinity `Diffeomorph` for
the standard real model, fixing the finite set and carrying the first point to
the second. `actualSmoothPointPushConsumer` expands the diffeomorphism type.
There is no desired path, homeomorphism, isotopy, or smooth point-move certificate
among the raw inputs.

The local construction chooses a ball of radius `r` inside the allowed open
set. Mathlib's actual smooth bump has support in the ball of radius `r/2` and
equals one on the closed ball of radius `r/4`. For a displacement shorter than
`r/8`, the literal line `p + t • (q-p)` stays in that inner closed ball for
`-1 < t < 2`. The field `χ(x) • (q-p)` is proved smooth as a tangent-bundle
section and compactly supported. Existing complete smooth-flow and time-slice
diffeomorphism theorems produce the actual map. Integral-curve uniqueness on
that open time interval identifies the time-one endpoint. Points outside the
allowed set are outside the field's support and remain stationary.

The reachable orbit and its complement are open in the allowed preconnected
open set, using these actual local smooth pushes and their inverses. This proves
point movement throughout the open set. A finite-set complement in `ℝ × ℝ` is
path connected; the required rank inequality is proved for the actual plane.
No compact-set/loop complement-connectivity claim is used. The only boundaryless
model needed by the flow theorem is the standard real plane, never an actual
capped cobordism.

**CP2 — smooth regular source-sphere network, ALL34.**
`smoothSphereNetworkTarget_holds` constructs real-line extensions of all arcs
on the same actual unit sphere, smooth for the standard sphere model `𝓡 2`,
with injective manifold derivatives on the closed unit interval, exact
independently prescribed endpoints, interval injectivity, and pairwise disjoint
whole interval traces. `actualSmoothSphereNetworkConsumer` expands the target.
The stronger producer `smooth_sphere_network` proves derivative injectivity,
injectivity, and pairwise range disjointness on the entire real line.

The existing finite-transitivity induction is adapted to actual smooth
diffeomorphisms and consumes CP1. Fresh parallel lines are placed beyond all
endpoint first coordinates, then transported by the constructed smooth finite
point move. Their straight derivatives are injective; differentiating the
diffeomorphism inverse identity proves that regularity survives transport.

`sphereChartInverse_smooth` and `sphereChartForward_smooth_at` are the named
smooth-chart bridge. They prove smoothness using membership of the actual
stereographic chart in the sphere's maximal smooth atlas and the actual
continuous linear coordinate equivalence. The forward/inverse identities prove
`sphereChartInverse_regular` by the derivative chain rule. This does not infer
smoothness from the previous arbitrary/PL homeomorphism. A pole is chosen outside
all finite endpoints and the smooth planar network is transported through this
actual chart inverse.

**CP3 — original smooth sheets, ALL98.**
`smoothOriginalSheetsTarget_holds` consumes the original continuous sheet maps
which are additionally smooth injective immersions, a finite actual common
image, and a fixed-point-free involution on that intersection. It produces one
`SmoothCleanArcPair` per matching orbit, retaining the two actual smooth regular
real extensions, their exact agreement with the unit-interval clean arcs, all
original endpoints and full original-sheet membership. Every interior misses
the ENTIRE actual intersection, and the whole boundary unions are pairwise
disjoint. `actualSmoothMatchedSheetsConsumer` expands both the extension output
and all geometric conclusions.

`exists_smooth_sheet_network` lifts endpoints through the original map and
composes the NEW smooth regular source network with that same smooth immersion.
The chain rule and the original immersion's injective derivative prove mapped
regularity. The original maps are not replaced. The prior packet is reused only
for its abstract endpoint-uniqueness lemma and finite matching representatives.
The latter gives a bijection from the two copies of the representative set to
the actual intersection. Endpoint uniqueness proves interior avoidance; any
cross-sheet equality must therefore be the same index at the same endpoint.
This supplies the clean-pair and pairwise whole-union conclusions for the newly
selected smooth arcs.

## Actual compilation and safety

Official Lean **4.35.0 Release**, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, compiled all **17 owned modules**
through `environment/build.py`. All builds were sequential. Each attempt retains
the exact source snapshot, environment snapshot, command, output log, exit code,
source/log hashes and, on success, object hash. No watchdog kill occurred.

- `CP1.json`: source-bound point-pushing checkpoint and ALL9 gate.
- `CP2.json`: source-bound smooth regular sphere checkpoint and ALL34 gate.
- `CP3.json`: source-bound original smooth-sheet checkpoint and ALL98 gate.
- `build/AuditSmoothDisjointSphereArcs-001.json` and `.log`: final actual gate.
- `verification.json`: independent receipt/hash/inventory checks by the local
  verification script; `MANIFEST.json`: delivered-file hashes.

The final gate enumerates all **98** owned declarations, including **14 internal
detail/generated declarations** and all constructors, projections and recursors;
there are **0 private declarations**. The current gate and both imported earlier
gates have zero declarations. Every transitive axiom set is contained in
`{propext, Classical.choice, Quot.sound}`. The gate rejects owned axioms, unsafe
or partial declarations, and `implementedBy`. Both frozen target files compiled
on their first attempt and remain byte-identical to their freezes.

All **10 failed attempts** remain in `build/`: five local smooth-section/API
elaboration attempts, one chart derivative/tangent-space elaboration attempt,
three straight-derivative elaboration attempts, and one dependent import run
started after its planar dependency had failed. No mathematical failure is
reported as a successful checkpoint. Failed elaborations that print `sorryAx`
are retained failure evidence; the final all-owned gate excludes it. The passing
local-push source has one benign unused-simp-argument warning.

## Residual scope

All three scoped contracts are proved, with no temporary Core producer left.
The original smooth injective immersions and the matching involution are the
permitted raw data, not outputs of this packet. This packet adds no adapter from
signed/group-ring matching data and no separate filling assembly.

The two constituent sheet arcs are smooth and regular through their endpoints.
No smoothness across the two sheet-switching corners of a closed boundary is
claimed. Compatible whiskers/nullhomotopies, any required corner rounding,
immersed/embedded/framed Whitney disks, disk disjointness, Whitney moves,
DET/Casson handles, geometric cancellation, the same-W product, and the original
Poincaré theorem remain separate obligations.
