# HA2b author report

Status: PARTIAL, exact `handleGlueTarget_holds` not yet supplied.
`HGBasic` (125 lines): official attempts 001/002 exit 1 (coordinate-continuity
elaboration); attempt 003 exit 0. The exact R2 models suffice for the proved
compact-embedding and thin-edge results; R2.1 inverses are not assumed.

Proved: cutoff nonnegativity and vanishing, `mu0 <= mu1`, compactness of
`modelRegion`, the thin-edge identity `mu0 = mu1 = 0`, the associated fixed-point
lemma, unchanged tail outside `O`, inclusion `X <= M.tail`, closed embeddings
of the chart regions, and closedness of the chart trace images.

`HGAudit` is being run over all declarations owned by HGBasic, including
generated declarations, with throwing axiom and constant-closure checks.

Still required: frontier/trace chart identities, cocore parametrization,
finite closed pasting, stratum checks, and assembly of the exact frozen target.
The original `poincare_4d_topological` is incomplete.

## HGPaste checkpoint

`HGPaste-002.json` official exit 0 (001 exit 1, API/elaboration repairs).
Proved finite closed pasting of continuous maps and homotopies, with exact
restriction equalities. `hg_stratRetract_of_closed_patches` preserves every
field of `StratRetract`, including both bottom/top preservation laws.
Its explicit hypotheses are a finite closed cover, local retraction laws,
and agreement on overlaps; the model-specific cover and local laws still
need to be supplied. HGBasic passed throwing audit HGAudit-001, exit 0:
15 owned declarations, 35123 constants in closure, exactly standard 3 axioms.
An expanded audit over HGBasic and HGPaste is now running.

## HGTransport checkpoint

`HGTransport-002.json` official exit 0 (001 failed on a namespace name).
The actual R2 trace chart has a continuous inverse, constructed from
compactness and injectivity, without any R2.1 hypothesis.
`hg_transport_homotopy` continuously conjugates any trace-preserving model
homotopy; `hg_two_transported_homotopies` extracts both HA2a homotopies
and proves that each transported map fixes every thin-edge point.
The complete homotopy laws are available by the transport equality and
the original HA2a fields, but have not yet been packaged into the global
local-patch structure. HGAudit-002 passed for HGBasic/HGPaste (44 roots,
35185 closure constants, standard 3 axioms); the expanded audit is running.

## HGGeometry checkpoint

`HGGeometry-002.json` official exit 0 (001 failed on local type elaboration).
Proved exact chartwise tail membership, openness of the original chart
restricted to `modelOpen`, positive `mu1` implies interior of the new tail,
and `hg_core_done`: every given site core is contained in that interior.
This uses the original R2 data, without a smooth inverse.
HGAudit-003 passed all previous modules (55 roots, 35204 closure constants,
standard 3 axioms); expanded audit over HGGeometry is running.

## HGFrontier checkpoint

`HGFrontier-002.json` official exit 0 (001: a no-progress dsimp call).
Proved `hg_frontier_chart_iff`: for `w in modelOpen`,
`M.chart i w in frontier M.tail` iff `mu1 w = 0`, assuming the supplied
closedness of M.tail. A zero point has nonzero z, and increasing its z
radius strictly decreases mu1 while staying in the chart near the point.
No derivative or R2.1 inverse hypothesis is required.
HGAudit-004 passed the first four modules (72 roots, 35236 closure constants,
standard 3 axioms); expanded audit including HGFrontier is running.

## HGOldFrontier checkpoint

`HGOldFrontier-002.json` official exit 0 (001: no-progress simplification).
Old zero-level points do not lie in interior X, even on the closed chart
edge. Proved exact old-interior and trace membership on `modelOpen`,
all chart trace images lie in the actual trace, an exact finite trace cover
by the residual and chart trace images, and closedness of the residual.
HGAudit-005 passed the first five modules (80 roots, 35265 closure constants,
standard 3 axioms); expanded audit including HGOldFrontier is running.

## HGResidual checkpoint

`HGResidual-002.json` official exit 0 (001: definitional reductions).
The residual piece lies in frontier X. The chart image of `modelCore`
is exactly the given site disk. The full core target is contained in the
actual trace, and its preimage in any chart trace is exactly the HA2a core
target. HGAudit-006 passed the first six modules (89 roots, 35279 closure
constants, standard 3 axioms); expanded audit including HGResidual is running.

## HGStrata checkpoint

`HGStrata-001.json` official exit 0. Bottom and top are disjoint by
their literal cylinder heights. `hg_chart_side_preserved` proves that
any face-preserving model map with values in the model region preserves
both physical sides, using `M.face` and `M.off_face`.
HGAudit-007 passed the first seven modules (101 roots, 35299 closure
constants, standard 3 axioms); expanded audit including HGStrata is running.

## HGCoreGlue checkpoint

`HGCoreGlue-003.json` official exit 0 (001: Prop-to-Type elimination;
002: unfolding the homeomorphism and specifying physical side).
`hg_retract_core` proves the EXACT `HandleResultR2.retract_core` field:
`modelRetractTarget -> IsClosed M.tail -> StratRetract U
(trace .attach X M.tail) (frontier X union union_i (S i).disk)`.
No extra geometric input or R2.1 inverse is assumed. The proof pastes
the transported HA2a core homotopy with the residual identity over the
actual finite closed trace cover. Every homotopy law and both strata
preservation laws are included. HGAudit-008 passed the first eight
modules (111 roots, 35311 closure constants, standard 3 axioms).
Expanded audit including HGCoreGlue is running.

Remaining for exact HA2b: actual CocoreR2 parametrizations and the second
retraction; the exact `handleGlueTarget_holds` is still not supplied.

## HGCocoreRadius checkpoint

`HGCocoreRadius-002.json` official exit 0 (001: normalize interval membership
before nonlinear arithmetic). There is a fixed radius `0 < r <= 1` at
which `-r^2 - 1 + 2 beta(2 r^2) = 0`. The scalar height is strictly
decreasing for nonnegative radius. `hg_modelCocore_ball` identifies
`modelCocore` exactly with `modelDomain intersect {x=0, norm z <= r}`.
This supplies the radius for the required sup-norm/Euclidean radial map.
HGAudit-009 passed all first nine modules (128 roots, 35329 closure constants,
standard 3 axioms); expanded audit including HGCocoreRadius is running.

## HGCocoreMap checkpoint

`HGCocoreMap-001.json` official exit 0. `hg_cubeMap` is a globally
continuous radial conversion from `Disk n x Real` (sup norm) into
`Disk (n+1)` (Euclidean norm), injective on the closed unit ball. Its
norm is exactly `r * min 1 (norm q)`. The coordinate stacking puts
`q.2` first, so it can preserve the half-cocore face.
HGAudit-010 passed the first ten modules (139 roots, 35351 closure
constants, standard 3 axioms); expanded audit including HGCocoreMap is running.

## HGCocoreSurj checkpoint

`HGCocoreSurj-002.json` official exit 0 (001: scalar reassociation).
The radial conversion is surjective onto the Euclidean radius-r closed ball.
Its first coordinate is zero iff q.2 is zero, and nonnegative iff q.2 is
nonnegative, for r > 0. HGAudit-011 passed the first eleven modules
(154 roots, 35385 closure constants, standard 3 axioms); expanded audit
including HGCocoreSurj is running.

## HGZMap checkpoint

`HGZMap-001.json` official exit 0. The radial conversion is now typed
exactly as `CD k -> Disk (5-k)` for k=1,2, with continuity, norm formula,
injectivity, surjectivity, and first-coordinate face/sign identities.
HGAudit-012 passed the first twelve modules (163 roots, 35395 closure
constants, standard 3 axioms); expanded audit including HGZMap is running.

## HGCocoreModel checkpoint

`HGCocoreModel-001.json` official exit 0. `hg_cocoreParam` is globally
continuous into `modelOpen`, injective on `cocoreDom`, with image exactly
`modelCocore`. A continuous clamp of q.2 outside the half-cocore domain
keeps the global map inside the chart without changing its restriction
to the required half-ball. Its norm on the domain is exactly r * norm q.
HGAudit-013 passed the first thirteen modules (181 roots, 35419 closure
constants, standard 3 axioms); expanded audit including HGCocoreModel is running.

## HGCocore checkpoint

`HGCocore-003.json` official exit 0 (001: missing namespace open; 002:
explicit dimension bounds and half-face rewriting). `hg_makeCocore`
constructs actual `CocoreR2` values, with global continuity, injectivity,
boundary in the new frontier, interior in the trace off that frontier,
correct physical strata, and support in O. `hg_makeCocore_set` identifies
its set exactly with the chart image of `modelCocore`.
HGAudit-014 passed the first fourteen modules (197 roots, 35438 closure
constants, standard 3 axioms); expanded audit including HGCocore is running.
Remaining: residual lies in the NEW frontier, second global retraction,
and the final exact HandleResultR2 assembly.

## HGNewFrontier checkpoint

`HGNewFrontier-002.json` official exit 0 (001: normalize set membership).
All changes from X to M.tail lie in a closed compact set contained in
the open chart images. It follows that the residual lies in frontier
M.tail. The new-frontier identity now holds on the ENTIRE closed model
trace, including its thin edge. HGAudit-015 passed the first fifteen
modules (215 roots, 35471 closure constants, standard 3 axioms); expanded
audit including HGNewFrontier is running.

## HGCocoreGlue checkpoint

`HGCocoreGlue-003.json` official exit 0 (001: section hypotheses must
be included explicitly; 002: documentation placement).
`hg_retract_cocore` proves the exact second retraction for any cocores
whose sets are the chart images of `modelCocore`; `hg_makeCocore_set`
supplies this equality for the constructed cocores. All retraction and
both physical-stratum laws are included. Final assembly HGMain is running.
The expanded throwing audit is awaiting the current run before being
advanced to this new module.

## HGMain checkpoint

`HGMain-001.json` official exit 0, source unchanged.
`Poincare4D.H1.Handle.handleGlueTarget_holds : handleGlueTarget U`
is now proved for the EXACT frozen R2 statement. It assumes HA2a only
as specified inside handleGlueTarget, uses the original R2 HandleModel,
and constructs both actual retractions and every CocoreR2 field.
HGAudit-016 passed the first sixteen modules (227 roots, 35483 closure
constants, standard 3 axioms). The stage-17 audit is now running; the
final audit will import HGMain and throw on an exact terminal type mismatch.
The original poincare_4d_topological remains incomplete.

## Stage-17 audit checkpoint

HGAudit-017 official exit 0: all seventeen support modules, 241 owned
roots, 35498 closure constants, exactly propext/Classical.choice/Quot.sound.
HGAudit-018 is now running over all eighteen proof modules, with the
throwing exact frozen terminal type check and explicit terminal axiom print.

---

# HA2b checkpoint after HGBasic

Task LEAD-CX-H1-HANDLE-GLUE; Claude leads. Work confined to this scope.
`HGBasic-003.json`: official exit 0. Earlier attempts 001/002 exit 1, fixed.
Module complete; no further retries needed. HGAudit pending.

Exact target `Poincare4D.H1.Handle.handleGlueTarget U` remains OPEN.
Continue with a finite closed pasting theorem and transport of the supplied
model homotopies. See PLAN.md for the precise remaining geometry.
No claim of the original theorem is made. No state-changing Git, network,
sub-agents, environment or frozen-source edits were used.

## HGPaste checkpoint

`HGPaste-002.json` official exit 0 (001 exit 1, API/elaboration repairs).
Proved finite closed pasting of continuous maps and homotopies, with exact
restriction equalities. `hg_stratRetract_of_closed_patches` preserves every
field of `StratRetract`, including both bottom/top preservation laws.
Its explicit hypotheses are a finite closed cover, local retraction laws,
and agreement on overlaps; the model-specific cover and local laws still
need to be supplied. HGBasic passed throwing audit HGAudit-001, exit 0:
15 owned declarations, 35123 constants in closure, exactly standard 3 axioms.
An expanded audit over HGBasic and HGPaste is now running.

## HGTransport checkpoint

`HGTransport-002.json` official exit 0 (001 failed on a namespace name).
The actual R2 trace chart has a continuous inverse, constructed from
compactness and injectivity, without any R2.1 hypothesis.
`hg_transport_homotopy` continuously conjugates any trace-preserving model
homotopy; `hg_two_transported_homotopies` extracts both HA2a homotopies
and proves that each transported map fixes every thin-edge point.
The complete homotopy laws are available by the transport equality and
the original HA2a fields, but have not yet been packaged into the global
local-patch structure. HGAudit-002 passed for HGBasic/HGPaste (44 roots,
35185 closure constants, standard 3 axioms); the expanded audit is running.

## HGGeometry checkpoint

`HGGeometry-002.json` official exit 0 (001 failed on local type elaboration).
Proved exact chartwise tail membership, openness of the original chart
restricted to `modelOpen`, positive `mu1` implies interior of the new tail,
and `hg_core_done`: every given site core is contained in that interior.
This uses the original R2 data, without a smooth inverse.
HGAudit-003 passed all previous modules (55 roots, 35204 closure constants,
standard 3 axioms); expanded audit over HGGeometry is running.

## HGFrontier checkpoint

`HGFrontier-002.json` official exit 0 (001: a no-progress dsimp call).
Proved `hg_frontier_chart_iff`: for `w in modelOpen`,
`M.chart i w in frontier M.tail` iff `mu1 w = 0`, assuming the supplied
closedness of M.tail. A zero point has nonzero z, and increasing its z
radius strictly decreases mu1 while staying in the chart near the point.
No derivative or R2.1 inverse hypothesis is required.
HGAudit-004 passed the first four modules (72 roots, 35236 closure constants,
standard 3 axioms); expanded audit including HGFrontier is running.

## HGOldFrontier checkpoint

`HGOldFrontier-002.json` official exit 0 (001: no-progress simplification).
Old zero-level points do not lie in interior X, even on the closed chart
edge. Proved exact old-interior and trace membership on `modelOpen`,
all chart trace images lie in the actual trace, an exact finite trace cover
by the residual and chart trace images, and closedness of the residual.
HGAudit-005 passed the first five modules (80 roots, 35265 closure constants,
standard 3 axioms); expanded audit including HGOldFrontier is running.

## HGResidual checkpoint

`HGResidual-002.json` official exit 0 (001: definitional reductions).
The residual piece lies in frontier X. The chart image of `modelCore`
is exactly the given site disk. The full core target is contained in the
actual trace, and its preimage in any chart trace is exactly the HA2a core
target. HGAudit-006 passed the first six modules (89 roots, 35279 closure
constants, standard 3 axioms); expanded audit including HGResidual is running.

## HGStrata checkpoint

`HGStrata-001.json` official exit 0. Bottom and top are disjoint by
their literal cylinder heights. `hg_chart_side_preserved` proves that
any face-preserving model map with values in the model region preserves
both physical sides, using `M.face` and `M.off_face`.
HGAudit-007 passed the first seven modules (101 roots, 35299 closure
constants, standard 3 axioms); expanded audit including HGStrata is running.

## HGCoreGlue checkpoint

`HGCoreGlue-003.json` official exit 0 (001: Prop-to-Type elimination;
002: unfolding the homeomorphism and specifying physical side).
`hg_retract_core` proves the EXACT `HandleResultR2.retract_core` field:
`modelRetractTarget -> IsClosed M.tail -> StratRetract U
(trace .attach X M.tail) (frontier X union union_i (S i).disk)`.
No extra geometric input or R2.1 inverse is assumed. The proof pastes
the transported HA2a core homotopy with the residual identity over the
actual finite closed trace cover. Every homotopy law and both strata
preservation laws are included. HGAudit-008 passed the first eight
modules (111 roots, 35311 closure constants, standard 3 axioms).
Expanded audit including HGCoreGlue is running.

Remaining for exact HA2b: actual CocoreR2 parametrizations and the second
retraction; the exact `handleGlueTarget_holds` is still not supplied.

## HGCocoreRadius checkpoint

`HGCocoreRadius-002.json` official exit 0 (001: normalize interval membership
before nonlinear arithmetic). There is a fixed radius `0 < r <= 1` at
which `-r^2 - 1 + 2 beta(2 r^2) = 0`. The scalar height is strictly
decreasing for nonnegative radius. `hg_modelCocore_ball` identifies
`modelCocore` exactly with `modelDomain intersect {x=0, norm z <= r}`.
This supplies the radius for the required sup-norm/Euclidean radial map.
HGAudit-009 passed all first nine modules (128 roots, 35329 closure constants,
standard 3 axioms); expanded audit including HGCocoreRadius is running.

## HGCocoreMap checkpoint

`HGCocoreMap-001.json` official exit 0. `hg_cubeMap` is a globally
continuous radial conversion from `Disk n x Real` (sup norm) into
`Disk (n+1)` (Euclidean norm), injective on the closed unit ball. Its
norm is exactly `r * min 1 (norm q)`. The coordinate stacking puts
`q.2` first, so it can preserve the half-cocore face.
HGAudit-010 passed the first ten modules (139 roots, 35351 closure
constants, standard 3 axioms); expanded audit including HGCocoreMap is running.

## HGCocoreSurj checkpoint

`HGCocoreSurj-002.json` official exit 0 (001: scalar reassociation).
The radial conversion is surjective onto the Euclidean radius-r closed ball.
Its first coordinate is zero iff q.2 is zero, and nonnegative iff q.2 is
nonnegative, for r > 0. HGAudit-011 passed the first eleven modules
(154 roots, 35385 closure constants, standard 3 axioms); expanded audit
including HGCocoreSurj is running.

## HGZMap checkpoint

`HGZMap-001.json` official exit 0. The radial conversion is now typed
exactly as `CD k -> Disk (5-k)` for k=1,2, with continuity, norm formula,
injectivity, surjectivity, and first-coordinate face/sign identities.
HGAudit-012 passed the first twelve modules (163 roots, 35395 closure
constants, standard 3 axioms); expanded audit including HGZMap is running.

## HGCocoreModel checkpoint

`HGCocoreModel-001.json` official exit 0. `hg_cocoreParam` is globally
continuous into `modelOpen`, injective on `cocoreDom`, with image exactly
`modelCocore`. A continuous clamp of q.2 outside the half-cocore domain
keeps the global map inside the chart without changing its restriction
to the required half-ball. Its norm on the domain is exactly r * norm q.
HGAudit-013 passed the first thirteen modules (181 roots, 35419 closure
constants, standard 3 axioms); expanded audit including HGCocoreModel is running.

## HGCocore checkpoint

`HGCocore-003.json` official exit 0 (001: missing namespace open; 002:
explicit dimension bounds and half-face rewriting). `hg_makeCocore`
constructs actual `CocoreR2` values, with global continuity, injectivity,
boundary in the new frontier, interior in the trace off that frontier,
correct physical strata, and support in O. `hg_makeCocore_set` identifies
its set exactly with the chart image of `modelCocore`.
HGAudit-014 passed the first fourteen modules (197 roots, 35438 closure
constants, standard 3 axioms); expanded audit including HGCocore is running.
Remaining: residual lies in the NEW frontier, second global retraction,
and the final exact HandleResultR2 assembly.

## HGNewFrontier checkpoint

`HGNewFrontier-002.json` official exit 0 (001: normalize set membership).
All changes from X to M.tail lie in a closed compact set contained in
the open chart images. It follows that the residual lies in frontier
M.tail. The new-frontier identity now holds on the ENTIRE closed model
trace, including its thin edge. HGAudit-015 passed the first fifteen
modules (215 roots, 35471 closure constants, standard 3 axioms); expanded
audit including HGNewFrontier is running.

## HGCocoreGlue checkpoint

`HGCocoreGlue-003.json` official exit 0 (001: section hypotheses must
be included explicitly; 002: documentation placement).
`hg_retract_cocore` proves the exact second retraction for any cocores
whose sets are the chart images of `modelCocore`; `hg_makeCocore_set`
supplies this equality for the constructed cocores. All retraction and
both physical-stratum laws are included. Final assembly HGMain is running.
The expanded throwing audit is awaiting the current run before being
advanced to this new module.

## HGMain checkpoint

`HGMain-001.json` official exit 0, source unchanged.
`Poincare4D.H1.Handle.handleGlueTarget_holds : handleGlueTarget U`
is now proved for the EXACT frozen R2 statement. It assumes HA2a only
as specified inside handleGlueTarget, uses the original R2 HandleModel,
and constructs both actual retractions and every CocoreR2 field.
HGAudit-016 passed the first sixteen modules (227 roots, 35483 closure
constants, standard 3 axioms). The stage-17 audit is now running; the
final audit will import HGMain and throw on an exact terminal type mismatch.
The original poincare_4d_topological remains incomplete.

## Stage-17 audit checkpoint

HGAudit-017 official exit 0: all seventeen support modules, 241 owned
roots, 35498 closure constants, exactly propext/Classical.choice/Quot.sound.
HGAudit-018 is now running over all eighteen proof modules, with the
throwing exact frozen terminal type check and explicit terminal axiom print.

## Final audit

HGMain-001 exit 0. HGAudit-018 exit 0: exact frozen R2 type, 242 owned
declarations, 35505 closure constants, standard 3 axioms. All source
and object hashes match. AUTHOR_VERIFIED; Claude review/integration next.
