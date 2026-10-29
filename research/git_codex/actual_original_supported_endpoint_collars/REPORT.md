# Original all-six supported endpoint closed collars

Task: CX-ORIGINAL-SUPPORTED-ENDPOINT-COLLARS, integration contract51dc899bc.

Exact frozen target is proved with SAME original D/B/H/Q/P and actual cap/opposing
physical rooms RC/RO. Generic input `ResidualSourceBoundary J` supplies every
source-circle inclusion; no circle inclusion or successful cutoff is an extra
premise. No root SupportedKTubePair import or dependency cycle is introduced.

Raw OriginalSupportedEndpointCollarsTarget compiled with zero warnings/std3 and
was frozen by exact-scope commit `a86b38b85` before producer source. The parent
uses the unchanged stable Prop:

`AllOriginalSupportedEndpointCollars D B H Q P RC RO :=
  forall i, Nonempty (OriginalSupportedEndpointCollar D B H Q P RC RO i)`.

## Supplied ALL SIX actual source inclusions

`source_branch_residual_inclusion D B hSource i` proves sourceBranchCircle D B i
lies in capResidual J if branchIsCap i=true and opposingResidual J otherwise.
The proof explicitly handles mixed-left/right, cap-self BOTH feet, and opposing-
self BOTH feet. It uses hSource's actual residual/cell intersection equalities
through the existing cap_source_boundary_subset/opposing_source_boundary_subset
lemmas. The self-circle inclusions use the corresponding left/right member of
the original union. `branchIsCap` tags source family, not the local side Bool.

`source_branch_circle_in_new_base` then DERIVES inclusion in the correct new
base by the actual RC/RO coordinate.source_contains. The source circle, center,
plumbing radius, self-branch order and selected packet remain literal.

## Positive WHOLE CLOSED collars in the common strip

For each original branch, compactness of the whole actual circle and openness of
the selected new base give a positive metric thickening contained in that base.
Explicit min/half cuts choose eps strictly below that thickening, the already
supplied actual cutoff.innerWidth, and old selected collar.eps. Eta is positive
and STRICTLY below BOTH new normal radii via
`endpointCommonRadius = min RC.coordinate.radius RO.coordinate.radius`, and below
the old selected collar.eta.

The entire original CollarParameters eps eta domain, including both radial
boundary levels and the whole closed normal disk, enters

`branchEndpointDomain = branchIsCap-selected base × ball 0 endpointCommonRadius`.

This is ONE shared normal strip for both residual source families. The old
collar's parameterInclusion retains Circle, radial cut and normal values
pointwise; source agreement is definitional equality. It also proves every point
lies in the SAME old K-product domain. No K/chart/map/radius is reselected apart
from the explicitly smaller positive collar cuts.

## Exact aggregate/SAME K/native chart endpoint

Actual aggregate P.finish_radial, with eps below the already proved positive
cutoff plateau, gives literal endpoint aggregate=SAME selected K at EVERY collar
point. Applying SAME branch F.H gives equality with the original old collar map
at exactly parameterInclusion of the SAME u/cut/w. Original collar.chart_identity
then proves the native chart product equation with its original left/right
output normalization and centerNormal map. These are pointwise equations, not
setwise image identifications.

## Actual enclosing endpoint chart and parameter uniqueness

`endpointPhysical_injOn_new_domain D B H Q P RC RO i` proves injectivity on the
LARGER selected base/common normal endpoint domain. Actual RC/RO physical open
embedding at time1 supplies injectivity, restricted to the common normal strip.
ALL SIX branch F.H equalities are proved by branch_bundle reduction; source-family
tag selection is retained even for the right cap-self branch.

The collar's parameter_unique follows this actual enclosing injectivity and the
proved collarSource_injective with positive radial coordinate. It does not infer
pointwise inverse agreement from setwise images.

## Validation and limits

See VERIFICATION.json and final AuditOriginalSupportedEndpointCollars receipt.
Every owned/private/generated declaration receives std3 and declaration safety
checks. Exact producer type is literally the frozen target constant. Actual
supplier closure requires hSource boundary suppliers, RC/RO source containment
and physical embeddings, aggregate whole-collar endpoint, exact old collar chart
law/source domain/radial positivity, true parameter inclusion/injectivity and
compact-circle thickening.

Official Lean4.35, source-bound source/snapshot/environment/wrapper/log/object
receipts. Needed compiled aggregate/residual/peer providers are recorded as unique
prefix additions before the unchanged root path and aliases. Effective input
objects and exact source Git provenance are bound to aggregate3e58fb29a,
physical-roomd45621714, source-rooms6794893ca, old original-Kb5b661623 and existing
boundary suppliers. No root or foreign scope is modified.

SourceCore-001/002 failed due to an uninferred domRestrict function and partial
endpoint function simplification; the former also had deprecated ite names.
Exact failed bytes/logs are retained. SourceCore-003 proves all six source and
endpoint-injectivity claims with zero warnings/std3. Main collars Core-001
accepted the full geometry on its FIRST compilation with zero warnings/std3.

Root owns full original witness/ledger and forget assembly, and future true
cell/tube overlap compatibility. No global ambient isotopy, whole-U collapse,
normal-frame equality or original Poincare completion is claimed. Independent
semantic review remains pending.
