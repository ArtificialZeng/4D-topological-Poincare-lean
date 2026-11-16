# LEAD-CX-H1-ARC — continuation 2

Claude leads. The accepted Euclidean theorem E and its frozen source are
unchanged. This continuation proves the requested new Euclidean endpoint
lemmas and supplies the explicitly named conditional transport reduction.
The unconditional H1 leaf T is **not proved**.

## New Euclidean endpoint results (deliverable a)

`ARC.endpoint_coordinate` constructs the smooth local inverse η of
`t ↦ ℓ (γ t - q)` at a regular endpoint. It proves smoothness on one actual
open interval, η(0)=1, η'(0)=1, and both local inverse identities.

`ARC.endpoint_graph_straightening` constructs an actual smooth homeomorphism
φ of E with smooth inverse, φ(q)=q, and φ equal to the identity off an
arbitrarily prescribed ball B(q,R). On a smaller interval,

```
φ (γ (η s)) = q + s • w.
```

`ARC.endpoint_parameter_straightening` proves the stronger parametrised form:

```
φ (γ t) = q + (t-1) • w       for t near 1.
```

This stronger form fits the exact terminal seed germ without a separate
reparametrisation. These statements assume γ is globally smooth,
γ(1)=q, γ'(1)=w, and ℓ(w)=1. They do not assume injectivity of γ.

The construction is a compactly supported correction with zero first jet at
the endpoint. `small_jet_extension` produces a globally smooth, ball-supported
extension F with Lipschitz K<1. The accepted perturbation inverse theorem gives
a genuine global smooth inverse. There is no topological-only extension hidden
in the proof.

Helpers: `cutoff_lipschitz`, `cutoff_smooth`, `small_jet_extension`.

## Frozen transport interfaces (deliverable b)

`source/ARCTransportStatements.lean` is frozen by
`ARC_TRANSPORT_FREEZE.sha256`. It uses the actual stratum subtype
`St A := arcStratum U A.placement` and
`exterior A := {x | x.val ∈ A.support ∧ x.val ∉ X}`.

`ChartMove` is a homeomorphism of St, compactly supported inside an exterior
chart, with a smooth Euclidean conjugate and explicit smooth-curve and immersion
laws in both directions. `composite` is a finite list of these moves. Moves
along a face act on the face stratum; no ambient homeomorphism supported only
on the boundary is asserted.

`Seed`, `TargetCollar`, `Prepared` and `Connector` spell out the intermediate
geometry. The target collar has tangential dimension at least three and
`N.ρ = N.c - s`. Its positive axis is exterior. Prepared seeds have the exact
straight terminal germ. Connectors have the exact one-point image intersection
with the prepared seed and matching straight initial germ.

The frozen proof obligations are `MoveTarget`, `SeedTarget`,
`JoinedTipsTarget`, `ReachTarget`, `EndTarget`, `ConnectorTarget`, and
`AssemblyTarget`. Mixed placement is excluded by the existing ArcRequest.
No frozen original I2 declaration was edited.

## Step proofs and useful parts (deliverable c)

* Step 1, ARCTransportMoves: inverse and finite-composite laws, preservation of
  exterior, compact support of composites, identity near every protected
  endpoint, and preservation of smoothness, injectivity and immersion. The
  local chart-move constructor `MoveTarget` itself remains open.
* Seed ingredient, ARCSeedAxis: uses the actual `HCLevelCollars.fflow` to prove
  smoothness on a collar interval, the exact level equation, injectivity,
  exterior membership at positive axis time, and preservation of both side
  strata. It does not assert that the already supplied level-flow package is
  a full product chart.
* Step 3, ARCTransportReach: topological propagation directly on the stratum
  subtype. `orbit_joined` proves propagation along any actual exterior path;
  `reachTarget_of_joinedTips : JoinedTipsTarget U → ReachTarget U` discharges
  the complete orbit argument. `ReachTarget` itself has the `MoveTarget`
  premise, exactly as frozen.
* Step 4, ARCEndStraight and ARCEndParam: the new Euclidean input is fully
  proved, including exact original-parameter straightening. Transfer through
  the actual stratum chart is still required by `EndTarget`.
* Step 5, ARCConnectorAvoidance and ARCConnectorLocal: the forbidden offset
  image has Hausdorff dimension at most one; arbitrarily small offsets avoid
  all intersections where χ is nonzero. The local version only assumes
  `ContDiffOn` on an arbitrary parameter set, suitable for the portion of a
  curve inside a chart. All offset connectors are smooth, injective and
  immersed. Compactness separates excluded endpoints from closed curve
  pieces. A nonnegative smooth χ with exactly the required open middle
  support is constructed. Actual collar/support placement and the χ=0
  portions still have to be assembled in `ConnectorTarget`.
* Step 6, ARCTransportGlue: `smooth_glue` works directly with W U and a common
  smooth model on the relevant half-germs. It does not require the unused
  branch extensions to agree. `injective_glue` proves global injectivity from
  the exact one-point image intersection. The reparametrisation to Disk 1 and
  all eight original core clauses still have to be assembled in
  `AssemblyTarget`.

## Compiled conditional fallback (deliverable d)

Namespace: `Poincare4D.H1.Handle.H1I2.ARCTransport`.

```lean
exactArcCoreTarget_of_transportTargets :
  MoveTarget U → SeedTarget U → JoinedTipsTarget U → EndTarget U →
  ConnectorTarget U → AssemblyTarget U → exactArcCoreTarget U

arcSiteLeaf_of_transportTargets :
  MoveTarget U → SeedTarget U → JoinedTipsTarget U → EndTarget U →
  ConnectorTarget U → AssemblyTarget U → ArcSiteLeaf U
```

The reduction constructs the intermediate seed/collar, finite moved tip,
prepared end and connector, then invokes the single-junction assembly and the
previous `arcSiteLeaf_of_exactCore`. `ReachTarget` is proved from the named
joined-tip statement. The conditional result assumes no `exactArcCoreTarget`
or `ArcSiteLeaf` supplier and does not claim either unconditionally.

## Exact open statements and one-line attempts

All six statements below have the exact types frozen in
`source/ARCTransportStatements.lean`.

| Open statement | What was tried/proved; remaining construction |
|---|---|
| `MoveTarget U` | Proved every finite-move/inverse/support/smoothness law; did not construct the chart-supported homeomorphism and smooth action laws in actual interior/face charts. |
| `SeedTarget U` | Proved the actual negative-time collar axes smooth, injective, exterior and stratum-preserving; global Disk-1 seed extension and target product-chart construction remain. |
| `JoinedTipsTarget U` | Proved topological orbit propagation on St; comparison of the actual request path with the collar half-balls remains. |
| `EndTarget U` | Proved compact Euclidean graph and exact-parameter straightening; transfer to the target stratum chart and packaging the moved seed remain. |
| `ConnectorTarget U` | Proved the chart-local dimension/null-image avoidance, cutoff and endpoint separation ingredients; zero-cutoff portions, support and native immersion packaging remain. |
| `AssemblyTarget U` | Proved native-manifold smooth gluing and separated-image injectivity; matching rescalings, Disk-1 conversion and all endpoint/transversality clauses remain. |

Consequently `exactArcCoreTarget U`, the frozen `ArcSiteLeaf U`, and an
unconditional `arcSiteLeaf_holds` remain open. No unconditional declaration of
that name is introduced. The fallback is an honest decomposition, not a
resolution of T. The previous generic “manifold transport gap” has been split
into these explicit interfaces and the proved components listed above.

## Build and audit record

Every new official source was first probed successfully and inspected before
its official build. Every new proof module currently has official attempt 001
exit 0. No new failing official attempts or watchdog kills occurred. The old
ARCTurn-001/002 history and prior protocol incidents remain in HANDOFF.md.
No artificial repeat builds were spent to exhaust strike counters.

All modules are at most 300 lines. Existing environment wrappers, toolchain,
imports and accepted files were preserved; no dependency rebuild, network,
subagent, install, Git state change or environment edit was used. All writes
are in this authorized scope. Exact successful receipt/source/probe hashes,
freeze verification, full official exit table and the throwing audit result
are recorded in HANDOFF.md and ARCManifest.json when final verification ends.

The continuation-1 report is preserved as ARC_REPORT_CONTINUATION1.md.
