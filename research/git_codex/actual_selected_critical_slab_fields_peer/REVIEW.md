# Assembled selected-critical-slab and forward-crossing semantic review

**Verdict: PASS for the exact source semantics reviewed below.** No concrete
mathematical defect was found in the three selected-slab modules composed with
the six frozen forward-crossing modules. This is a bounded independent source
review, not a new compilation, a completed all-owned gate, or an assertion of
the original Poincare theorem. The reviewer authored none of these nine
mathematical modules. No mathematical source, Git/index, or orchestration
state was changed.

The current-source successful official-4.35 receipts are
`SelectedCriticalSlabConditions-008.json`, `SelectedCriticalSlabFields-002.json`,
and `OriginalSelectedCriticalSlabDynamics-005.json` in the selected scope's
`build/`. Their recorded source hashes before/after agree with the three
reviewed hashes below, with `source_stable=true` and `exit_code=0`. This review
did not rerun them. The frozen forward verification records matching hashes
and successful receipts for its six sources. These observations preserve the
distinction between author build evidence and independent source semantics.

At the latest root update, the new selected-slab all-owned Audit was still
LIVE (reported PID 36953, traversing the original transitive closure). **This
review does not claim that gate passed.** Root must bind its real successful
receipt/log separately. No source change or repeated compile is requested by
this semantic verdict.

## Reviewed source binding

Selected scope:
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_selected_critical_slab_fields/`.

| Mathematical source | SHA256 reviewed |
|---|---|
| `SelectedCriticalSlabConditions.lean` | `dd876742d733c482a3a447ba4d51b33389f351bfe75917e38e74d074907bb568` |
| `SelectedCriticalSlabFields.lean` | `799899b9f3c02ea8f026ff692c9bdfc2b85be0a050a22437c264f94743df5766` |
| `OriginalSelectedCriticalSlabDynamics.lean` | `641b8951a7778dbe62d910576acc872f653ffc2cd8ee5cca657e1d1046c9e8d5` |

Frozen forward scope, identified by root as candidate 83512:
`/Users/zeng/Lean4D-worktrees/codex/research/parallel_codex/actual_critical_barrier_flow_20261020/`.

| Mathematical source | SHA256 reviewed |
|---|---|
| `ClosedFirstContact.lean` | `ca8e0ec298f2ff9626bc7f1fdbe517340eb7c14d94833c8ca804d881665965a6` |
| `ActualAnnulusRadiusDynamics.lean` | `d2b6569354ccf7c665ca538f9877bc7f9f2292f30af15ed0a64d3cf5b7672f60` |
| `ActualBarrierNoEntry.lean` | `a6f1ee5628b457d8730955871b697903d699a9300ab682fbe21cd199933c8340` |
| `ActualProtectedCrossing.lean` | `f7ed18602582b159fdc28c12f23ac552b8eef74cae641d083338d375d8bf8aa4` |
| `OriginalProtectedCriticalFlow.lean` | `bf972c8e8764bd3428a07b6a0dfcdf7d8779670c821fe4a0c2deea4f48f85178` |
| `ActualMovedBeltCriticalCrossing.lean` | `a70caa02a09fba626a56f06bacb69716bc89ebed90ba540ed724f30386f7b1ad` |

Only directly required dependency signatures/definitions were additionally
checked: `RegularSphereChart` and `regularSphereChart_levels`,
`selectedSphereChart`/`refinedJointFamily`, `refinedOriginalRealization`, the
boundary-separated original-realization producer, the actual field/complete
native-flow structures and height bounds, and the actual barrier trace.
No full library survey, hash census, or reference rebuild was performed.

## PASS — genuine whole-slab conditions on the selected chart

In `SelectedCriticalSlabConditions.lean:28`, the entire literal CLOSED interval
`[c-h,c+h/2]`, with `h=handleHeight S.chart`, is proved to lie in the SAME
selected chart's produced gap `|t-c|<S.δ`. The proof uses the existing
`regularSphereChart_levels S` bounds, including `h<S.δ/2`, and positive height.
It does not infer whole-window regularity merely from two regular endpoint
levels or select an unrelated smaller gap.

At lines 40–62, the physical functions on the whole closed interval are handled
with the necessary split: away from `c`, use `S.regular` and the literal
original restriction equalities for `g` on bottom/top; at `c`, use actual
boundary-separated physical regularity. Thus both physical-end functions are
noncritical throughout the full window, including its center and endpoints.
There is no invalid inference from native critical-value injectivity to
physical critical-value avoidance.

At lines 66–76, native critical-point uniqueness is also proved on the entire
closed slab. Away from `c`, actual punctured native regularity is used. At
`c`, SAME-function injectivity of native critical values identifies the point
with `q`. This correctly fills the central-value blind spot of a punctured
gap; uniqueness of a critical value alone would not suffice without `hinj`.

## PASS — same refined family, function, field and flow

`SelectedCriticalSlabFields.lean:43` sets
`S := selectedSphereChart D₀ J q`, `J' := refinedJointFamily D₀ J`, and
`Dq := indexTwoChart (J'.interior.D q) hq`. The actual chart in `J'` is
definitionally `S.chart`; no second choice of chart is made.
`indexTwoChart_handleHeight` explicitly transports the handle height across
the index cast. The derived `hOnly`, `hB`, and `hT` therefore concern the SAME
literal interval used by the actual field producer, with the clearance-radius
bound referring to this SAME refined chart.

The call at line 61 supplies those derived conditions to
`exists_joint_safe_slab_field D₀ J' q ...`. Its existing joint-family center
and native-interior lemmas concern `J'`, not an older family. Completeness at
line 62 is obtained from this produced field `V` itself using
`V.has_complete_flow`. There is no supplied desired field, flow, annular
matching, protected-trajectory, or chart-agreement premise.

The actual `ActualRadialExteriorFlow V` type retains complete integral curves,
the group law, joint native smoothness, both physical-end SET preservation,
support preservation, and stationarity off support. This does not assert that
all points on either physical end are fixed pointwise.

## PASS — original M/h/p endpoint and exact Rgood representation

The endpoint at `OriginalSelectedCriticalSlabDynamics.lean:32` takes only the
original Type-0 topological homotopy-sphere data `M`, `h : M ≃ₕ Sphere4`, and
`p : M`, with the original topological/ChartedSpace/T2 instances. Compatible
puncture smoothing, `U`, the original Morse realization, the selected charts,
and the field/flow are outputs. No `hwindow`, chosen gap, singleton-slab,
whole-end-window regularity, field, flow, or no-entry premise is added there.

Crucially, lines 71–76 obtain the original realization `R₀`, then obtain the
genuinely rebuilt boundary-separated `Rsep`, and explicitly define
`Rgood := refinedOriginalRealization Rsep`. This retains the representation
needed for the selected-chart result instead of unpacking an opaque
existential realization and silently assuming that representation.

Through this refinement, `function`, `bottom_function`, `top_function`, `data`,
stage levels/buffers, and the critical-point subtype remain definitionally
those of `Rsep`; its actual stage family is definitionally
`refinedJointFamily Rsep.data (Rsep.inputs.family n)`. Accordingly the call at
lines 83–84 uses `Rsep.data`, `Rsep.inputs.family n`, `hinj`, and
`hphysical q.val q.property.2` for the SAME refined chart in the returned
`Rgood`. No chart from `R₀` is applied to a newly perturbed function.

The retained frame/collar and buffer-transport data at lines 77–81 are likewise
on `Rgood`: actual stage separation is rebuilt there, refined framed tubes
and collars use their existing `Rsep`-to-refined producers, and buffer dynamics
use `originalBufferTransport Rgood n`. Old and new attachment-source colimits
are not identified by a false equality.

The endpoint is correctly universal over each actual index-two stage chart
and each `0<ρ<handleRadius Dq`. It does not claim existence of a particular
index-two critical point, order all handles by index, or select a common
cancellation level. The validity bounds for `ρ` and the initial condition
outside the CLOSED barrier are still real conditional arguments inside the
returned dynamics, not hypotheses on the original `M/h/p` input.

## PASS — forward first contact, annulus calculus and original height

`ClosedFirstContact.lean:16` constructs a first contact from a nonempty compact
closed hitting-time set in `[0,t]`. Initial CLOSED-set avoidance makes the
minimum positive. Continuity rules out first contact in the prescribed open
subset by giving an earlier contact. First-contact time, minimality, and
boundary location are proved, not assumed.

`ActualAnnulusRadiusDynamics.lean:75` reconstructs a first contact with the
actual original chart ball, proves its model radius equals `barrierRadius`,
and justifies inverse-chart cancellation with the actual source-radius bound.
The genuine strict inner/outer radii put that contact inside an OPEN original
chart annulus. Its inverse image under the actual flow provides a preceding
time interval; there is no assumed radial coordinate outside its chart.

The scalar chain rule at lines 20–44 only requires differentiability of the
observable at the current actual point. At lines 101–116, local native inverse
chart smoothness and the split Euclidean norm-square calculus give this for
the SAME `actualRadiusSq Dq`. The actual field's `radius_rate_shell` is zero
on WHOLE matching annulus `A`, not only on `A∩safeSlab`. This distinction is
necessary: a first-contact neighborhood has not yet been proved protected.
The real mean-value argument then makes radius squared constant on the true
preceding closed interval, yielding an earlier point in the original CLOSED
ball and contradicting first-contact minimality.

The proof is not circular. Before no-entry, `Φ.height_mem_crossing_slab` uses
only globally proved `0≤dg(V)≤1` (monotone height and antitone height-minus-time).
It gives literal slab containment for the preceding interval without assuming
safe-set membership. Only AFTER closed-barrier exclusion,
`ActualProtectedCrossing.lean:30` proves membership in `safeSlab`; then lines
42–63 use the field's exact `dg(V)=1` on that set to derive
`g(Φ(x,t))=g(x)+t`. The endpoint uses the unchanged original duration
`(c+h/2)-(c-h)=3h/2` and `h=handleRadius²`, so it reaches the literal outgoing
value `c+handleRadius²/2`, rather than an equal-energy replacement model.

The new original endpoint passes its SAME produced `V`, `Φ`, `Rgood.data`,
chart, radius and initial conditions directly to these forward theorems at
lines 90–93. It supplies every premise those theorems actually require.

The frozen whole-belt consumer additionally derives initial CLOSED-barrier
avoidance for EVERY point of the actual moved compact belt from the earlier
whole-belt clearance/barrier producer (`ActualMovedBeltCriticalCrossing.lean:76–85`).
It uses the incoming trace reconstruction of the chart ball in the actual
attaching tube, not a false inclusion of a whole five-dimensional chart ball
in a four-dimensional level tube. Its retained prior regular transport `B`
and true endpoint memberships are real additional data, not supplied by the
new selected-slab terminal. Given such data on `Rgood`, the latter's universal
pointwise protected crossing can be applied to all those belt points without
another slab-isolation or physical-window premise.

## Obligation status and scope boundary

| Status | Exact obligation |
|---|---|
| PASS | Derive whole selected critical-slab native singleton and both physical-end regular windows on the SAME selected refined chart. |
| PASS | Produce the actual compact native field and its SAME-field complete smooth flow from the original endpoint, with the real protected forward crossing. |
| PASS | Preserve original actual stage frames/collars and buffer transports on the returned `Rgood`. |
| PASS | Frozen forward first-contact, annular scalar-radius and exact original-height argument under its stated real initial conditions. |
| PENDING GATE | New selected-slab all-owned Audit; root reported it LIVE. This review neither reruns nor certifies that gate. |
| NOT REVIEWED HERE | Root's newer frozen reverse-crossing/literal level-complement HOMEOMORPHISM candidate (28 owned declarations). Its existence is not contradicted by the older forward REPORT's historical next-step text. |
| NOT REVIEWED HERE | Root's newly author-compiled `joint_endpoint_eq_local_complement_on_barrier` candidate in `actual_radial_boundary_track_agreement`, using the corrected cutoff `ρ/2`, with its Audit reported running. No acceptance is inferred from that report alone. |
| MISSING FROM THIS ASSEMBLED RESULT | Canonical smooth level-complement Diffeomorph, and full original attachment/pasting compatibility. The newer local agreement candidate is relevant progress, not by itself the full attachment theorem. |
| MISSING FROM THIS ASSEMBLED RESULT | Original choice/order/common-level and working-level group inputs needed for full Whitney/framing/DET/cancellation and the compatible proper product. |
| BLOCKED | None found in the source-semantic obligation reviewed here. The separate pending Audit is not presented as a mathematical obstruction. |

In particular, no future local-track or seam report is counted as proved by
this review. The strict local cutoff matters: `ρ/√2` reaches the radial
boundary and cannot justify a strict open-overlap claim; the root-reported
candidate uses `ρ/2`. That candidate was not needed for the nine-source forward
composition checked here, and its further scope/gate needs separate binding.

The exact supported semantic claim is original-data production of selected
critical-slab dynamics with genuine protected forward trajectories, not a
canonical attachment diffeomorphism, a framed Whitney disk, DET, cancellation,
a proper product, or completion of the original Poincare theorem.
