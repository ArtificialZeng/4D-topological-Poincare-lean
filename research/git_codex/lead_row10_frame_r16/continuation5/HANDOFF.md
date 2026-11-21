# Row 10 continuation 5 handoff

Open own terminal leaves **16 → 15**. The Row 8 supplier stays at one.
The reduction counts the universal separation theorem and removal of the
independent upper-diagonal input against one new input from the sphere split.
Read [LEAVES_ROW10.md](LEAVES_ROW10.md) for the exact types and counts.

## T1. R4.2 decisions and B6.TARGET

- `R10FStatementsR42` is frozen and officially built. `R10FFrameR42`
  re-proves the corrected terminal `row10Target_of_named_leaves`. The
  compact design has one specified relation `closedDesignWhGen` on its
  closed raw carrier, with height one at the missing rim.
- `R10FClosedRimR42` and `R10FClosedEmbeddingR42` give the nonempty normal
  rim, exact saturation, and dense open embedding of the accepted open
  design. `frontierSlice_top_empty` proves that the constant-true slice
  and any corresponding binding domain are empty. Its branch map still
  covers the entire compact realization by the accepted association contract.
- `R10FPortFrontierR42.next_ports_disjoint_positive` checks the actual
  next open attaching interiors at all depths. Existing fork overlap
  inclusion remains the terminal hypothesis. The full frontier identity
  and marked compact-extension comparison remain outside the assembly.
- `R10FSphereTargetR42.alphaSphereTarget` and
  `R10FStatementsR42.b6_target_on_placement` prove B6.TARGET using the
  accepted α recognition, full collar binding, exact negative-face equality,
  and proper β interior quotient. The proof constructs the quotient
  homeomorphism, including its finite and infinity fibers. B6.SOURCE is a
  separate leaf at the actual defining data. B8 uses the induced target.

## T2. Meeting and β

- `sep_of_meeting` proves separation for every exact R4 meeting. It excludes
  disk and bare-gap frontier points by support inside the ideal core. It rules
  out bare-gap interior points by α-injectivity on a neighborhood with a varying
  normal coordinate.
- `explicit_beta_not_sep` and `no_meeting_with_explicit_beta` test the
  actual R4 witness. Its disks are inside its wide collar. Its existence
  does not establish existence of the selected meeting.
- `proper_iff_avoids_positive` reduces properness exactly to the compact
  gap-plus closure test in the ambient compact realization. The meeting's
  metric range gives Hausdorff β. The proof uses closedness of a quotient with
  compact connected fibers out of the locally compact retained source.
- `meeting_descent_of_fibers` gives the descent and range identification on
  the exact representative equations, subject to the remaining meeting
  geometry, matching fibers and properness. `compactMetric_of_actual`
  supplies the diagonal metric. Paired null closed cells remain an open
  producer route for B8.
- `b8_protected_of_meeting` produces the protected set on the induced sphere.
  `beta_sphere_singular_countable` uses the selected countable disk and hole
  indices. `SphereResidualOn` keeps finiteness at each positive scale and
  nowhere density.

## T3. Source

- For every selected placement, `relativeEngulfing_of_protected_charts`
  proves the full relative small-ball conclusion from
  `ProtectedUpperChartLeaf P`. F:1683–1697 uses engulfability of the actual
  one-complex spine, which is the unresolved chart-supplier step in Lean.
  `exists_protected_upper_neighborhoods` proves openness, separation and
  avoidance before the smooth chart requirement. No use of the Row 8
  assembly is required in the conditional proof.
- `initial_image_boundary` proves the initial finite image has exactly the
  correct root boundary. `host_boundary_iff_balls` isolates the separate
  contact check for the added level-zero balls.
  `retained_interior_away_from_negative` proves finite exposure at every
  retained point outside the closed negative mark. The proof uses the
  genuine open Euclidean germ in the stabilized original exterior, and
  invariance of domain for its placed stage embedding.
- The accepted density of the actual strict regular rim gives
  `positive_exterior_of_initial_balls`. Its proof rules out image interior
  there and uses compactness to pass from the infinite intersection to a
  single missing finite graph. The whole `FrontierControlLeaf I` follows
  from `NegativeRootExposureLeaf I` and `InitialBallBoundaryLeaf I` via
  `frontierControl_of_negative_and_initial_balls` in the `positive/` scope.
  The actual selected iteration and the two residual geometric inputs remain
  UNKNOWN.
- `regularRead_iff` reduces the read to regular finite germs. The canonical
  retained inclusion supplies the smooth retained germs and their rank.
  `regular_chunk_germ` proves the continuous lift and exact local read at
  the required six-layer depths on the actual regular locus.

## Non-vacuity status

- **NON-VACUOUS:** actual compact and retained geometry, finite-rim and
  next-port sets on the unary tower, the fixed ideal design and its open
  embedding, the standalone actual β space with nonempty support and
  nonempty interior, the explicit β counterexample, and the metric on the
  actual compact realization. Witnesses are `R4NonVacuity.explicit_retained_and_beta`,
  `R10F.unaryAlphaInput`, and `R10FNonVacuity5`.
- **NON-VACUOUS:** the supported dilation on Euclidean four-space moves a
  nonzero point in a genuine closed ball and fixes off a compact set.
  The local ambient construction and finite assembly apply with explicit
  charts and the normal disk is genuinely open.
- **Actual inhabitance UNKNOWN:** the selected placement family, chart supply,
  coherent iteration, literal meeting, branch binding and full collar binding.
  Statements taking those inputs are universal conditional proofs. None is
  labeled VACUOUS without an emptiness proof. The published standalone β
  witness is ruled out as the β member of a meeting by compiled evidence.
  B6.SOURCE, remaining B8 clauses, and the terminal are not inhabited proofs
  of the actual open Casson standardness conclusion.

`REVIEW_R42.md` records verification and the distinctions from the received
review. Lean proofs, provenance receipts and the throwing audit are under
`source/` and `build/`. There is no additional lead decision required for the
compiled reductions. The chart supplier and the remaining producers are open.

## Certificate coverage

| Proved statements | Inhabitant or actual status |
|---|---|
| `finite_positive_iff_norm`, `next_port_mem_openSeams`, `next_ports_disjoint_positive`, `finitePositiveTrace_next_ports_redundant` | NON-VACUOUS. Both sides of the disjointness test are nonempty on the actual unary stages by `unary_next_ports_nonempty` and `unary_positive_finite_nonempty`. |
| `closedDesignChart_rim_iff`, `open_wh_into_closed`, `closed_wh_on_open`, `includeDesign_openEmbedding`, `includeDesign_dense`, `closedRim_nonempty`, `closedProjection_rim_saturated`, the two extreme `frontierSlice` evaluations | NON-VACUOUS as statements about the chosen model, supplied by `R10F.unaryAlphaInput`, `unary_closed_design_embedding` and `frontierSlice_bottom_nonempty`. These witnesses instantiate the carriers and the path design. A distinct rim pair in one Whitehead class and inhabitance of the actual `BranchBinding` remain UNKNOWN. |
| `solidTorus_open_disk_iff`, `handleInteriorEuclidean`, `collar_open_has_other`, `protected_design_has_other` | NON-VACUOUS. The closed root tori and open normal balls are genuine, and the actual ideal protected carrier exists. The induced reads through a selected placed source remain conditional. |
| `beta_gapPlus_fiber`, `bareGap_preconnected`, `bareGap_q_constant`, `bareGap_eq_gapFor_mk`, `disk_q_constant` | NON-VACUOUS on `actualBetaPresentationR4` with its nonempty disk and unexplored loci. `beta_singular_countable` and the sphere transfer still use a selected meeting, whose actual inhabitance is UNKNOWN. |
| `sep_of_meeting`, `protected_design_avoids_support`, `proper_iff_avoids_positive`, `meeting_descent_of_fibers`, `b6_target_on_placement`, `b8_protected_of_meeting`, terminal recognition | Universal reductions under the stated actual inputs. Actual selected M, matching fibers, the marked lift, beta properness, B6.SOURCE and the remaining B8 data have UNKNOWN inhabitance. `explicit_beta_not_sep` is NON-VACUOUS on the recorded explicit actual β object. `no_meeting_with_explicit_beta` excludes this object from any meeting, with actual meeting inhabitance still UNKNOWN. |
| `exists_supported_dilation`, `shrink_chart_compact`, `disjoint_motions`, `exists_protected_upper_neighborhoods`, `relativeEngulfing_of_protected_charts` | NON-VACUOUS Euclidean-four model for the smooth contraction, with a moved point. Actual selected P and occurrence charts remain UNKNOWN. |
| `initial_image_boundary`, `host_boundary_iff_balls`, `regular_chunk_cover`, `regular_chunk_germ`, `retained_interior_away_from_negative`, `regularRead_iff` | Universal for each selected iteration. Its canonical domain, stabilized finite germs and unary host are inhabited. The actual selected finite iteration remains UNKNOWN. |

## Build verification

`R10FAudit5` receipt 002 checks the frozen R4.2 statements, the final frame
and its exact telescope. It reports 249 owned declarations, 98,317 transitive
declarations and only `Quot.sound`, `Classical.choice` and `propext`.
`R10FGeometryAudit5` separately checks the nine later geometry and witness
theorems, using the same axiom allowlist. The full combined traversal reached
the per-invocation time cap, so the two official audits carry separate receipts.
The official `R10FPositiveExteriorR42` build in `positive/` passes
its axiom audit for the host interior chart, compact projection identity,
positive exterior theorem and frontier assembly. The actual strict rim and
the unary successor interior have witnesses. The selected iteration, initial
ball contact and negative-root exposure premises have UNKNOWN inhabitance.
