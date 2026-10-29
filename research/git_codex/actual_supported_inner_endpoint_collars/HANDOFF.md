# CX-SUPPORTED-INNER-ENDPOINT-COLLARS author handoff

Proof commit: `45f13e69571c628fdd23e8a68b3d36e2a5616b45`.
Frozen raw: `797a4ce0e` (unchanged).
Status: author verified; independent major semantic review pending.
The original full Freedman4D theorem remains parent-owned and unproved.

Import `SupportedInnerEndpointMain` and open
`Poincare4D.ActualSupportedInnerEndpointCollars`.

```
obtain ⟨I⟩ := supportedInnerEndpointCollarsTarget_holds
  X cap g S C J D B H Q P RC RO E epsBound etaBound M Loc hSource
```

Inputs are SAME original D/B/H/Q/P/RC/RO/E, actual outer bounded matching M,
actual Loc and old hSource : ResidualSourceBoundary J. No inner-room/circle/
window-success/cutoff premise is added.

`I.endpoint i` is the actual old endpoint producer APPLIED to NEW
`Loc.refinements.cap.room` and `.opposing.room`, using hSource. `I.inner` is
then the existing bounded matching producer APPLIED to these same rooms and
endpoints, with OUTER M.separated.shrink cuts as numeric bounds. Thus the new
inner cuts are strictly smaller than the outer cuts. New metadata is exposed as
`I.inner.separated` and `I.inner.windows`. Old H in P, old RC/RO/E, outer M, Loc
and all original maps remain unchanged.

Key direct fields:

- `I.common_radius_eq`, `I.common_pos`: actual NEW common min radius equals
  `overlapCommonRadius ... Loc.refinements`, positive.
- `I.circle_new_source`: original source branch circle at zero normal lies in
  the NEW branchEndpointDomain, derived using hSource.
- `I.source_new_domain`, `I.source_overlap_domain`: ENTIRE CLOSED inner source
  products lie in the NEW min-radius branch/overlap domains.
- `I.parameter_inclusion`: literal matchingSource equality with OUTER source
  parameters through actual `parameterInclusion`; u/cut/w remain the same.
- `I.strict_parameter_eq`: the same closed inner parameters give real STRICT
  outer parameters via `closedInnerToStrictOuter`, with strictToClosed exactly
  the inclusion above.
- `I.endpoint_outer_pointwise`: literal SAME physical endpoint equals the outer
  strictWindowMap at these unchanged original parameters.
- `I.closed_in_outer_open`: ENTIRE closed inner physical image lies in
  `oldWindow M.separated i`, including all closed parameter boundary points.
- `I.closed_in_new_tube`: ENTIRE closed inner image lies in the actual correct
  NEW restricted physical endpoint image at `branchIsCap i`. `restrictedTubeImage`
  is the actual supported endpoint image of the NEW individual base/radius,
  rather than an unchanged-H SubcoreTube image.
- `I.closed_cell`, `I.closed_frontier`: actual physical mixed cell/frontier iff
  original cut ≤ 0 / cut = 0 on EVERY closed inner parameter.
- `I.core_in_closed_inner`, `I.closed_in_old_V`, `I.closed_images_disjoint`,
  `I.compact_closed_support`: original core inclusion and genuine physical
  separation/compact finite support. H.V_disjoint supplies separation. EMPTY
  branch index is supported without a nonempty assumption.

Native chart/strict inverse/open window/closure laws are inherited from
`I.inner` without adding duplicate assumptions or reproving old recognition.
Its `inverse_source`, `inverse_endpoint`, `inverse_native_chart`, `inverse_cell`
and `inverse_frontier` use the actual NEW endpoint domains. Its
`closure_endpoint_range` gives actual ambient closure equals the whole closed
inner physical image. Root can feed `I.inner.separated` and `.windows` into
existing boundary/caller census suppliers.

Final official source-bound clean receipts:

- SupportedInnerEndpointTarget-001.json
- InnerEndpointAdaptationCore-002.json
- SupportedInnerEndpointMain-001.json
- AuditSupportedInnerEndpoint-001.json

Audit: 52 owned / 0 private / 6 generated declarations, actual closure 30,162,
46 required suppliers, 1 exact literal raw, only propext/Classical.choice/
Quot.sound; no owned axioms/unsafe/partial/implementedBy or unsafe closure.
All final builds exit 0 with zero warnings. VERIFICATION.json rehashes all four
source/snapshot/object/log/environment/wrapper receipts, exact frozen raw and
six reused actual supplier modules. `environment/verify.py` reproduces these
checks. A failed development attempt remains preserved, excluded from finals.

Root retains the original supported cross-compatibility composite, full ledger/
main, separate whole-time cell/scaling compatibility and outer-only clip/whole-U
applications. No whole outer-window-survives-restriction or whole-U claim is
made. Only this exclusive scope was written and committed.
