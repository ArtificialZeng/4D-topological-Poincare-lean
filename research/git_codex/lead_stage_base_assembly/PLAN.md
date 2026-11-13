# LEAD-CX-STAGE-BASE-A5

Authority: Claude; scope only; no network, dispatch, Git mutations or dependency edits. Original Poincare theorem remains incomplete.

| Field | Intended supplier / construction |
|---|---|
| StageBase.chart/off_seams/cover | A1BlockFamily plus canonical interior charts, restricted through A0 offSeamMap |
| StageBase.reads | A1 GoodChart and physicalBoundary on an off-seam block |
| StageBase.compat/canon | A1BlockFamily / GoodChart; disjoint images for distinct blocks |
| SeamCollar.epsilon | minimum of A4 and ParentCollar radii |
| Gamma | parent blockIn composed with ParentCollar.G at nonpositive depth, child blockIn composed with A4 Gamma otherwise |
| periodic | parent periodic, child explicit coordinates and outsideInclusion injectivity |
| inj | same-side injectivity; adjacent_block_equal_iff and traces at cross-side equality |
| emb | closed-half gluing into Stage using adjacent_block_equal_iff; must verify openness at zero depth |
| seam | ParentCollar trace / parent-half plug, A4 ChildTrace, A0 childMark_eq_parentMark |
| off_seams/off_others | ParentCollar off_tubes/off_outer, child coordinates, A0 block-meet classification and seam disjointness |
| child/child_interior | A4 ChildCoordinates transported by blockIn |
| parent | branch definition / parent-half plug |
| boundary | ParentCollar.boundary, A4 ChildBoundary and Stage physicalBoundary seam removal |
| parentChart/source/apply | frozen pcollParentHalfTarget with shrinking |
| parentChart_base | explicitly excluded by parent author; check A3 supplies relative boundary compatibility, otherwise named gap |
| childChart/source/apply | A4 chart transport through the child positive side |
| childChart_base | A4 compatibility is only with NormalChart; check overlap with every A1BlockFamily chart kind, otherwise named gap |

Develop in SBA5-prefixed probes first. At most three failed construction attempts per module; official builds only through environment/build.py. Audit must reject unsafe declarations, non-std3 axioms and missing constants in the transitive closure. Report exact residual inputs; never report a gap assumption as proved.

## Observed disposition

- Official: SBA5Transport, SBA5Gluing, SBA5AtlasTransport, SBA5ChildInjectivity, SBA5Injectivity, SBA5Gap, SBA5Assembly, each first official receipt exit 0.
- All glued-map algebraic fields are proved: width bounds, periodicity, full injectivity modulo integers, seam trace, child, child_interior, parent.
- Raw block atlas and generic open-subset transport are proved.
- SBA5Base stopped at probes 011/012/013, final error is the source-membership rewrite at line 109. The module has no official acceptance.
- Unfinished fields are explicitly collected in CollarRemainder; actual StageBase existence is also in AssemblyResidualTarget. No claim is made that all residual fields need new mathematical assumptions.
- The final conditional theorem adds exactly one named residual Prop, but the requested theorem from frozen leaves alone is NOT completed.
