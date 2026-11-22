# B3 range equality consumers before R3

I searched the Lean declaration references in the H2, H3, H345 and hunt
sources. The old equality relates `range (M.cut p).cell` to the trace of
the *same* `M.core.canonical` labelled handle. The following consumers
have different needs.

| Consumer | What it reads | R3 preservation |
|---|---|---|
| `b3a_b3b_forces_disjoint_traces`, `b3a_b3b_forces_disjoint_tubes` in the hunt | The two equalities directly, by rewriting a point of each final trace into its native cut cell. | Retained as R2 obstruction theorems. R3's inclusion permits points of the final trace outside the cut cell. |
| `blueprintR2`, `Bexport/Xexport`, `BlueprintR21.BhandleTrace`, `PresentationExportR21` | `F.B/F.X` actual canonical presentations, their marking equivalences, and `A4Target`. The blueprint constructor never reads `b3bY/b3bQ` or the two range equalities. | The same export and `CoreData.relative23` constructors read the R3 canonical presentations. The ambient trace is still defined by the realized characteristic cell. |
| H3 `handleCenterR4`, `criticalSet`, `FlowExportR3.B_height/X_height`, `ConnectingR4` and ORBITS | Exact ambient canonical centres, labels and height; a native cut trace is not a flow endpoint. | R3 retains `final (twoCenter j) = p.val` and `final (threeCenter j) = p.val`, the smooth time-one opening and the height pullback exactly. The frozen flow equations and same-centre requirements are unchanged. |
| `frame_morseProvenanceR2`, `chunkMorseProvenanceTargetR21` | `B4Target` on the final B/X canonical heights and the exact tail bracket. | Recompiled through the same `ChunkMorse` and `ChunkTailProvenanceR21` fields. |
| `frame_slabConventionR2`, `frame_inTailR2`, `SlabLevelsR2` | The actual carved slab arrays and actual core/tail membership. `SlabLevelsR2.N_in` reads slabs at chunk zero. | Retain the slab/provenance readouts and expose the zero-index footprint check. |
| H345 `H2Read.blueprint/h2Target/checkedJoint` and `H345CertificateR2.h3Hypotheses` | The explicit H2 witness, `C3`, `INIT` from selected index zero, B4 and the slab readout. | Pass the R3 blueprint and recompiled readouts for the fixed layout. Selected index zero stays exact; the H345 owner must migrate its old `H2Read` parameter. |
| H345 `MiddleLeaf/FlowLeaf/SupportLeaf/PairsLeaf/OrbitsLeaf/IdentLeaf`, H4/H5 port laws | The exact canonical marked tubes, relative pair maps, centre/flow data, cellular incidence, and chosen joint export. | All stay as separate exact requirements in the H3/H345 owners' scopes. Neither the old B3 equality nor its replacement supplies any of them. |

C2 and D1 compare different traces from the final moved/retained
characteristic cells. Their endpoint equations are independent of the
native-cut-to-canonical equality and remain exact.

The H345 owner's `H345CompareR2.joint_compare_has_no_handles` separately
obstructs the R2 H3 COMPARE contract at nonzero handle counts. The R3
H2 frame does not use that contract as a premise or credit its empty case.
A non-vacuous H345 comparison must come from its owning scope.
