# R4 H4 interface adopted in continuation 2

The module is source/R10FH4Port.lean. Its namespace is Poincare4D.R10F.H4R4. All ports use the original H3 request, tower, cut, chosen radius and H4 flow. The relative homeomorphism is on the exact projected R4 placement. No new H3 input is introduced by the wrapper.

| Historical declaration | Adopted declaration or consumer | Change H345 should make |
|---|---|---|
| H2R5PortBridge.PlacementInput and placementInputTarget | H4R4.PlacementInput and placementInputTarget | Keep RequestGeometryR4.corrected and RequestPlacementR4.source and lift. Package toRaw/root_eq, collar and frame_eq as MarkedStageChoice. Keep boundary_eq for any H345 geometry consumer that uses it. |
| H45.placementOf | H4R4.placementOf | Project through ControlledSBPlacementR4.toPlacement. Its map, attaching root and collar are those of RequestPlacementR4.asPlacement. |
| H45.Threaded, Threaded.chosen and Threaded.chosen_open | H4R4.Threaded and its two projections | Align H345.ThreadedR4 and its chosen projection. The chosen open chart still reads the same underlying tower and exact relative standardness. |
| H45.threadingTarget, suppliedThreadingTarget and threading_of_supplied | Identical names in H4R4 | H345.ThreadingLeafR4 is the inhabited threaded request. H345.RelativeRecognitionLeaf is the corresponding projection on the selected placement. H4R4.suppliedThreadingTarget_of_leaves supplies the anchored request from AnchoredLeaves. |
| H45.Produced | H4R4.Produced | Keep the selected Threaded witness and equality of the chosen handles. H345.ReturnedRequestR4 supplies it from its threaded field and chart. |
| H45.requestTarget and requestTarget_of | Identical names in H4R4 | H4R4.ReturnedRequest and chart, produced, covered and returnedRequest_of give the witness-retaining form used by H345.ReturnedRequestR4. |
| H45.TowerTube, compact_in_tower, TowerTube.returned, Covered and returnTarget | Reused unchanged | These use the same raw tower already in the request and the returned chart. They have no R1 retained-geometry field. |
| H45.H4aTarget, H4bTarget, H4Output, H4TargetAt and h4_assembly | Identical names in H4R4 | H4a and each produced field use R4 threading. H4b is the existing same-track return condition. H345.H4ReadR4 retains three families of ReturnedRequest witnesses, which project to H4R4.H4Output. |
| H45.H4Output.portH4, portRequest, minus_same_tower | Identical projection theorems in H4R4 | H345.H4ReadR4.returns/minusReturns keep their types and use exactly the selected plus, X and minus charts. |
| H45.H4Statement and h4Statement_of_subtargets | Identical names in H4R4 | Replace the old premise in package-wide H4 consumers. H456.H4OutputR4, h4_portR4, h4_requests_returnsR4, h4_assemblyR4 and H4StatementR4 currently reference the historical wrapper. |
| H45.H5TargetAt/H5Statement/H45Statement, h45_of_h4_h5, chain_h3_h45 | H345's native H4ReadR4 and H5ReadR4 | The historical versions mention H45.H4Output. H345.H345Certificate.h4, h4Target, XSideR4, H5ReadR4 and their dependent motion/properness consumers can retain H4ReadR4 and its chart projection, or re-index as a group. The motion equations stay on those literal charts. |

The wrapper uses FullCollarBinding directly in relativeStandardOfLeaves. Its beta and alpha approximations agree on the entire original request collar. The selected R4 source and lift in placementInputOfLeaves are definitionally the ones used by the comparison. The stock binding is empty for cut < 7R/8 by R10FSanity.stockBinding_isEmpty_of_wideCut. No cut inequality beyond the original request enters the port.

All H4 assembly results are conditional on supplied R4 placement/recognition and return data. Actual H3-request, H4-output, and full frame inhabitance are still open. The compiled canonical R4 seed and wide-cut model from continuation 1 verify the separate geometry and normalization inputs.
