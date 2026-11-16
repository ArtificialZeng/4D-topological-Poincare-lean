# Critical path and unresolved implications

Each indentation means the parent needs the child. Every edge is marked: `[PROVED EDGE]` is an existing conditional adapter, with all displayed inputs still required; `[UNPROVED / UNKNOWN EDGE]` is a source-recorded dependency/producer gap whose exact implication is not certified here; it does not assert no auxiliary lemma exists elsewhere. Explicit source-open and unverified bindings are not promoted to proved implications. A repeated ID refers to its earlier expansion.

## Older literal terminal, including its unresolved stronger-input binding

```text
R01.END — Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product [CONDITIONAL]
  [PROVED EDGE] R13.BARE — product (binder of poincare_of_actual_bare_proper_product) [FROZEN-OPEN]
    [UNPROVED / UNKNOWN EDGE] R13.BARE_BINDING — NOT STATED IN LEAN [UNKNOWN]
      [UNPROVED / UNKNOWN EDGE] R13.PRODUCT — OwnRealizationProduct [FROZEN-OPEN]
        [PROVED EDGE] R13.BLOCKS — OwnRealizationBlockCharts [FROZEN-OPEN]
          [UNPROVED / UNKNOWN EDGE] R16.H7 — H7TargetR3 [FROZEN-OPEN]
            [PROVED EDGE] R16.H7.BRIDGE — h6ToH7Target_holds [CONDITIONAL]
              [PROVED EDGE] R16.H6.CERTIFIED — CertifiedChunks [FROZEN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R16.H6.E — oneChunkExchangeTarget [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R15.H1.N — Poincare4D.H1.neatLevelTarget_holds [PROVED (unconditional)]
                    [UNPROVED / UNKNOWN EDGE] R15.H1.I1 — Poincare4D.H1.improveTarget_zero_holds [PROVED (unconditional)]
                    [UNPROVED / UNKNOWN EDGE] R15.H1.I2 — i2GeometryW [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H1.HANDLE — handleNeatTargetR2_holds [PROVED (unconditional)]
                    [UNPROVED / UNKNOWN EDGE] R15.H1.I3 — i3GeometryW [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H1.HANDLE — handleNeatTargetR2_holds [PROVED (unconditional)] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H1.I2 — i2GeometryW [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H1.I4 — i4GeometryWR21 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H1.HANDLE — handleNeatTargetR2_holds [PROVED (unconditional)] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H1.I3 — i3GeometryW [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H1.I5 — i5GeometryW [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H1.HANDLE — handleNeatTargetR2_holds [PROVED (unconditional)] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H1.I4 — i4GeometryWR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H1.FRONTIER — stagesMeetFrontier [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R15.H2.A1 — NOT STATED IN LEAN [UNKNOWN]
                      [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.A3 — CollarSlabEquivalence [DESIGN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.A1 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.A4 — SmoothRealizationR5 [DESIGN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.A3 — CollarSlabEquivalence [DESIGN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B1 — NOT STATED IN LEAN [UNKNOWN]
                      [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B2 — NOT STATED IN LEAN [NOT STATED]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S1 — NOT STATED IN LEAN [NOT STATED]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S2 — NOT STATED IN LEAN [NOT STATED]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S3 — NOT STATED IN LEAN [NOT STATED]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S4 — NOT STATED IN LEAN [NOT STATED]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S5 — NOT STATED IN LEAN [NOT STATED]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S6 — NOT STATED IN LEAN [NOT STATED]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S7 — NOT STATED IN LEAN [NOT STATED]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S8 — NOT STATED IN LEAN [NOT STATED]
                        [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S1 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S3 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S4 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S5 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S6 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S7 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B3A — NOT STATED IN LEAN [UNKNOWN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B3B — NOT STATED IN LEAN [UNKNOWN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B3A — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B4 — chunkMorseProvenanceTargetR21 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B3B — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.C1 — NOT STATED IN LEAN [UNKNOWN]
                      [UNPROVED / UNKNOWN EDGE] R15.H1.I4 — i4GeometryWR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.C2 — NOT STATED IN LEAN [DESIGN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.C2.COLUMN — columnReductionTarget_holds [PROVED (unconditional)]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.C2.KERNEL — kernelBasisTarget_holds [PROVED (unconditional)]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.C2.GEOMETRY — NOT STATED IN LEAN [DESIGN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R15.H2.B3A — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.C2.COLUMN — columnReductionTarget_holds [PROVED (unconditional)] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.C3 — classToTailTargetR21 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.C1 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.C2 — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.D1 — NOT STATED IN LEAN [UNKNOWN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B3B — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.C2 — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.D2 — NOT STATED IN LEAN [UNKNOWN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B1 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.D1 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.E1 — ChunkTailProvenanceR21 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.E2 — SlabConventionR21 [DESIGN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.E3 — H2TargetR21At [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.D1 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.D2 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.C3 — classToTailTargetR21 [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.E2 — SlabConventionR21 [DESIGN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.A2D — inTailTarget5R21 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R15.H2.E1 — ChunkTailProvenanceR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.A2E — slabFacesTargetR21 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B3B — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.MIDDLE — middleLevelRegularTarget [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2.B3B — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3 — H3StatementR4 [FROZEN-OPEN]
                    [PROVED EDGE] R16.H3.A — H3aTargetR4 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R15.H2.MIDDLE — middleLevelRegularTarget [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A1 — SlabLevelsR2 [DESIGN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R15.H2.E2 — SlabConventionR21 [DESIGN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.MIDDLE — middleLevelRegularTarget [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A2 — NOT STATED IN LEAN [NOT STATED]
                        [UNPROVED / UNKNOWN EDGE] R15.H2.C3 — classToTailTargetR21 [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A3 — BSystemR2.casson [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A4 — BSystemR2.cover [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A3 — BSystemR2.casson [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H3.TSHRINK — NOT STATED IN LEAN [DESIGN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A5 — BSystemR2.signs [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A3 — BSystemR2.casson [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A6 — KIsSurgery / KFlow / XFlow / DirectFlowR3 [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R15.H2.FLOW — FlowExportR3 [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A3 — BSystemR2.casson [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A7 — XCertificateR2 [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R15.H2.MIDDLE — middleLevelRegularTarget [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A8 — A_negligible / D_negligible [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A6 — KIsSurgery / KFlow / XFlow / DirectFlowR3 [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A7 — XCertificateR2 [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A10 — towers_off_sheets / CleanAttachment / XDisjointR3 [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A4 — BSystemR2.cover [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H3.D2 — PostPassTowers [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R16.H3.D1 — NOT STATED IN LEAN [NOT STATED]
                            [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN] (see earlier)
                            [UNPROVED / UNKNOWN EDGE] R16.H3.C4 — PostPassConfiguration [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R16.H3.C3 — NOT STATED IN LEAN [DESIGN-OPEN]
                                [UNPROVED / UNKNOWN EDGE] R15.H2.B3A — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R16.H3.TSHRINK — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A11 — MinusThreads / PushedCollar [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A6 — KIsSurgery / KFlow / XFlow / DirectFlowR3 [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.FLOW — FlowExportR3 [FROZEN-OPEN] (see earlier)
                    [PROVED EDGE] R16.H3.B — h3b_of_jointR4 [CONDITIONAL]
                      [PROVED EDGE] R15.H2.JOINT — JointExportR4 [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R15.H2.FLOW — FlowExportR3 [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.INIT — CellularExportR4.initialEmpty [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.SUPPORT — IncidenceSupportR4 [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.PAIRS — PairCompatibilityR4 [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.ORBITS — JointExportR4.orbitSamples [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.COMPARE — JointExportR4.compare3 [DESIGN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.IDENT — JointExportR4.identified [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                    [PROVED EDGE] R16.H3.C — H3cTargetR4 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H3.B — h3b_of_jointR4 [CONDITIONAL] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.C2 — NOT STATED IN LEAN [UNKNOWN]
                      [UNPROVED / UNKNOWN EDGE] R16.H3.C3 — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.C4 — PostPassConfiguration [FROZEN-OPEN] (see earlier)
                    [PROVED EDGE] R16.H3.D — H3dTargetR4 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H3.D1 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.D2 — PostPassTowers [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.D3 — PostPassTowers.sourceFrame / H3dCertificateR2.Battachment [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.D2 — PostPassTowers [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.D4 — RequestFamily [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.D3 — PostPassTowers.sourceFrame / H3dCertificateR2.Battachment [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R15.H2.FLOW — FlowExportR3 [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.D5 — H3dCertificateR2.negligible [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.D2 — PostPassTowers [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.D6 — not_moved / same_height [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.D4 — RequestFamily [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.D7 — ThreadingRequestR3 [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A11 — MinusThreads / PushedCollar [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H3.D4 — RequestFamily [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H4 — H4StatementR4 [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3 — H3StatementR4 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H4.T0 — PlacementInput.geometry / SixStageGeometry [DESIGN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H3.D4 — RequestFamily [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R08.1.INPUT — NOT STATED IN LEAN [DESIGN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R05.RESIDUAL — NOT STATED IN LEAN [UNKNOWN]
                    [UNPROVED / UNKNOWN EDGE] R16.H4.T1 — sourceTheorem51Target [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R08.T51 — sourceTheorem51TargetR3 [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R08.8.ITERATION — NOT STATED IN LEAN [NOT STATED]
                          [UNPROVED / UNKNOWN EDGE] R08.4.ALL — row4_of_leaves [CONDITIONAL]
                            [PROVED EDGE] R08.3.DUAL — a9Target [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.2.SMOOTH — smoothStageTarget [FROZEN-OPEN]
                                [UNPROVED / UNKNOWN EDGE] R08.2.SEAM — Poincare4D.SSRimRounding.singleSeamRoundingTarget_holds [PROVED (unconditional)]
                                [UNPROVED / UNKNOWN EDGE] R08.2.A0 — NOT STATED IN LEAN [UNKNOWN]
                                [UNPROVED / UNKNOWN EDGE] R08.2.A1 — Poincare4D.SBase.a1_holds [PROVED (unconditional)]
                                [UNPROVED / UNKNOWN EDGE] R08.2.A4 — Poincare4D.SBase.a4_holds [PROVED (unconditional)]
                                [UNPROVED / UNKNOWN EDGE] R08.2.A2 — pcollA2CertifiedTargetR2_of_junctionSmall [CONDITIONAL]
                                  [PROVED EDGE] R08.2.JUNCTION — junctionSmallTarget_holds [PROVED (unconditional)]
                                  [PROVED EDGE] R08.2.INJ — FundamentalInjectivityProduced [FROZEN-OPEN]
                                  [PROVED EDGE] R08.2.EMB — EmbProduced [FROZEN-OPEN]
                                  [PROVED EDGE] R08.2.OFF — offTubesAnnulusProduced_of_inj [CONDITIONAL]
                                    [PROVED EDGE] R08.2.INJ — FundamentalInjectivityProduced [FROZEN-OPEN] (see earlier)
                                  [PROVED EDGE] R08.2.NEG — SmoothNegProduced [FROZEN-OPEN]
                                [UNPROVED / UNKNOWN EDGE] R08.2.A5 — smoothStage_of_A2certified_of_common_cases [CONDITIONAL]
                                  [PROVED EDGE] R08.2.A2 — pcollA2CertifiedTargetR2_of_junctionSmall [CONDITIONAL] (see earlier)
                                  [PROVED EDGE] R08.2.LOCAL — BoundaryLocalCaseTargetR4 [FROZEN-OPEN]
                                  [PROVED EDGE] R08.2.OUTSIDE — BoundaryOutsideCaseTargetR4 [FROZEN-OPEN]
                                  [PROVED EDGE] R08.2.CONE — BoundaryConeCaseTargetR4 [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.GP.DISK — diskTransversalityTarget_holds [PROVED (unconditional)]
                              [UNPROVED / UNKNOWN EDGE] R08.GP.BRIDGE — NOT STATED IN LEAN [DESIGN-OPEN]
                            [PROVED EDGE] R08.4.MOVES — lemma31MovesTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.GP.DISK — diskTransversalityTarget_holds [PROVED (unconditional)] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R08.GP.IMMERSION — NOT STATED IN LEAN [DESIGN-OPEN]
                            [PROVED EDGE] R08.4.NEGL — geometricDualNegligibleTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.GP.NATIVE_LOOP — NOT STATED IN LEAN [DESIGN-OPEN]
                                [UNPROVED / UNKNOWN EDGE] R08.GP.LOOP — loopAvoidanceTarget_holds [PROVED (unconditional)]
                                [UNPROVED / UNKNOWN EDGE] R08.GP.CHARTS — NOT STATED IN LEAN [DESIGN-OPEN]
                                [UNPROVED / UNKNOWN EDGE] R08.GP.COVER — NOT STATED IN LEAN [DESIGN-OPEN]
                                [UNPROVED / UNKNOWN EDGE] R08.GP.BRIDGE — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R08.GP.DISK — diskTransversalityTarget_holds [PROVED (unconditional)] (see earlier)
                            [PROVED EDGE] R08.4.NBHD — towerNeighbourhoodTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.2.SMOOTH — smoothStageTarget [FROZEN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R08.4.MOVES — lemma31MovesTarget [FROZEN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R08.4.NBHD_MODEL — NOT STATED IN LEAN [DESIGN-OPEN]
                            [PROVED EDGE] R08.4.SUB — subTowerTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.2.SMOOTH — smoothStageTarget [FROZEN-OPEN] (see earlier)
                            [PROVED EDGE] R08.4.GRAFT — graftTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.4.SUB — subTowerTarget [FROZEN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R08.1.PREFIX — prefixComparisonTarget_holds [PROVED (unconditional)]
                            [PROVED EDGE] R08.4.GRAFTPI1 — graftPi1Target [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.4.GRAFT — graftTarget [FROZEN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R08.4.WORDS — NOT STATED IN LEAN [DESIGN-OPEN]
                            [PROVED EDGE] R08.4.RESTRICT — restrictTowerTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.2.SMOOTH — smoothStageTarget [FROZEN-OPEN] (see earlier)
                            [PROVED EDGE] R08.4.SHADOW — embeddedShadowStrong [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.4.GRAFT — graftTarget [FROZEN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R08.4.MOVES — lemma31MovesTarget [FROZEN-OPEN] (see earlier)
                            [PROVED EDGE] R08.4.COLLAR — collarCorrectionTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.4.MOVES — lemma31MovesTarget [FROZEN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R08.4.NEGL — geometricDualNegligibleTarget [FROZEN-OPEN] (see earlier)
                            [PROVED EDGE] R08.4.CHAIN — collarChainStepTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.4.SHADOW — embeddedShadowStrong [FROZEN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R08.4.COLLAR — collarCorrectionTarget [FROZEN-OPEN] (see earlier)
                            [PROVED EDGE] R08.4.TRIANGULAR — triangularStageTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.4.CHAIN — collarChainStepTarget [FROZEN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R08.4.FRAMING — NOT STATED IN LEAN [NOT STATED]
                            [PROVED EDGE] R08.4.FIVE — addendumFiveTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.4.ADDENDUM — NOT STATED IN LEAN [NOT STATED]
                            [PROVED EDGE] R08.4.SEVEN — addendumSevenTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R08.4.ADDENDUM — NOT STATED IN LEAN [NOT STATED] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.5 — NOT STATED IN LEAN [NOT STATED]
                            [UNPROVED / UNKNOWN EDGE] R08.4.ALL — row4_of_leaves [CONDITIONAL] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.6 — NOT STATED IN LEAN [NOT STATED]
                            [UNPROVED / UNKNOWN EDGE] R08.5 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.7.SMOOTH — SBDefiningData [DESIGN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R08.5 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                            [UNPROVED / UNKNOWN EDGE] R08.6 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                            [UNPROVED / UNKNOWN EDGE] R08.2.SMOOTH — smoothStageTarget [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R08.7.SMOOTH — SBDefiningData [DESIGN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H4.T2RAW — RawModelComparison [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R08.8.RAW — rawStageComparisonTarget [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R08.8.RAWCASSON — rawCassonComparisonTarget [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H4.T2LIFT — CollarLift [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R08.8.LIFT — collarLiftTarget [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R08.T51 — sourceTheorem51TargetR3 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H4.T3 — RelativeOpenStandard [DESIGN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R10.COMMON — CollarEndpoint.ofCommonQuotient [CONDITIONAL]
                        [PROVED EDGE] R10.A.RECOGNITION — actualAlphaRecognition_holds [PROVED (unconditional)]
                        [PROVED EDGE] R10.J.MEETING — jointAssociationMeetingProducerTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R10.J.ASSOC — geometricAssociationProducerTarget [FROZEN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R08.T51 — sourceTheorem51TargetR3 [FROZEN-OPEN] (see earlier)
                        [PROVED EDGE] R10.B11 — actualBetaToCommonQuotientTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R10.B2 — actualBetaDesignIdentificationTarget [FROZEN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R10.J.MEETING — jointAssociationMeetingProducerTarget [FROZEN-OPEN] (see earlier)
                            [UNPROVED / UNKNOWN EDGE] R10.J.FRONTIER — NOT STATED IN LEAN [NOT STATED]
                              [UNPROVED / UNKNOWN EDGE] R10.J.ASSOC — geometricAssociationProducerTarget [FROZEN-OPEN] (see earlier)
                            [UNPROVED / UNKNOWN EDGE] R10.J.EXTENSION — NOT STATED IN LEAN [NOT STATED]
                              [UNPROVED / UNKNOWN EDGE] R10.J.ASSOC — geometricAssociationProducerTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R10.B9 — actualBetaRecognitionFromControl_holds [CONDITIONAL]
                            [PROVED EDGE] R10.B8 — betaSphereControlTarget [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R10.B7 — betaSphereMap [DESIGN-OPEN]
                                [UNPROVED / UNKNOWN EDGE] R10.B4.PROPER — BetaInteriorGeometry.proper [FROZEN-OPEN]
                                  [UNPROVED / UNKNOWN EDGE] R10.B2 — actualBetaDesignIdentificationTarget [FROZEN-OPEN] (see earlier)
                                  [UNPROVED / UNKNOWN EDGE] R10.B3 — NOT STATED IN LEAN [DESIGN-OPEN]
                                    [UNPROVED / UNKNOWN EDGE] R10.B2 — actualBetaDesignIdentificationTarget [FROZEN-OPEN] (see earlier)
                                    [UNPROVED / UNKNOWN EDGE] R10.I.DISKS — idealDiskFamily_holds [PROVED (unconditional)]
                                [UNPROVED / UNKNOWN EDGE] R10.B4.BOUNDARY — BetaInteriorGeometry.regular_negative [FROZEN-OPEN]
                                  [UNPROVED / UNKNOWN EDGE] R10.B4 — betaCollarSeparationTarget [FROZEN-OPEN]
                                    [UNPROVED / UNKNOWN EDGE] R10.B2 — actualBetaDesignIdentificationTarget [FROZEN-OPEN] (see earlier)
                                    [UNPROVED / UNKNOWN EDGE] R10.B3 — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                                [UNPROVED / UNKNOWN EDGE] R10.B6.SOURCE — NOT STATED IN LEAN [UNKNOWN]
                                  [UNPROVED / UNKNOWN EDGE] R08.T51 — sourceTheorem51TargetR3 [FROZEN-OPEN] (see earlier)
                                [UNPROVED / UNKNOWN EDGE] R10.B6.TARGET — NOT STATED IN LEAN [DESIGN-OPEN]
                                  [UNPROVED / UNKNOWN EDGE] R10.A.RECOGNITION — actualAlphaRecognition_holds [PROVED (unconditional)] (see earlier)
                                  [UNPROVED / UNKNOWN EDGE] R10.J.MEETING — jointAssociationMeetingProducerTarget [FROZEN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R10.J.UPPER — Meeting.upperDiagonalControlTarget [FROZEN-OPEN]
                                [UNPROVED / UNKNOWN EDGE] R10.J.MEETING — jointAssociationMeetingProducerTarget [FROZEN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R10.B3 — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                            [PROVED EDGE] R10.B4.PROPER — BetaInteriorGeometry.proper [FROZEN-OPEN] (see earlier)
                            [PROVED EDGE] R10.B4.BOUNDARY — BetaInteriorGeometry.regular_negative [FROZEN-OPEN] (see earlier)
                            [PROVED EDGE] R10.B4.METRIC — NOT STATED IN LEAN [DESIGN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R10.B4.PROPER — BetaInteriorGeometry.proper [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.8.RAWCASSON — rawCassonComparisonTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.8.LIFT — collarLiftTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R10.COLLAR — FullCollarNormalizationTargetR3 [FROZEN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R10.B11.EXT — NOT STATED IN LEAN [DESIGN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H4.R0 — SameTrackTube [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A11 — MinusThreads / PushedCollar [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H4.R1 — TowerTube [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H4.R0 — SameTrackTube [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H5 — H5StatementR4 [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H4 — H4StatementR4 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5.ACTION — OneMoveActionR4 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H5.W0 — NOT STATED IN LEAN [NOT STATED]
                        [UNPROVED / UNKNOWN EDGE] R16.H4 — H4StatementR4 [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H5.W1 — NOT STATED IN LEAN [NOT STATED]
                        [UNPROVED / UNKNOWN EDGE] R16.H5.W0 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H5.W2 — RemovesPair [DESIGN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H5.W0 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H5.W1 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H5.W3 — OneMoveActionR4.half_casson / half_whitney [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H5.W0 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H5.W1 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H5.W4 — XSide.local_supports [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A10 — towers_off_sheets / CleanAttachment / XDisjointR3 [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H5.W1 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5.BELTS — FinalBeltDataR4 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H5.ACTION — OneMoveActionR4 [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.A6 — KIsSurgery / KFlow / XFlow / DirectFlowR3 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5.PAIR — FinalPairingR4 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H5.BELTS — FinalBeltDataR4 [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H5.W2 — RemovesPair [DESIGN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5.W4 — XSide.local_supports [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5.W5 — H5BTarget / H5XTarget [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H5.W2 — RemovesPair [DESIGN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H5.W4 — XSide.local_supports [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H6.E1 — TopCertificate [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H4 — H4StatementR4 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5 — H5StatementR4 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H6.E2 — CancellingPresentation [DESIGN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H3.C — H3cTargetR4 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5.BELTS — FinalBeltDataR4 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H6.N1 — crossing / crossing_only [DESIGN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.D — H3dTargetR4 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5.PAIR — FinalPairingR4 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H6.E3 — side_eq / side_chart_eq [DESIGN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R15.H2.E2 — SlabConventionR21 [DESIGN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5.ACTION — OneMoveActionR4 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H6.E4 — NOT STATED IN LEAN [DESIGN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H5.BELTS — FinalBeltDataR4 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R12.CANCEL — cancellationProductTarget_holds [PROVED (unconditional)]
                [UNPROVED / UNKNOWN EDGE] R16.H6.T2 — CertifiedChunks.cover / locallyFinite [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H5.W4 — XSide.local_supports [FROZEN-OPEN] (see earlier)
              [PROVED EDGE] R16.H6.ITINERARY — Itinerary [DESIGN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R16.H6.T1A — Itinerary.faces / continuation / bottom_cover / forward / backward [DESIGN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H6.E — oneChunkExchangeTarget [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H6.T1B — Itinerary.base / rooted / start_zero [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H6.T1A — Itinerary.faces / continuation / bottom_cover / forward / backward [DESIGN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H6.T1C — Itinerary.start / stop / window / two_legs [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H6.T1A — Itinerary.faces / continuation / bottom_cover / forward / backward [DESIGN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H6.T1D — Itinerary.side_agree [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H6.T1C — Itinerary.start / stop / window / two_legs [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H6.T1E — Itinerary.unique [DESIGN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.E2 — SlabConventionR21 [DESIGN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H6.T2 — CertifiedChunks.cover / locallyFinite [FROZEN-OPEN] (see earlier)
          [UNPROVED / UNKNOWN EDGE] R13.UNIVERSAL — NOT STATED IN LEAN [DESIGN-OPEN]
            [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R16.H3 — H3StatementR4 [FROZEN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R16.H4 — H4StatementR4 [FROZEN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R16.H5 — H5StatementR4 [FROZEN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R16.H6.E — oneChunkExchangeTarget [FROZEN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R16.H6.ITINERARY — Itinerary [DESIGN-OPEN] (see earlier)
```

R13.BARE_BINDING is UNKNOWN. The sufficient own-U terminal reaches the same original conclusion without supplying the older all-U product hypothesis. The unproved binding above is not a claimed implication or an obligation needed on the sufficient own-U route.

Known adapter IDs: R13.PRODUCT uses R13.CONSUMER; R16.H7 uses R16.H7.BRIDGE; R16.H3 uses R16.H3.ASSEMBLY. Their cited theorem evidence justifies the corresponding proved edges.

## Proved sufficient own-realization terminal route

```text
R14.TERMINAL — terminal_of_ownProduct [CONDITIONAL]
  [PROVED EDGE] R13.PRODUCT — OwnRealizationProduct [FROZEN-OPEN]
    [PROVED EDGE] R13.BLOCKS — OwnRealizationBlockCharts [FROZEN-OPEN]
      [UNPROVED / UNKNOWN EDGE] R16.H7 — H7TargetR3 [FROZEN-OPEN]
        [PROVED EDGE] R16.H7.BRIDGE — h6ToH7Target_holds [CONDITIONAL]
          [PROVED EDGE] R16.H6.CERTIFIED — CertifiedChunks [FROZEN-OPEN]
            [UNPROVED / UNKNOWN EDGE] R16.H6.E — oneChunkExchangeTarget [FROZEN-OPEN]
              [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R15.H1.N — Poincare4D.H1.neatLevelTarget_holds [PROVED (unconditional)]
                [UNPROVED / UNKNOWN EDGE] R15.H1.I1 — Poincare4D.H1.improveTarget_zero_holds [PROVED (unconditional)]
                [UNPROVED / UNKNOWN EDGE] R15.H1.I2 — i2GeometryW [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H1.HANDLE — handleNeatTargetR2_holds [PROVED (unconditional)]
                [UNPROVED / UNKNOWN EDGE] R15.H1.I3 — i3GeometryW [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H1.HANDLE — handleNeatTargetR2_holds [PROVED (unconditional)] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H1.I2 — i2GeometryW [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H1.I4 — i4GeometryWR21 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H1.HANDLE — handleNeatTargetR2_holds [PROVED (unconditional)] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H1.I3 — i3GeometryW [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H1.I5 — i5GeometryW [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H1.HANDLE — handleNeatTargetR2_holds [PROVED (unconditional)] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H1.I4 — i4GeometryWR21 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H1.FRONTIER — stagesMeetFrontier [FROZEN-OPEN]
              [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R15.H2.A1 — NOT STATED IN LEAN [UNKNOWN]
                  [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.A3 — CollarSlabEquivalence [DESIGN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.A1 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.A4 — SmoothRealizationR5 [DESIGN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.A3 — CollarSlabEquivalence [DESIGN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.B1 — NOT STATED IN LEAN [UNKNOWN]
                  [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.B2 — NOT STATED IN LEAN [NOT STATED]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S1 — NOT STATED IN LEAN [NOT STATED]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S2 — NOT STATED IN LEAN [NOT STATED]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S3 — NOT STATED IN LEAN [NOT STATED]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S4 — NOT STATED IN LEAN [NOT STATED]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S5 — NOT STATED IN LEAN [NOT STATED]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S6 — NOT STATED IN LEAN [NOT STATED]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S7 — NOT STATED IN LEAN [NOT STATED]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S8 — NOT STATED IN LEAN [NOT STATED]
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S1 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S3 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S4 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S5 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S6 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B2.S7 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.B3A — NOT STATED IN LEAN [UNKNOWN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.B3B — NOT STATED IN LEAN [UNKNOWN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B3A — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.B4 — chunkMorseProvenanceTargetR21 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B3B — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.C1 — NOT STATED IN LEAN [UNKNOWN]
                  [UNPROVED / UNKNOWN EDGE] R15.H1.I4 — i4GeometryWR21 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.C2 — NOT STATED IN LEAN [DESIGN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.C2.COLUMN — columnReductionTarget_holds [PROVED (unconditional)]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.C2.KERNEL — kernelBasisTarget_holds [PROVED (unconditional)]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.C2.GEOMETRY — NOT STATED IN LEAN [DESIGN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R15.H2.B3A — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.C2.COLUMN — columnReductionTarget_holds [PROVED (unconditional)] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.C3 — classToTailTargetR21 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.C1 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.C2 — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.D1 — NOT STATED IN LEAN [UNKNOWN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B3B — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.C2 — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.D2 — NOT STATED IN LEAN [UNKNOWN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B1 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.D1 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.E1 — ChunkTailProvenanceR21 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.E2 — SlabConventionR21 [DESIGN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.E3 — H2TargetR21At [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.D1 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.D2 — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.C3 — classToTailTargetR21 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.E2 — SlabConventionR21 [DESIGN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.A2D — inTailTarget5R21 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.A2 — slabConventionR21 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R15.H2.E1 — ChunkTailProvenanceR21 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.A2E — slabFacesTargetR21 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B3B — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R15.H2.MIDDLE — middleLevelRegularTarget [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R15.H2.B3B — NOT STATED IN LEAN [UNKNOWN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R16.H3 — H3StatementR4 [FROZEN-OPEN]
                [PROVED EDGE] R16.H3.A — H3aTargetR4 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R15.H2.MIDDLE — middleLevelRegularTarget [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A1 — SlabLevelsR2 [DESIGN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R15.H2.E2 — SlabConventionR21 [DESIGN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.MIDDLE — middleLevelRegularTarget [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A2 — NOT STATED IN LEAN [NOT STATED]
                    [UNPROVED / UNKNOWN EDGE] R15.H2.C3 — classToTailTargetR21 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A3 — BSystemR2.casson [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A4 — BSystemR2.cover [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A2 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A3 — BSystemR2.casson [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H3.TSHRINK — NOT STATED IN LEAN [DESIGN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A5 — BSystemR2.signs [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A3 — BSystemR2.casson [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A6 — KIsSurgery / KFlow / XFlow / DirectFlowR3 [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R15.H2.FLOW — FlowExportR3 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A3 — BSystemR2.casson [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A7 — XCertificateR2 [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R15.H2.MIDDLE — middleLevelRegularTarget [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A8 — A_negligible / D_negligible [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A6 — KIsSurgery / KFlow / XFlow / DirectFlowR3 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A7 — XCertificateR2 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A10 — towers_off_sheets / CleanAttachment / XDisjointR3 [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A4 — BSystemR2.cover [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H3.D2 — PostPassTowers [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R16.H3.D1 — NOT STATED IN LEAN [NOT STATED]
                        [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R16.H3.C4 — PostPassConfiguration [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R16.H3.C3 — NOT STATED IN LEAN [DESIGN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R15.H2.B3A — NOT STATED IN LEAN [UNKNOWN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R16.H3.A0 — OrientedSheets [DESIGN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R16.H3.TSHRINK — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A11 — MinusThreads / PushedCollar [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A6 — KIsSurgery / KFlow / XFlow / DirectFlowR3 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.FLOW — FlowExportR3 [FROZEN-OPEN] (see earlier)
                [PROVED EDGE] R16.H3.B — h3b_of_jointR4 [CONDITIONAL]
                  [PROVED EDGE] R15.H2.JOINT — JointExportR4 [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R15.H2.FLOW — FlowExportR3 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.INIT — CellularExportR4.initialEmpty [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.SUPPORT — IncidenceSupportR4 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.PAIRS — PairCompatibilityR4 [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.ORBITS — JointExportR4.orbitSamples [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.COMPARE — JointExportR4.compare3 [DESIGN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.IDENT — JointExportR4.identified [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                [PROVED EDGE] R16.H3.C — H3cTargetR4 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H3.B — h3b_of_jointR4 [CONDITIONAL] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.C2 — NOT STATED IN LEAN [UNKNOWN]
                  [UNPROVED / UNKNOWN EDGE] R16.H3.C3 — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.C4 — PostPassConfiguration [FROZEN-OPEN] (see earlier)
                [PROVED EDGE] R16.H3.D — H3dTargetR4 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H3.D1 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.D2 — PostPassTowers [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.D3 — PostPassTowers.sourceFrame / H3dCertificateR2.Battachment [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.D2 — PostPassTowers [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.D4 — RequestFamily [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.D3 — PostPassTowers.sourceFrame / H3dCertificateR2.Battachment [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R15.H2.FLOW — FlowExportR3 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.D5 — H3dCertificateR2.negligible [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.D2 — PostPassTowers [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.D6 — not_moved / same_height [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.D4 — RequestFamily [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.D7 — ThreadingRequestR3 [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A11 — MinusThreads / PushedCollar [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H3.D4 — RequestFamily [FROZEN-OPEN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R16.H4 — H4StatementR4 [FROZEN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R16.H3 — H3StatementR4 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H4.T0 — PlacementInput.geometry / SixStageGeometry [DESIGN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H3.D4 — RequestFamily [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R08.1.INPUT — NOT STATED IN LEAN [DESIGN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R05.RESIDUAL — NOT STATED IN LEAN [UNKNOWN]
                [UNPROVED / UNKNOWN EDGE] R16.H4.T1 — sourceTheorem51Target [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R08.T51 — sourceTheorem51TargetR3 [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R08.8.ITERATION — NOT STATED IN LEAN [NOT STATED]
                      [UNPROVED / UNKNOWN EDGE] R08.4.ALL — row4_of_leaves [CONDITIONAL]
                        [PROVED EDGE] R08.3.DUAL — a9Target [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.2.SMOOTH — smoothStageTarget [FROZEN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R08.2.SEAM — Poincare4D.SSRimRounding.singleSeamRoundingTarget_holds [PROVED (unconditional)]
                            [UNPROVED / UNKNOWN EDGE] R08.2.A0 — NOT STATED IN LEAN [UNKNOWN]
                            [UNPROVED / UNKNOWN EDGE] R08.2.A1 — Poincare4D.SBase.a1_holds [PROVED (unconditional)]
                            [UNPROVED / UNKNOWN EDGE] R08.2.A4 — Poincare4D.SBase.a4_holds [PROVED (unconditional)]
                            [UNPROVED / UNKNOWN EDGE] R08.2.A2 — pcollA2CertifiedTargetR2_of_junctionSmall [CONDITIONAL]
                              [PROVED EDGE] R08.2.JUNCTION — junctionSmallTarget_holds [PROVED (unconditional)]
                              [PROVED EDGE] R08.2.INJ — FundamentalInjectivityProduced [FROZEN-OPEN]
                              [PROVED EDGE] R08.2.EMB — EmbProduced [FROZEN-OPEN]
                              [PROVED EDGE] R08.2.OFF — offTubesAnnulusProduced_of_inj [CONDITIONAL]
                                [PROVED EDGE] R08.2.INJ — FundamentalInjectivityProduced [FROZEN-OPEN] (see earlier)
                              [PROVED EDGE] R08.2.NEG — SmoothNegProduced [FROZEN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R08.2.A5 — smoothStage_of_A2certified_of_common_cases [CONDITIONAL]
                              [PROVED EDGE] R08.2.A2 — pcollA2CertifiedTargetR2_of_junctionSmall [CONDITIONAL] (see earlier)
                              [PROVED EDGE] R08.2.LOCAL — BoundaryLocalCaseTargetR4 [FROZEN-OPEN]
                              [PROVED EDGE] R08.2.OUTSIDE — BoundaryOutsideCaseTargetR4 [FROZEN-OPEN]
                              [PROVED EDGE] R08.2.CONE — BoundaryConeCaseTargetR4 [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.GP.DISK — diskTransversalityTarget_holds [PROVED (unconditional)]
                          [UNPROVED / UNKNOWN EDGE] R08.GP.BRIDGE — NOT STATED IN LEAN [DESIGN-OPEN]
                        [PROVED EDGE] R08.4.MOVES — lemma31MovesTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.GP.DISK — diskTransversalityTarget_holds [PROVED (unconditional)] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.GP.IMMERSION — NOT STATED IN LEAN [DESIGN-OPEN]
                        [PROVED EDGE] R08.4.NEGL — geometricDualNegligibleTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.GP.NATIVE_LOOP — NOT STATED IN LEAN [DESIGN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R08.GP.LOOP — loopAvoidanceTarget_holds [PROVED (unconditional)]
                            [UNPROVED / UNKNOWN EDGE] R08.GP.CHARTS — NOT STATED IN LEAN [DESIGN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R08.GP.COVER — NOT STATED IN LEAN [DESIGN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R08.GP.BRIDGE — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.GP.DISK — diskTransversalityTarget_holds [PROVED (unconditional)] (see earlier)
                        [PROVED EDGE] R08.4.NBHD — towerNeighbourhoodTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.2.SMOOTH — smoothStageTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.4.MOVES — lemma31MovesTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.4.NBHD_MODEL — NOT STATED IN LEAN [DESIGN-OPEN]
                        [PROVED EDGE] R08.4.SUB — subTowerTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.2.SMOOTH — smoothStageTarget [FROZEN-OPEN] (see earlier)
                        [PROVED EDGE] R08.4.GRAFT — graftTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.4.SUB — subTowerTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.1.PREFIX — prefixComparisonTarget_holds [PROVED (unconditional)]
                        [PROVED EDGE] R08.4.GRAFTPI1 — graftPi1Target [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.4.GRAFT — graftTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.4.WORDS — NOT STATED IN LEAN [DESIGN-OPEN]
                        [PROVED EDGE] R08.4.RESTRICT — restrictTowerTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.2.SMOOTH — smoothStageTarget [FROZEN-OPEN] (see earlier)
                        [PROVED EDGE] R08.4.SHADOW — embeddedShadowStrong [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.4.GRAFT — graftTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.4.MOVES — lemma31MovesTarget [FROZEN-OPEN] (see earlier)
                        [PROVED EDGE] R08.4.COLLAR — collarCorrectionTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.4.MOVES — lemma31MovesTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.4.NEGL — geometricDualNegligibleTarget [FROZEN-OPEN] (see earlier)
                        [PROVED EDGE] R08.4.CHAIN — collarChainStepTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.4.SHADOW — embeddedShadowStrong [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.4.COLLAR — collarCorrectionTarget [FROZEN-OPEN] (see earlier)
                        [PROVED EDGE] R08.4.TRIANGULAR — triangularStageTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.4.CHAIN — collarChainStepTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R08.4.FRAMING — NOT STATED IN LEAN [NOT STATED]
                        [PROVED EDGE] R08.4.FIVE — addendumFiveTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.4.ADDENDUM — NOT STATED IN LEAN [NOT STATED]
                        [PROVED EDGE] R08.4.SEVEN — addendumSevenTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R08.4.ADDENDUM — NOT STATED IN LEAN [NOT STATED] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R08.5 — NOT STATED IN LEAN [NOT STATED]
                        [UNPROVED / UNKNOWN EDGE] R08.4.ALL — row4_of_leaves [CONDITIONAL] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R08.6 — NOT STATED IN LEAN [NOT STATED]
                        [UNPROVED / UNKNOWN EDGE] R08.5 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R08.7.SMOOTH — SBDefiningData [DESIGN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R08.5 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R08.6 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R08.2.SMOOTH — smoothStageTarget [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R08.7.SMOOTH — SBDefiningData [DESIGN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H4.T2RAW — RawModelComparison [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R08.8.RAW — rawStageComparisonTarget [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R08.8.RAWCASSON — rawCassonComparisonTarget [FROZEN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R16.H4.T2LIFT — CollarLift [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R08.8.LIFT — collarLiftTarget [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R08.T51 — sourceTheorem51TargetR3 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H4.T3 — RelativeOpenStandard [DESIGN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R10.COMMON — CollarEndpoint.ofCommonQuotient [CONDITIONAL]
                    [PROVED EDGE] R10.A.RECOGNITION — actualAlphaRecognition_holds [PROVED (unconditional)]
                    [PROVED EDGE] R10.J.MEETING — jointAssociationMeetingProducerTarget [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R10.J.ASSOC — geometricAssociationProducerTarget [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R08.T51 — sourceTheorem51TargetR3 [FROZEN-OPEN] (see earlier)
                    [PROVED EDGE] R10.B11 — actualBetaToCommonQuotientTarget [FROZEN-OPEN]
                      [UNPROVED / UNKNOWN EDGE] R10.B2 — actualBetaDesignIdentificationTarget [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R10.J.MEETING — jointAssociationMeetingProducerTarget [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R10.J.FRONTIER — NOT STATED IN LEAN [NOT STATED]
                          [UNPROVED / UNKNOWN EDGE] R10.J.ASSOC — geometricAssociationProducerTarget [FROZEN-OPEN] (see earlier)
                        [UNPROVED / UNKNOWN EDGE] R10.J.EXTENSION — NOT STATED IN LEAN [NOT STATED]
                          [UNPROVED / UNKNOWN EDGE] R10.J.ASSOC — geometricAssociationProducerTarget [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R10.B9 — actualBetaRecognitionFromControl_holds [CONDITIONAL]
                        [PROVED EDGE] R10.B8 — betaSphereControlTarget [FROZEN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R10.B7 — betaSphereMap [DESIGN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R10.B4.PROPER — BetaInteriorGeometry.proper [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R10.B2 — actualBetaDesignIdentificationTarget [FROZEN-OPEN] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R10.B3 — NOT STATED IN LEAN [DESIGN-OPEN]
                                [UNPROVED / UNKNOWN EDGE] R10.B2 — actualBetaDesignIdentificationTarget [FROZEN-OPEN] (see earlier)
                                [UNPROVED / UNKNOWN EDGE] R10.I.DISKS — idealDiskFamily_holds [PROVED (unconditional)]
                            [UNPROVED / UNKNOWN EDGE] R10.B4.BOUNDARY — BetaInteriorGeometry.regular_negative [FROZEN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R10.B4 — betaCollarSeparationTarget [FROZEN-OPEN]
                                [UNPROVED / UNKNOWN EDGE] R10.B2 — actualBetaDesignIdentificationTarget [FROZEN-OPEN] (see earlier)
                                [UNPROVED / UNKNOWN EDGE] R10.B3 — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                            [UNPROVED / UNKNOWN EDGE] R10.B6.SOURCE — NOT STATED IN LEAN [UNKNOWN]
                              [UNPROVED / UNKNOWN EDGE] R08.T51 — sourceTheorem51TargetR3 [FROZEN-OPEN] (see earlier)
                            [UNPROVED / UNKNOWN EDGE] R10.B6.TARGET — NOT STATED IN LEAN [DESIGN-OPEN]
                              [UNPROVED / UNKNOWN EDGE] R10.A.RECOGNITION — actualAlphaRecognition_holds [PROVED (unconditional)] (see earlier)
                              [UNPROVED / UNKNOWN EDGE] R10.J.MEETING — jointAssociationMeetingProducerTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R10.J.UPPER — Meeting.upperDiagonalControlTarget [FROZEN-OPEN]
                            [UNPROVED / UNKNOWN EDGE] R10.J.MEETING — jointAssociationMeetingProducerTarget [FROZEN-OPEN] (see earlier)
                          [UNPROVED / UNKNOWN EDGE] R10.B3 — NOT STATED IN LEAN [DESIGN-OPEN] (see earlier)
                        [PROVED EDGE] R10.B4.PROPER — BetaInteriorGeometry.proper [FROZEN-OPEN] (see earlier)
                        [PROVED EDGE] R10.B4.BOUNDARY — BetaInteriorGeometry.regular_negative [FROZEN-OPEN] (see earlier)
                        [PROVED EDGE] R10.B4.METRIC — NOT STATED IN LEAN [DESIGN-OPEN]
                          [UNPROVED / UNKNOWN EDGE] R10.B4.PROPER — BetaInteriorGeometry.proper [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R08.8.RAWCASSON — rawCassonComparisonTarget [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R08.8.LIFT — collarLiftTarget [FROZEN-OPEN] (see earlier)
                      [UNPROVED / UNKNOWN EDGE] R10.COLLAR — FullCollarNormalizationTargetR3 [FROZEN-OPEN]
                        [UNPROVED / UNKNOWN EDGE] R10.B11.EXT — NOT STATED IN LEAN [DESIGN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R16.H4.R0 — SameTrackTube [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A11 — MinusThreads / PushedCollar [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H4.R1 — TowerTube [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H4.R0 — SameTrackTube [FROZEN-OPEN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R16.H5 — H5StatementR4 [FROZEN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R16.H4 — H4StatementR4 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H5.ACTION — OneMoveActionR4 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H5.W0 — NOT STATED IN LEAN [NOT STATED]
                    [UNPROVED / UNKNOWN EDGE] R16.H4 — H4StatementR4 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H5.W1 — NOT STATED IN LEAN [NOT STATED]
                    [UNPROVED / UNKNOWN EDGE] R16.H5.W0 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H5.W2 — RemovesPair [DESIGN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H5.W0 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5.W1 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H5.W3 — OneMoveActionR4.half_casson / half_whitney [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H5.W0 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5.W1 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H5.W4 — XSide.local_supports [FROZEN-OPEN]
                    [UNPROVED / UNKNOWN EDGE] R16.H3.A10 — towers_off_sheets / CleanAttachment / XDisjointR3 [FROZEN-OPEN] (see earlier)
                    [UNPROVED / UNKNOWN EDGE] R16.H5.W1 — NOT STATED IN LEAN [NOT STATED] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H5.BELTS — FinalBeltDataR4 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H5.ACTION — OneMoveActionR4 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H3.A6 — KIsSurgery / KFlow / XFlow / DirectFlowR3 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H5.PAIR — FinalPairingR4 [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H5.BELTS — FinalBeltDataR4 [FROZEN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H5.W2 — RemovesPair [DESIGN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H5.W4 — XSide.local_supports [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H5.W5 — H5BTarget / H5XTarget [FROZEN-OPEN]
                  [UNPROVED / UNKNOWN EDGE] R16.H5.W2 — RemovesPair [DESIGN-OPEN] (see earlier)
                  [UNPROVED / UNKNOWN EDGE] R16.H5.W4 — XSide.local_supports [FROZEN-OPEN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R16.H6.E1 — TopCertificate [FROZEN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H4 — H4StatementR4 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H5 — H5StatementR4 [FROZEN-OPEN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R16.H6.E2 — CancellingPresentation [DESIGN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H3.C — H3cTargetR4 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H5.BELTS — FinalBeltDataR4 [FROZEN-OPEN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R16.H6.N1 — crossing / crossing_only [DESIGN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R16.H3.D — H3dTargetR4 [FROZEN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H5.PAIR — FinalPairingR4 [FROZEN-OPEN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R16.H6.E3 — side_eq / side_chart_eq [DESIGN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R15.H2.E2 — SlabConventionR21 [DESIGN-OPEN] (see earlier)
                [UNPROVED / UNKNOWN EDGE] R16.H5.ACTION — OneMoveActionR4 [FROZEN-OPEN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R16.H6.E4 — NOT STATED IN LEAN [DESIGN-OPEN]
                [UNPROVED / UNKNOWN EDGE] R16.H5.BELTS — FinalBeltDataR4 [FROZEN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R12.CANCEL — cancellationProductTarget_holds [PROVED (unconditional)]
            [UNPROVED / UNKNOWN EDGE] R16.H6.T2 — CertifiedChunks.cover / locallyFinite [FROZEN-OPEN]
              [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R16.H5.W4 — XSide.local_supports [FROZEN-OPEN] (see earlier)
          [PROVED EDGE] R16.H6.ITINERARY — Itinerary [DESIGN-OPEN]
            [UNPROVED / UNKNOWN EDGE] R16.H6.T1A — Itinerary.faces / continuation / bottom_cover / forward / backward [DESIGN-OPEN]
              [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R16.H6.E — oneChunkExchangeTarget [FROZEN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R16.H6.T1B — Itinerary.base / rooted / start_zero [FROZEN-OPEN]
              [UNPROVED / UNKNOWN EDGE] R16.H6.T1A — Itinerary.faces / continuation / bottom_cover / forward / backward [DESIGN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R16.H6.T1C — Itinerary.start / stop / window / two_legs [FROZEN-OPEN]
              [UNPROVED / UNKNOWN EDGE] R16.H6.T1A — Itinerary.faces / continuation / bottom_cover / forward / backward [DESIGN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R16.H6.T1D — Itinerary.side_agree [FROZEN-OPEN]
              [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
              [UNPROVED / UNKNOWN EDGE] R16.H6.T1C — Itinerary.start / stop / window / two_legs [FROZEN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R16.H6.T1E — Itinerary.unique [DESIGN-OPEN]
              [UNPROVED / UNKNOWN EDGE] R15.H2.E2 — SlabConventionR21 [DESIGN-OPEN] (see earlier)
            [UNPROVED / UNKNOWN EDGE] R16.H6.T2 — CertifiedChunks.cover / locallyFinite [FROZEN-OPEN] (see earlier)
      [UNPROVED / UNKNOWN EDGE] R13.UNIVERSAL — NOT STATED IN LEAN [DESIGN-OPEN]
        [UNPROVED / UNKNOWN EDGE] R15.H1 — H1Target [FROZEN-OPEN] (see earlier)
        [UNPROVED / UNKNOWN EDGE] R15.H2 — H2TargetR21 [FROZEN-OPEN] (see earlier)
        [UNPROVED / UNKNOWN EDGE] R16.H3 — H3StatementR4 [FROZEN-OPEN] (see earlier)
        [UNPROVED / UNKNOWN EDGE] R16.H4 — H4StatementR4 [FROZEN-OPEN] (see earlier)
        [UNPROVED / UNKNOWN EDGE] R16.H5 — H5StatementR4 [FROZEN-OPEN] (see earlier)
        [UNPROVED / UNKNOWN EDGE] R16.H6.E — oneChunkExchangeTarget [FROZEN-OPEN] (see earlier)
        [UNPROVED / UNKNOWN EDGE] R16.H6.ITINERARY — Itinerary [DESIGN-OPEN] (see earlier)
```

## Unbound ledger boundaries, other adapters and parked branch

These entries do not acquire a verified terminal-consumer binding merely by appearing in the ledger. The parked cap-finger branch has no asserted active consumer.

- R01.END — Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product [CONDITIONAL]; [codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:12](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:12)
- R02.W — NOT STATED IN LEAN [UNKNOWN]; [integration/coord/resumptions/20261110-claude-lead/CURRENT.md:113](/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261110-claude-lead/CURRENT.md:113)
- R04.RELATIVE — NOT STATED IN LEAN [DESIGN-OPEN]; [codex/research/git_codex/lead_rows_survey/ROWS_STATE.md:60](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_rows_survey/ROWS_STATE.md:60)
- R06.RESIDUAL — NOT STATED IN LEAN [UNKNOWN]; [integration/coord/resumptions/20261110-claude-lead/CURRENT.md:117](/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261110-claude-lead/CURRENT.md:117)
- R07.RESIDUAL — NOT STATED IN LEAN [UNKNOWN]; [integration/coord/resumptions/20261110-claude-lead/CURRENT.md:118](/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261110-claude-lead/CURRENT.md:118)
- R08.3.GEOMETRY — torusTransverseOnceTarget [FROZEN-OPEN]; [codex-2/research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean:74](/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean:74); [claude-q/research/git_claude/lead_row4_design/PROOF_DAG.md:63](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_row4_design/PROOF_DAG.md:63)
- R08.3.COMPRESSION — torusCompressionBridgeTarget [FROZEN-OPEN]; [codex-2/research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean:93](/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean:93); [codex-2/research/git_codex/lead_thm51_rows34_r2/HANDOFF.md:32](/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2/HANDOFF.md:32)
- R08.3.VISIBLE — visibleInfiniteBridgeTarget [FROZEN-OPEN]; [codex-2/research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean:105](/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean:105); [codex-2/research/git_codex/lead_thm51_rows34_r2/HANDOFF.md:32](/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2/HANDOFF.md:32)
- R08.3.TERMINAL — terminalReductionTarget [FROZEN-OPEN]; [codex-2/research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean:117](/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean:117); [codex-2/research/git_codex/lead_thm51_rows34_r2/HANDOFF.md:32](/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2/HANDOFF.md:32)
- R08.4.TERMINAL — terminalRow4Reduction [DESIGN-OPEN]; [claude-q/research/git_claude/lead_row4_design/source/R4DStatements.lean:446](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_row4_design/source/R4DStatements.lean:446); [claude-q/research/git_claude/lead_row4_design/PROOF_DAG.md:78](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_row4_design/PROOF_DAG.md:78)
- R08.8.COLLAR — admissibleCollarTarget [FROZEN-OPEN]; [codex-3/research/git_codex/lead_placement_contract_r3/source/ControlledSBPlacementTargetR3.lean:49](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/source/ControlledSBPlacementTargetR3.lean:49); [codex-3/research/git_codex/lead_placement_contract_r3/HANDOFF.md:3](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/HANDOFF.md:3)
- R08.8.LOCAL — localCollarTarget_holds [CONDITIONAL]; [codex-4/research/git_codex/lead_row8_local_collar/source/LocalAdmissibleCollar.lean:125](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row8_local_collar/source/LocalAdmissibleCollar.lean:125); [codex-4/research/git_codex/lead_row8_local_collar/HANDOFF.md:7](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row8_local_collar/HANDOFF.md:7)
- R08.8.CHART — NOT STATED IN LEAN [DESIGN-OPEN]; [codex-4/research/git_codex/lead_row8_local_collar/HANDOFF.md:9](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row8_local_collar/HANDOFF.md:9)
- R10.J.RECOGNITION — Meeting.recognitionTarget [FROZEN-OPEN]; [claude-q/research/git_claude/lead_joint_association/HANDOFF.md:59](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_joint_association/HANDOFF.md:59)
- R11.DET — NOT STATED IN LEAN [DESIGN-OPEN]; [integration/docs/CLAUDE_LEADER_HANDOFF.md:127](/Users/zeng/Lean4D-worktrees/integration/docs/CLAUDE_LEADER_HANDOFF.md:127)
- R11.CAPFINGER — pairPreparation_of_label [CONDITIONAL]; [integration/coord/lead/STATUS_BOARD.md:140](/Users/zeng/Lean4D-worktrees/integration/coord/lead/STATUS_BOARD.md:140); gate `AcceptCapFingerR12`
- R11.CAPINPUT — NOT STATED IN LEAN [UNKNOWN]; [integration/coord/lead/STATUS_BOARD.md:140](/Users/zeng/Lean4D-worktrees/integration/coord/lead/STATUS_BOARD.md:140)
- R12.ACTUAL — oneChunkTarget [FROZEN-OPEN]; [claude-q/research/git_claude/lead_h6_one_chunk/source/OneChunkTarget.lean:191](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk/source/OneChunkTarget.lean:191); [claude-q/research/git_claude/lead_h6_one_chunk/PROOF_DAG.md:12](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk/PROOF_DAG.md:12)
- R13.CONSUMER — ownProduct_of_blockCharts [CONDITIONAL]; [claude/research/git_claude/top_chain_terminal/source/OriginalRealizationTerminal.lean:51](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/source/OriginalRealizationTerminal.lean:51); [claude/research/git_claude/top_chain_terminal/source/OriginalRealizationTerminal.lean:51](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/source/OriginalRealizationTerminal.lean:51)
- R14.ORIGINAL — poincare_4d_topological [FROZEN-OPEN]; [integration/coord/resumptions/20261114-checkpoint/CHECKPOINT.md:4](/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261114-checkpoint/CHECKPOINT.md:4)
- R14.BUILD — NOT STATED IN LEAN [UNKNOWN]; [codex/research/git_codex/lead_rows_survey/ROWS_STATE.md:142](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_rows_survey/ROWS_STATE.md:142)
- R15.H1.CORNER — NOT STATED IN LEAN [NOT STATED]; [claude-q/research/git_claude/lead_h1_handle_leaf/HANDOFF.md:31](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf/HANDOFF.md:31)
- R16.H3.A0FLIP — OrientedCharts.positive_transition [FROZEN-OPEN]; [claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md:84](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md:84)
- R16.H3.ASSEMBLY — h3StatementR4_of_subtargets [CONDITIONAL]; [claude-q/research/git_claude/lead_h3_design/source/H3AssemblyR4.lean:103](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design/source/H3AssemblyR4.lean:103); [claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md:112](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md:112)
- R16.H4.RETURN — TowerTube.returned [CONDITIONAL]; [claude-q/research/git_claude/lead_h45_design/source/H45Assembly.lean:57](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h45_design/source/H45Assembly.lean:57); [claude-q/research/git_claude/lead_h45_design/PROOF_DAG.md:49](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h45_design/PROOF_DAG.md:49)
- R16.H4.ASSEMBLY — h4_assemblyR4 [CONDITIONAL]; [codex-3/research/git_codex/lead_h456_migration/source/H456H4H5.lean:28](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h456_migration/source/H456H4H5.lean:28); [codex-3/research/git_codex/lead_h456_migration/HANDOFF.md:5](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h456_migration/HANDOFF.md:5)
- R16.H5.DELTA — final_deltaR4 [CONDITIONAL]; [claude-q/research/git_claude/lead_h3_design/source/H3AssemblyR4.lean:146](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design/source/H3AssemblyR4.lean:146); [claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md:146](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md:146)
- R16.H5.ASSEMBLY — h5_assemblyR4 [CONDITIONAL]; [codex-3/research/git_codex/lead_h456_migration/source/H456H4H5.lean:59](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h456_migration/source/H456H4H5.lean:59); [codex-3/research/git_codex/lead_h456_migration/HANDOFF.md:5](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h456_migration/HANDOFF.md:5)
- R16.MIGRATION — live_h45_to_h6 [CONDITIONAL]; [codex-3/research/git_codex/lead_h456_migration/source/H456Gate.lean:92](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h456_migration/source/H456Gate.lean:92); [codex-3/research/git_codex/lead_h456_migration/HANDOFF.md:7](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h456_migration/HANDOFF.md:7)
- R16.H6.FINITE — finiteChunks_of_oneChunk [CONDITIONAL]; [claude-q/research/git_claude/lead_h6_one_chunk/source/OneChunkReductions.lean:33](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk/source/OneChunkReductions.lean:33); [claude-q/research/git_claude/lead_h6_one_chunk/PROOF_DAG.md:72](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk/PROOF_DAG.md:72)
- R16.H6.SEAMS — SharedSeams [DESIGN-OPEN]; [claude-q/research/git_claude/lead_h6_one_chunk/source/OneChunkTarget.lean:41](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk/source/OneChunkTarget.lean:41); [claude-q/research/git_claude/lead_h6_one_chunk/PROOF_DAG.md:73](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk/PROOF_DAG.md:73)
- R13.BARE — product (binder of poincare_of_actual_bare_proper_product) [FROZEN-OPEN]; [codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:15](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:15)
- R13.BARE_BINDING — NOT STATED IN LEAN [UNKNOWN]; [claude/research/git_claude/top_chain_terminal/source/OriginalRealizationTerminal.lean:37](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/source/OriginalRealizationTerminal.lean:37)
- R15.H1.HNF_REDUCE — handleNormalFormTarget_of_HNF [CONDITIONAL]; [codex/research/git_codex/lead_h1_normal_form/source/HNFAssembly.lean:113](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_normal_form/source/HNFAssembly.lean:113); [codex/research/git_codex/lead_h1_normal_form/source/HNFAssembly.lean:113](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_normal_form/source/HNFAssembly.lean:113)
- R15.H1.HANDLE_REDUCE — handleNeatTargetR2_of_normalForm [CONDITIONAL]; [codex-3/research/git_codex/lead_h1_handle_assembly/source/H1AChain.lean:33](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_handle_assembly/source/H1AChain.lean:33); [codex-3/research/git_codex/lead_h1_handle_assembly/source/H1AChain.lean:33](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_handle_assembly/source/H1AChain.lean:33)
- R16.H5.PORTSUPPORT — hs (whole Bmove support premise) [FROZEN-OPEN]; [codex-3/research/git_codex/lead_h456_migration/source/H456Gate.lean:60](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h456_migration/source/H456Gate.lean:60)
- R16.H5.PORTBOUNDARY — hb (whole-time B boundary premise) [FROZEN-OPEN]; [codex-3/research/git_codex/lead_h456_migration/source/H456Gate.lean:61](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h456_migration/source/H456Gate.lean:61)
- R16.H5.PORTLEVEL — hl (whole-time B level premise) [FROZEN-OPEN]; [codex-3/research/git_codex/lead_h456_migration/source/H456Gate.lean:63](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h456_migration/source/H456Gate.lean:63)
- R16.H5.PORTFORMULA — RemainingGeometryR3.whitney_formula [DESIGN-OPEN]; [codex-3/research/git_codex/lead_h456_migration/source/H456Gate.lean:93](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h456_migration/source/H456Gate.lean:93)

## True design gaps: NOT STATED IN LEAN

- R08.4.FRAMING: Relative Euler class/framing object has no library object in the source. Looked in R4DStatements/R4DAssembly and rows34 revised target files; no separate exact leaf target found. [claude-q/research/git_claude/lead_row4_design/PROOF_DAG.md:75](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_row4_design/PROOF_DAG.md:75)
- R08.4.ADDENDUM: Inductive step of Theorem 3.2 not formalized. Looked in R4DStatements/R4DAssembly and rows34 revised target files; no separate exact leaf target found. [claude-q/research/git_claude/lead_row4_design/PROOF_DAG.md:76](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_row4_design/PROOF_DAG.md:76)
- R08.5: Mitosis/truncation with shifted relative inputs and complement preservation. Source explicitly says no full proof-ready statement/complete producer. [codex-3/research/git_codex/lead_placement_contract_r3/DECOMPOSITION_R3.md:13](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/DECOMPOSITION_R3.md:13)
- R08.6: Boundary-fixed engulfing and full controlled iteration. Source explicitly says no full proof-ready statement/complete producer. [codex-3/research/git_codex/lead_placement_contract_r3/DECOMPOSITION_R3.md:14](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/DECOMPOSITION_R3.md:14)
- R08.8.ITERATION: controlledIteration_to_SourcePlacement: faithful full controlled geometric input still must be described; no claimed implication from fragments. [codex-3/research/git_codex/lead_placement_contract_r3/DECOMPOSITION_R3.md:20](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/DECOMPOSITION_R3.md:20)
- R10.J.FRONTIER: Exact printed frontier intersection identity and open next-attaching-face model. Existing contract only freezes containment; source explicitly retains this design gap. [claude-q/research/git_claude/lead_joint_association/HANDOFF.md:77](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_joint_association/HANDOFF.md:77)
- R10.J.EXTENSION: Full compact design extension and remaining frontier collar pieces. Existing contract only freezes containment; source explicitly retains this design gap. [claude-q/research/git_claude/lead_joint_association/HANDOFF.md:79](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_joint_association/HANDOFF.md:79)
- R15.H1.CORNER: At least four corner crossings remain DESIGN-OPEN; handle geometry must cover actual I4 incidence. No exact target for this residual risk is named. [claude-q/research/git_claude/lead_h1_handle_leaf/HANDOFF.md:31](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf/HANDOFF.md:31)
- R15.H2.B2: Round15 B2 spike identifies eight missing suppliers and explicitly no frozen B2 reduction. NO-GO is a current-library feasibility verdict, not mathematical impossibility. Size XL is the older H2 DAG category; source line budget 7100–14100 copied, not re-estimated. [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46); [claude-q/research/git_claude/lead_h2_export_r5/PROOF_DAG.md:57](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h2_export_r5/PROOF_DAG.md:57)
- R16.H3.A2: Source R4:150–151 explicitly retains unchanged A/C/D and collar-shrink obligations. Source explicitly says not frozen: level H2/intersection form (A2), or group-ring delta (D1). [claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md:34](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md:34)
- R16.H3.D1: Source R4:150–151 explicitly retains unchanged A/C/D and collar-shrink obligations. Source explicitly says not frozen: level H2/intersection form (A2), or group-ring delta (D1). [claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md:45](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design/PROOF_DAG.md:45)
- R16.H5.W0: R4 deletes old W3 plus_transport, retaining Casson/Whitney concatenation. Source explicitly identifies no named formula/extension producer. [claude-q/research/git_claude/lead_h45_design/PROOF_DAG.md:51](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h45_design/PROOF_DAG.md:51)
- R16.H5.W1: R4 deletes old W3 plus_transport, retaining Casson/Whitney concatenation. Source explicitly identifies no named formula/extension producer. [claude-q/research/git_claude/lead_h45_design/PROOF_DAG.md:52](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h45_design/PROOF_DAG.md:52)
- R15.H2.B2.S1: Compact-sided Morse seed and side-tangent field. VERDICT:45–48 explicitly says no B2SStatements/freeze/conditional B2 reduction; only B2SInventoryAudit is present in source at inspection. New funding/dispatch is not a completed statement or proof. Dependency details are informal inventory relationships, not proved implications. No frozen per-supplier dependency signature is supplied; no new edges are inferred here. [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:16](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:16); [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46)
- R15.H2.B2.S2: Side-relative adjacent swaps and finite ordering. VERDICT:45–48 explicitly says no B2SStatements/freeze/conditional B2 reduction; only B2SInventoryAudit is present in source at inspection. New funding/dispatch is not a completed statement or proof. Dependency details are informal inventory relationships, not proved implications. No frozen per-supplier dependency signature is supplied; no new edges are inferred here. [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:17](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:17); [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46)
- R15.H2.B2.S3: Connectivity to isolated 0/1 pairs and finite elimination. VERDICT:45–48 explicitly says no B2SStatements/freeze/conditional B2 reduction; only B2SInventoryAudit is present in source at inspection. New funding/dispatch is not a completed statement or proof. Dependency details are informal inventory relationships, not proved implications. No frozen per-supplier dependency signature is supplied; no new edges are inferred here. [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:18](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:18); [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46)
- R15.H2.B2.S4: Genuine local cancelling (2,3)-pair insertion. VERDICT:45–48 explicitly says no B2SStatements/freeze/conditional B2 reduction; only B2SInventoryAudit is present in source at inspection. New funding/dispatch is not a completed statement or proof. Dependency details are informal inventory relationships, not proved implications. No frozen per-supplier dependency signature is supplied; no new edges are inferred here. [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:19](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:19); [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46)
- R15.H2.B2.S5: Homotopic circles: embedding isotopy, supported ambient extension and normal-data transport. VERDICT:45–48 explicitly says no B2SStatements/freeze/conditional B2 reduction; only B2SInventoryAudit is present in source at inspection. New funding/dispatch is not a completed statement or proof. Dependency details are informal inventory relationships, not proved implications. No frozen per-supplier dependency signature is supplied; no new edges are inferred here. [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:20](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:20); [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46)
- R15.H2.B2.S6: B1-to-once-crossing handle trade and finite iteration. VERDICT:45–48 explicitly says no B2SStatements/freeze/conditional B2 reduction; only B2SInventoryAudit is present in source at inspection. New funding/dispatch is not a completed statement or proof. Dependency details are informal inventory relationships, not proved implications. No frozen per-supplier dependency signature is supplied; no new edges are inferred here. [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:21](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:21); [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46)
- R15.H2.B2.S7: Smooth first cancellation relative to the fixed side collar. VERDICT:45–48 explicitly says no B2SStatements/freeze/conditional B2 reduction; only B2SInventoryAudit is present in source at inspection. New funding/dispatch is not a completed statement or proof. Dependency details are informal inventory relationships, not proved implications. No frozen per-supplier dependency signature is supplied; no new edges are inferred here. [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:22](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:22); [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46)
- R15.H2.B2.S8: Duality, opposite-face use and final index control. VERDICT:45–48 explicitly says no B2SStatements/freeze/conditional B2 reduction; only B2SInventoryAudit is present in source at inspection. New funding/dispatch is not a completed statement or proof. Dependency details are informal inventory relationships, not proved implications. [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:23](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:23); [codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_b2_spike/VERDICT.md:46)
