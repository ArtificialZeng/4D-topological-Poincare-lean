# H2 leaf queue for R3

Write `w : Windows O`, `L : Layout w`, `S : SlabLayout L`, `push : ∀ i, SlabPushR2 S i`,
`F : FrameDataR3 L S push labels`, `h : VerifiedFrameR3 F`, and `B := blueprintR3 F h`.
The source of these types is [H2FStatementsR3](r3/source/H2FStatementsR3.lean). PROVED marks the precise scope of each proof.

| Leaf | Exact R3 type | Status and owner | Rebase |
|---|---|---|---|
| E1 selection | `E1SelectionR2 w` | PROVED by `e1a_selection_holds` on the selected H1 tails, `lead_h2_e1_a1_r16` | Reuse on its named windows |
| E1 consecutive | `H6ConsecutiveWindows w` | PROVED by `e1a_consecutive` in the same scope | Reuse on its named windows |
| E1 between | `∀ i, E1Between w i (F.B i).core (F.X i).core` | OPEN actual B/X sandwiches, H2 layout | Yes, use joint B/X |
| A1 | `A1Target w` | PROVED by `e1a_a1` and `e1a_a1_of_selection` in `lead_h2_e1_a1_r16` | Reuse on its named windows |
| A2a | `BoundaryCollar U` | PROVED by `boundaryCollar U`, `lead_h2_a2a_r16_cx` | Reuse collar |
| A2b / A2 | `A2TargetR2 L S push` | PROVED by `a2_on_canonical` on the earlier layout, `lead_h2_e1_a1_r16/a3_marked` | `a2_from_jointCorrection` supplies the rebase given an actual correction. That correction is OPEN |
| A3 | `A3Target L F.Yrounded F.Qrounded` | OPEN pending `H2J.jointLayout`, `lead_h2_e1_a1_r16/joint`. The earlier canonical Q input is VACUOUS at the pushed corner | Yes |
| Whole-Z orientation | `ZOrientationR3 L` | OPEN on the jointly rounded whole-Z faces and side, H2 layout | Yes, then pass unchanged to H67 |
| Labels | `LabelsAdmissible labels` | OPEN for the printed diagram, figure transcription by lead. PROVED compatibility for a synthetic list in R3 | Use one actual transcription |
| A2c / E2 | `E2IncidenceR3 F.diagram` | OPEN actual six slabs, away intervals and seven-step chains at zero and later, H2 diagram. `e2_footprint0_carved_model_R3` proves the footprint conjunct on a resident collar | Yes for zero and restricted inheritance |
| B1 | `B1TargetR2 L F.faceMaps` | OPEN on joint pushed faces. `lead_h2_a2a_r16_cx` proves the face-map parts and an exact conditional reduction | Yes, supply actual pushed retractions and π₁ |
| B2 | `∀ i, B2Target (F.Yrounded i) (F.Ystate i)` and `∀ i, B2Target (F.Qrounded i) (F.Qstate i)` | OPEN geometric crossing supply, `lead_h2_b2_chain_r16` via `b2R3b_of_leaves` (AcceptB2InterfaceR3b) | Use `B2CProductCrossingSectionsR3b`, `B2CA3OrderingExtensionR3b` and `B2CZeroOneCrossingSupplyR3b` on the chosen A3 input |
| B3a | `∀ i, B3aTargetR3 (F.Ynative i)` and `∀ i, B3aTargetR3 (F.Qnative i)` | REDUCED by `b3aTargetR3_iff_sided_after` in `leaves/`. `NativeCutOnlyFootR3` and `SidedAfterSupplyR3` OPEN on positive 2/3 cuts | Keep the exact same native cuts. Exclude index zero and obtain the marked R5.1 after-sublevel |
| B3b | `∀ i, B3bTargetR3 (F.Ynative i)` and `∀ i, B3bTargetR3 (F.Qnative i)` | UNIVERSAL PRODUCER REFUTED on inhabited presentation types by `universal_B3b_iff_empty_R3`. `sided_bad_B3b` gives a concrete sided example. `ChosenB3PresentationSupplyR3` OPEN for positive matching, this run | Pin the chosen core height and native containment with exact centres |
| C1 | `C1Target w F.basis` | Both closed-pair excisions, triple map and eventual lifts PROVED in `leaves/`. Fixed window REDUCED to `C1FixedShellSurjectiveSupplyR3 w`. Adaptive window REDUCED to `C1CompactKernelSupplyR3 O` | Check the selected middle cuts, or choose windows after supplying the finite compact model |
| C2 | `∀ i, C2Target (F.B i)` | OPEN geometric slides and retained subbody, H2 C2. `kernelBasisTarget_holds` and `columnReductionTarget_holds` are PROVED | Reuse algebra, build slides on the actual filtration |
| C1/C2 rank | `∀ i, (F.basis i).rank = (F.B i).core.canonical.triad.filtration.three` | OPEN actual basis/retained-cell count, H2 C1/C2 | Yes, same chosen basis and body |
| D1 | `∀ i, D1TargetR2 (L.Z i) (F.X i)` | OPEN individual isotopies, off-side tracks and B/X contacts, H2 reorder | Yes, keep A3 and support data |
| D2 | `∀ i, D2Target (F.X i)` | OPEN dual trivial disks and face π₁, H2 reorder | Use exact D1 output |
| A4 | `∀ i, A4Target (F.B i).core (F.X i).core` | OPEN smooth realization of the two marked cores, H2 final geometry | Use exact B/X |
| B4 | `∀ i, B4Target (F.B i).core (F.X i).core` | OPEN final Morse marks, H2 final geometry. Conditional readout `frame_morseProvenanceR3` compiled | Reuse exact centres and levels |
| C3 | `C3TargetR2 B` | OPEN enlarged-pair class comparison, H2 C3. Special literal case `classToTailTargetR21_of_literal` is PROVED | Use the same blueprint and characteristic classes |
| A2d / A2e | `inTailTarget5R21 B` / `slabFacesTargetR21 B` | First is a PROVED conditional readout `frame_inTailR3`. Second OPEN, H2 diagram | Rebase face incidences to E2 R3 |
| E3 | `H2LeavesR3 seed labels windows layouts slabs pushes → H2TargetR21 (anchoredOriginalRealization seed)` | PROVED conditional assembly `h2Target_of_leaves_R3`, this run. Inhabitance of the named joint-frame hypotheses OPEN | Instantiate by `H2J.jointLayout`, its slabs and push |

| H3-facing leaf | Exact type or field over the same `B` | Status and rebase |
|---|---|---|
| MIDDLE | `middleLevelRegularTarget B` | OPEN positive marked transversality, H345. Retain marked tubes and coefficients |
| INIT | `((blueprintR3 F h).raw.Bhandles 0).three = 0` | PROVED conditional `frame_init_R3`, this run. Use the actual checked frame |
| FLOW | `FlowExportR3 B` | OPEN seamwise gluing and affine reparametrization, H345. Use final B/X fields and centres |
| SUPPORT | `IncidenceSupportR4 (fun i => range (rowHandleR4 i)) (fun i => range (colHandleR4 i)) (fun i => i % 2 = 1) Γ.inc` | OPEN H345. Reuse the E2 R3 labels and physical orientation |
| PAIRS | `∀ i, PairCompatibilityR4 Γ i` | OPEN H345. Recover the ordered inclusion/restriction squares on the same pieces |
| ORBITS | `JointExportR4 B` fields `orbitSamples`, `connecting`, `complete`, `uniqueOrbit`, `orientation`, `orientation_unit`, and `incidence` | OPEN H345. Rebase to the global flow |
| IDENT | `Γ.Identified J.flowExport.flow` for `Γ := J.cellular.toR3` | OPEN H345. Use the common physical and parity conventions |
| COMPARE | `CompareTargetR2 J` | OPEN positive comparison, H345. The earlier normalized coupled target forces zero handles, so repair it before use |
| JOINT | `JointExportTargetR2 B` | OPEN H345. rebase the coupled export after COMPARE and the same-geometry suppliers |

C1 algebra and the B2 native R3b suppliers can run in parallel. After the joint layout is pinned,
E2 and B1 can run in parallel given their labels and face maps. B3a feeds B3b. C2 slides can proceed
independently once their Y⁺ filtration and actual attaching marks are available.

Continuation 4 across the H2 rows above. Before: 19 rows with open proof work, including 3 assigned here. After: 18, including the 2 assigned reductions. The remaining assigned universal producer is refuted on inhabited inputs. The new sided 2,2,3,3 state is proved. Its chosen presentation and the joint B3 benchmark remain open. Conditional assembly E3 and the H3-facing rows are outside this count.
