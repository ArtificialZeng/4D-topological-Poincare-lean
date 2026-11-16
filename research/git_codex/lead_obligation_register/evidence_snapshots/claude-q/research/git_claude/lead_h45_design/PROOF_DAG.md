# H45 proof DAG and bounded leaves

All sizes below are estimates for future proofs, not progress percentages.
PROVED entries refer to local conditional reductions and are tied to REPORT
receipts. OPEN entries have no claimed producer. No subtask was dispatched.
The original Poincare theorem remains INCOMPLETE.

## Graph

    H2 SAME flow export F + H3 PackageR3 B F (external OPEN producers)
      | request frames/collars/protected sets, K+, K-, post-pass X
      +-- T0 six-stage source geometry
      +-- T1 exact sourceTheorem51Target -> SourcePlacement
      +-- T2 RawModelComparison + CollarLift
      +-- T3 OpenPairStandard -> allowable relative collar normalisation
      |        -> RelativeOpenStandard on SAME placement
      +------> Threaded -> chosenHandleOfRelative -> Produced
      +-- R0 nonsingular protected tracks for tower and pushed collar/shadow
      +-- R1 flow-box and frame transport -> TowerTube
      +------> requestTarget_of -> h4_assembly -> H4Output
                                      |-> portH4 / portRequest (forget K-)
                                      v
      W0 framed local Whitney formula on the selected B0/K- or X chart
      W1 ambient extension + support + clean other sheets
      W2 per-level finite composition / protected standard points
      W3 Casson concatenation + plus_transport
      W4 simultaneous B/X compatibility and local finiteness
      +------> BSide, XSide FOR THAT BSide
                   -> h5_assembly -> H5Output
                   -> H45Statement (some compatible Ho per Pk)
                   -> corrected H6 action port [OWNER EDIT REQUIRED]
                   -> oneChunkExchangeTarget [OPEN H6; no product claimed]

Unedited port route is CONDITIONAL:
H5Output + legacy K+-only support + whole-time Bboundary/Blevel
  -> toPort; + D.whitney_formula -> portH5.

## Leaf ledger

| Leaf | Estimate | Existing exact interfaces / lemmas | Weaker prover suitability |
|---|---:|---|---|
| T0 source-frame geometric realisation | >500 | PlacementInput.geometry, SixStageGeometry | No; new geometry |
| T1 threading inside six-stage tower | >500 | PlacementContractR2.sourceTheorem51Target, SourcePlacement | No; deep 5.1 producer still OPEN |
| T2 model comparison and collar lift | 200->500+ each | RawModelComparison, CollarLift, ControlledSBPlacement.toPlacement | Mixed; only bookkeeping adapters suitable |
| T3 relative standardisation | >500 | OpenPairStandard, RelativeOpenStandard | No; setwise-to-full-collar gap |
| T4 chosen-chart conversion | existing + 10-30 | chosenHandleOfRelative, Threaded.chosen_open, threading_of_supplied | Yes; PROVED local adapter |
| R0 track existence/protection | >500 | SameTrackTube (derivative/nonzero/avoids), H3dCertificateR3 | No; compactness/flow geometry |
| R1 tower-wide box and framed terminal | 200-500+ | TowerTube, returnTarget | Mixed; existence OPEN, whole-tower demand may need revision |
| R2 returned chart from tube | ~40 | TowerTube.returned, compact_in_tower | Yes; PROVED conditional construction |
| R3 family assembly/projections | ~60 | requestTarget_of, h4_assembly, portH4, portRequest, minus_same_tower | Yes; PROVED |
| W0 local formula and paired endpoint effect | >500 | WhitneyPair, WhitneyAttachment, CompactHandle, RemovesPair | No; no named formula producer exists |
| W1 relative ambient extension/support | >500 | AmbientIsotopyR2, BsupportR2, XSide.support | No; no existing extension theorem identified |
| W2 finite pair removal + matched standard points | 100-500 after W0/W1 | PostPassTowers.coverage, RemovesPair.comp, two_tricks_rejected | Yes for finite-set algebra; geometric standardness remains deep |
| W3 concatenate Casson/Whitney; transport K+ | 100-300 after W1 | firstHalf/secondHalf, BSystemR2.casson, AlongFlow | Mixed; continuity/time algebra suitable, transport is geometric |
| W4 simultaneous actions/local finiteness | 200-500+ | H3 disjointness/collar guards, XSide.local_supports | Mixed; requires actual support geometry |
| W5 offB and delta | 100-400 after W0-W4 | B tower coverage, post-pass excess coverage, standard certificates | Yes only after local geometric effects are available |
| A1 B/X output assembly | <30 | h5_assembly, BSide.ofOneMove, BSide.asOneMove | Yes; PROVED, not an existence theorem |
| A2 legacy/H6 projection adapters | ~100 | toPort, toPort_movedDescending, toPort_movedAscending, toPort_removed, toPort_added, portH5 | Yes; PROVED with explicit side conditions |
| A3 H3->H45 chain | <30 | h4Statement_of_subtargets, h45_of_h4_h5, chain_h3_h45 | Yes; PROVED conditional chain |

`H5BTarget` contains offB and `H5XTarget` contains delta: these are output
subtargets, not independent solved leaves. W0-W5 explain the missing proof
work rather than relabel those conclusions as assumptions of a final theorem.
`formula_eq_motionOf` witnesses that recording coordinate action alone does
not discharge W0. The no-repeat lemma discharges only set-level algebra.

All assembly reductions together fit under approximately 500 lines in
H45Assembly. No change to an external frozen file was necessary or applied.
