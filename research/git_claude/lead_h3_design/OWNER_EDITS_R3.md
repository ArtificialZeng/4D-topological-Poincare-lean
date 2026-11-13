# OWNER_EDITS_R3 — edits that H3 revision 3 needs from other owners (LEAD-CL-H3-DESIGN)

Nothing here is applied: every listed package is read-only for me. Names are those of the `BlueprintCore` ports (`lead_h2_export_r5/source`,
generated from the bridge and the skeleton; edit the generator inputs). H3 objects are in `source/H3TargetR2.lean` (`TR2`) and
`source/H3TargetR3.lean` (`TR3`).

## 1. H2 (`lead_h2_export_r5`, targets on `BlueprintR21`)

| # | Target / record | Edit | Why |
|---|---|---|---|
| H2-1 | new open Prop `flowExportTarget (B : BlueprintR21 O) : Prop := Nonempty (H3.FlowExportR3 B)` (or move `FlowExportR3`, `criticalSet`, `dir`, `EvenConvention`, into H2's namespace and re-export) | Add. Fields to supply: `flow`, `domain_zero`, `critical_fixed`, `strict`, `Boffset`, `Bscale`, `Bscale_pos`, `B_height`, `Xoffset`, `Xscale`, `Xscale_pos`, `X_height`, `even`. | D-RR1. The flow is not H3's data. |
| H2-2 | `H2TargetR21At` (or a separate conjunct beside it, like `middleLevelRegularTarget`) | Add `flowExportTarget B`. `H3.H3StatementR3` quantifies over every `F`; H2 must produce one. | D-RR1 |
| H2-3 | `chunkMorseProvenanceTargetR21` | No change. `FlowExportR3.B_height`/`X_height` are the statement "compatible with the chunk Morse functions on `W`"; they live on the canonical cores (`canonical.final`). If the height must also be controlled in the collar between a core and its legacy chunk, add a field `collar_strict` to `FlowExportR3` (not needed by H3 as frozen). | re-review Q4c |
| H2-4 | `MiddleLevelRegular` | Replace the free `sign` by an oriented sign: add immersion data (`Thm51Rows34.R2.IntersectionAmbient` of `regularLevel`, `ImmersedSurface` of `regularDescending k`, `regularAscending j`) and `sign_eq : sign k j p = intersectionSign …`. | Leaf A0′: `XCertificateR2.honest_block` then follows from `incidence_eq` (`H3.honest_block_iff_entry`). |
| H2-5 | new open Prop `cellularExportTarget (B) : Prop := Nonempty (H3.CellularExportR3 B.core)` with the Diagram 10.6 cross-chunk incidence | Add. Fields: `inc`, `inc_parity`, `col_finite`, `row_finite`, `X_block`, `B_block`, `acyclic`, `tail_surj`, `tail_ker`. Its `inc` must be the incidence of the handle decomposition for the SAME flow as H2-1 (not expressible in `TR3`; state it where the cellular complex is built). | D-RR2 |

## 2. Request bridge (`lead_section10_request_bridge`; ports `H2R5PortBridge*`, `H2R5PortPhases`)

| # | Record | Field to add | Source in H3 |
|---|---|---|---|
| BR-1 | `RawMiddle` and `RawMiddleR3` | `BthreadMinus : ∀ i (j : Fin (Bconstructed (i+1)).count), TowerIn (M1 i) ((Bconstructed (i+1)).tree j) 5` | `MinusThreads.thread` (`TR2`) |
| BR-2 | `RequestFamily` | `BminusSourceFrame`, `BminusTargetFrame`, `Bminus_source`, `Bminus_target`, `BminusMorse : RelativeMorseData R (M1 i) (N (i+1) 7)`; method `RequestFamily.BminusRequest` | `H3dCertificateR2.minusRequest`, `minus_source`, `minus_target`, `minus_flow` |
| BR-3 | `RequestFamilyR3` | `BminusRequest : ∀ i j, ThreadingRequestR3 R (T.M1 i) (T.N (i+1) 7) ((T.Bconstructed (i+1)).tree j)`, `BminusSource`, `BminusTarget` | same |
| BR-4 | `RequestFamily.toLegacy`, `requestBridgeTarget`, `h4RequestTarget` | carry the K⁻ family through (one more conjunct `∀ i j, K.BminusRequest i j = J.BminusRequest i j`) | — |
| BR-5 | `PostPassTowers`, `WhitneyAttachment` | optional: move the fields `X_off_*`, `Xshadow_*`, `Xshadows_disjoint` of `H3dCertificateR2` into the bridge records | review R3 |

Until BR-1..BR-4 are applied, H3 carries the K⁻ family beside the bridge (`MinusThreads`, `H3dCertificateR2.minusRequest`, `MinusReturned`).

## 3. H4 (`H4TargetR3 J := Nonempty (ReturnedFamilyR3 J)`)

| # | Record | Field to add |
|---|---|---|
| H4-1 | `ReturnedFamilyR3` | `Bminus : ∀ i j, ReturnedChartR3 (J.BminusRequest i j)`. This is `H3.MinusReturned.chosen`. `H4TargetR3` then returns both tracks. |
| H4-2 | — | No other change. The K⁺ charts of chunks `i+1` are still returned (they bound the support, `BsupportR2`), but no formula is attached to them. |

## 4. H5 (`PrescribedMotionR3`, `WhitneyActionR3`, `H5TargetR3`)

Target statement: `H3.OneMoveActionR3` (`TR3`). Edits, in place, so that the name `WhitneyActionR3` survives:

| # | Record | Edit |
|---|---|---|
| H5-1 | `PrescribedMotionR3` | Restrict `Bformula`, `Bstart` to chunk `0` (`OneMoveActionR3.formula0`, `start0`). Add `Bminusformula : ∀ i j, C(unitInterval × CompactHandle ((T.Bconstructed (i+1)).tree j) (J.BminusRequest i j).radius, W U)` and `Bminusstart` (`formula`, `start`). ONE formula per tower. |
| H5-2 | `WhitneyActionR3` | Add `whitney : ℕ → AmbientIsotopyR2 U` and the Casson isotopies as an argument (from `BSystemR2.casson`); add `half_casson`, `half_whitney` (`H3.firstHalf`, `H3.secondHalf`). |
| H5-3 | `WhitneyActionR3.Bcoordinate_action` | Replace by `action0` (chunk `0`, on `H.Bchosen 0 j`) and `action` (chunk `i+1`, on `H.Bminus i j`), both for `whitney`, i.e. on the Whitney half and relative to the post-Casson sheets. No action on `H.Bchosen (i+1) j`. |
| H5-4 | `WhitneyActionR3.Bsupport` | Replace by `H3.BsupportR2` (K⁺ tubes ∪ K⁻ tubes ∪ `casson.support`). `H3.bsupportR2_of_port` shows this only weakens the obligation. |
| H5-5 | `WhitneyActionR3` | Add `plus_transport` (`OneMoveActionR3.plus_transport`): the moved K⁺ columns are flow transports by the exported flow. Needs the flow export as an argument. See the reservation in `SPEC_R3.md` §4 before freezing it. |
| H5-6 | `WhitneyActionR3.Blevel`, `Bboundary` | State for `whitney` (the Casson part preserves `N i 1`, not a statement about `N i 7` at all times). `offB`, `delta`, `local_supports`: unchanged. |

## 5. H6 (`H2R5PortH6`: `oneChunkExchangeTarget`, `ExchangedChunk`, `movedDescending`, `movedAscending`)

No edit of content. H6 reads `I.Bmove`, `I.Xmove`, `I.removed`, `I.added` and the passed spheres only; `movedAscending` already moves the
`K⁻_{i+1}` columns by `Bmove (i+1)`. If H5 edits `WhitneyActionR3` and `PrescribedMotionR3` IN PLACE (same names), the H6 sources compile
unchanged. If H5 instead introduces a new action record, H6 needs the mechanical re-indexing of `I`'s type and nothing else.
I did not compile H6 against an edited H5 (there is none).

## 6. H1, H7

None.
