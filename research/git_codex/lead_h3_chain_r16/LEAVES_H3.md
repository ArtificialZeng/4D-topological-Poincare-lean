# H3 R5 leaf ledger

**21 → 11 named open groups by consolidation.** The 21-group Run 2
ledger and the independent audit's 11-group ledger are reconciled
below. The reductions shrink the obligations inside the groups.
The group count measures no newly inhabited anchored geometry.

Every row uses one `I : AnchoredH3Input seed labels` and one
`T : RawMiddle I.read.blueprint.core`. Write `M : CanonicalMiddleR5 I T`,
`Ps : CanonicalPassR5 I T M` and `D : CanonicalTowersR5 I T M Ps`.
Selected `IdentOnR5 I T M.toMiddleAtR5` is an upstream H2/H3 check on
this pre-pass matrix. H2 also owns `I.middle` (MIDDLE), `I.draft.flow`
(FLOW), `I.support` (SUPPORT), and `I.orbits` (ORBITS). INIT and PAIRS
come from the existing H2 checks and SUPPORT. R3 removed COMPARE.

| One leaf name | Exact obligation on that selected input | Status and owner |
|---|---|---|
| `H3aLevelsLeaf` | `M.a.slabs : SlabLevelsR2 T`, the canonical levels of `T`, `M.N7_level`, `M.M1_level`, `M.M2_level`, and `M.middle_connected`. The last field comes from `H2LowerConnectedLeaf I` and `H2MiddleSurgeryLeaf I` via `middle_connected_of_H2_surgery`. | OPEN on the anchor. H2 MIDDLE, FLOW, `slabConventionR21`, `SevenDeath` and the exact D2 lower-face comparison. D2 transfers connectedness from the H2 X carrier. The time-one collar push transports it from the characteristic middle. The carrier and marked lower-to-middle surgery word need producers. Run 2 A1 and D4 heights. F:3758–3778, 3846–3852. |
| `H3aBSystemLeaf` | `∀ i, BSystemR2 T M.a.slabs i` with the actual `SphericalBIntegralDuals T i`, Lemma 10.1 motion, sheets, signs, tower coverage and clearance. | OPEN on the anchor. Rows 3–4 `row3AlgebraicDualTarget`, `lemma31MovesTarget`, `geometricDualNegligibleTarget`, `towerNeighbourhoodTarget`, `Row34R31.graftTarget` require transfer to the same selected B pair. Run 2 A2–A5 and B part of A8. F:3771–3814. |
| `H3aKSystemLeaf` | The selected `M.a.ksrc i`, `M.a.minus` and `KIsSurgery`, `KFlow`, `XFlow`, `DirectFlowR3` in `M.provenance`. | OPEN on the anchor. H2 FLOW and H3a. The exact flow composition is proved on the named domains. Run 2 A6 and the surgery/copy input to A7. F:3821–3838. |
| `H3aXSystemLeaf` | `M.a.xsys i : XCertificateR2 T M.a.minus i`, `M.a.xdisj i` and `M.provenance`'s `orient.Agrees`. Includes actual finite hits, `honest_block`, and the B-copy and X-sheet disjointness on the chosen levels. | OPEN on the anchor. H2 MIDDLE, FLOW and selected IDENT with H3a. Run 2 A0, A7 and X part of A8. F:3826–3841. |
| `H3aBTowerSeamLeaf` | `M.BsourceFrame`, `M.BtargetFrame`, `M.Bsource`, `M.Btarget`, `M.Bprotected`, `M.Bradius_ok`, `M.Battachment`, `M.Bshadows_disjoint`, `M.plus_pushed`, `M.minusRequest`, its frame and flow checks, `M.minus_attachment`, `M.minus_pushed`, `M.origD_off_*_collar`, and `M.casson_N7_shell/boundary`. | OPEN on the anchor. Rows 3–4 `embeddedShadowStrong`, `collarCorrectionTarget`, `cleanCollarStrong`. Row 10 consumes the exact returned frame and trajectory. Run 2 D3B, D4+, B side of D7 and the separate Casson extension group. F:3777–3781, 3875–3881. |
| `C3-Lift` | `M.initial_charts` on the original marked hit, and `FinalTransverseChartLeaf S` on the chosen `S : FinalSignedFamily M.a f` after the word. | OPEN on the anchor. H3c, native pullback/transport charts from the H2 middle geometry. Final calibrated counts already give the retained physical positive hit. Run 2 C4 transverse charts. F:3826–3843. |
| `C3-InitNeg` | `M.bare_ascending_closed`, `M.bare_ascending_complement_connected`, `M.initial_negligible`, and `FinalNegligibleLeaf S` on the final actual A/D complement in M2. | OPEN on the anchor. MIDDLE and H3c. The exact bare wall is excluded by its complement field. Initial and final M2 coverage requirements are coordinated here. F:3830–3833, 3846–3852. |
| `C3-SignFlip` | `CertifiedReversalStep S.signed k` for the checked presentation. | OPEN on the anchor. Triad R5.1 and H3c. Its diagonal matrix rule is proved. Preserving the belt carriers preserves collar clearance. Run 2 C3b. F:3843. |
| `C3-Slide` | `ProtectedBandComplementLeaf M i` and `FramedPlacementAlongProtectedPathLeaf S e` on the checked presentation, then `SameTriadGluedExportLeaf G.marked`, `ParallelCapRead E` and `NativeMarkedOrientationRead S.signed.hits (framedPhysicalRead P)` **on that same placement and export**. | OPEN on the anchor. H3c and Triad R5.1. The literal path, cut disks, cap hit algebra and signed assembly isolate the native embedded framed placement, marked re-export and parallel orientation transport. Run 2 C3a. F:3843. |
| `H3dXTowerLeaf` | `PostPassAccess (finalExports S) i k α` on the selected D/A pair in M1, `D.X : PostPassTowers Ps.N Ps.C`, `D.Xprotected`, `D.Xradius_ok`, `D.not_moved`, `D.negligible`, and the `D.X_off_*` and `D.Xshadow_*` checks on the tower carriers and shadows apart from pushed-collar checks. | OPEN on the anchor. Rows 3–4 Theorem 10.1 inputs, including the actual `ExcessTowerFamily Ps.N Ps.C`, `XFrames`, and the first-death group-ring access. Run 2 D1, D2, D3X, D5 and the X request parameters of D4. F:3846–3853, 3875–3876. |
| `H3dCollarCleanLeaf` | `D.X_off_plus_collar`, `D.X_off_minus_collar`, `D.Xshadow_off_plus_collar`, `D.Xshadow_off_minus_collar` on `M`, `Ps`, and `D.X`. | OPEN on the anchor. H3d and the chosen tower/collar geometry. The original and passed D parts of the same clearance come from H3a and H3c. Run 2 D7 and D4+ collar clearance. F:3878–3881. |

F cites `integration/research/sources/freedman1982.txt` by line.
The Rows 3–4 R3.2 geometry is read-only and unincluded here.
Row 10's `sourceTheorem51TargetR4` and revised R4.1 source choice
read the exact tower and request. Row 10 performs Theorem 5.1 with
Theorem 1.1 on those data. Its reduction `R10F.R41.row10Target_of_named_leaves`
supplies no B or X tower input upstream.

The smallest active count profile has one B2 and one B3 in chunk 1
and one X3 in each of chunks 0 and 1. The two transverse B hits have
opposite signs and one coverage slot. The six connected-level
reference compiles and is NON-VACUOUS. The rank-one distinct-label
slide request is VACUOUS there. An actual H2 anchor with a framed B1
tower and the selected `CanonicalPackageR5` remains open.

The count model, round two-hit geometry, straight framed room,
capped sphere, parallel determinant track and rank-two matrix
generation have NON-VACUOUS reference witnesses. The under-five
branch on the anchored export, the old R3 active branch with
universal IDENT, and the distinct-row request in either rank-one
block of the minimum are VACUOUS. Every selected conditional phase,
path, marked transport, reachable word and C4 assembly reads
the named witnesses in the table. Anchored inhabitance of those
hypotheses remains open.
