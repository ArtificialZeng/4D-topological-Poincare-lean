# Source-only specification: SAME repaired-cap global thickening

Task: CX-REPAIRED-CAP-THICKENING-SPEC-20261101. This is a source-only interface/DAG report. No Lean source was written or compiled; no new mathematical result or independent acceptance of the author's finite-plumbing packet is claimed. Exact first providers, source/object/receipt/Git hashes and the dispatch-time target-only original-factory boundary are in `SOURCE_PINS.json`.

## Findings that change the next task

1. **A new smooth normal frame is already present.** The actual current family field is `R.repaired.F.Match m` (not a field named `Mat`). Set `f := (R.repaired.F.L m).capNew` and `B := (R.repaired.F.Match m).integer.coordinates`. `B : SmoothNormalCoordinateData f (R.repaired.F.L m).smooth UnitDisk` is genuinely for the SAME physical f. It contains:
   * `room : RegularRoom f UnitDisk`, an actual open source room containing the disk, with genuine native derivative injectivity and physical interior;
   * total actual ambient tangent fields `frame : Fin 2 → ∀ z, TangentSpace JFour (f z)` and `frame_smooth` on that open room;
   * actual quotient bases `basis z`, with `basis_eq` identifying their columns with the literal quotient classes of those ambient fields;
   * `smooth`, the real forward AND inverse smooth quotient coordinates in the existing canonical `NormalTotal` topology/derivative atlas.
   Thus it is incorrect to call new free-frame existence or smooth quotient coordinates missing. It is also incorrect to identify quotient coordinates with an already supplied physical H or independently specified Whitney frame.

2. **The needed full native splitting is already algebraically available.** `ActualImmersedNormalThickening.native_normal_block` applies directly to `B.room.injective_derivative`, `B.frame`, `B.basis` and `B.basis_eq`; its underlying existing `quotient_basis_block_equiv` constructs the genuine continuous-linear equivalence `(a,w) ↦ Df_z a + frameColumn(B.frame_z) w`. No complement/splitting/success matrix is an input. There is no literal joint ambient-splitting-inverse field in B, but no such new premise is needed by the physical thickening construction: the true frame is smooth, the native block is invertible pointwise, and existing `constructed_normal_family_smooth`, `weighted_master_normal_first_jet`, `native_product_jet_equiv` and `uniform_native_full_rank_room` build a jointly smooth positive-radius physical H with its actual full derivative. The model spelling `JFour.tangent` versus `JFour.prod 𝓘(ℝ,E4)` needs only an explicit existing-model type adapter; do not change the model/provider.

3. **General physical thickening and global plumbing already have real suppliers.** `ActualImmersedNormalThickening.actualImmersedNormalThickeningFinal` supplies a genuine physical free H from raw immersion/interior/compact contractible-source data. `ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds` in **PlumbingPastingUniform** supplies the complete `CompatiblePlumbingData` for any fixed actual P, including empty representative families. The earlier GlobalPlumbingConsumers module alone contains CP1/empty results; it must not be used to revive the historical claim that full general gluing is unproved.

4. **The old fixed-cap wrapper is real but weaker than the marked next interface.** `ActualOriginalSameCapCompatibleRealization.produce_same_cap_compatible_packet` literally calls `finite_isolated_double_point_packet` then `exact_old_full_raw_target_holds` on its input map. Applying it to the actual new f would produce new P/G immediately. It does NOT preserve the already chosen `D.selfFamily` normal-form charts, left/right source labels or `B.frame`; the helper's own comment explicitly disclaims a match to the old frame. It is not a replacement for the stronger preservation contract in NEXT_TASK.md.

## The genuine minimal new adapters

### A. Selected self cells to the packet interface

`RepairedFinitePlumbingData R m` already fixes a true mixed family `D.Q` and `SF := D.selfFamily`. `SF` is indexed by literal physical self double images, with `leftPoint/rightPoint`, actual left/right values, complete two-preimage law and actual IsolatedSelfPlumbing. The latter contains the chosen full `DoublePointNormalForm` through `SF.localData q |>.localData.plumbing.normalForm`.

No existing inspected producer converts this selected SF to `IsolatedDoublePointPacket f disk` while preserving those particular charts and ordered source parameters. `finite_isolated_double_point_packet` reconstructs normal forms, so calling it and claiming they are SF's charts would be false. This is an interface adapter, not a new local-normal-form or IFT problem.

Construct representatives from the literal SF ordered pairs. Their image is finite, their actual physical centers identify their index q, and `SF.all_preimages` plus source distinctness supplies exactly one representative of each source swap orbit. The canonical actual swap is already available. The generic matching-endpoint bijection proof is the finite involution argument in FiniteMatchingRepresentatives; it may be factored for the specifically chosen representative set rather than silently choosing a different set/order.

For each selected pair, use its SAME SF normal form. The expected common physical point `f x` versus stored q requires actual equality transport along `SF.left_value q`; compare the resulting `.chart` and `.radius` literally, not an ill-typed dependent normal-form equality. Shrink an open target inside the actual old SF self cell (e.g. intersect its actual chart source/neighborhood with the preimage of the open polydisk of its positive radius). Apply existing `compact_two_branch_exclusion` with that SAME normal form and target. It returns genuine open left/right source branches, full original source exclusion and exact source-axis formulas. Pairwise separation and avoidance of the entire mixed support descend from SF's actual neighborhoods. No IFT or free frame is reproved. Every output target and later finite closed room can be retained inside the SAME selected SF physical cell, with all labels explicit and empty families included.

### B. The already chosen smooth coordinates to a physical free seed

The raw factory `actualImmersedNormalThickeningFinal` chooses its own free frame. To keep the particular actual B frame, factor a bounded supplied-coordinate consumer:

`∀ d hd S hS (B : SmoothNormalCoordinateData d hd S), ∃ F : FreeImmersion d S, F.v = B.frame ∧ F.Omega ⊆ B.room.omega`.

This is not an unproved free-frame/splitting existence problem. Reuse the bodies of NormalThickeningZeroJetCore and ActualImmersedNormalThickeningCore after their initial frame-selection call, replacing that call with literal B data and existing native_normal_block. Existing subordinate atlas, chart-motion/weighted parameter construction, full native product jet and uniform rank-room lemmas perform all geometric work. There is no successful physical H, atlas, splitting or matrix input. Smoothness and quotient topology are not rebuilt. `F` is an immersed neighborhood (full rank), not a global embedding when d has self intersections.

### C. Keep this free seed through the already proved gluing

For fixed P and that F, factor the remainder of GlobalPlumbingMain to construct `J : PlumbingJetData f disk P` with `J.free = F`; `actual_branch_jet` already accepts any actual F. `finitePlumbingRoomsTarget_holds` keeps SAME P charts and yields actual uniform closed rooms. Then factor the remainder of `actual_supported_family` for given J, call existing `actual_supported_branch_piece`, `assemble_actual_family`, and `complete_actual_assembly`. The latter sets `G.jets := W.J` literally, so the selected free seed survives as `G.jets.free.v = B.frame`.

This does **not** imply `mfderiv G.H (z,0) (0,w)=frameColumn B.frame_z w` at every z in the final foot rooms. Compatibility on a whole positive foot requires fixed local triangular Lambda maps and generally changes the final vertical jet away from the center. The valid retained data are the seed F, its actual full zero jet, actual center-jet comparisons of `BranchJet`, and the exact whole-foot equations in G. Do not put a globally unchanged final B jet into the raw; it is not supplied and need not be true.

## Exact consumer and scope boundary

NEXT_TASK.md gives one bounded chosen-data producer: same R/m/D plus honest old native ledger; return a packet tied to SF by explicit physical-center/left/right/chart/target equations, and a complete new compatible G seeded from B. This keeps SAME actual f, D.Q and selected self cells without copying old H/G/Ready. Every physical immersion/interior input is either already in B.room/L or the supplied native ledger; no additional favorable geometric success premise is needed.

`CompatiblePlumbingData` is a self-plumbing interface: it has no g/C/mixed Q argument. Its actual local equations are at P's self branches. Keeping D.Q unchanged and self targets disjoint from its support is valid; claiming G automatically matches both branches of all mixed cap/g charts is not. Full mixed normal-map matching would need a separate joint-map interface. `JointFinitePlumbing` supplies joint chart separation, not a global mixed-map compatibility theorem. This is an explicitly excluded later obligation, not silently supplied by the self G.

Canonical normalization after G is already `ActualCanonicalPlumbingRealization.actualCanonicalPlumbingRealizationTarget_holds`. With a real ambient `oX`, it keeps SAME d/S/P/chosen rooms and yields the exact canonical changes/signedSwap, actual finalMap, boundary-fibre identity and actual realized cuts. Its signs are the literal `decide(normalDet(G.jets.left i).change < 0)`; they are not all +1 and not independently specified Whitney signs. It rebuilds the actual final free frame from the new H using actualFrameFromThickening; do not assert the canonical G' frame equals B.frame globally. No new orientation/Whitney identity, zero obstruction, DET/Casson or original theorem follows from this report.

The original-only factory raw4638c7a699153dc9c6d6b05f3020c8ed70517232 was target-only at task dispatch and is not used as a proved supplier in this specification. Its later actual completion must be supplied by root separately. The writer does not independently review their own finite packet here.
