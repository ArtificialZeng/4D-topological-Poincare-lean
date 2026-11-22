# Handoff: `LEAD-R16-AGY-MASTER-HUNT`

- **Scope**: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_master_hunt_r16_agy`
- **Module prefix**: `MHA`
- **Base environment**: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16/environment/environment.json` + `lead_h7_first_seam_r16/objects` (includes `lead_h2_frame_r16/r2/objects` and `lead_row10_frame_r16/objects`)
- **Final theorem status**: `poincare_4d_topological` remains UNPROVED. Five critical defects in the frozen R16 master contracts (`OwnH2LeavesR2`, `OwnH345Leaves`, `OwnH67Leaves`, and free `labels`) were confirmed by compiled Lean refutations/emptiness/trap theorems BEFORE worker dispatch.

---

## Deliverable Index

| Target | Deliverable | Status |
|---|---|---|
| **T1** | `SUSPECTS.md` (124 lines): 1-line audit of all 49 open master items (+ 5 I4 expansion + 11 Row 10 leaves + 2 Row 10 source specs) + ranked top-9 suspect table | **DONE** |
| **T2** | 5 compiled Lean modules (`source/MHA*.lean`, all ≤ 190 lines, zero warnings, 1st-attempt official builds `exit_code=0`) settling the top 5 suspects | **DONE (5/5 confirmed defects)** |
| **T3** | `ROW10_ANSWERS.md` (74 lines): answers to `DESIGN_QUESTIONS.md` items 3–5 with Freedman (1982) `F:` line citations, recommendations, exact statement changes, and false/vacuous checks | **DONE** |
| **T4** | `REPAIRS.md` (33 lines, ≤ 50 line cap): minimal repairs preserving `poincare_of_all_named_leaves` + 5 contracts requiring named canonical witnesses before parallel dispatch | **DONE** |
| **Audit** | `source/MHAAudit.lean` (80 lines, `build/MHAAudit-001.json`, `exit_code=0`): `MHAAudit PASS: 78 owned declarations across 5 modules, 93562 transitive deps, axioms #[propext, Classical.choice, Quot.sound]` | **DONE** |

---

## T2 Compiled Modules & Official Receipts

All five modules compiled officially via `python3 environment/build.py <Module>` with `exit_code=0`, 0-byte warning logs, and only `[propext, Classical.choice, Quot.sound]`:

1. **Suspect #1 — `MHAFinalBelt` (`source/MHAFinalBelt.lean`, 127 lines, `build/MHAFinalBelt-001.json`, `exit_code=0`)**
   - **Target**: `Poincare4D.H3.FinalBeltDataR4.plus` (`H3TargetR4.lean:173–175`) inside `H5ReadR4` (`H345Motion.lean:45`).
   - **Proved**:
     - `Poincare4D.MHA.h5Read_empty_of_forward_trapped_plus : IsEmpty (H5ReadR4 Pk H)` (even `i`, forward-trapped orbit on `a_j`)
     - `Poincare4D.MHA.h5Read_empty_of_backward_trapped_plus : IsEmpty (H5ReadR4 Pk H)` (odd `i`, backward-trapped orbit on `a_j`)
     - `Poincare4D.MHA.h5Read_empty_of_odd_B_connecting : IsEmpty (H5ReadR4 Pk H)` (concrete `ConnectingR4` orbit from `handleCenterR4 B (hB3 i k)` to `a_j`)
   - **Defect**: `FinalBeltDataR4.plus` flows the unmoved ascending sphere `a_j` of `B_i` along the unmodified Morse flow `F.flow` into `Pk.T.M2 i`. Any connecting orbit to a 3-handle of `B_i` is trapped by `FlowExportR3.strict`, making `H5ReadR4` empty.

2. **Suspect #2 — `MHAB3Traces` (`source/MHAB3Traces.lean`, 176 lines, `build/MHAB3Traces-001.json`, `exit_code=0`)**
   - **Target**: `Poincare4D.H2F.B3aTargetR2` + `B3bTargetR2` (`H2FStatementsR2.lean:63–80`, `H2FCollarsR2.lean:114–138`).
   - **Proved**:
     - `Poincare4D.MHA.collaredCut_cell_ge_below`, `nativeCut_cell_le_above`, `cut_above_lt_below_of_between`
     - `Poincare4D.MHA.b3a_b3b_forces_disjoint_traces : Disjoint (M.core.canonical.twoTrace j) (M.core.canonical.threeTrace k)`
     - `Poincare4D.MHA.b3a_b3b_forces_disjoint_tubes : Disjoint (Set.range (M.core.canonical.ascendingTube j)) (Set.range (M.core.canonical.descendingTube k))`
   - **Defect**: `B3bTargetR2` equates `twoTrace j = range (M.cut p).cell` and `threeTrace k = range (M.cut q).cell`. Together with `CollaredAttachedCutR2` and `NativeCutR2.onlyCritical`, ANY intermediate critical point `r` (`S.f p < S.f r < S.f q`) forces `twoTrace j` and `threeTrace k` (and hence their tubes) to be disjoint — false for real handlebodies with ≥ 2 index-2 or ≥ 2 index-3 handles.

3. **Suspect #3 — `MHALiveSupport` (`source/MHALiveSupport.lean`, 96 lines, `build/MHALiveSupport-001.json`, `exit_code=0`)**
   - **Target**: `Poincare4D.H345.LiveWholeMotionLeaf.support` (`H345Motion.lean:71`) vs `OneMoveActionR4.offB` and `XSideR4.delta`.
   - **Proved**:
     - `Poincare4D.MHA.whitney_fixed_outside_plus`
     - `Poincare4D.MHA.liveWholeMotion_refuted_by_raw_B_intersection : ¬ LiveWholeMotionLeaf I`
     - `Poincare4D.MHA.liveWholeMotion_refuted_by_zero_towers_raw_B_hit : ¬ LiveWholeMotionLeaf I` (when `(Pk.a.bsys m).Bconstructed.count = 0` with any raw `B` hit)
     - `Poincare4D.MHA.liveWholeMotion_refuted_by_unmatched_Kminus_hit : ¬ LiveWholeMotionLeaf I`
     - `Poincare4D.MHA.liveWholeMotion_refuted_by_unmatched_Kplus_hit : ¬ LiveWholeMotionLeaf I`
   - **Defect**: `LiveWholeMotionLeaf.support` restricts `(I.b.Bmove i).support` to `K⁺` tubes only (dropping `K⁻` tubes and `casson.support` present in `BsupportR2`), refuting `LiveWholeMotionLeaf` on real `B`/`X` intersections outside `K⁺` tubes.

4. **Suspect #4 — `MHAH7SOrient` (`source/MHAH7SOrient.lean`, 97 lines, `build/MHAH7SOrient-001.json`, `exit_code=0`)**
   - **Target**: `Poincare4D.H7S.ItineraryRemainder` (`H7SItineraryR2.lean:14–19`), `flipEven = true` (`H7SStatementsR2.lean:23`), and `ExchangedChunkR4.side_chart_eq` (`H456H6.lean:346`).
   - **Proved**:
     - `Poincare4D.MHA.even_upper_subset_bottom_of_itineraryRemainder`
     - `Poincare4D.MHA.not_seamPastingLeaf_of_even_upper_off_bottom`
     - `Poincare4D.MHA.not_seamPastingLeaf_of_even_upper_meets_top`
     - `Poincare4D.MHA.side_upper_transferred_to_exchanged`
     - `Poincare4D.MHA.not_h67Leaves_of_even_preChunk_side_upper_off_bottom : ¬ H67Leaves A.source`
   - **Defect**: `flipEven = true` + `ItineraryRemainder` force `(S.Z i).upper ⊆ range bottom` for every even `i`, opposite to `H2FData.lean:55–66` (`upperEnd = topFace` for even `i`). Via `side_chart_eq`, even one side-upper point of `(A.blueprint.raw.z i)` off `bottom` (for even `i`) unconditionally refutes `H67Leaves A.source`.

5. **Suspect #5 — `MHAExistentialTrap` (`source/MHAExistentialTrap.lean`, 190 lines, `build/MHAExistentialTrap-001.json`, `exit_code=0`)**
   - **Target**: Existential/parameter traps in `E1SelectionR2`, `E2IncidenceR2`, `SlabLevelsR2`, and `Diagram106Labels`.
   - **Proved**:
     - `Poincare4D.MHA.exists_e1R2_nonconsecutive_uncovered`: every `O : AnchoredOutput seed` admits a valid `E1SelectionR2` witness with `w.finish 0 < w.first 1` and an uncovered point `x ∈ frontier (tail 3)` missed by all `w.whole i` (breaking H6 ambient cover).
     - `Poincare4D.MHA.e2IncidenceR2_chunk0_blind` + `Poincare4D.MHA.slabLevelsR2_empty_of_empty_slabs0`: `E2IncidenceR2` is invariant under replacing all `slabs 0 s` by `emptyRelTriad`, which makes `IsEmpty (SlabLevelsR2 T)` whenever `(T.N 0 7 \ (B 0).carrier).Nonempty`.
     - `Poincare4D.MHA.degenerateDiagram106Labels` + `Poincare4D.MHA.degenerate_labels_inherited_empty`: the free `labels : Diagram106Labels` parameter of `poincare_of_all_named_leaves` admits a degenerate `Unit` inhabitant with empty inherited bars.

---

## Key Lead Decisions Required Before Parallel Dispatch

1. **Apply the 5 minimal master-contract repairs in `REPAIRS.md` §1** before workers spend time on `OwnH2LeavesR2` (`B3bTargetR2`, `E1`/`E2`, `FrameChecksR2`), `OwnH345Leaves` (`FinalBeltDataR4.plus`, `LiveWholeMotionLeaf.support`/`.boundary`/`.level`), and `OwnH67Leaves` (`flipEven` / `ExchangedSeamIncidence` vs `H2F` `Z i` orientation).
2. **Pin canonical named witnesses (`REPAIRS.md` §2)** for `Diagram106Labels`, `H2Read O labels` (`FrameDataR2` + `VerifiedFrameR2`), `H345Certificate C`, and Row 10 `source`/`markedStage`/`association`/`design` before dispatching downstream parallel leaves.
3. **Adopt Row 10 answers (`ROW10_ANSWERS.md`)**:
   - Q3 (`frontierIdentitySpecification`): keep `m = 6*(n+1)-1` and open `nextOpenPorts`, verify `nextOpenPorts ∩ (finiteInKR4⁻¹' positiveFrontier) = ∅` before promoting strict `=` over `frontier_overlap_control`.
   - Q4 (`compactExtensionSpecification`): replace free `ClosedDesignModel` with canonical `closedDesignWhGen` (extending `SameStagePiece` to `‖z.2‖ ≤ 4`, collapsing `Wh_{c=1}` on `rim`); check `frontierSlice (fun _ => true) = ∅` for `BranchBindingR4`.
   - Q5 (`SphereChoice`): port Freedman Thm 2.1 for `B6.SOURCE` (keeping `DefinesActual`), and **derive `B6.TARGET` as a compiled lemma** from already-proved `actualAlphaRecognition_holds` + `FullCollarBinding` + `BetaInteriorGeometryR4` (removing B6.TARGET from open leaves and aligning B8 with `Sing(α)`).
4. **Minor cleanups noted in `SUSPECTS.md` (Ranks 8–9)**: tighten `I4PreservesInv123` to tails (`IsCompact (compactCompl X)`), move `∃ b` inside `∀ X` in `I4GeneratorBatchConnected`, and align `LiveWholeMotionLeaf.boundary`/`.level` on `N^{1/7}` vs `N¹`.
