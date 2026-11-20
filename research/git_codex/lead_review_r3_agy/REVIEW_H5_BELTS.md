# Independent Review of Repaired H5 Belt Interface (`lead_row11_frame_r16`)

**Scope reviewed:** `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_row11_frame_r16` (`source/{R11FRefutation.lean, R11FLeaves.lean, R11FLeavesR2.lean, R11FFrame.lean, R11FFrameR2.lean, R11FPort.lean, R11FGeometry.lean, R11FLocal.lean, R11FActualDisk.lean, R11FSanity.lean, R11FAudit.lean}`, `continuation2/source/{R11FCanonical.lean, R11FCanonicalH5.lean, R11FEndpoint.lean}`, `LANE_STATUS.md`, `CHANGES.md`, `DESIGN_QUESTIONS.md`, `HANDOFF.md`) and downstream H6/H345 consumers (`codex-2/research/git_codex/lead_h7_first_seam_r16/source/{H345Leaves.lean, H345Motion.lean, H345Placement.lean, H7SLeaves.lean, H7SCarrierLeaves.lean}`, `integration/research/git_codex/lead_h456_migration/source/{H456H4H5.lean, H456H6.lean}`, `claude-q/research/git_claude/lead_h3_design/source/{H3TargetR2.lean, H3TargetR4.lean, H3AssemblyR4.lean}`, `lead_h45_design/source/H45Sanity.lean`).
**Freeze & audit check:** `STATEMENT_FREEZE.sha256` and `STATEMENT_FREEZE_R2.sha256` both pass `shasum -a 256 -c`; `R11FAudit` passed (452 owned, 66,128 closure, axioms `[Quot.sound, Classical.choice, propext]`).
**Compiled independent probes:** `probe_h5/dev/probe/ReviewH5Port.lean` (exit 0, 14 s, zero `sorry`).

---

## 1. Verdict

**`ACCEPT WITH CHANGES`** (specifically: **ACCEPT** `frozen_h5_active_b_impossible` as a genuine refutation and **ACCEPT** `R11F.R2.BeltData`'s deletion of `whitney_fixes_a`/`casson_fixes_a`; **DO NOT** ratify `R11F.R2` as a complete H5 → H6 handoff until the H345/PortH6 consumer migration, whole-motion support repair, and canonical H4 indexing edits below are applied).

---

## 2. Is `frozen_h5_active_b_impossible` Genuine for the Actual Towers?

**YES — 100% genuine, minimal, and unavoidable on every active B tower.**

Inspecting `R11FRefutation.lean:23-68`:
1. Given any `i : ℕ` and any active B-tower index `j : Fin (Pk.T.Bconstructed i).count`, `Pk.a.bsys i` provides a covered post-Casson intersection `p = z.cover.pair j` whose first point satisfies `z.d p.k p.first.x = z.a p.j p.first.y =: e`.
2. By `z.d_eq` and `full_endpointR4` (from `OneMoveActionR4.half_whitney`), `(act.Bmove i).map 1 rawD = (act.whitney i).map 1 e`.
3. The frozen field `FinalBeltDataR4.whitney_fixes_a` (`H3TargetR4.lean:172`) asserts `(act.whitney i).map 1 e = e` pointwise on the entire ascending sphere `z.a`, forcing `e ∈ (act.Bmove i).map 1 '' Bdescending i p.k`.
4. By `z.a_eq`, `e ∈ Bascending i p.j`, directly contradicting `OneMoveActionR4.offB i p.k p.j` (`Disjoint ((Bmove i).map 1 '' Bdescending) Bascending`).
5. **Why it is genuine for actual towers (not an artifact of old H4 wrappers):** `frozen_belts_active_b_impossible` (`R11FRefutation.lean:23-51`) takes an arbitrary `act : OneMoveActionR4` and reads **no** H4 `Produced`/`Covered` placement evidence. Mathematically, no ambient homeomorphism can simultaneously fix a sheet `A` pointwise (hence fix every intersection point `e ∈ D ∩ A`) and push `D` disjoint from `A`.
6. **Impact on `H345Leaves.lean` (compiled counter-instance):** Because `H345.H5ReadR4` (`H345Motion.lean:40-48`) still stores `FinalBeltDataR4` alongside `OneMoveActionR4`, our compiled probe `ReviewH5Port.h345_h5Read_active_b_impossible` (`probe_h5/dev/probe/ReviewH5Port.lean:23-27`) proves `IsEmpty (H5ReadR4 Pk H)` (and hence **`H345Certificate` at `H345Leaves.lean:65-73` is EMPTY**) at every active B tower!
7. **Is deleting `casson_fixes_a` (`H3TargetR4.lean:171`) alongside `whitney_fixes_a` sound?** **Yes.** A repo-wide grep across `lead_h3_design`, `lead_h456_migration`, `lead_h7_first_seam_r16`, and `lead_h6_one_chunk` confirms the **only** proof consumer of either `casson_fixes_a` or `whitney_fixes_a` was `H3AssemblyR4.plus_source_full_endpointR4` (`H3AssemblyR4.lean:133-136`). Nothing in `PortH6.ActionR4` or `ExchangedChunkR4` reads them, and `R11F.R2.BeltData` keeps the exact honest/plus/minus belt flow sources (`R11FLeavesR2.lean:20-30`) and `H5Output.final_delta` (`R11FFrameR2.lean:39-54`).

---

## 3. Does `R11F.R2` Give the H6 Port What It Reads (`WhitneyFormulaLeaf`, Whole-Motion Laws, `H345Leaves.lean`)?

**NO — there are three concrete mismatches/breaks between `R11F.R2` and the live H6 port (`H345Leaves.lean`, `H345Motion.lean`, `H7SLeaves.lean`, `H456H6.lean`):**

1. **Consumer type break (cannot construct `H345.H5ReadR4`, `PortH6.ActionR4`, or `H7S.AnchoredH56`):**
   - `H345Certificate` (`H345Leaves.lean:65-73`) → `AnchoredH56` (`H7SLeaves.lean:99-110`) requires `H345.H5ReadR4` and `PortH6.ActionR4` (`H456H6.lean:265-274`), both of which still hardcode the refuted `H3.FinalBeltDataR4` and `FinalPairingR4`.
   - `R11F.R2.H5Output` (`R11FLeavesR2.lean:52-58`) is also still parameterized by the deprecated `H4OutputR4` (`H456H4H5.lean:23`) instead of the canonical retained-R4 `R10F.H4R4.H4Output` / `H345.H4ReadR4` (`H345Placement.lean:46`). (`continuation2/source/R11FCanonicalH5.lean` starts a canonical `CanonicalH5Output` on `R10F.H4R4.H4Output`, but has no compiled port to `H345` or `PortH6`.)
2. **Whole-motion laws (`LiveWholeMotionLeaf`) are NOT supplied by `R11F.R2` — and its support clause is REFUTED on off-track B towers!**
   - `R11F.R2.h5TargetAt_of_leaves` (`R11FFrameR2.lean:19-23`) produces `H5Output` with **none** of the three whole-motion laws (`support`, `boundary`, `level`) required by `H345.LiveWholeMotionLeaf` (`H345Motion.lean:70-75`) and `R11FPort.lean:26-30` (`hs`, `hb`, `hl`).
   - `hb` and `hl` (boundary and level invariance of `Bmove` across `[0, 1]`, including the Casson half) are omitted from `BSideR4`/`R11F.R2` even though `BSystemR2.casson_boundary` + `casson_level` and `BSideR4.boundary` + `OneMoveActionR4.level` should prove them directly.
   - **Critical falsity of `hs` / `LiveWholeMotionLeaf.support`:** Both `R11FPort.lean:27` and `H345Motion.lean:71` demand `(I.b.Bmove i).support ⊆ ⋃ j, (Bchosen i j).tube.box.target` — **legacy `K⁺`-only support**, whereas R4 `OneMoveActionR4.support` (`H3TargetR4.lean:158`) uses `BsupportR2` (`K⁺ ∪ K⁻ ∪ casson.support`, `H3TargetR2.lean:403-409`). Our compiled probes `ReviewH5Port.r2_port_legacy_support_impossible` and `ReviewH5Port.h345_liveWholeMotion_legacy_support_impossible` (`probe_h5/dev/probe/ReviewH5Port.lean:33-63`) confirm via `H45.Sanity.legacy_support_rejected` that **both `R11FPort.toPortComplex` and `H345.LiveWholeMotionLeaf` are EMPTY** whenever any raw B-intersection point lies off the `K⁺` flow tracks!
3. **`WhitneyFormulaLeaf` vs legacy `RemainingGeometryR3.whitney_formula`:**
   - `H345.WhitneyFormulaLeaf` (`H345Motion.lean:60-67`) IS satisfied trivially by `R11F.R2.H5Output.motion` (`R11FPort.lean:20-24`: `Bcoordinate` holds by `rfl`, `Xcoordinate` holds by `I.x.action`).
   - However, `R11F.R2.H5Output.portH5` (`R11FPort.lean:53-57`) still demands an external unproved `hw : D.whitney_formula ... I.motion` from the legacy `RemainingGeometryR3` record (and routes through `WhitneyActionR3`, inheriting the refuted `K⁺`-only `Bsupport`).

---

## 4. Faithfulness, Minimality, Inhabitance, and Leaf Risk

- **Faithfulness to Freedman (pp. 437–438, 450–451):** Good. The single-move-per-B-tower discipline (`bZeroIndex_isEmpty` at `B₀`, minus-returned towers `Ho.Hm.chosen` at `B_{i+1}`, topological conjugation in `pairMove_nonempty`, no spurious DET or cap-finger detour) matches Freedman's actual H456 architecture, and `LANE_STATUS.md` is thorough and unusually honest about every conditional boundary and open producer.
- **Inhabitance audit (Model vs Actual):**
  - `R11FSanity` inhabits `AdaptedPair`, `PairMove`, and the flat normal disk on the **Euclidean reference model** (`modelPair`, `model_marked_disk_embedded`), and `R11FActualDisk` proves `actualB_disk_embedded`, `actualX_disk_embedded`, and exact sheet contacts **conditionally** on an actual H3/H4 return.
  - **No actual inhabitant** exists yet for `SelectedDisks` (`bMarkedDiskLeaf`, `xMarkedDiskLeaf`, `simultaneousDisksLeaf`), `CompatibleExtensions`, `finalBeltsLeaf`, or even an active B tower (`ActualActiveReturns` is open). `R11FAudit` verifies no axioms/sorries, not active inhabitance.
- **Subtle leaf risk (`XJoined.transported_sheet`, `R11FLeaves.lean:115-117`):** `XDisk` (`R11FLeaves.lean:54-59`) is defined on the **pre-B-move** `ascending Pk.toR3.T i a`, and `XJoined.transported_sheet` demands that inside every X-disk chart target, `movedA b.Bmove i a = ascending T i a` — even for `K⁻_{i+1}` columns (`Sum.inr (Sum.inr c)`) where `movedA` applies `(b.Bmove (i+1)).map 1`. Simultaneously `FinalPairing` (`R11FLeavesR2.lean:38`) equates `D ∩ range (belt i a)` with `D ∩ movedA b.Bmove i a`. This is only consistent if `Bmove (i+1)`'s footprint in `M2 i` avoids every X-disk chart target; if an X excess pair lies on the part of `K⁻_{i+1}` moved by `Bmove (i+1)`, `XJoined.transported_sheet` will be false/uninhabitable unless `XDisk` is indexed on the post-B sheet `movedA`.

---

## 5. Exact Mandatory Edits

1. **`lead_h456_migration/source/H456H6.lean:269,272` (`PortH6.ActionR4`) and `lead_h7_first_seam_r16/source/H345Motion.lean:45,48` (`H345.H5ReadR4`):** Replace `H3.FinalBeltDataR4` and `H3.FinalPairingR4` with the fixation-free `R11F.R2.BeltData` and `R11F.R2.FinalPairing` (or equivalent `H3.FinalBeltDataR5` deleting `H3TargetR4.lean:171-172`), unblocking `H345Certificate` and `AnchoredH56` on active B towers.
2. **`lead_h7_first_seam_r16/source/H345Motion.lean:70-75` (`LiveWholeMotionLeaf`), `lead_row11_frame_r16/source/R11FPort.lean:26-57`, and `PortH6.ActionR4` (`H456H6.lean:265`):** Decouple `PortH6.ActionR4` / `AnchoredH56` from legacy `WhitneyActionR3.Bsupport` (`K⁺`-only tubes, refuted by `ReviewH5Port.h345_liveWholeMotion_legacy_support_impossible`); replace `support` with `BsupportR2` (`H3TargetR2.lean:403-409`), drop the legacy `RemainingGeometryR3.whitney_formula` argument in `R11FPort.lean:54` in favor of `H345.WhitneyFormulaLeaf`, and prove whole-motion `boundary`/`level` (`hb`, `hl`) directly from `BSystemR2.casson_{boundary,level}` + `BSideR4.boundary` + `OneMoveActionR4.level`.
3. **`lead_row11_frame_r16/source/R11FLeavesR2.lean:15` & `R11FFrameR2.lean:15` (or finish `continuation2/source/R11FCanonicalH5.lean`):** Re-index `R11F.R2.H5Output` and `h5TargetAt_of_leaves` on the canonical retained-R4 H4 return (`R10F.H4R4.H4Output` / `H345.H4ReadR4`) and provide a direct compiled coercion to the migrated `H345.H5ReadR4` / `PortH6.ActionR4`.
4. **Design watchpoint (`lead_row11_frame_r16/source/R11FLeaves.lean:54-59, 115-117`):** Before proving `compatibleExtensionsLeaf`, decide whether to enforce disjointness of `Bmove (i+1).support ∩ M2 i` from the X-pair charts or re-index `XDisk` on post-B `movedA`.
