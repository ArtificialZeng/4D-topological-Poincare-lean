# CL-ACTUAL-TYPE-II-OPEN-ROOM: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope `research/git_claude/actual_type_ii_open_room/`.
- Successor named by Codex root in `integration 97683da35`.
- Freeze commit `d477e36bb`.

## Result

Both frozen targets (`TypeIIOpenRoomTarget.lean`, sha256 `3c048dfd…`) are proved with official Lean 4.35. The axioms
are only `propext`, `Classical.choice` and `Quot.sound`.

| frozen target | proof |
|---|---|
| `stageOpenRoomTarget` | `stageOpenRoom_holds` |
| `placedDiskFlatTarget` | `placedDiskFlat_holds` |

**The open room.** For the SAME original child `T`, `D`, `w : Vertex T (D + 1)`, there is ONE
`OpenPartialHomeomorph E` of `Ambient`, with continuous inverse on its open target, such that:
- its open source contains the whole prototype region `{x | ‖x.2.2‖ ≤ 2}`;
- in particular, it contains the whole ORIGINAL capsule lift `boxLift W L '' spanDomain`, collar included, and every
  prototype box `spanBox 2 L w₀`;
- `E` equals the same-child `stagePlacement T D w` on that region;
- `E` keeps the height.

**Flatness.** The placed ORIGINAL type II disk `stagePlacement T D w '' (boxLift W L '' truncDisk 2)` is a flat
2-cell (`IsFlatTwoCell`) for every `W > 0`.

## Proof

1. **The chart.** `E = levelProd ((mirrorH m).trans Ψ).trans e) (Homeomorph.refl ℝ)`, built from:
   - the mirror `(θ, w) ↦ (θ, conj w)` for `m = s ^^ true` (via `Complex.conjCLE`);
   - the S4d child homeomorphism `Ψ` (`childOpenChart_holds`): `Ψ (toPair b) = toPair (childChart (T.sign D v) k b)`;
   - the S4d parent stage chart `e` at `(D, v)` (`openStageChart_holds`): `{‖x.2‖ ≤ 2} ⊆ e.source` and
     `e (toPair a) = toPair (stdPath T D v a)`.
2. **The source.** On a region point, `Ψ (mirror (x.1, x.2.2)) = toPair (childChart (mirrorIf m b))`, which has
   normal norm `< 2` (`childChart_interior`). So it lies in `e.source`, and hence the point lies in `E.source`.
3. **Agreement with the placement.** There
   `E x = (toPair (stdPath T D v (childChart (mirrorIf m b))), x.2.1)`, which is `stagePlacement T D w x`
   (`stagePlacement_of_le`).
4. **Flatness.** `isFlatTwoCell_boxLift` at `R = 2` gives a flat prototype disk. `E` is continuous, injective and
   open on its open source, so `flat_image_of_openOn` transports flatness, and `E = stagePlacement` on the disk.

**Attributed copy.** `flat_image_of_openOn` and `exists_thin_reparam` are copied VERBATIM from Claude's
`shrinking/WhiteheadPlacedFlat.lean` (commit `0a82af9f6`), from line 34 to the end of
`IsFlatTwoCell.image_of_openOn`. They sit in the sub-namespace `FlatCopy`, and the only change is the rename to
`flat_image_of_openOn`.
- **Why copied.** `WhiteheadPlacedFlat` imports `WhiteheadLimitQuotient`, whose import closure is not on this scope's
  LEAN_PATH. It needs Codex's `PrototypeLimitQuotientContract`, then `WhiteheadCantorExitDense`, and DeepSeek
  Cantor-gap objects that may use another Mathlib object set. The copied section depends only on `ChartPlaneFlat`
  and `FlatCellStar`.
- **Byte check.** A probe-side byte comparison shows the copy equals the original section with only that rename.
  The original section's sha256 is `303c41aa…`, and the extracted text is archived as
  `dev/probe-runs/thin_section_from_WhiteheadPlacedFlat_0a82af9f6.txt`.

## Receipts

All receipts come from official `environment/build.py`. Every log is empty or contains only gate and `#print axioms`
output (zero warnings).

| module | receipt | peak RSS | time |
|---|---|---|---|
| TypeIIOpenRoomTarget (frozen, rechecked OK) | `-001` | 3.46 GB | 4 s |
| TypeIIOpenRoom | `-002` (official) | 3.71 GB | 19 s |
| AuditTypeIIOpenRoom | `-001` | 4.02 GB | 156 s |

**Receipt `TypeIIOpenRoom-001` (kept, superseded).** While trying to import `WhiteheadPlacedFlat`, the scope's
`environment.json` had one read-only directory appended at its end: Codex's committed
`prototype_outer_induction_contract/objects`, holding only `PrototypeLimitQuotientContract.olean`.
- After the switch to the attributed copy, that entry was unused. `environment.json` was restored byte-for-byte to
  its committed state with `git checkout`.
- `-001` was built under the transient environment (environment sha256 `bc7f4d12…`). `-002`, from the same source
  bytes, was built under the committed environment `cce05dca…`, the same one as the target and audit receipts. Both
  are kept.

**Development probe.** All 7 probe runs are archived with source and log in `dev/probe-runs/`, together with the
runner. They are not evidence. Runs 002, 003 and 005 failed:
- 002 and 003 were the missing import closure described above;
- 005 had an extra `refine` after `simp only` had already reduced the source goal.

Run 004 was an import check (two failed `#check`s of names in another namespace). Run 006 is the official proof
source, and run 007 the audit.

## Audit (`AuditTypeIIOpenRoom-001`)

- **Origin of names.** The frozen targets and 19 consumed original declarations come from their original modules.
  These include `childOpenChart_holds`, `openStageChart_holds`, `toPair`, `childChart`, `childChart_interior`,
  `levelProd`, `isFlatTwoCell_boxLift`, `boxLift`, `boxLift_proj`, `spanBox`, `truncDisk`, `spanDomain`,
  `norm_spanMap_snd_le`, `IsFlatTwoCell`, and the stage placement's `stagePlacement`, `stagePlacement_of_le`,
  `boxLift_mem_region` and `spanBox_subset_region`.
- **std3 and safety.** All 26 owned declarations pass std3 with no unsafe/partial/implementedBy: 3 in the target
  module and 23 in the proof module, including the copied ones.
- **Exact types.** Both proofs have exactly the frozen target types.
- **Direct consumption.** 16 pairs are checked, including `childOpenChart_holds`, `openStageChart_holds`,
  `childChart_interior`, `levelProd`, `isFlatTwoCell_boxLift`, `flat_image_of_openOn` → `exists_thin_reparam`, and
  `OpenPartialHomeomorph.isOpen_image_of_subset_source`.
- **Owned supplier frontier.** 16 modules, listed in the log. None is a shrinking, reembedding, nullity or
  standardness module.
- **Full transitive closure.** It has 30182 names and 47 project modules. `BoxShrink` is reported as supplier-internal.
- **Raw consumer.** `exact_raw_open_room_flat` states three things literally: ONE open partial homeomorphism `E` whose
  source contains the whole ORIGINAL capsule lift; `E '' d = stagePlacement '' d`; and the placed disk is a flat
  2-cell.

## Commits

| commit | content |
|---|---|
| `d477e36bb` | ACK of root `97683da35`, environment, frozen targets with receipt `-001` |
| (this commit) | Proof, audit, the receipts, REPORT, MANIFEST and the probe archive |

## Not claimed; open inputs

Not claimed:
- Lemma 8.1 for the placed disk. Flatness is its input, now supplied on the actual open room.
- Root review item 4: the signed/ramified Cantor gap and heights with the exact `B` at that child, the actual `θ`,
  properties (1)–(4), avoidance, and the one-disk/one-hair constraints.
- The Step 3 mapping cylinder / `hstar₃`.
- Casson standardness, DET or Poincaré.

None of these is taken as an input. The original 4D topological Poincaré theorem remains INCOMPLETE.
