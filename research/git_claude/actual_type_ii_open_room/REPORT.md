# CL-ACTUAL-TYPE-II-OPEN-ROOM: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope `research/git_claude/actual_type_ii_open_room/`.
- Successor named by Codex root in `integration 97683da35`.
- Freeze commit `d477e36bb`.

## Revision 2 (after root approval `d8e03e8d4`): the genuine flatness supplier

Root's approval of this raw (`integration d8e03e8d4`) says: "Import WhiteheadPlacedFlat for the genuine flatness
supplier." Revision 1 (`74d5d01a0`) had used a verbatim attributed copy instead. Revision 2 imports the genuine module
and uses `Poincare4D.BingShrinking.Whitehead.IsFlatTwoCell.image_of_openOn` directly. The copy is deleted.

**Environment change.** `environment.json` is extended in two ways, both read-only and both byte-checked.
- **Appended at the END.** The exact remaining entries of the path that originally built
  `WhiteheadLimitQuotient` / `WhiteheadPlacedFlat` (`shrinking/whitehead-spanning-disk-build/leancheck-limit-quotient-path.sh`):
  - Codex's `prototype_outer_induction_contract/objects`;
  - the `claude-whitehead-cantor-exit` packet LEAN_PATH;
  - DS063 objects.

  Every olean in these entries that an earlier entry also provides is byte-identical: 4002 identical, 0 different.
  They contribute 11 new modules.
- **A scope-local Mathlib union overlay** `mathlib-overlay/`, inserted right before the first Mathlib entry. Lean
  resolves the `Mathlib` prefix to the first directory containing `Mathlib/`, and the genuine chain needs Mathlib
  modules that only the packet tree has (e.g. `Mathlib.Topology.Instances.CantorSet`).
  - It is the union of `multichild_framed/mathlib-objects` and `deepseek-cantor-gap-intervals/mathlib-objects`:
    52051 files, 0 byte conflicts. All 3984 common oleans are identical.
  - The overlay is a git-ignored symlink tree. `environment/make_mathlib_overlay.py` rebuilds it deterministically
    and prints its certificate, `1a17cfdf7e7de4b63e3d1ce889ff34e3d997febc1267148ef2840dad5c3726b0`.

**Revision 2 receipts.** All are exit 0 with zero warnings, under environment sha256 `9f40ec18…`.

| module | receipt | peak RSS | time |
|---|---|---|---|
| TypeIIOpenRoom (source sha256 `760e7f77…`, imports `WhiteheadPlacedFlat`) | `-003` | 3.60 GB | 12 s |
| AuditTypeIIOpenRoom (source sha256 `9a3e78f8…`) | `-002` | 4.03 GB | 132 s |

**Revision 2 audit.** 10 owned declarations, all std3 (3 in the target module, 7 in the proof module). The proofs
have exactly the frozen types. The genuine `IsFlatTwoCell.image_of_openOn` is origin-checked in `WhiteheadPlacedFlat`
and consumed by `placedDiskFlat_holds`. The direct frontier now includes `WhiteheadPlacedFlat`; none of its modules is
a shrinking, reembedding, nullity or standardness module. The closure has 30182 names and 48 project modules, with
`BoxShrink` reported. The raw consumer `exact_raw_open_room_flat` passes.

**Revision 2 probe runs.** 008–010 are archived.
- 008 failed: a missing packet Mathlib module, which led to the overlay.
- 009 failed: dot notation could not find the genuine lemma, whose namespace is `Whitehead`.
- 010 passed.

The revision 1 sections below are kept for the record. Their receipts (`TypeIIOpenRoom-001/-002`,
`AuditTypeIIOpenRoom-001`) remain in `build/`, but they are superseded.

## Result (revision 1 text, superseded where revision 2 differs)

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
