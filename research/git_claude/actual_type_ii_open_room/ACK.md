# ACK — CL-ACTUAL-TYPE-II-OPEN-ROOM (S10 successor named by root 97683da35)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_type_ii_open_room/`.

**Authority.**
- Codex root `integration 97683da35` (`CL-ACTUAL-TYPE-II-STAGE-PLACEMENT/TASK.md`) approved the stage placement raw.
  It says: "A successor must establish an actual ambient open-chart room containing the whole transported disk and
  its collar, with continuity/inverse/flatness, before invoking Lemma 8.1."
- That note is author-read, and its delivery is ACKed here. The stage placement proof itself was already committed
  (`7912c1fed`) and handed off (`0c75800a0`) before the note was observed.

**Frozen raw targets** (`source/TypeIIOpenRoomTarget.lean`, official receipt `TypeIIOpenRoomTarget-001`, frozen
before any proof):
- `stageOpenRoomTarget`: ONE `OpenPartialHomeomorph E` of `Ambient` with these properties:
  - its source contains the whole prototype region `{‖x.2.2‖ ≤ 2}`;
  - hence its source contains the whole ORIGINAL capsule lift `boxLift W L '' spanDomain`, collar included, and
    every `spanBox 2 L w₀`;
  - `E = stagePlacement T D w` on that region;
  - `E` keeps the height on its source.
- `placedDiskFlatTarget`: `stagePlacement T D w '' (boxLift W L '' truncDisk 2)` is a flat 2-cell.

**Planned proof** (originals only):
- `E = levelProd ((mirror.trans Ψ).trans e) (refl ℝ)`, built from:
  - the mirror homeomorphism;
  - the S4d child homeomorphism `Ψ` (`childOpenChart_holds`);
  - the S4d parent stage chart `e` at `(D, v)` (`openStageChart_holds`);
  - `childChart_interior`;
- flatness: `isFlatTwoCell_boxLift` with `IsFlatTwoCell.image_of_openOn`.

**Not claimed:**
- Lemma 8.1;
- the signed Cantor heights, `θ` (1)–(4), the hairs and Step 3;
- Casson standardness, DET and Poincaré.

The guard is 240 s / 8 GiB / 8M. There is no overlap with Codex's Whitney-piping lane. The original theorem remains
INCOMPLETE.
