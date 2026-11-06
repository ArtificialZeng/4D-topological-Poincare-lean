# CL-ACTUAL-TYPE-II-STAGE-PLACEMENT: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_stage_placement/`.
- Items 1–3 of Codex root review `integration dda0fe009`, in the S10 successor chain of `083baf6cb`.
- Freeze commit `2ec03f29a`.

## Result

The frozen `stagePlacementTarget` (`TypeIIStagePlacementTarget.lean`, sha256 `965852af…`) is proved as
`stagePlacement_holds`, with official Lean 4.35. The axioms are only `propext`, `Classical.choice` and `Quot.sound`.

**Setting.** This is the SAME original child: `T : LevelTree`, `D`, `w : Vertex T (D + 1)`, `(v, k) = T.children D w`,
`s = T.sign D v k`, and the full stage radius `2`. The placement `P = stagePlacement T D w` is the original
`stdPath T D v ∘ childChart (T.sign D v) k ∘ mirrorIf (s ^^ true)` (S4c `mirrorP`) on prototype points with
`‖x.2.2‖ ≤ 2`, crossed with the identity on height. `J`, `Fdisk` are the same-child chart data
(`J b = G (diskTwist b)`, `Fdisk = old ∘ J`). For `0 < w₀ < W` and every `L`:
1. `P` is injective on `{x | ‖x.2.2‖ ≤ 2}`.
2. `P '' spanBox 2 L w₀` equals the ORIGINAL stage box
   `{x | (x.1, x.2.2) ∈ toPair '' range (stdPath T (D + 1) w) ∧ x.2.1 ∈ Icc (L - w₀) (L + w₀)}`, as in root's
   review.
3. Through the disk-framed box chart, `P (diskFramedBox L w₀ (b.1, b.2, y)) = (Fdisk b, L + w₀ y)` for
   `y ∈ [-1, 1]`.
4. Pointwise, `P (boxLift W L (innerCircleMap 2 u)) = (Fdisk (u, 2), L)` for every ORIGINAL source angle `u`.
5. The placed ORIGINAL type II disk meets the ORIGINAL stage box exactly in that circle:
   `P '' (boxLift W L '' truncDisk 2) ∩ stageBox = range (u ↦ (Fdisk (u, 2), L))`.

## Proof

1. **Placement of the disk-framed tube.** On `tubeChart (u, collarNormal u · z)`, the mirrored parameter is literally
   `diskParam (s ^^ true) (u, z)`. So `P` there is `stdPath T D v (childChart (diskParam _ (u, z)))`, which is
   `Fdisk (u, z)` by the proved `old_comp_transition`.
2. **Injectivity.** `injective_stdPath`, `injective_childChart`, the involutive mirror, and the kept height.
3. **The box.** The disk-framed chart is onto `spanBox` (`diskFramedBox_surjOn`), and `range Fdisk = range old`,
   since `J` is onto. Conversely, the old mark `a` is reached at `J.symm a` with height parameter
   `(x.2.1 - L) / w₀`.
4. **The circle.** The proved `typeIIBoundaryPointwise_holds` at `R = 2`.
5. **The intersection.** Both the disk and `spanBox 2 L w₀` lie in `{‖x.2.2‖ ≤ 2}`, by `norm_spanMap_snd_le` and
   `norm_tubeChart_le`. So `Set.InjOn.image_inter` moves the intersection inside. There the proved
   `typeII_inter_box` applies.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt. Every log is empty or
contains only gate and `#print axioms` output (zero warnings).

| module | receipt | peak RSS | time |
|---|---|---|---|
| TypeIIStagePlacementTarget (frozen, rechecked OK) | `-001` | 3.49 GB | 5 s |
| TypeIIStagePlacement | `-001` | 3.63 GB | 6 s |
| AuditTypeIIStagePlacement | `-001` | 4.35 GB | 148 s |

**Development probe.** All 7 probe runs are archived with source and log in `dev/probe-runs/`, together with the
runner. They are not evidence. Runs 002–005 failed:
- a wrong namespace for `norm_tubeChart_le_half` (now `Whitehead.norm_tubeChart_le`);
- a hypothesis typed for `tubeChart` where the rewrite needed the `diskFramedBox` form;
- `congrArg` unifying against the whole triple;
- a destructuring of `toPair '' range` membership;
- a missing side condition of `mirrorIf_diskTube`;
- deprecated `dif_pos` and `dite_cond_eq_true`, now `dite_eq_left_of_eq_true`.

Run 006 is the official proof source. Run 007, the audit, printed two unused-binding warnings, for `Br` and `F`.
Those two `let` lines were then deleted, and that edit was compiled only by the official build. Its log has zero
warnings.

## Audit (`AuditTypeIIStagePlacement-001`)

- **Origin of names.** The frozen target and 24 consumed original declarations come from their original modules.
  These include `stdPath`, `injective_stdPath`, `childChart`, `injective_childChart`, `mirrorP`, `toPair`, `boxLift`,
  `boxLift_proj`, `spanBox`, `truncDisk`, `innerCircleMap`, `norm_spanMap_snd_le`, `norm_tubeChart_le`, and the
  proved type II / same-child lemmas.
- **std3 and safety.** All 24 owned declarations pass std3 with no unsafe/partial/implementedBy: 8 in the target
  module and 16 in the proof module.
- **Exact type.** The proof has exactly the frozen target type.
- **Direct consumption.** 16 pairs are checked, following generated auxiliary proofs. They include
  `old_comp_transition`, `typeIIBoundaryPointwise_holds`, `diskFramedBox_surjOn`, `diskFramedBox_mem`,
  `typeII_inter_box` and `Set.InjOn.image_inter`.
- **Owned supplier frontier.** 20 modules, listed in the log. None is a shrinking, reembedding, nullity or
  standardness module.
- **Full transitive closure.** It has 87342 names and 994 project modules. As in S3, three supplier-internal "Shrink"
  modules are reached only through the original design, and they are reported.
- **Raw consumer.** `exact_raw_placed_disk_meets_stage_box` is written with the literal stage box and literal
  original boundary points: the placed disk meets the box exactly in
  `range (u ↦ P (boxLift W L (innerCircleMap 2 u)))`, all at height `L`.

## Commits

| commit | content |
|---|---|
| `2ec03f29a` | ACK, environment, frozen target with receipt `-001` |
| (this commit) | Proof, audit, their `-001` receipts, REPORT, MANIFEST and the probe archive |

## Not claimed; open inputs

Not claimed:
- continuity, openness or local flatness of `P`; for flatness, the actual open chart (S4d) and
  `IsFlatTwoCell.image_of_openOn` are needed;
- root review item 4: the signed/ramified identification of the Cantor gap and heights with the exact `B` at that
  child, the actual `θ`, its properties (1)–(4), whole physical avoidance and the one-disk/one-hair constraints;
- Lemma 8.1 per disk, and the Step 3 mapping cylinder / `hstar₃`;
- Casson standardness, DET or Poincaré.

None of these is taken as an input. The original 4D topological Poincaré theorem remains INCOMPLETE.
