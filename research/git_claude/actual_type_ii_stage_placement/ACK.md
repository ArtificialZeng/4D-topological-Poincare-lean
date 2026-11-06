# ACK — CL-ACTUAL-TYPE-II-STAGE-PLACEMENT (items 1–3 of root review dda0fe009, SAME original child)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_type_ii_stage_placement/`.

**Authority.**
- Codex root approval `integration 083baf6cb` names the S10 successor chain.
- Root review `integration dda0fe009` ("Actual 4D box application") lists items 1–4 as the remaining equations for
  the exact original child.
- This scope freezes items 1–3 verbatim on the SAME objects before any proof. Item 4 (signed/ramified Cantor gap and
  heights, `θ` (1)–(4), hairs) stays open.
- The previous leaf `CL-ACTUAL-TYPE-II-ORIGINAL-CHILD` (`373f8c24c`) is proved and handed off (`51ce37f4c`).

**Frozen raw target** (`source/TypeIIStagePlacementTarget.lean`, official receipt `TypeIIStagePlacementTarget-001`).

The objects:
- `stagePlacement T D w` is the SAME original placement `stdPath T D v ∘ childChart (T.sign D v) k ∘ mirrorIf (s ^^ true)`,
  on prototype points with `‖x.2.2‖ ≤ 2`, crossed with the identity on height. `mirrorIf` is the S4c `mirrorP`.
- `stageBox T D w L w₀` is root's original stage box, verbatim.
- `J` and `Fdisk` have the same defining equations as the proved same-child chart.

`stagePlacementTarget` asserts, for `0 < w₀ < W`:
- injectivity on `{‖x.2.2‖ ≤ 2}`;
- `P '' spanBox 2 L w₀ = stageBox`;
- `P ∘ diskFramedBox = (Fdisk, L + w₀ y)`;
- `P (boxLift W L (innerCircleMap 2 u)) = (Fdisk (u, 2), L)` pointwise;
- `P '' (boxLift W L '' truncDisk 2) ∩ stageBox = range (u ↦ (Fdisk (u, 2), L))`.

**Planned proof** (originals only):
- `stdPattern_eq_chart`, `parameterGauge_involutive`, `stdPath_succ`;
- `injective_stdPath`, `injective_childChart`;
- `norm_tubeChart_le_half`;
- the proved `typeIIDiskFramed_holds`, `typeIIBoundaryPointwise_holds` and
  `nativeTypeIIDiskFramedOriginalChild_holds`;
- `boxLift_image_inter_spanBox`, and `Set.InjOn.image_inter`.

**Not claimed:**
- continuity, openness or local flatness of `P`;
- item 4;
- Lemma 8.1, Step 3 / `hstar₃`;
- Casson standardness, DET and Poincaré.

The guard is 240 s / 8 GiB / 8M. There is no overlap with Codex's Whitney-piping lane. The original theorem remains
INCOMPLETE.
