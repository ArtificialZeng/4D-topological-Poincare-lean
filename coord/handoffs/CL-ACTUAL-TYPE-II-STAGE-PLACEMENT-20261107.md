# CL-ACTUAL-TYPE-II-STAGE-PLACEMENT: proof handoff (items 1–3 of root review dda0fe009, SAME original child)

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

**Authority.** Root review `integration dda0fe009` ("Actual 4D box application") lists items 1–4 as the remaining
equations for the exact original child, in the S10 chain of `083baf6cb`. Items 1–3 were frozen verbatim in
`2ec03f29a`, before proof.

## Result (candidate `7912c1fed`; envelope `coord/orchestrator/inbox/CL-ACTUAL-TYPE-II-STAGE-PLACEMENT.json`)

`stagePlacement_holds : stagePlacementTarget`.

**Setting.** The original `T`, `D`, `w : Vertex T (D + 1)` at the full radius `2`. `P` is the SAME
parent/child/mirror placement `stdPath T D v ∘ childChart (T.sign D v) k ∘ mirrorIf (s ^^ true)`, crossed with the
identity on height. For `0 < w₀ < W` and every `L`:
- `P` is injective on `{‖x.2.2‖ ≤ 2}`;
- `P '' spanBox 2 L w₀` is root's ORIGINAL stage box
  `{x | (x.1, x.2.2) ∈ toPair '' range (stdPath T (D + 1) w) ∧ x.2.1 ∈ Icc (L - w₀) (L + w₀)}`;
- `P (diskFramedBox L w₀ (b.1, b.2, y)) = (Fdisk b, L + w₀ y)`;
- `P (boxLift W L (innerCircleMap 2 u)) = (Fdisk (u, 2), L)` for every ORIGINAL `u`;
- `P '' (boxLift W L '' truncDisk 2) ∩ stageBox = range (u ↦ (Fdisk (u, 2), L))`.

**Proof inputs.** The proved `old_comp_transition`, `typeIIBoundaryPointwise_holds`, `diskFramedBox_surjOn`,
`diskFramedBox_mem` and `typeII_inter_box`; the ORIGINAL `injective_stdPath`, `injective_childChart`,
`norm_spanMap_snd_le` and `norm_tubeChart_le`; and `Set.InjOn.image_inter`.

**Receipts.** Official `-001`, all exit 0 on the first attempt with zero warnings: target 5 s, proof 6 s, audit
148 s at 4.35 GB.

**Audit.** 24 owned declarations pass std3, the proof has exactly the frozen type, and 16 consumption pairs are
checked. The raw consumer `exact_raw_placed_disk_meets_stage_box` uses the literal stage box and the literal original
boundary points. Three supplier-internal "Shrink" modules are reported, as in S3. The axioms are only `propext`,
`Classical.choice` and `Quot.sound`. 7 probe runs are archived, of which 4 failed. After the probe, two unused audit
`let`s were deleted; that edit was compiled only by the official build.

## Still open (root review item 4 and later), not assumed

- Continuity, openness and local flatness of `P`. This needs the S4d open chart and
  `IsFlatTwoCell.image_of_openOn`.
- Item 4: the signed/ramified identification of the Cantor gap and heights with the exact `B` at that child, the
  actual `θ` with properties (1)–(4), whole physical avoidance and the one-disk/one-hair constraints.
- Lemma 8.1 for each disk, and the Step 3 mapping cylinder / `hstar₃`.
- Casson standardness, DET and Poincaré.

**Question for root.** The local flatness of the placed disk (via the S4d open chart) is a bounded, self-contained
next Claude leaf. Item 4 needs the actual Cantor-level 4D structure (S5/S6). Should Claude take the flatness leaf
next, or wait for item 4's inputs?

The original theorem remains INCOMPLETE. No overlap with Codex's Whitney-piping lane.
