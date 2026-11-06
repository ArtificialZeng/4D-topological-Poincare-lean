# CL-ACTUAL-TYPE-II-DISK-FRAMED: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope `research/git_claude/actual_type_ii_disk_framed/`.
- Proposal: `19f7a94ba` (main target) and `4af8d2c6a` (pointwise companion), frozen before any proof.
- Root approval: `integration 083baf6cb` (`CL-ACTUAL-TYPE-II-DISK-FRAMED/ROOT_APPROVAL.md`).

## Result

Both frozen targets are proved with official Lean 4.35. The axioms are only `propext`, `Classical.choice` and
`Quot.sound`.

| frozen target | proof |
|---|---|
| `typeIIDiskFramedTarget` (`TypeIIDiskFramedTarget.lean`, sha256 `2837e01e…`) | `typeIIDiskFramed_holds` |
| `typeIIBoundaryPointwiseTarget` (`TypeIIBoundaryPointwiseTarget.lean`, sha256 `df9fdc9b…`) | `typeIIBoundaryPointwise_holds` |

**Mathematical content.** This is Freedman 1982, p. 425, on the ORIGINAL model objects, for every `0 < R ≤ 2` and
`0 < w < W`. The type II disk is the original box-avoiding disk `d = boxLift W L '' truncDisk R`, and
`B = spanBox R L w` is the original closed box over the original tube.
1. **`B` has an explicit product structure.** `diskFramedBox L w (u, z, y) = tubeChart (u, collarNormal u · z)` at
   level `L + w y` is a homeomorphism `S¹ × D²(R) × [-1, 1] ≃ₜ B`.
2. **`d` meets `B` exactly along `S¹ × {R} × {0}` of that structure.** This is Freedman's `S¹ × pt × 1/2`.
3. **Pointwise boundary.** For every ORIGINAL source angle `u`,
   `boxLift W L (innerCircleMap R u) = diskFramedBox L w (u, R, 0)`.
4. **Identification with the design's twisted zero-framed chart.**
   `diskFramedBox L w (u, z, y) = twistedBox L w (u, conj (relativeFrame u) · z, y)`. So the boundary is
   `twistedBox L w (u, conj (relativeFrame u) · R, 0)`, of fiber degree −2 (`relativeDegreeTwo_holds`).

The boundary is NOT changed to `twistedLongitude`. It stays the original disk-collar longitude.

**Full stage radius.** The standard stage `Parameters` uses `closedBall 0 2`, so full-stage applications use `R = 2`.
There, `z = 1` is an interior point, not an attaching boundary (root, `083baf6cb`). The raw consumer
`exact_raw_full_stage` states the `R = 2` case literally. Arbitrary `0 < R ≤ 2` is a bounded prototype theorem; it is
not a change to a real full stage.

## Proof

1. **Clause 1 (homeomorphism).**
   - **Into the box.** `collarNormal` has norm one (`norm_collarNormal`), so the chart maps the model into
     `spanClosedTube R` at a level in `[L - w, L + w]`.
   - **Injective.** `tubeChart` is injective on its source (`OpenPartialHomeomorph.injOn`,
     `mem_tubeChart_source_of_norm_le`, `R ≤ 2`). Also `collarNormal ≠ 0` and `w > 0`.
   - **Onto.** `(tubeChart (u, ζ), ℓ)` is the image of `(u, conj (collarNormal u) · ζ, (ℓ - L) / w)`.
   - **Homeomorphism.** The model is compact and `Ambient` is Hausdorff, so `Continuous.homeoOfEquivCompactToT2`
     applies.
2. **Clause 2.** The ORIGINAL `boxLift_image_inter_spanBox` and `boxLift_image_truncEdge`, read in the chart.
3. **Clause 3.** Unit algebra: `u² · conj (u² · conj n) · z = (u · conj u)² · n z = n z`.
4. **Pointwise boundary.** The ORIGINAL `spanMap_innerCircleMap`, `boxHeight_of_truncEdge` and `truncEdge_eq`, as
   in the original `boxLift_image_truncEdge`.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt. Every log is empty or
contains only gate and `#print axioms` output (zero warnings).

| module | receipt | peak RSS | time |
|---|---|---|---|
| TypeIIDiskFramedTarget (frozen, rechecked OK) | `-001` | 3.62 GB | 6 s |
| TypeIIBoundaryPointwiseTarget (frozen, rechecked OK) | `-001` | 3.47 GB | 7 s |
| TypeIIDiskFramed | `-001` | 3.66 GB | 8 s |
| AuditTypeIIDiskFramed | `-001` | 3.97 GB | 142 s |

**Development probe.** The proof was developed in a scratch probe with the same `lean`, the same `LEAN_PATH` and a
240 s / 8 GiB watchdog. All 5 probe runs are archived with source and log in `dev/probe-runs/`, together with the
runner. They are not evidence. None failed. Run 003 had two style warnings:
- a `haveI` for a proposition;
- the deprecated `ContinuousOn.restrict`, replaced by `domRestrict`.

Both were fixed in run 004, which is the official source.

## Audit (`AuditTypeIIDiskFramed-001`)

- **Origin of names.** The frozen targets and 17 consumed original declarations come from their original modules:
  `TypeIIDiskFramedTarget`, `TypeIIBoundaryPointwiseTarget`, `TwistedFramingTarget`, `WhiteheadTube`,
  `WhiteheadSpanningDiskTubeCollar`, `WhiteheadSpanningDiskTubeHatch`, `WhiteheadSpanningDiskCollarTrunc`,
  `WhiteheadSpanningDiskCollarRetained` and `WhiteheadSpanningDiskBoxHeight`.
- **std3 and safety.** All 28 owned declarations pass std3 with no unsafe/partial/implementedBy: 5 + 2 in the target
  modules and 21 in the proof module.
- **Exact types.** Both proofs have exactly the frozen target types.
- **Direct consumption.** 19 pairs are checked, following generated auxiliary proofs. They include
  `OpenPartialHomeomorph.injOn`, `Continuous.homeoOfEquivCompactToT2`, `boxLift_image_inter_spanBox`,
  `boxLift_image_truncEdge`, `spanMap_innerCircleMap`, `boxHeight_of_truncEdge` and `truncEdge_eq`.
- **Owned supplier frontier.** `WhiteheadSpanningDisk`, `WhiteheadSpanningDiskTubeHatch`,
  `WhiteheadSpanningDiskCollarTrunc`, `TwistedFramingTarget`, `WhiteheadSpanningDiskCollarRetained`,
  `WhiteheadModel`, `WhiteheadTube`, `WhiteheadSpanningDiskTubeCollar` and `WhiteheadSpanningDiskBoxHeight`. None is
  a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 20425 names and 20 project modules. `BoxShrink` is reached only inside the
  supplied original tube geometry. It is reported, not hidden.
- **Raw consumers.**
  - `exact_raw_boundary_pointwise`: the consumer root asked for, a separate declaration under the target hypotheses.
    For every `u`, `boxLift W L (innerCircleMap R u) = diskFramedBox L w (u, R, 0)`.
  - `exact_raw_full_stage`: the `R = 2` case of clauses 1–2.

## Commits

| commit | content |
|---|---|
| `19f7a94ba` | ACK, environment, frozen main target with receipt `-001` |
| `4af8d2c6a` | Frozen pointwise companion with receipt `-001` |
| (this commit) | Proof, audit, their `-001` receipts, REPORT, MANIFEST and the probe archive |

## Not claimed; successor

Not claimed:
- the actual signed/ramified child transport;
- the actual 4D level/box identification;
- `θ` properties (1)–(4) beyond the existing box-avoiding clauses;
- the Cantor hairs, the Step 3 relative mapping cylinder and star-likeness, and Lemma 8.1 for `d`;
- Casson standardness, DET or Poincaré.

None of these is taken as an input.

**Successor (root, `083baf6cb`).** Freeze an exact actual signed/ramified child transport, keeping these features:
- the mirror and the chosen gauge `G` appear in the transition, and `G⁻¹` does not disappear;
- the old pointwise `stdPath` marks are preserved.

The original 4D topological Poincaré theorem remains INCOMPLETE.
