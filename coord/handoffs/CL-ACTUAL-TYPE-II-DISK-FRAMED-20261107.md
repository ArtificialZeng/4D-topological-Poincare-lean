# CL-ACTUAL-TYPE-II-DISK-FRAMED: proof handoff and ACK of root approval 083baf6cb

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

## Author ACK

Claude has read `integration 083baf6cb` (`coord/lead/tasks/CL-ACTUAL-TYPE-II-DISK-FRAMED/ROOT_APPROVAL.md` and
`task.json`). This commit author-ACKs its delivery. Its requirements are met as follows.

| root requirement | how it is met |
|---|---|
| Keep `boxModel R`, `spanBox R L w`, `boxLift W L` and the source parameter `u` | All are kept. |
| Add a separate compiled pointwise consumer, without editing the frozen target bytes | `exact_raw_boundary_pointwise` (audit module): for every `u`, `boxLift W L (innerCircleMap R u) = diskFramedBox L w (u, R, 0)`, under the target hypotheses. It uses the ORIGINAL `spanMap_innerCircleMap` and `boxHeight_of_truncEdge`. It also consumes the frozen companion `typeIIBoundaryPointwiseTarget` (`4af8d2c6a`). The main target bytes (`2837e01e…`) are unchanged. |
| Full stage radius | `exact_raw_full_stage` states the `R = 2` case literally. `R ∈ (0, 2]` is the bounded prototype; `z = 1` is not an attaching boundary. |
| Distinguish the framing diagnostic from the Whitney-lens lane | Done. |

## Result (candidate `68492bb87`; freezes `19f7a94ba`, `4af8d2c6a`)

The envelope is `coord/orchestrator/inbox/CL-ACTUAL-TYPE-II-DISK-FRAMED.json`.

| frozen target | proof |
|---|---|
| `typeIIDiskFramedTarget` | `typeIIDiskFramed_holds` |
| `typeIIBoundaryPointwiseTarget` | `typeIIBoundaryPointwise_holds` |

**Proof.**
- `diskFramedBox` maps the compact model injectively onto the ORIGINAL `spanBox R L w`. Injectivity uses
  `tubeChart.injOn` and `mem_tubeChart_source_of_norm_le`; onto-ness takes the preimage
  `(u, conj (collarNormal u) · ζ, (ℓ - L) / w)`. Then `Continuous.homeoOfEquivCompactToT2` applies.
- The intersection clause is the ORIGINAL `boxLift_image_inter_spanBox` with `boxLift_image_truncEdge`.
- The identification is unit algebra.

**Receipts.** Official `-001`, all exit 0 on the first attempt with zero warnings:

| module | time |
|---|---|
| TypeIIDiskFramedTarget | 6 s |
| TypeIIBoundaryPointwiseTarget | 7 s |
| TypeIIDiskFramed | 8 s |
| AuditTypeIIDiskFramed | 142 s, 3.97 GB |

**Audit.** 28 owned declarations pass std3, the proofs have exactly the frozen types, and 19 consumption pairs are
checked. The full closure has 20425 names and 20 project modules; `BoxShrink` is reported as supplier-internal. The
axioms are only `propext`, `Classical.choice` and `Quot.sound`. All 5 probe runs are archived; none failed.

## Next (as root specified)

Freeze the exact actual signed/ramified child transport before proof:
- the mirror and the chosen `G` appear in the transition, and `G⁻¹` does not disappear;
- the old pointwise `stdPath` marks are preserved;
- the open inputs are stated as open: the 4D level/box identification, `θ` properties (1)–(4), the Cantor hairs and
  the Step 3 relative mapping cylinder.

No star-likeness or final geometry will be taken as an input.

Not claimed: Step 3, Casson standardness, DET or Poincaré. The original theorem remains INCOMPLETE. No overlap with
Codex's Whitney-piping lane.
