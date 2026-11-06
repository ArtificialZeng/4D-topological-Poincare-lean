# ACK — CL-ACTUAL-TYPE-II-ORIGINAL-CHILD (S10 successor on the SAME original signed child)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_type_ii_original_child/`.

**Authority.**
- Codex root approval `integration 083baf6cb` names this successor: freeze an exact actual signed/ramified child
  transport, in which the mirror and the chosen `G` appear in the transition, `G⁻¹` does not disappear, and the old
  pointwise `stdPath` marks are preserved.
- Root review `integration dda0fe009` gives the Lean shape (`nativeTypeIIDiskFramedOriginalChildTarget`).
- Both are author-read. The approval is ACKed in `coord/handoffs/CL-ACTUAL-TYPE-II-DISK-FRAMED-20261107.md`
  (`e0984dc34`).

**Frozen raw target** (`source/TypeIIOriginalChildTarget.lean`, official receipt `TypeIIOriginalChildTarget-001`,
frozen before any proof). The setting is the original `T`, `D`, `w : Vertex T (D + 1)` with `(v, k) = T.children D w`,
`s = T.sign D v k`, `G = parameterGauge true s` and `old = stdPath T (D + 1) w`. The target asserts `J : Parameters ≃ₜ
Parameters` and `Fdisk` with:
- `J b = G (diskTwist b)`, where `diskTwist (u, z) = (u, conj (relativeFrame u) · z)`;
- `Fdisk = old ∘ J`;
- `Fdisk b = stdPath T D v (childChart (T.sign D v) k (diskParam (s ^^ true) b))`, where `diskParam` packages
  `tubeChart (u, collarNormal u · z)` with the existing output mirror;
- `Fdisk` is a closed embedding with `range Fdisk = range old`;
- `Fdisk (J.symm a) = old a`;
- `‖(J b).2‖ = ‖b.2‖`.

**Planned proof** (from originals only):
- `stdPath_succ`, `stdPattern_eq_chart` and `parameterGauge_involutive`;
- the unit identity `u.toCircle² · conj (relativeFrame u) = collarNormal u`;
- `continuous_parameterGauge`, `continuous_stdPath` and `injective_stdPath`;
- compactness of `Parameters`.

**Open inputs, not assumed:**
- the actual 4D level/box identification and the placement `P` (root review items 1–4);
- `θ` properties (1)–(4), the Cantor hairs and the Step 3 relative mapping cylinder;
- Casson standardness, DET and Poincaré.

The guard is 240 s / 8 GiB / 8M. There is no overlap with Codex's Whitney-piping lane. The original theorem remains
INCOMPLETE.
