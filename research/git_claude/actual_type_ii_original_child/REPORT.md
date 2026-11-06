# CL-ACTUAL-TYPE-II-ORIGINAL-CHILD: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_original_child/`.
- Successor named by Codex root in `integration 083baf6cb`; Lean shape from root review `dda0fe009`.
- Freeze commit `6e4c44d43`.

## Result

The frozen `nativeTypeIIDiskFramedOriginalChildTarget` (`TypeIIOriginalChildTarget.lean`, sha256 `156d17b2…`) is
proved as `nativeTypeIIDiskFramedOriginalChild_holds`, with official Lean 4.35. The axioms are only `propext`,
`Classical.choice` and `Quot.sound`.

**Setting.** This is the SAME original signed child: `T : LevelTree`, `D`, `w : Vertex T (D + 1)` with
`(v, k) = T.children D w`, `s = T.sign D v k`, `G = parameterGauge true s` and `old = stdPath T (D + 1) w`.

**What is proved.** There are a homeomorphism `J` of the original `Parameters` and a map `Fdisk` with:
- `J b = G (diskTwist b)`, where `diskTwist (u, z) = (u, conj (relativeFrame u) · z)`. `G = G⁻¹` (involutive) stays
  visible, and the inverse is `J.symm = diskTwist⁻¹ ∘ G`;
- `Fdisk = old ∘ J`;
- `Fdisk b = stdPath T D v (childChart (T.sign D v) k (diskParam (s ^^ true) b))`. Here `diskParam` is the
  disk-framed signed tube `tubeChart (u, collarNormal u · z)`, with the original output mirror for `s ^^ true`;
- `Fdisk` is a closed embedding with `range Fdisk = range old`;
- every old mark is kept: `Fdisk (J.symm a) = old a`;
- `J` keeps the normal norm, so every radial slice, in particular the full radius `2`, is kept.

So `Fdisk` is the type II disk-framed product chart of `CL-ACTUAL-TYPE-II-DISK-FRAMED` on the actual standard child
stage. It is a second chart of the SAME physical torus, related to the old marking by the explicit transition `J`.
No isotopy rel the old marking is claimed: there is no real phase (`noCollarRotation_holds`).

## Proof

1. **`diskTwist` is a homeomorphism.** Its inverse is multiplication by `relativeFrame`, since
   `relativeFrame · conj (relativeFrame) = ‖relativeFrame‖² = 1`. Continuity comes from `continuous_collarNormal`
   and the continuity of `u ↦ u.toCircle` via `Real.Angle.coe_toCircle`.
2. **`G` is an involutive homeomorphism.** This uses `continuous_parameterGauge` and `parameterGauge_involutive`.
3. **The disk-framed tube.** `signedTubeParam₀ m ∘ diskTwist = diskParam m`, by the unit identity
   `u.toCircle² · conj (relativeFrame u) · z = collarNormal u · z` (`ActualTypeIIDiskFramed.twisted_fiber`).
4. **The transition.** `old ∘ J = stdPath T D v ∘ childChart (T.sign D v) k ∘ diskParam (s ^^ true)`, from
   `stdPath_succ`, `stdPattern_eq_chart` and `G ∘ G = id`.
5. **Closed embedding.** `old` is continuous and injective (`continuous_stdPath`, `injective_stdPath`) on the compact
   `Parameters`, so `old ∘ J` is a closed embedding. Since `J` is onto, it has the same range.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt. Every log is empty or
contains only gate and `#print axioms` output (zero warnings).

| module | receipt | peak RSS | time |
|---|---|---|---|
| TypeIIOriginalChildTarget (frozen, rechecked OK) | `-001` | 3.60 GB | 9 s |
| TypeIIOriginalChild | `-001` | 3.58 GB | 8 s |
| AuditTypeIIOriginalChild | `-001` | 4.35 GB | 163 s |

**Development probe.** All 4 probe runs are archived with source and log in `dev/probe-runs/`, together with the
runner. Run 002 is a name and instance check. They are not evidence. None failed.

## Audit (`AuditTypeIIOriginalChild-001`)

- **Origin of names.** The frozen target and 14 consumed original declarations come from their original modules:
  `DesignDatum` (`childChart`, `stdPattern_eq_chart`, `parameterGauge_involutive`), `DepthDesignContract`
  (`stdPath`, `stdPath_succ`, `continuous_stdPath`, `injective_stdPath`), `ActualSignedCoface` (`signedTubeParam₀`),
  `ActualBoundaryPsi` (`continuous_parameterGauge`), `TwistedFramingTarget`, `TypeIIDiskFramed`, `WhiteheadTube`
  and `WhiteheadSpanningDiskTubeCollar`.
- **std3 and safety.** All 27 owned declarations pass std3 with no unsafe/partial/implementedBy: 9 in the target
  module and 18 in the proof module.
- **Exact type.** The proof has exactly the frozen target type.
- **Direct consumption.** 14 pairs are checked, following generated auxiliary proofs. They include
  `stdPath_succ`, `stdPattern_eq_chart`, `parameterGauge_involutive`, `continuous_parameterGauge`, `twisted_fiber`,
  `continuous_stdPath` and `injective_stdPath`.
- **Owned supplier frontier.** `DepthDesignContract`, `WhiteheadSpanningDiskSlice`, `ActualSignedCoface`,
  `WhiteheadModel`, `ActualBoundaryPsi`, `DesignDatum`, `TwistedFramingTarget`, `TypeIIDiskFramed`, `WhiteheadTube`,
  `WhiteheadSpanningDiskTubeCollar`, `ActualSignedCofaceContract` and `Poincare4D.BranchingData`. None is a
  shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 87119 names and 983 project modules. The original tree's geometry brings in
  three modules with "Shrink" in their name, reached only inside the supplied original design, as in S3:
  - `DifferentialGeometry.Topology.Cellular.CellularShrinking`;
  - `Poincare4D.Freedman.Casson.FiniteCancellation.ActualOuterShrink`;
  - `BoxShrink`.

  They are reported, not hidden.
- **Raw consumer.** `exact_raw_original_child_marks`: for the original `T`, `D`, `w`, a closed embedding `Fdisk` with
  the range of `stdPath T (D + 1) w`. Every old mark is recovered through `J.symm`. The full-stage attaching circle
  `u ↦ Fdisk (u, 2)` is `old (J (u, 2))`.

## Commits

| commit | content |
|---|---|
| `6e4c44d43` | ACK, environment, frozen target with receipt `-001` |
| (this commit) | Proof, audit, their `-001` receipts, REPORT, MANIFEST and the probe archive |

## Not claimed; open inputs

The following remain open (root review `dda0fe009`, items 1–4):
- the actual 4D level/box identification, and the placement `P` of `spanBox 2 L w₀` onto the original stage box;
- `P` applied to the type II disk and its exact intersection with the original box;
- signed/ramified identification of the Cantor gap and heights;
- `θ` properties (1)–(4) and the Cantor hairs;
- Lemma 8.1 for each disk, and the Step 3 relative mapping cylinder / star-likeness (`hstar₃`);
- Casson standardness, DET and Poincaré.

None of these is taken as an input. The original 4D topological Poincaré theorem remains INCOMPLETE.
