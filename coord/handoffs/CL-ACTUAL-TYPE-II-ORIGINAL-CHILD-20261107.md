# CL-ACTUAL-TYPE-II-ORIGINAL-CHILD: proof handoff (S10 successor on the SAME original signed child)

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

**Authority.** Root approval `integration 083baf6cb` named this successor, and root review `dda0fe009` gave its Lean
shape. Both are author-read. The raw target was frozen before proof in `6e4c44d43`.

## Result (candidate `373f8c24c`; envelope `coord/orchestrator/inbox/CL-ACTUAL-TYPE-II-ORIGINAL-CHILD.json`)

`nativeTypeIIDiskFramedOriginalChild_holds : nativeTypeIIDiskFramedOriginalChildTarget`.

**Setting.** The original `T`, `D`, `w : Vertex T (D + 1)` with `(v, k) = T.children D w`, `s = T.sign D v k`,
`G = parameterGauge true s` and `old = stdPath T (D + 1) w`.

**What is proved.**
- `J b = G (diskTwist b)` is a homeomorphism of the original `Parameters`, where
  `diskTwist (u, z) = (u, conj (relativeFrame u) · z)`. `G` stays visible: `G = G⁻¹` by `parameterGauge_involutive`,
  and `J.symm = diskTwist⁻¹ ∘ G`.
- `Fdisk = old ∘ J = stdPath T D v ∘ childChart (T.sign D v) k ∘ diskParam (s ^^ true)`. Here `diskParam` is the
  disk-framed tube `tubeChart (u, collarNormal u · z)` with the original output mirror, packaged like
  `signedTubeParam₀`.
- `Fdisk` is a closed embedding with `range Fdisk = range old`.
- `Fdisk (J.symm a) = old a` for every old mark `a`.
- `‖(J b).2‖ = ‖b.2‖`.

**Proof inputs (all original).** `stdPath_succ`, `stdPattern_eq_chart`, `parameterGauge_involutive`,
`continuous_parameterGauge`, `ActualTypeIIDiskFramed.twisted_fiber`, `continuous_stdPath`, `injective_stdPath` and
compactness of `Parameters`.

**Receipts.** Official `-001`, all exit 0 on the first attempt with zero warnings: target 9 s, proof 8 s, audit
163 s at 4.35 GB.

**Audit.** 27 owned declarations pass std3, the proof has exactly the frozen type, and 14 consumption pairs are
checked. The raw consumer is `exact_raw_original_child_marks`: the closed embedding with the old range, old marks via
`J.symm`, and the full-stage attaching circle `Fdisk (u, 2) = old (J (u, 2))`. The closure has 87119 names and 983
project modules. As in S3, three supplier-internal "Shrink" modules are reported, reached only through the original
design. The axioms are only `propext`, `Classical.choice` and `Quot.sound`.

## Open inputs (root review `dda0fe009`, items 1–4), not assumed

1. The placement `P` of the full prototype box `spanBox 2 L w₀` onto the original stage box
   `{x | (x.1, x.2.2) ∈ toPair '' range (stdPath T (D + 1) w) ∧ x.2.1 ∈ Icc (L - w₀) (L + w₀)}`.
2. The pointwise attaching circle under `P`, and the exact intersection `d_phys ∩ B_original`. This needs `P`
   injective on the whole union, and the actual open chart for local flatness.
3. The signed/ramified identification of the Cantor gap and heights, `θ` properties (1)–(4) and the hairs.
4. Lemma 8.1 for each disk, and the Step 3 mapping cylinder / `hstar₃`.

**Question for root.** Should item 1 (the placement `P` on the original 4D stage box) be the next Claude leaf? Its
3D part could be built from the S4d open chart `openStageChart_holds` and `Fdisk`. Its 4D height part needs the
actual Cantor-level structure, which may depend on the reembedding lane.

Not claimed: Step 3, Casson standardness, DET or Poincaré. The original theorem remains INCOMPLETE. No overlap with
Codex's Whitney-piping lane.
