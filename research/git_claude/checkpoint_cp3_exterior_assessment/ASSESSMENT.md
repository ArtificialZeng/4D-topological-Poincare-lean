# Claude-Q bounded assessment: cp3 restriction × SAME-witness chart, and the next exterior extension

Contract: integration `a6bc3b986` (`CL-CHECKPOINT-CP3-EXTERIOR-ASSESSMENT`). Read-only. No Lean compiled, no producer
written, no agent or model started.

**Evidence labels**: [body] = proof body read; [type] = frozen or WIP statement read; [receipt] = build JSON read;
[report] = checkpoint/HANDOFF text only.

**Read set**:
- integration `CLAUDE.md` and `docs/CHECKPOINT_DECISION_20261023.md`;
- `ReferencePairModelTarget.lean:73–83`;
- my BOX-CHART sources (`c6e27d7c6`) and LB-2 `PairLowerBlockTarget.lean`;
- Codex WIP `codex-desk/research/git_codex/actual_box_cp3_transfer/source/{BoxCP3Target, BoxCP3RawType, BoxCP3Main,
  BoxCP3Transfer, BoxCP3OriginalTarget}.lean`, its `TARGET_FREEZE.json` and `build/*.json`;
- DG `Topology/Attachment/Basic.lean:79`.
Nothing else was read.

## 1. Does the cp3 restriction match the SAME-witness chart? — Yes, with two retention notes

- **The SAME model product** [body]. `boxCP3Target_holds` (`BoxCP3Main.lean:51`) obtains `h` from ONE call of
  `ReferencePair.cp3Target_holds`, and `restrictProduct` restricts it to `Body = Box ∪ H2 ∪ H3 → Box`.
  - This is valid because `h` is base-preserving and `Body = (slab ∪ H2 ∪ H3) ∩ {‖a‖, ‖c‖ ≤ 2}`.
  - The new wall law (`2 ≤ ‖a‖ ∨ 2 ≤ ‖c‖ → fixed`) follows from cp3's support law `φstd z ≠ 0 → ‖a‖, ‖c‖ < 2`
    (`ReferencePairModelTarget.lean:83`).
  - cp3's `φ2`/`φ3` are existential and unrelated to `h`'s laws (`:73–83`), so using the named `ReferencePair.φ2/φ3`
    in the chart creates no mismatch.
- **The SAME chart and placement** [type, compared by `diff`].
  - `originalBoxCP3Target` (`BoxCP3OriginalTarget.lean:47`) is EXACTLY my SAME-witness consumer form: the lower block
    produced under c₂-isolation and the window premise, inside the given-`Ψ` branch, with the SAME `Φψ`/`G`.
  - It adds one conjunct (`:369–370`), `placedCP3Conclusion ΨZ Ψlow jlow`. The `jlow` there is literally my
    `fun x : Zlow => (Φψ (adjunctionLower … (C₂.lowerCopy ⟨x.val, hZlow x.property⟩))).val`.
  - `Body`/`Box` are definitionally my codomain `BOX ∪ H2 ∪ H3`.
  - The codomain of `J` is `range jl`, the PLACED lower block, not a self-map of `Z` (`BoxCP3Transfer.lean:8–20`).
- **The generic transfer** `exists_placedCP3` (`BoxCP3Transfer.lean:23`) [body] is
  `J = ΨZ ≫ r ≫ Ψlow⁻¹ ≫ (jl onto its range)`. It fixes every `p` whose `ΨZ`-image has `t = −1`, `φstd = 0` or lies
  on a wall, using my law `ΨZ (jlow x) = Ψlow x`.
  - Its inputs `hc` and `hi` (continuity and injectivity of `jl`) are NOT exported by my target. They are derivable
    from that law alone, as `jlow = ↑ ∘ ΨZ⁻¹ ∘ ι ∘ Ψlow`, so no adjunction argument needs reopening.
- **Retention note A** [type]. `placedCP3Conclusion` keeps `r`'s laws but drops `r = h|Body`, which `boxCP3Target`
  states. The exterior step does not need it; keep it for provenance if cheap.
- **Retention note B (needed next)** [type + body].
  - The consumer form exports, for the produced `Zlow`, only the four chart hypotheses.
  - My consumer proof DISCARDS LB-2's frontier and ends laws for that SAME `Zlow` (`PairBoxChartConsumer.lean:405`,
    pattern `-`).
  - The exterior step needs the frontier law: `PairLowerBlockTarget.lean:287–290`, ends at `:274`.
  - So the next target must re-pack from the box-chart theorem keeping those fields. This is a projection, not a
    replay.
- **Status of the evidence** [receipt]:
  - `BoxCP3Target-001`, `RawType-002`, `Main-002`, `Transfer-002` and `OriginalTarget-001` show exit 0; `Main-001`,
    `RawType-001` and `Transfer-001` show exit 1 (kept).
  - The original-data proof module does not exist yet.
  - `TARGET_FREEZE.json` honestly says the Git freeze came after `Main002` compiled.
  - **Unknown**: a gate, raw-consumer application and std3 audit for the original target.

## 2. The exact next ambient exterior-extension target

**Ambient.** Let `X := SublevelSpace g (c₃ + C₃.scales.b/4)`, the codomain of `Φψ`. Let
`jlower y := (Φψ (adjunctionLower (i := C₃.inclusion) att₃ψ (C₂.lowerCopy y))).val` for `y ∈ C₂.lowerSet`, so
`jlow = jlower|Zlow`. There are two different sets:
- **the source union** `Z = jlow (Zlow) ∪ j₂ ∪ j₃`, the domain of `J`;
- **the placed lower block** `range jlow`, the codomain of `J`.

**Target (to freeze).** It goes in the SAME scope as `originalBoxCP3Target`: inside the given-`Ψ` branch, after `J`,
for the SAME produced lower block. It carries its LB-2 frontier law `O` and its ends law.
- **(X1) Openness, the only genuinely new topology.** `Zo := {z ∈ Z | −1 < (ΨZ z).2 ∧ ‖(ΨZ z).1.1‖ < 2 ∧
  ‖(ΨZ z).1.2‖ < 2}` is OPEN in `X`.
  - Then the topological frontier of `Z` in `X` lies in `Z ∖ Zo` (bottom face ∪ walls), where `J = id`.
  - The free faces of the cells and the top face of the open box lie in `Zo`. Do not ask `J` to fix them; `h` moves
    them.
- **(X2) The extension.** `∃ K : X ≃ₜ X'` with `X' = {x ∈ X | x.val ∉ Z ∨ x.val ∈ range jlow}`, `K = J` on `Z` and
  `K = id` off `Z`.
  - It glues over the closed cover `{Z, X ∖ Zo}` of `X`. `Z` is closed: it is compact (exported) and `X` is T2. The
    two pieces agree on `Z ∖ Zo`.
  - It is bijective since `J(Z) = range jlow ⊆ Z`, and a homeomorphism since `X` is compact.
- **(X3) The identification.** `X' = range jlower`, and `jlower : C₂.lowerSet ≃ₜ range jlower` (a compact-to-T2
  embedding). So `X ≃ₜ C₂.lowerSet = {g ≤ c₂ − δ₂}`: the actual conditional 2/3 cancellation.
- **(X4) Laws.** `K` fixes the physical ends and the deep part `{g ≤ c₂ − b₂}`.

**How (X1) is proved — no manifold or collar theorem.** Use the quotient criterion `isQuotientMap_adjunctionMk` (DG
`Attachment/Basic.lean:79`) twice, once for `A₃ = AdjunctionSpace(i₃, att₃ψ)` and once for `A₂ = C₂.adjunction`, and
transport through `Φψ`. The preimages are:
- **lower piece**: `{y ∈ Zlow | Ψlow y ∈ open box}`, which is `O ∩ lowerSet₂` by LB-2's frontier law. A lower `y ∉ Zlow`
  never lands in `Z`, by the fibre arguments of `PairBoxChart` (`hfib₂`, `hslab`, `hY₃`), which hold for EVERY lower
  point;
- **`p₂`/`p₃` cells**: preimages of an open condition under `φ2 ∘ Ec₂ ∘ Dtwo.se` and `φ3 ∘ Ec₃ ∘ Dthree.se`, hence
  open.

**Missing premise (new, on the original data).** `∀ i : Index F c₃, i = Sum.inl p₃`, i.e. `p₃` is alone at `c₃`.
- **Why**: `Index F c₃` contains every critical point at `c₃`.
- **Consequence**: any other `c₃`-cell whose `att₃ψ`-image meets the lower part of `Zo` gives a nonempty set of face
  points as a preimage, which is not open. Then (X1) is false, and (X3) fails as well.
- **Status**: it is the exact analogue of LB-1's c₂-isolation (N-node normalization). A weaker
  "other `c₃` cells avoid `Zo`" would be a D/Q output; I do not propose it.

**Derivable but not exported** (each a few lines; no replay):
- the continuity and injectivity of `jlow` (§1);
- `range jlower ∩ Z = range jlow`, for all lower points;
- that `Zo` avoids the ends. Chain: C₃.ends, then `L`'s ends behaviour (from the retained `H₂ ∘ L⁻¹` law, `B₃.ends` and
  the retained `H₂` ends law), then `M` fixes ends, then `interior_cell_avoids_ends`;
- that `jlower` fixes deep points. Chain: retained `H₂` deep law, then `M` local, then `L = H₂` below `s − ε₃` (from
  the `H₂ ∘ L⁻¹` law; needs `collarDrop = id` below the collar — **unverified, to be checked**), then `C₃.deep`.

## 3. Continued investment, by inputs actually eliminated

The handle lane has eliminated these since whole3:
- **the lower block**: LB-2 built it with invariance of domain plus one band flow. The assessment-time escalation risk
  (a regular-neighbourhood theorem) did not materialize;
- **the chart**: BOX-CHART;
- **the model-to-actual conjugation**: Codex's restriction and `exists_placedCP3`, compiled WIP.

Each was an explicit open input in my `930510eb0` §2 list. The C node now needs ONE more target, (X1)–(X4). It is
size M, and needs the c₃-isolation premise and the frontier-retention projection.

**Recommendation.**
- Do (X1)–(X4) as the last handle-lane target, then **pause the handle lane**. After it, the cancellation is complete
  modulo exactly five inputs:
  - `ψ` with its moved singleton, and the given `Ψ` (D/Whitney);
  - c₂- and c₃-isolation, and the lower window gap (N normalization).
- Further handle-lane packaging would not reduce these. The next investment belongs to their suppliers, which is where
  the checkpoint's deep gaps sit (DET, framed embedded Whitney discs, 4.3/4.4).

**What would change this.**
- If proving (X1) needs any input beyond the quotient criterion, LB-2's frontier law and c₃-isolation (for example a
  manifold-boundary statement for `X`), stop and report it.
- If c₃-isolation cannot be supplied by normalization, the lane needs a remote-avoidance output, and its priority drops
  behind D.

No percentages: the only meaningful measure is this list of remaining inputs.

## 4. Sources and unknowns

- **Statements**:
  - cp3: `ReferencePairModelTarget.lean:73–83`;
  - box chart: `PairBoxChartTarget.lean:331–376` (new conjunct), `:367` (`IsCompact Z`), `:370` (`ΨZ`), `:307` (`Φψ`);
  - LB-2 lower block: `PairLowerBlockTarget.lean:273–290`;
  - consumer drop: `PairBoxChartConsumer.lean:405`;
  - Codex: `BoxCP3Target.lean:12`, `BoxCP3Main.lean:51`, `BoxCP3Transfer.lean:8, 23`,
    `BoxCP3OriginalTarget.lean:47, 369–370`.
- **Unknowns**:
  - Codex's original-data proof, gate and std3 are not yet present;
  - the `collarDrop` identity below the collar is unverified;
  - the BoxCP3OriginalTarget header doc is stale, copied from my consumer (cosmetic).
- **Not claimed**: the exterior extension, cancellation, DET, the product, the original theorem.

## Erratum (after commit `8c57440e6`; relayed by the user and integration `d8a65048c`)

1. **Read cutoff.** My unknown "Codex's original-data proof, gate and std3 are not yet present" was true at my read
   time only. Root has since delivered `59e40b830` (handoff `ff4207a78`):
   - `BoxCP3OriginalMain-001` proves the frozen original target and its independent raw consumer;
   - `AuditBoxCP3-001`: ALL82, std3/safety, nine final receipts, zero warnings [report: root HANDOFF/REPORT; I did not
     re-run them].
   The match in §1 is unchanged: `originalBoxCP3Target_holds` is proved from my `boxChartSameWitness_holds` and
   `exists_placedCP3` [body, `BoxCP3OriginalMain.lean`].
2. **(X2) compactness.** "a homeomorphism since `X` is compact" must NOT be relied on. Sublevels of a proper real-valued
   map need not be compact without bounded-below data, and I cited no exact compactness theorem. Root's X2 uses
   closed gluing in both directions and needs no global compactness. (X1) never used it.
