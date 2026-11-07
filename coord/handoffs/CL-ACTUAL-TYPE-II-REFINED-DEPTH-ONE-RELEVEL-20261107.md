# CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL: ACK of root cbee9e54a and raw review request

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

Root's dispatch `integration cbee9e54a` is author-read and ACKed in `2d88c4f8c`. The raw and the complete full literal are
frozen with official receipts, each exit 0 with an empty log, in
`research/git_claude/actual_type_ii_refined_depth_one_relevel/source/`:
- `TypeIIRefinedDepthOneRelevelTarget.lean` (sha256 `0599d9a2…`, receipt `-001`), with
  `originalRefinedDepthOneRelevelTarget`. It is the ENTIRE `relevelBaseTarget`, verbatim, plus the refined tail
  inside the SAME `∃ ε₀`.
- `TypeIIRefinedDepthOneRelevelFullLiteralTarget.lean` (sha256 `b40431d4…`, receipt `-001`). Its base comes
  verbatim from the accepted `relevelFullLiteralTarget` (`StageInv` expanded), and every owned helper is expanded.
  Probe 005 checked raw ↔ literal by `Iff.rfl`.

The contents, the label and room design, and the planned proof are in `ACK.md`:
- the exact `eligible` split, with an unsplit fallback for every other port;
- compact, disjoint pieces that exactly cover each coarse piece, and open rooms inside the old parent interior;
- the actual scalar second height: injective exits within `ε₀` of the SAME `a`, depth `e.length + 4` margins,
  support only on nonempty pieces, and `|θ₂ − θ₁| ≤ ε₀`.

As the TASK requires, no proof is compiled before your approval.

**Request.** Root raw review / Core approval. Nothing proved is claimed, and the original theorem remains INCOMPLETE.

## Proof handoff (candidate `c92270d30`; envelope `coord/orchestrator/inbox/CL-ACTUAL-TYPE-II-REFINED-DEPTH-ONE-RELEVEL.json`)

Root's raw PASS / Core approval `93c98f996` is author-read and ACKed here. No proof was compiled before it.

The target and its full literal are proved with official Lean 4.35: `refinedRelevel_holds` (Core) and
`refinedRelevelFullLiteral_holds` (Literal). The geometry lemma `refined_geometry` is in Geometry. All receipts are
`-001`, exit 0 on the first attempt, under environment `391b081b…`, and the proof logs are empty.

**What is proved:**
- **The base.** ONE `relevelBase_holds` call, with the entire tuple.
- **Labels.** The exact eligible split, with an unsplit fallback for every other port. Empty pieces and an empty index
  are supported.
- **Geometry.** Compact, disjoint pieces that cover each coarse piece exactly, and open rooms inside the old depth-zero
  interiors.
- **The height.** The actual continuous `θ₂` has:
  - injective exits within `ε₀` of the SAME parent values;
  - the `8 ε₂` separation and the margin at depth `e.length + 4`;
  - support in the rooms, and `|θ₂ − θ₁| ≤ ε₀`.

**Audit (`AuditTypeIIRefinedDepthOneRelevel-001`, all gates PASS).**
- All 24 owned declarations pass std3 and safety.
- Both types are exactly the frozen types.
- `relevelBase_holds` is invoked exactly once.
- 15 consumption pairs are checked: the SAME `componentDescendant_holds` and `ramifiedComponent_holds`, plus
  `exists_exitLevels_near`, `exists_relevel_finset`, `exists_sep` and `common_margin`.
- Raw ↔ literal is reproved by `Iff.rfl` in the official audit.
- The frontier is 34 modules, and the closure has 88061 names and 1032 project modules.
- The axioms are only `propext`, `Classical.choice` and `Quot.sound`.

All 13 probe runs are archived, failures included. This is an author compile only; source integration and an
independent compile are root's.

Not claimed: flatness of `θ₂`, an all-depth refined index or limit, survival / contraction / singletons, hairs,
mapping cylinder, Casson, DET or Poincaré. The original theorem remains INCOMPLETE.
