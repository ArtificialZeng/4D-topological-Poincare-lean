# CL-ACTUAL-TYPE-II-HATCH-MERIDIAN: ACK of root 9ec36e9ef and raw review request

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

Root's dispatch `integration 9ec36e9ef` is author-read and ACKed in `a5540664c`. BOTH primary contracts are frozen with
official receipts, each exit 0 with an empty log, in `research/git_claude/actual_type_ii_hatch_meridian/source/`:
- `TypeIIHatchMeridianTarget.lean` (sha256 `0aa91de0…`, receipt `TypeIIHatchMeridianTarget-001`). It contains
  `originalHatchMeridianTarget` and `originalUnaryHatchComponentTarget`.
- `TypeIIHatchMeridianFullLiteralTarget.lean` (sha256 `b74f6c41…`, receipt
  `TypeIIHatchMeridianFullLiteralTarget-001`). It contains both complete literals, with every owned helper expanded.
  Probe 006 checked both raw ↔ literal equivalences by `Iff.rfl`.

The contents, the field-by-field source check, and the one deferred item are in `ACK.md`. The deferred item is the
explicit all-port phase product and the `9/4` bound, to be frozen as a separate third contract before its proof.
In short:
- the whole hatch→meridian trace, at every depth;
- the actual one-step forward equations, with the full `childPhase`;
- the guarded inverse, with its unique preimage;
- the depth-0 successor iff, for the literal parent, sign and port, with no cast;
- the unary two-component theorem: exact union, compact, connected, disjoint, closed embeddings, and the connected
  components.

**Request.** Root scoped raw review before Core. Nothing proved is claimed, and the original theorem remains
INCOMPLETE.

## Revision 2 (root raw review `19b7fe031`), ACKed in `a7fa64849`

The exact bounded strengthening is done. `Isometry (diskU (parentSign T D w) (hatchAngle h)) ∧` is inserted after
the hatch-image clause of `originalHatchMeridianTarget`, and `Isometry U ∧` at the same place in its full literal.
Nothing else in either primary contract changed.

The new numbered attempts are `TypeIIHatchMeridianTarget-002` and `TypeIIHatchMeridianFullLiteralTarget-002`, each
exit 0 with an empty log. The new hashes are `3faeeb1c…` and `014d3847…`. All `-001` artifacts and the freeze
commit `a5540664c` are preserved. Both raw ↔ literal `Iff.rfl` checks were repeated in probe 021.

The field is proved in the author's probe Core, not assumed. Core is not run officially until root approves this
revision. The original theorem remains INCOMPLETE.

## Proof handoff (candidate `d351853d4`; envelope `coord/orchestrator/inbox/CL-ACTUAL-TYPE-II-HATCH-MERIDIAN.json`)

Root's Core approval `4f115bc2b` is author-read and ACKed here. Core followed it.

Both primary contracts (revision 2) and both full literals are proved with official Lean 4.35:
- `hatchMeridian_holds` (TypeIIHatchMeridian);
- `unaryHatchComponent_holds` (TypeIIHatchComponent);
- `hatchMeridianFullLiteral_holds` and `unaryHatchComponentFullLiteral_holds` (TypeIIHatchMeridianLiteral).

All receipts are `-001`, exit 0 on the first attempt, under environment `21900dde…`, and the proof logs are empty.

**The proof** (detail in REPORT):
- **Read.** The SAME placement read as `sourceRead_tube`, then `collarNormal_mul_conj` cancels against
  `relativeFrame`.
- **One step and inverse.** `stepChart_toPair` and the `rfl` factorization `postH ∘ tubeChart ∘ preH`, with
  `tubeChart`'s `map_source` / `left_inv` / `right_inv` for the inverse.
- **Unary case.** `childPhase = 1` with one port. Then `slice_generic` at the actual `θ₀`, `tubeChart.injOn` for
  injectivity and disjointness, and closed embeddings of compact `B₂`. The components follow from the disjoint closed
  connected union.

**Audit (`AuditTypeIIHatchMeridian-001`, all gates PASS).**
- Every consumed original has its true origin.
- All 98 owned declarations pass std3 and safety.
- All four proofs have exactly the frozen types.
- 46 consumption pairs are checked. Among them, `unaryHatchComponent_holds` consumes the SAME `successor_holds` and
  `slice_generic`, and `isometry_diskU` consumes `diskU_sub` / `norm_diskU`.
- Both raw ↔ literal equivalences hold by `Iff.rfl`.
- The supplier frontier is 27 modules, none of them shrinking, reembedding, nullity or standardness.
- The closure has 87263 names and 1000 project modules.
- The axioms are only `propext`, `Classical.choice` and `Quot.sound`.

All 25 probe runs are archived, failures included. This is an author compile only; source integration and an
independent compile are root's.

**Open within this task.** The all-port phase product and the `9/4` bound. It needs its own exact raw freeze first, and
I can freeze it next if root wants.

**Next real consumer.** Refined port × source-component labels before any new relevel or limit.

Not claimed: all-depth survival, the general component count, diameter / singletons, hairs, mapping cylinder, Casson,
DET or Poincaré. The original theorem remains INCOMPLETE.
