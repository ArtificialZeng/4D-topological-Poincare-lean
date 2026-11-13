# LEAD-CL-H3-DESIGN, revision 3 (lead: Claude Opus 5.5, 2026-11-13): the re-review's RR1–RR5 with the lead's decisions

Same role, scope (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design`), rules and prefix (`H3`) as before. `HANDOFF.md`
FIRST and after every deliverable. Do NOT edit `H3Target.lean` or `H3TargetR2.lean` (frozen, accepted): write `H3TargetR3.lean` and keep the
old files. Tool outputs ≤ 8 KB. Do not re-read what you already know; read only what the items below need.

The independent re-review (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h3/REVIEW_R2.md`, compiled checks in that
scope's `source/RevH3CheckR2.lean`) is **MAJOR, narrower**: R2/R6/R8 resolved; your parity reading (R7) is right; `h3_assemblyR2` may stay
accepted; but F-FLOW, the re-freeze of `exchangedChainTarget` and the Q4 decisions come first. Read its §Q1, §Q2, §Q4 and "Required changes".

## Lead decisions (binding unless you prove, with F: line numbers and a COMPILED check, that one is wrong — then freeze the alternative
## and say so in `SPEC_R3.md` §0; never freeze two Whitney formulas on one Whitney pair)
- **D-RR1 (flow).** The flow is not H3's free data. Freeze in YOUR scope an interface `H3.FlowExportR3` (what H3 needs from H2): a global
  gradient-like flow of `W` for the global Morse function assembled from the chunk Morse functions (compatible with
  `chunkMorseProvenanceTargetR21` on `W`, not on the canonical triad), with `EvenConvention` as a FIELD of the export. Every H3 target takes
  `F : FlowExportR3 …` as a parameter, and H3a's certificate is required to use `F.flow` (no separate flow field). H2's owner will
  supply the export later (record the exact owner edit). COMPILED sanity: the zero-flow trick of the re-review (`evenConvention_zeroFlow`)
  no longer yields a certificate.
- **D-RR2.** Re-freeze `exchangedChainTarget` as RR2 says: blocks derived from a frozen cellular complex of `(W, V)` in flow-direction
  indices (transposed for even `i`), `Identified` as a lemma about `F.flow` (not a field), `Excision` derived from acyclicity plus the
  chunk-face homology hypotheses. Search for an existing cellular/handle chain complex of `(W, V)` before defining one.
- **D-RR3.** Add the missing disjointness (RR3) as explicit fields: tower copies pairwise disjoint and off the honest ascending `A`'s;
  pushed collars off the `D`'s, the X towers and the X shadows. Put shadows into the K cores only if Freedman does (cite).
- **D-RR4a (one move per tower).** ONE Whitney move per tower of `N¹_{i+1}`, performed by the 2-handle returned from the **K⁻_{i+1}** copy
  (F:3886, ℓ is an isotopy of descending 3-manifolds; consistent with H6's `movedAscending`, which already moves the K⁻ columns by
  `Bmove (i+1)`). The K⁺_{i+1}-returned handle carries NO second formula; for the K⁺_{i+1} columns of `M¹_{i+1}` freeze a separate field
  stating that their moved position is the flow transport (by `F.flow`) of the same isotopy. COMPILED: the one-move H5 action is satisfiable
  on the trivial instance (no towers) and `two_returns_same_tower` no longer forces two formulas.
- **D-RR4b (Casson).** `Bmove` is the concatenation: Casson isotopy on times `[0, 1/2]`, Whitney motion on `[1/2, 1]` (reparametrised);
  `Bcoordinate_action` is stated only on the Whitney part, relative to the post-Casson (time `1/2`) sheets.
- **D-RR5.** Add the leaf "collar shrink" for the tower supplier to `PROOF_DAG.md`.

## Deliverables (in order; `HANDOFF.md` after each)
1. `SPEC_R3.md`: §0 decisions applied (or overridden with evidence), then each RR item: what changed, F: lines.
2. `H3TargetR3.lean` (official compile, `STATEMENT_FREEZE_R3.sha256`), `H3AssemblyR3.lean` (re-prove the assembly for R3; ≤ 500 lines),
   `H3SanityR3.lean` (the COMPILED checks above, plus one false variant rejected).
3. `OWNER_EDITS_R3.md`: the exact edits for H2 (flow export, oriented signs), the request bridge (K⁻ family in `RequestFamilyR3`/`H4TargetR3`),
   H4 (return `MinusReturned`), H5 (one move per tower, the concatenated `Bmove`), H6 (expected: none — confirm). Each with the target name
   and the field to add.
4. `PROOF_DAG.md` update (leaves, sizes, weaker-prover suitability), throwing audit `H3AuditR3`, `REPORT.md`, `HANDOFF.md`.
Final message: status per deliverable, official exit codes, any overridden decision, `HANDOFF.md` path.
