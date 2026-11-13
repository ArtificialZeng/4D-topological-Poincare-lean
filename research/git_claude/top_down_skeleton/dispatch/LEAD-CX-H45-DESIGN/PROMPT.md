# LEAD-CX-H45-DESIGN (lead: Claude, 2026-11-14): finish the §10 H4/H5 design from an interrupted draft

You are Codex, a design author and proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run,
NO sandbox; boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

A Claude (Fable 5.2) design session in the scope below was cut off by an API outage after drafting `source/H45Target.lean` (probe run 006
exit 0, NOT official, NOT frozen), `source/H45Assembly.lean`, `source/H45Sanity.lean` and a short `HANDOFF.md`; no `SPEC.md`. You finish
the job with the SAME brief (below). Treat the draft as a proposal: keep what is right, fix what is not, and say in `SPEC.md` §0 what you
changed and why. Additional boundary for you: HARD OUTPUT CAP 8 KB per tool output (`grep -n`/`sed -n` ≤ 60 lines; never `cat` whole
Lean files); strikes count official builds only; probe first; an unresolved step is a reason to TRY.

The original brief follows verbatim.

---
# LEAD-CL-H45-DESIGN (lead: Claude Opus 5.5, 2026-11-14): §10 H4 (threaded 2-handles, chosen charts, same-track return) and H5 (the Whitney action) — design and statement freeze

You are Claude (Fable 5.2), a design author under the lead of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture (Freedman 1982, §10, F:3874–3900: "Through each Whitney tower thread a topological 2-handle (by Theorems 5.1
and 1.1) … slide them along gradient lines … back into the level in which their containing tower was first constructed … the usual formula
… produce Whitney tricks … an ambient topological isotopy ℓ of descending 3-manifolds"). Non-interactive run: nobody answers questions; when
blocked, write `HANDOFF.md` and stop. Critical path: H1 → H2 → H3 → **H4 → H5** → H6 → H7.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h45_design`. Everything else is read-only. No Git commands that
  change state, no installs, no network, no environment edits, no sub-agents, no other sessions.
- Lean only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe). Environment
  prepared by the lead (H3 design environment): `dev/probe/Imp.lean` imports `H3TargetR3`, `H3AssemblyR3`, `Section10SkeletonTargetR3`,
  `ThreadingChartTarget`, `ThreadingReturnTarget`, `PostPassTowerTarget`, `RequestBridgeTarget`, `OneChunkTarget` (run 003 exit 0). Caps
  240 s / 8 GiB. Prefix modules with `H45`. Only receipts in `build/`. Tool outputs ≤ 8 KB.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. Audits walk the constant closure and throw on unknown constants. `HANDOFF.md` FIRST and after every deliverable. Three strikes
  per module. Never edit a frozen file of another scope; owner edits are written as `OWNER_EDITS_H45.md`, not applied.
- Freedman text: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` (`grep -n`).
- The original theorem is INCOMPLETE. DESIGN task: definitions, frozen statements, honest instances, a proof DAG, bounded proofs.

## Where it stands (read in this order; only what you need)
1. §10 map `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_skeleton_r3/MAP.md` rows H4, H5 (l. 18–19, 42–52) and the skeleton
   `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/lead_section10_skeleton/source/Section10SkeletonTargetR3.lean` (`H4TargetR3` l. ~57,
   `ReturnedFamilyR3`, `H5TargetR3` l. ~61, `WhitneyActionR3`, `PrescribedMotionR3`).
2. H3 revision 3 (accepted, under independent review now): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h3_design`
   `SPEC_R3.md`, `OWNER_EDITS_R3.md` (what H4/H5 must carry: the K⁻ request family, `MinusReturned`, one move per tower, the concatenated
   `Bmove`), `source/H3TargetR3.lean` (`H3StatementR3`, `OneMoveActionR3`, `FlowExportR3`).
3. The threading contract `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_threading_contract` (`ThreadingChartTarget`,
   `ThreadingReturnTarget`, `ThreadingTransport`: the interface to Theorem 5.1's topological 2-handles) and the request bridge
   `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_request_bridge` (`RequestBridgeTarget`, `PostPassTowerTarget`,
   `RequestTransport`).
4. H6 `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk` (`OneChunkTarget`: `oneChunkExchangeTarget` consumes
   `WhitneyActionR3`; the H2 port `H2R5PortOneChunk.movedAscending` moves the K⁻ columns by `Bmove (i+1)`).
5. Find where Theorem 5.1 / Theorem 1.1 are stated for consumers (grep `theorem51`, `Theorem51`, `ThreadedHandle`, `topological2Handle` in the
   threading contract and the unified environment); H4 must consume EXACTLY that interface, never a restated stronger one.

## Lead decisions (binding unless you prove one wrong with F: lines and a COMPILED check)
- One Whitney move per tower of `N¹_{i+1}`, performed by the 2-handle returned from the K⁻_{i+1} copy; for the towers of `B_0` (no K⁻ copy) by the
  K⁺ copy. Never two formulas on one Whitney pair.
- `Bmove` = Casson isotopy on `[0, 1/2]`, Whitney motion on `[1/2, 1]`; the coordinate action is stated on the Whitney part only.
- H4 does not construct the request family `J` (H3d/bridge do); H4 produces, for every request, the threaded handle (from Theorem 5.1), its
  slide back along the flow `F.flow` of `FlowExportR3` to the level where its tower was built, the chosen chart, and the protected return tube.

## Deliverables (in order; `HANDOFF.md` after each)
1. `SPEC.md`: H4 and H5 step by step in Freedman (page/line): the threading by Theorems 5.1/1.1, the slide along gradient lines, the chart/
   standardness data, the return tubes and their protection, the Whitney formula on the returned chart, the ambient isotopy ℓ and its support
   (`offB`, `delta`), what the skeleton R3 records already say, what is missing, what is a conclusion in disguise.
2. Freeze `H45Target.lean` (official compile, `STATEMENT_FREEZE.sha256`): H4 and H5 statements over the SAME H3 R3 package and flow export (no
   arbitrary input class), outputs exactly as H6's exchange port consumes them; split into bounded sub-targets with assembly reductions to the
   skeleton's `H4TargetR3`/`H5TargetR3` (or to their owner-edited shapes: then say so and write the edit). Sanity (`H45Sanity.lean`): trivial honest
   instance (no towers), one false variant rejected (e.g. two formulas on one pair), COMPILED.
3. Prove the assembly reductions if each is ≤ ~500 lines; `PROOF_DAG.md` to leaves with sizes, existing lemma names, weaker-prover suitability.
4. `OWNER_EDITS_H45.md`, throwing audit `H45Audit`, `REPORT.md`, `HANDOFF.md`. Final message: status per deliverable, official exit codes,
   `HANDOFF.md` path.
