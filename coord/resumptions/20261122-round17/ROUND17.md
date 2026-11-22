# Round 17 — the project is RESUMED (2026-11-22), lead: Claude

**`poincare_4d_topological` is INCOMPLETE.** This file records the restart; the state before it is
`coord/resumptions/20261121-checkpoint/CHECKPOINT.md`.

## The human's instruction (2026-11-22 about 14:00Z, verbatim)

> 再尝试开启该项目， 你作为主控leader，主要给agy定方向，写好边界条件，开5个agy --dangerously-skip-permissions 帮你。
> agy的模型选opus 5.5 思考high最高档

Carried out: five Antigravity CLI sessions, `agy --dangerously-skip-permissions --model claude-opus-5-5-high --effort high`
(the top level the CLI lists for Claude Opus 5.5; smoke test passed 14:05Z). No Codex session. The lead writes no Lean:
it sets direction, boundary conditions, gates and records. Launcher: `dispatch/tools/launch_agy.sh` (default model changed).

## Direction of the round (the lead's decisions)

1. Close H1 first — the only frame near completion (three open leaves): one session per leaf.
2. Settle the H2 layout. DECISION on checkpoint §7.3: the index-zero fit is certified (`bottomExtra = none`) as layout
   revision R2 in the SUPPLIER; reason: `designedFit` is `Classical.choice` of a type that admits a singular witness
   (`zero_fit_allows_singular_away_slab`), so regularity of the opaque choice is unprovable. R2 counts as adopted only when
   `a2_on_jointR2` is re-proved on it.
3. Replace the unverified ledger rows (5–7, 4, 12–13: 38% of the weight) by an audit that states the residual of each row
   exactly, against the master frame.
4. Checkpoint §7.5: `LinkedHalfCutUpdateLeaf` and `I4Stage2ControlledGeneratorStep` are ATTACKED before they are proved; for
   I4 Stage 2 the frozen target is `I4Stage2ArchFreeR23`, the residue is only a route, and the route (interior site /
   basis change / half two-handle step) is decided by compiled evidence.
5. Deferred to the next wave (no session yet): A9 inhabitant of `Row3GeometryR32` (the pinned stage is another opaque
   choice — strengthen `smoothStageTarget` with the seam charts), row 10 statements R4.4, H3 R5, B2 revision R3c, rows
   3–4 B8 chain, H6–H7.

## Boundary conditions

`claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md` (binding for every worker): write only in the own
scope; accepted modules are never edited or rebuilt; no state-changing Git, no network, no sub-agents; the soundness rules
(attack before proving, non-vacuity on the actual object and every case, one canonical witness, opaque choices, revisions
with re-proved consumers, the four honest classes PROVED / REDUCED / REFUTED / NOT BUILT, open-leaf counts instead of
percentages); one Lean process per session; what the gate checks.

## Lanes (all started 2026-11-22T14:15Z; time box 120 minutes each)

| Task | Worktree, scope (`research/git_codex/…`) | Target (gate roots) | Conversation |
|---|---|---|---|
| LEAD-R17-H1-I3 | `codex-2`, `lead_r17_h1_i3` (prefix `I3V`) | attack `I3U.LinkedHalfCutUpdateLeaf`; `I3V.linkedHalfCutUpdateLeaf_holds`, `I3V.i3GeometryW_holds` | `cb80e31d-6454-4532-ac86-727c7d3e0be3` |
| LEAD-R17-H1-I4S1 | `codex-4`, `lead_r17_h1_i4_stage1` (prefix `I4D`) | `I4C.i4Stage1ArchFree_holds`; `I4C.i4GeometryWR22_of_stage2_R23` (five unbuilt drafts of the last round are the plan) | `f3045d8f-8644-42d5-8fea-2ccffd5a3fee` |
| LEAD-R17-H1-I4S2 | `codex-4`, `lead_r17_h1_i4_stage2` (prefix `I4T`) | attack `I4S.I4Stage2ControlledGeneratorStep`; `I4T.i4Stage2ArchFreeR23_holds` | `2f9cc884-6bf7-4bab-9108-d0fb62abde8d` (second start 14:17Z; the first returned "empty conversation id") |
| LEAD-R17-H2-FIT | `codex-3`, `lead_r17_h2_fit` (prefix `H2N`) | `H2N.designedFitR2`, R2 layout, `H2N.a2_on_jointR2`; then A3 on the R2 layout | `ac7c5dd2-f933-47c4-8277-31f09a9aa067` |
| LEAD-R17-AUDIT | `claude-q`, `lead_r17_residual_audit` (prefix `RAU`) | `RESIDUALS.md`, `COUNTS.md`, compiled gap statements for rows 5–7, 4, 12–13 | `103dbfbf-cc4f-4d86-804a-06baa5ba045e` |

Briefs: `dispatch/LEAD-R17-*/PROMPT.md`. The five scopes were created by the lead with `mkscope_from.py`; an import probe
of each passed before the launch (`dev/probe/LeadImport.lean`, run 001 in every scope).

## Reporting rule of this round (lesson of the pause)

The headline is the count of open leaves and the list of gated, unconditional, non-vacuous theorems. A run that only reduces
is reported as "reduced". No percentage is raised without a gated theorem behind it; the ledger stays at the checkpoint's
"about 59%" until the audit lane and gated closures give a basis for a different number.

## Update 14:48Z — quota, model switch, first gates

- The five Opus 5.5 high sessions were cut by the provider at 14:35Z ("Individual quota reached … Resets in 4h30m") after
  17–19 minutes. The human, 14:40Z, verbatim: "额度上限到了赶紧全部换Neon 思考 Extra high模式". All lanes continue on
  `gemini-4-neon-xhigh` (`--effort xhigh`) in fresh sessions with continuation briefs `PROMPT2.md`.
- Gated from the Opus sessions: AcceptR17I4Stage1 (H1 I4 Stage 1 CLOSED, exact frozen type), AcceptR17I4ModuloStage2,
  AcceptR17H2LayoutR2 (layout revision R2 with `a2_on_jointR2`; ADOPTED by the lead as the canonical H2 layout).
- H1 open leaves: 2 (`I3U.LinkedHalfCutUpdateLeaf`, `I4Stage2ArchFreeR23`).

| Task (second run) | Worktree, scope | Model | Conversation |
|---|---|---|---|
| LEAD-R17-H1-I3 / PROMPT2 | `codex-2`, `lead_r17_h1_i3` | gemini-4-neon-xhigh | `b30b3fc5-96d6-414b-b8ee-7e0d4ed49f2b` |
| LEAD-R17-H1-I4S2 / PROMPT2 | `codex-4`, `lead_r17_h1_i4_stage2` | gemini-4-neon-xhigh | `18e344e2-971d-4eda-9e32-8d2d08db7727` |
| LEAD-R17-H2-FIT / PROMPT2 | `codex-3`, `lead_r17_h2_fit/t4` (A3 on R2) | gemini-4-neon-xhigh | `6b6879ca-8f25-431e-8202-e2c1cc994ac9` |
| LEAD-R17-AUDIT / PROMPT2 | `claude-q`, `lead_r17_residual_audit` | gemini-4-neon-xhigh | `33a2b0b1-0b30-4266-998a-a14223882bae` |
| LEAD-R17-A9 / PROMPT (new lane, slot of the closed I4 Stage 1) | `codex-4`, `lead_r17_a9` (prefix `A9Y`) | gemini-4-neon-xhigh | `4238b47e-57ad-4520-9b06-2dad76654e36` |

Opus 5.5 high stays available for short bursts: the window is about 95 session-minutes per reset (next reset about 19:05Z);
`AGY_MODEL=claude-opus-5-5-high tools/launch_agy.sh …`. Whether to spend it is the human's call.
