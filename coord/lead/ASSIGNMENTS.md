# Leader assignments (Claude lead) — live table

Authority: coord/LEADERSHIP.json (human transfer 2026-10-22). Each row names the real consumer.
Status values are ASSIGNED, RUNNING, AUTHOR_COMPILED, ACCEPTED and BLOCKED. No percentages are used.

Author column, exact identities:
- "Codex CLI #1" is the `codex exec` session 01a15ff2… working in C.
- "Codex CLI #2" is session 01a16008… working in /Users/zeng/Lean4D-worktrees/codex-2.
- "Codex desktop" is the ChatGPT-app Codex thread.

The CLI sandboxes cannot write .git. The leader commits their scopes and names the author in the commit message.

| ID | Author | Scope | Goal | Real consumer | Status |
|---|---|---|---|---|---|
| LEAD-001 | Codex CLI #1 | C/research/git_codex/native_cancel_pball_middle | Whole closed p-ball → middle with one ρs (ref CancelFlow.lean:2127) | native reaches_bottom leaf (ref CancelFlowExit:1060) | ACCEPTED-AUTHOR 7edd24b96 (Main001 + Gate001 ALL7 PASS) |
| LEAD-002 | Claude | L/research/git_claude/native_qregion_first_face | qRegion designated-face first hit (ref CancelFlowQ2:121–170) | LEAD-004 q positive face | ACCEPTED-AUTHOR b362b82dd (Main004 + Audit001 PASS) |
| LEAD-003 | DeepSeek CLI (deepseek-4) | D/research/git_deepseek/DS-202-native-qhi-face-sign | Pointwise: 2δ<uB and uB ≤ σ·uq on the hi₁ level of literal Q coordinates | LEAD-004 Final (ref CancelFlowQ2 two_δ_lt_uB / hi₁_face) | ACCEPTED-AUTHOR fe7b3ff06 (Main002 + Audit001 PASS) |
| LEAD-004 | Codex CLI #2 | codex-2/research/git_codex/native_cancel_qpositive_face | q positive-region face exit with middle entry (ref CancelFlowQ2:171–247) | native reaches_bottom leaf (ref CancelFlowExit:1087) | ACCEPTED-AUTHOR e254d13c1 (Final consumes DS-202; Audit002 ALL38 PASS) |
| LEAD-005 | Codex desktop | codex-desk/research/git_codex/native_cancel_modification | Freeze native reaches_bottom/top and the modification consumer; prove the modification from them (ref CancelFunction.lean:226–744); reaches_top; leaf DAG of reaches_bottom | native cancel-pair strip (ref CancelPair.lean:33) → low-index removal | RUNNING (Targets frozen a18321ca7 on agent/codex-desk) |
| LEAD-006 | Codex CLI #1 | C/research/git_codex/native_cancel_crossing_region | Crossing region: Lyapunov antitone + exit-set first hit, ρs-parametrized (ref CancelFlowExit.lean:28–1000) | native reaches_bottom leaves (ref CancelFlowExit:1009/1066) | RUNNING |

Not assigned this round, though they remain genuine obligations:
- Casson standardness/design/shrinking;
- Whitney/DET (first leaf: W02 actual middle level as a 4D environment, I/research/audit_whitney_20261020);
- geometric 2/3 cancellation;
- proper product.

The DeepSeek Harness desktop is a retired writer (a6a8479e3).
