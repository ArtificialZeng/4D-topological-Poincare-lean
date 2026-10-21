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
| LEAD-005 | Codex desktop | codex-desk/research/git_codex/native_cancel_modification | Freeze native reaches_bottom/top and the modification consumer; prove the modification from them (ref CancelFunction.lean:226–744); reaches_top; leaf DAG of reaches_bottom | native cancel-pair strip (ref CancelPair.lean:33) → low-index removal | ACCEPTED-AUTHOR 7ffdb62ab (modification from ONE raw bottom Prop; top from bottom; bottom DAG; ALL224) — continues as LEAD-015 |
| LEAD-006 | Codex CLI #1 | C/research/git_codex/native_cancel_crossing_region | Crossing region: Lyapunov antitone + exit-set first hit, ρs-parametrized (ref CancelFlowExit.lean:28–1000) | native reaches_bottom leaves (ref CancelFlowExit:1009/1066) | RUNNING |
| LEAD-008 | Codex CLI #2 | codex-2/research/git_codex/native_cancel_qside_bottom | q-side remainder: face→bottom, q negative region, q axis, perturbation cases (ref CancelFlowQ2:244–643, 707–737) | native reaches_bottom leaves (ref CancelFlowExit:1087–1174) | ACCEPTED-AUTHOR 81a047a0b (Core/Final/Audit001; support-case Final waits for DS-203) |
| LEAD-009 | DeepSeek CLI (deepseek-4) | D/research/git_deepseek/DS-203-native-tube-high-qpositive | Pointwise: actual closed middle tube above hi₁ ⊆ literal q positive region (ref CancelFlowQ2:644–706) | LEAD-006 (middle at hi₁), LEAD-008 (perturbation cases) | RUNNING (packet b29453896) |
| LEAD-010 | Codex CLI #3 | codex-3/research/git_codex/det_lane_plan (+ first-leaf scope) | DET/Whitney lane: consumer-first plan to the same-W proper product (W02–W12, PRT 2025), DET↔Casson interface Prop, first leaf | outer endpoint poincare_of_actual_bare_proper_product | ACCEPTED-AUTHOR 6985f7782 (PLAN.md + W02 ActualDETLevelComponent ALL22) — continues as LEAD-014 |
| LEAD-011 | Claude (fork) | L/research/git_claude/casson_lane_plan (+ first-leaf scope) | Casson standardness lane: consumer-first plan (shrinkability, design completion, arbitrary Casson standardness), first leaf | LEAD-010 DET↔Casson interface | RUNNING — re-staffed 05:03 by a new Claude session `casson-lane` (previous fork lost with the old leader session; frozen target c1fbf9c86 kept) |
| LEAD-012 | Claude (leader) | claude-lead/research/git_claude/native_reach_bottom_assembly | native reaches_bottom assembly (ref CancelFlowExit.lean:1003–1203) from frozen leaves LEAD-006/008/DS-203 + proved p/q producers | LEAD-005 nativeReachBottomTarget → modification Final | SUPERSEDED by LEAD-015 (single bottom assembler); frozen NativeSupportOrBottomTarget 923b957cb is an input |
| LEAD-013 | Codex CLI #2 | codex-2/research/git_codex/normalization_lane_plan + native_cancel_pair_strip | N lane plan (proper 2/3 normalization) + first leaf: native cancel-pair strip from LEAD-005 modification (ref CancelPair.lean:33) | DET node N → V/A | RUNNING (run LEAD-013-20261021T205948Z) |
| LEAD-014 | Codex CLI #3 | codex-3/research/git_codex/<leaf> | DET lane next leaf after W02 (T local Whitney disk, C cancellation core, or G) | DET nodes T/C/G | RUNNING (run LEAD-014-20261021T205948Z) |
| LEAD-015 | Codex desktop | codex-desk/research/git_codex/native_cancel_modification (+ new) | Unconditional native reaches_bottom, then unconditional modification Final | native cancel-pair strip (LEAD-013) | ASSIGNED f1714cf87 |
| CL-Q-CORE | Claude (leader, own lane) | claude-q/research/git_claude/proper_exhaustion_product | DET node Q core (W12): compatible stage homeomorphisms of exhaustions ⇒ Nonempty (CappedCylinder U ≃ₜ P × unitInterval) | outer endpoint product binder | RUNNING |

Deep lanes are now open: LEAD-010 (DET/Whitney, 2/3 cancellation, proper product plan) and LEAD-011 (Casson standardness).
Their PLAN.md files define the next dispatchable leaves.

The DeepSeek Harness desktop is a retired writer (a6a8479e3).

Leader session note (2026-10-22 ~05:05): the leader session was lost at a human re-login; the leader role continues in the original desktop Claude session (author of ebb4c70ef/8894c0912/a1b98ab5f/d89311f5c/b27016566). Its claim file is coord/lead/claims/CLAUDE-ORIGINAL-SESSION-20261022.md.
