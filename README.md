# Freedman's 4D Topological Poincaré Theorem in Lean 4

**English** | [中文](#中文说明)

> **Status (2026-12-08 08:00 UTC+8): the theorem is NOT yet proved.** The root file `poincare4d_modern/Poincare4DModern/Final/Poincare4DTopological.lean` still contains placeholders and does not compile. A conditional reduction or a compiled sub-theorem is never counted as the theorem.

## Goal

Formalize, in Lean 4.35.0 with Mathlib, Freedman's theorem: a topological 4-manifold homotopy equivalent to S⁴ is homeomorphic to S⁴. Only the three standard axioms `propext`, `Classical.choice`, `Quot.sound` are allowed; no `sorry`, no `admit`, no new axioms.

The active tree is `poincare4d_modern/`, organized along Behrens–Kalmár–Kim–Powell–Ray, *The Disc Embedding Theorem*. Earlier work (`formal435/`, `stable435/`, `research/`, `checkpoint/`, …) is kept as history and as a dependency.

## Progress

| Module | State | Basis |
|---|---|---|
| Outer pipeline: topological statement → puncture smoothing → controlled disc embedding | closed | independent closure check |
| Pillar 1B (`hP1B_v3`) | closed, unconditional | closure of 94,876 constants |
| Pillar 1A: frontier #2 (Whitney completion), #4, #5 | closed | independent closure check |
| Pillar 1A: frontier #3 (Stage 4 torus attachments), part Sub2.4 | closed (new, 2026-12-08) | closure of 72,032 constants |
| Pillar 1A: frontier #3, part Sub2.5 | **open** | reductions and obstruction theorems only |
| Root theorem `poincare_4d_topological` | **open** | root file has placeholders |

- The whole theorem is reduced to **one** unproved hypothesis, `SwRootWireSub25ClosedLocHalfwayAngularReserve` (all of Sub2.5). The reduction itself passes the closure check: `swRootWire_hP1A_v3_of_halfwayAngularSub25` (71,211 constants) followed by `poincare_4d_topological_of_one_pillar_hP1A_SwarmV13` (135,075 constants).
- Estimate: about **91%** on the strict ruler (only whole closed residuals count), about **94%** on a finer ruler; the executing swarm's own table reads 23 of 24 cells. The last cell is the hardest mathematics of the project, so a cell count overstates.
- Known difficulty: with the present intermediate interface (the `b_B` clearance fields of `V0Round1WitnessV3`), the planned finger-move construction (BKKPR Figs. 15.6 / 16.12) meets a formalized 4D linking obstruction. The route being tried weakens that field to a thin strip on the consumer side; it needs a parallel proof chain and is not yet verified.

## How we got here

1. **October 2026 — the first attempt, about 2.7 million lines.** The project began as a Codex/GPT-led effort with Claude and DeepSeek as proof engineers, building the proof bottom-up from explicit handle, Kirby-calculus and shrinking constructions. It grew to roughly 2.7 million lines of Lean (the owner's count) without reaching the theorem.
2. **2026-11-10 — Claude takes over as lead.** Claude introduced a strict ledger: frozen target statements, per-leaf acceptance gates, and progress counted only for gated leaves. On that ledger the honest figure was about 41%. Several frozen interfaces turned out to be false as typed. On 2026-11-25 the lead said it was not confident of finishing within a month, and the project was paused.
3. **2026-12-02 — Antigravity rewrites the project.** Google Antigravity (Gemini) rebuilt everything in a few hours as `poincare4d_modern`, about 200 thousand lines following the modern BKKPR exposition instead of the 1982 constructions. Claude's audit found it free of `sorry` where compiled, but conditional: the disc embedding theorem was a hypothesis (about 50% by the lead's count, against a self-reported 82%).
4. **2026-12-05/06 — restart with a swarm.** After OpenAI published its Lean library for smooth 4D sphere recognition (`openai/math`, vendored here), the owner restarted the work. An Antigravity swarm of parallel Gemini lanes, plus Codex CLI lanes, writes all the Lean. Claude stopped writing proofs and became lead and gatekeeper: direction notes every 30–60 minutes, independent closure checks, a compile-slot cap, the clean-rebuild script, snapshots. Named residual hypotheses went from 7 to 1.
5. **2026-12-07 — GPT joins as lead and red team.** GPT took over direction: it found over-strong or vacuous interfaces that the gates could not see, recompiled key endpoints itself and supplied reference lemmas (`Core/GPTLead29*.lean`). Claude now audits on request. The swarm keeps execution and scheduling.

## Process

1. **Freeze statements first.** Target statements and key interface files are frozen with their SHA-256 before proofs are written.
2. **Reduce top-down.** The root theorem is reduced to residual hypotheses; each closed residual yields a new end-to-end conditional theorem (`Final/Frontier_Swarm_V*.lean`).
3. **Accept by closure check, not by report.** From the target constant, walk every dependency and confirm: only the three standard axioms, no `sorryAx`, no unknown constant, no `unsafe`/`partial` definition. Results: `poincare4d_modern/coord_lead/W2/CLAUDE_GATE_RESULTS.md`.
4. **A closure check verifies derivations, not provability of hypotheses.** Five intermediate hypotheses, each universally quantified over an intermediate structure, were later found unprovable or vacuous and were replaced by witness chains on one concrete object. This was the main source of rework.
5. **Root gate.** When everything is closed, the whole dependency closure is rebuilt from source on a clean path and the root theorem is checked once more, together with its statement. The clean rebuild has started early: 3,163 modules built, 0 failures; the final list has about 3,840 modules.

## Multi-model collaboration

| Role | Who | What |
|---|---|---|
| Execution and scheduling | Google Antigravity swarm (Gemini 4 Neon lanes, with Codex CLI lanes) | writes all Lean proofs, splits tasks, compiles, keeps the state table `coord_lead/W2/SWARM_STATE.md` |
| Lead and review, 2026-12-06 to 12-07 | Claude | direction notes (`CLAUDE_LEAD_MSG_10…28.md`), independent closure checks, compile cap, clean rebuild, snapshots |
| Lead and red team, from 2026-12-07 | GPT | direction notes (`CLAUDE_LEAD_MSG_29…35.md`, old file name kept), interface review, independent recompilation, reference lemmas |
| Reused code | OpenAI `openai/math` | vendored at `poincare4d_modern/vendor/oai_smooth_sphere`; its tower types and `fill_tower_disk` are used through a bridge |

Rules: only the executing side writes formal proofs; leads write notes and verification probes; notes travel as files, picked up by the swarm's patrol and acknowledged in the state table; a claim counts when the closure check passes, whatever the tone of the report.

## Layout

- `poincare4d_modern/Poincare4DModern/` — sources of the modern route (`Core/`, `Final/`, `Outer/`, …)
- `poincare4d_modern/coord_lead/` — coordination records, closure-check tools and results, root-gate preparation
- `poincare4d_modern/vendor/` — vendored external code, origin kept
- other top-level directories — the earlier project and its checkpoints

Books and papers are not in the repository. Caches, toolchains, build products and credentials are not part of the source backup.

---

# 中文说明

> **状态（2026-12-08 08:00 北京时间）：原定理尚未证明完成。** 根文件仍有占位，不能编译。条件归约或编译通过的子定理都不等于原题完成。

## 目标

在 Lean 4.35.0 + Mathlib 上形式化 Freedman 定理：与 S⁴ 同伦等价的四维拓扑流形同胚于 S⁴。只允许 `propext`、`Classical.choice`、`Quot.sound` 三条标准公理，不允许 `sorry`、`admit` 或新增公理。当前主干是 `poincare4d_modern/`，按 BKKPR《The Disc Embedding Theorem》组织；旧工程全部保留。

## 当前进度

| 模块 | 状态 |
|---|---|
| 外层管线（拓扑陈述 → 去点光滑化 → 受控圆盘嵌入） | 已闭合 |
| Pillar 1B（`hP1B_v3`） | 已闭合（无条件） |
| Pillar 1A：frontier #2、#4、#5 | 已闭合 |
| Pillar 1A：frontier #3 的 Sub2.4 | 已闭合（12-08 新） |
| Pillar 1A：frontier #3 的 Sub2.5 | **未闭合** |
| 根定理 | **未闭合** |

整个定理已归约到**一个**未证假设 `SwRootWireSub25ClosedLocHalfwayAngularReserve`（即整个 Sub2.5）。严格口径约 **91%**，细口径约 **94%**，执行方自己的表为 23/24；最后一格是全题最难的部分。已知困难：按现有中间接口，计划中的手指推移构造遇到已形式化的四维环绕障碍，正在尝试把该接口字段削弱为薄带，尚未验证。

## 过程

1. **2026 年 10 月：最初约 270 万行。** 由 Codex/GPT 主导，Claude、DeepSeek 作为证明工程师，自底向上按环柄、Kirby 演算和收缩构造来写，累计约 270 万行 Lean（所有者统计），没有到达定理。
2. **11 月 10 日：Claude 接手主控。** 引入严格账本：冻结陈述、逐叶验收、只算过闸的叶子。按这个账本真实进度约 41%，并发现数个冻结接口按类型是假的。11 月 25 日主控表示没有把握一个月内完成，项目暂停。
3. **12 月 2 日：Antigravity 重写。** Google Antigravity（Gemini）几小时内按现代 BKKPR 路线重建为 `poincare4d_modern`，约 20 万行。Claude 审计：已编译部分无 `sorry`，但结论是条件的，圆盘嵌入定理仍是假设（主控估计约 50%，其自报 82%）。
4. **12 月 5–6 日：蜂群重启。** OpenAI 公开光滑四维球面识别的 Lean 库后，所有者重启项目。Antigravity 蜂群（多条 Gemini 车道加 Codex CLI 车道）写全部 Lean；Claude 不再写证明，改做主控和验收：每 30–60 分钟给方向意见、独立闭包检查、编译并发上限、干净重建、快照。残项从 7 个降到 1 个。
5. **12 月 7 日：GPT 加入做主控和红队。** GPT 接手方向，发现闸门查不出的过强或空真接口，独立复编关键端点，并提供参考引理。Claude 改为按需审计。执行与调度仍在蜂群。

## 验收与协作规则

- 先冻结陈述并记录 SHA-256，再写证明；自顶向下归约，每闭合一个残项发布一个端到端条件定理。
- 验收靠闭包检查：从目标常量遍历全部依赖，确认只用三条标准公理、不经过 `sorryAx`、无未知常量、无 `unsafe`/`partial`。闭包检查只查推导，不查假设能否证出；有五个中间假设后来被判定不可证或空真，这是主要返工来源。
- 全部闭合后做根闸门：从源码在干净路径重建整个依赖闭包（已建 3,163 个模块，0 失败；最终约 3,840 个），再做一次总检查。
- 正式证明只由执行方写；主控只写意见文件和验证探针；意见以文件传递，由蜂群巡检读取并在状态表回执；结论以闭包检查为准。

---

## Earlier note (2026-11-07 and before, kept verbatim) / 历史说明（原文保留）

2026-11-07 最新成果及两周比较见[当前报告](docs/PROGRESS-20261107-CURRENT.md)。

新增一组、6份正式编译的 Lean 源码：受原标记环面保护的一次帽盘指移，精确删除一个混合交对并记录新双点。旧成果和检查点全部保留。完整原定理未证明，全新检出的完整构建尚未验证。见[本次清单](checkpoint/20261107-verified-protected-cap-finger/MANIFEST.json)。

# Freedman 4D Topological Poincaré — private source checkpoint

这是当前 Lean 研究工程的私有备份，包含 Codex、Claude、DeepSeek 的已提交成果、各工作树未提交源码、历史导出版本、审计和依赖来源。**原始四维拓扑庞加莱定理的完整 Lean 形式化尚未完成。**

本次备份没有把草稿、条件归约或“编译通过”提升为原题完成；各模块状态以自己的证明、编译、公理与数学审查记录为准。

- [本次清单与来源](checkpoint/MANIFEST.json)
- [各工作树差异源码和逐文件校验](checkpoint/worktrees/)
- [恢复说明](checkpoint/RESTORE.md)
- [最新详细进展](docs/PROGRESS_20261020_POST_WHITNEY_AUDIT.md)
- [Whitney / DET 接口审计](research/audit_whitney_20261020/REPORT.md)

根目录保留 integration 工作树的快照。`checkpoint/worktrees/` 保存其他工作树相对 integration 的差异；清单所列的 `checkpoint/...` 分支保留每个工作树的完整原始路径。旧本地分支、原 Git 历史及作者未提交修改均未被覆盖。

备份采用逐文件稳定读取，记录捕获时间和校验值；各作者继续研究，因此它不是跨所有工作树的单一瞬间快照。缓存、工具链及凭据不属于源码备份。参考库源码包含时保留其来源，不计为本项目自产成果。
