# Claude 贡献与资源评估（只读快照）

检查时间：2026-10-19，Asia/Kuala_Lumpur。integration 快照 `4dc9143e65b8a1969f6e97fbcce47cb04b421cc2`，state.updated_at `2026-10-18T20:25:31.482968+00:00`。
本次只读源码、Git、已有编译/集成收据、选定状态字段及进程元数据；未运行模型、Lean、GUI或调度操作。这里区分作者执行记录与本次语义盘点，没有新增验收。

**结论：Claude 已交付实质收缩几何和可复用判据，但 design 的实际实例、Casson 标准性与 DET 仍未关闭。** 最近产出不只是陈述包装；同时，不能把模型中的解缠映射等同于原 Casson handle 的实际几何。

## 已集成的贡献

| 精确候选 commit | 实际数学范围 | 保留的边界 |
|---|---|---|
| `41d36531cb04d9ea60978fd9f4761e921e773585`，`de71909965a30b9a722ba1af704783727949aa45` | compact Bing shrinking criterion 及相对版本 | 不是完整非紧 proper/majorant 定理；实际分解仍须满足收缩条件 |
| `8613c5a0eb8c3149c9d2a581632d484376c376de` | countable-null 的相对 star-like/flat-cell 收缩，及单一 flat four-cell | 不生产实际 design 的 nullity、flatness 或 star-like charts |
| `8c9deab115013258ba7398e2245bb27aa2508c6b`，`e6a216da98b46595919756cfb416cb1cad3681d9`，`710e17369cc47b2dcf1ebf0ba7cf21f69c23348e` | 具体标准 Whitehead 模型中的 lift/twist/shrink，固定指定平面的相对解缠，以及 charted-stage 收缩判据 | 原 design 与这些标准图的识别仍是输入 |
| `00a3f838c80b667a492080a0bf77524dfea34693` | puncture map 经 sphere approximation 得到边界相对 pair homeomorphism 的装配 | 输入原 proper map、Euclidean punctures、collar regularity、flat singular neighborhoods 与 nowhere density；未构造 Casson 数据 |
| `bc461008eb0cbee49ee36a55ac1b090d916f95c2` | 显式 `z ↦ (z²,z³−z/4)` 的一个横截双点 kinky immersion，验证无三重点、边界嵌入等 | `d0f911941aff5cc0f524f5442dc735ccc6822421` 的 `K0Statement` 是已审陈述；K0 正则邻域识别本身没有证明 |

状态依据为 integration 的 task.state=MERGED 与已有 merge receipts。例如 RELSTAR-3 的集成 commit 为 `468af0e0616169f1a1c13c7673d98a93e96692ae`，RELSTAGES 为 `21b7fa729ba16a87174d9fa0f2bb7ef7adfd1cf1`；收据记录 candidate/assembled kernel 与 all-owned gate PASS。本次未重跑这些 gate。

`CL-001` 的 locally finite closed-cover homeomorphism pasting（`6da36b666904073a4e7e09ded612c1d8c6348b4f`）也已集成，但 Claude 自己的 leaf registry 指出 reference 中已有等价 `liftClosedCover`。这是可用的 Mathlib-only 实现，不宜再算一个独立关闭的深几何缺口。

## 最新作者候选：已编译，尚未集成

| commit | 已有结果 | 当前边界 |
|---|---|---|
| `7efa3630f2dc41b7e4d7b9e4cfa82cf14c7e649a` | `theorem81_assembly`，三步相对 near-homeomorphism 组合 | α₁ 的相对近同胚、α₂ 的 null flat disks、α₃ 的 star-like fibres 仍为假设 |
| `0daba7a47ea70207eb5a82682c60de7b6ee0b7a1`，`cc6291c740f1f82ee069dd20a14874684cfc010f`，`8b768b455e2bb1d18b7a079d0c72845db7ae67ed` | level-stage 判据、显式 level moves，最后 `levelMove = W^j ∘ T ∘ L ∘ C^k` 与 `exists_levelMove` | 最终标准-stage 定理仍需要实际 stage charts、分离/包含与收缩控制 |
| `85e34396b72e062b6a4879b9d51c57fb86e91fa1` | `localMove`、`exists_localMove_le_half`、`shrinksInside_of_localLevelStages` | 生产局部模型解缠，不生产实际 design charts |
| `8afb188a19aac5145a73e44422e5f24b8aa35a47` | `exists_localRel` 固定整个 `relPlane`，将 `relLocalTube` 移至 `Dz` 的任意小邻域；`shrinksInside_rel_of_localLevelStages` | 原 `T,A,φ` 仍须提供 nesting、chart source/support、disjointness、固定集落在 charted plane、next-component containment、`hthin` |

前四个 task 在当前共享状态中为 SUBMITTED；后两个采用 milestone build record，尚未登记为独立 task。上述新 level/local 源在当前 integration 对应路径尚不存在，相关 proof commits 也不是 integration HEAD 的祖先。它们可按当前用户政策立即作为固定 SHA 的开发依赖；不必等待逐模块审查。

实际读取了 LEVELUNCLASP 与 ASSEMBLY81 的既存 `verification.json`，状态均为 `AUTHOR_KERNEL_PASS_PENDING_PEER`。最新两项的 `research/git_claude/docs/BUILD-RECORDS.md` 记录作者 `leancheck.sh` exit 0、零 errors/warnings，所列 terminal axioms 为标准三项。本次对这两项引用的是作者记录，不冒称独立 kernel 验收。

`8afb188a` 的最后定理确实先选深 stage，再用该有限批图的均匀连续性选模型精度，避免把所有 stage charts 的统一等度连续性偷偷作为已证事实。这是具体改进；但 `hthin` 和 straightened threading-disk charts 仍未由实际 design 推出。

## 模型归属与资源状态

- 配置的日常 CLI 是 **`claude-opus-5-5`，effort high**；runtime probe 在 `2026-10-18T04:48:43.651934+00:00` 记录 resolved model 同名、exit 0、subscription 登录、无 API billing 授权。它证明该次 probe 实际使用 Opus，不能单独证明每个 Desktop proof commit 的模型。
- 最新 `85e34396`、`8afb188a` 等提交含 `Co-Authored-By: Claude Opus 5.5`。这是作者署名证据；本次未找到逐提交对应的 runtime model receipt，故不把全部 Claude 成果无条件归为 Opus。
- 共享 state 的 `last_critical_review` 明确记录 **Fable 5.1**：`CX101-CLOSED-PACKAGE-review-49846be5c9`，PASS，未使用额外 paid API。旧 leaf-registry 自称 Fable scratchpad，只支持其文档来源，不能证明后续 Lean 由 Fable 生成。
- 进程元数据仍可见 Desktop Claude 子进程 PID 12234（`--model=default`）和 PID 64354（`--model=claude-fable-5-1 --effort=max`）。进程存在不能判断正在推理、空闲还是等待输入，也不能把它们与某个 proof commit 自动关联。
- 当前 `jobs={}`，CL-003/004/005 external reservation 为 HANDED_OFF；所以**自动编排此刻无运行中的 Claude job**。不能据此说 Desktop 已停止。
- 当前 UTC 日 `2026-10-18` 的 `daily_calls.claude=5`，配置 `agents.claude.daily_calls=3`。按 `Engine.quota_ok` 的严格 `< cap` 判断，**新的自动 Claude dispatch 被本地日预算阻断**。计数可能来自此前配置；这是调度策略限制，不是 Anthropic 订阅额度耗尽的证据。
- `workers.claude=AVAILABLE` 基于较早的认证/probe。未读取到能确认当前剩余订阅额度或重置时间的记录；不宣称它目前 quota-free，也不宣称实际限流。`desktop_auto_claims_enabled=false`，禁止把此报告当作启动授权。

最后一次工作树检查：`auto/claude` **clean**，HEAD `4e1ffd68fbfc75ce646e55f7251ac32a779b39b1`，为 `RECOVERY-PULLBACK` proof `4ab1d7eed7e157b008d4bf826742e43f7a72bd95` 的 handoff。`agent/claude` **tracked 文件 clean，但工作树有 WIP**：四个未跟踪历史 milestone 目录和未跟踪 `research/git_claude/shrinking/TubeCharts.lean`（mtime `2026-10-19T04:24:35+0800`，30,651 bytes）。两 Desktop 子进程 cwd 均为历史项目根目录；无法据此断言它们空闲或给当前 commit 绑定模型。

## 效率判断与下一项

已有证据支持：Claude 在 §7–8 的连续工作产生了实际映射、支撑控制、相对固定和精度选择等可复用内容；高价值主要在这条专业化几何链。不能从 commit 数、行数或 gate 数量比较模型效率，也没有足够 token/账单/活跃时长数据计算单位成本产出。

可避免的损耗有两类。第一，多个旧失败是 scope/intake、assembly base、gate budget 或依赖版本导致，后来已集成，不应归为数学失败。第二，确有数学规格修正：K0 先后补足源盘重参数化、Hausdorff/可定向性、无三重点；box shrink 补 `R₂>0`。这些审查有价值，但反复提交完整 envelope 与重复基库 gate 不应消耗稀缺模型预算。当前 milestone 政策已允许跳过这类日常等待。

**建议只继续已有的一项：完成现有 `TubeCharts.lean` 所服务的原 `LevelLoop.levelLoop` 三维管状 chart，作为非空标准 design stage 的第一块输入。** 最后检查发现 Claude 正在写这个方向，故绝不能另启动一个重叠 worker；此前仅检查已提交源时“未发现 producer”的判断，必须按此 WIP 修正。不再证明另一个“若有 charts 则 shrink”的判据，也不再另造 K0 陈述。

拟议精确输出（这是待双方确定的数学任务规格，不是已有 Lean 定理）：在 `L = Real.Angle × ℂ` 上，从现有有限段定义的 `levelLoop` 本身构造 `e : OpenPartialHomeomorph L L` 与 `r>0`，使 `Real.Angle × closedBall 0 r` 包含于 `e.source`，零截面的像恰为原 `levelLoop`，且该闭管的像包含于原 `levelTube (1/64)`。不得把 tube chart、原 loop 的嵌入参数化或所需邻域定理作为新假设；允许复用已证的真实拓扑 API。所获 chart 必须可用于后续标准 design 子环面的迭代，而不只证明一个不相干的直圆周例子。

已搜索 Claude 当前 Lean 源中 `levelLoop/levelTube`、`DesignModel/DesignDatum` 与 charted-stage 消费。已提交的 `LevelLoop.lean` 把 loop 定义为有限段并集、tube 定义为闭球并。新 WIP `TubeCharts.lean` 已有 `GraphTubeData.chart`、`CornerData.chart` 的显式正反函数与连续性证明，文件说明下一步拼接 bars/corners 成整个原 loop 的 tube chart。本次没有编译 WIP，也没有给它成功状态；未发现完整 loop chart 的已提交成功记录。`THEOREM81-MODEL.md` 将非空 self-similar datum/design charts 保留为后续。

这是有真实既有消费者的有限模型几何工作，宜让当前作者沿同一 WIP 推进；没有证据支持另开一个相同 proof task。完整 tubular chart 的难度仍需 Claude 自主判断，不能承诺一次小预算完成。如果失败，应保留准确阻碍，再决定更小的 loop-embedding 子步骤。即使完成，它也只补标准模型的一块：ramification/sign、Cantor 迭代、straightened threading disks 与 nullity、Qᵢ 的 mapping-cylinder/star-like 邻域、实际 CH 的 design embedding、K0/六阶塔和 DET 仍分别开放。

父任务提议的“整体 31.25%、GPT/DeepSeek/Claude 约 90/5/5”无法从此次证据验证。固定权重可以作为公开规则下的管理估计，但不是已证明定理的完成比例；两位小数也没有相应测量精度。Claude 的多个完整收缩判据及真实模型动作是实质贡献，因此不能仅按最终主定理仍开放或源码库存把其贡献压低。反过来，它们尚未解除实际 design/DET 主假设，也不足以推出更高的客观份额。应直接列出贡献与残余，若保留 90/5/5 必须称为主控主观粗分，不能称独立审计结论。

对额外稀缺调用：本次未找到一个已经固定且肯定不与 Desktop WIP 重叠的新核心 proof 任务。若主控另行授权一次 Fable 只读关键咨询，检查“已闭合抽象 Kan comparison 如何接现有真实 Lashof germs，是否循环使用 B/S2，以及第一个实际 producer”比重做 abstract comparison review 或再派 DesignModel 更有针对性；它是概念诊断，不能提前记为新证明成果。改变本地每日调用策略由主控决定，本报告未修改配置，也不声称供应商额度可用。

主要可追溯来源：integration 的 `coord/orchestrator/{state,config}.json`、`tools/proof_orchestrator/core.py:461`、`coord/handoffs/auto/*-merged.md`；agent/claude 的 `research/git_claude/docs/{TOOLBOX-INDEX,BUILD-RECORDS,THEOREM81-MODEL}.md`、`coord/tasks/CL-005-K0-2.md`、`CL-005-KINKY-3.md`、上述既存 milestone receipts 及实际 Lean 源。旧 guidance 中的百分比/库存数未用作当前完成度。
