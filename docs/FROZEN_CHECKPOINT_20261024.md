# Freedman 四维拓扑庞加莱 Lean 工程：暂停 checkpoint 与快速恢复手册

**状态：用户主动暂停；2026-10-24 最后一轮已收尾。完整原题尚未形式化。**

请未来模型先读本文件，不要先扫描整个仓库、历史聊天或所有审稿。本文是恢复入口，不是新派单。只有用户明确恢复后才能继续证明、领取旧任务或启动任何模型。此前“持续运行”“无限 goal”“一小时无人派单接管”等指令均被本次暂停覆盖。

## 1. 一分钟结论

- 目标是**拓扑**四维庞加莱：原同伦四维球面与标准四维球面同胚。不是四维光滑庞加莱；不开展光滑猜想证明/反证支线。
- 已有大量真实、带编译和公理收据的局部数学。存在外围识别、题目特定穿刺光滑化、proper 同伦、实际初始五维配边、Morse/有限附着、相对收缩、有限 Casson 模型、原盘局部几何等成果。
- **没有闭合任意无限 Casson 标准性、完整受控收缩、规定标架下的嵌入分离 Whitney 盘/完整 DET、无条件实际柄消去、同一 W 的 proper 乘积。** 这些仍挡住最终证明。
- 最后 Codex 包已在真实粘合闭盘上构造保留交点的原局部图、正向源坐标及 native 横截性；最后 Claude 包证明原 C3 参数化在指定点有角点。两者没有冲突：前者是另一个保留交点的局部结果，后者阻止未经证明地把整个原参数化称为光滑。
- **参数化不可微 ≠ 像不可光滑重参数化 ≠ Freedman 原证明错误。** 后续可能修正源坐标，但尚未形式化。
- 最后两位作者均已正式交接并停工；DeepSeek 未启动新调用。App 定时监控已暂停，本地 launchd 调度已禁用并卸载，配置和全部历史保留。
- 旧“53%总进度”“82/10/8模型贡献比例”已经撤回：没有可复算的总数学工作量分母。不要重新使用，也不要用文件数/行数/通过编译的局部包数替代最终依赖闭合。

## 2. 冻结位置与恢复范围

| 项目 | 位置 / 标识 |
|---|---|
| 共享控制分支 | `/Users/zeng/Lean4D-worktrees/integration`，`integration` |
| 当前暂停权威 | `coord/STOP_AFTER_CURRENT.json`、`coord/LEADERSHIP.json` |
| 本次机器清单 | `coord/checkpoints/20261024-paused/CHECKPOINT.json` |
| 本次本地备份目录 | `/Users/zeng/Lean4D-checkpoints/20261024-paused/` |
| checkpoint tag | `checkpoint/freedman4d-paused-20261024`；最终 SHA 与备份校验见 BACKUP_RECEIPT.json |
| Codex 最后工作树 | `/Users/zeng/Lean4D-worktrees/codex-desk`，`agent/codex-desk` |
| Codex 最后证明 / 交接 | `c2c567daf19a40d4c6f108d219dd474c65cde845` / `ce0899257b1783f1687c90bc7c71eb22a7e95022` |
| Claude 最后工作树 | `/Users/zeng/Lean4D-worktrees/claude-q`，`agent/claude-q` |
| Claude 最后两阶段证明 | `7dddb35fb` / `d0f565b1d9e84e9bc526f86edb1ac11d1e386baa` |
| Claude 最后交接 | `c4b91ed01011f02b2ade89881a846bbc71ccb8d1` |
| Lean | 本轮实际 Lean **4.35.0**，darwin aarch64 |
| Mathlib 固定提交 | `56a005855ea17e0b0958f73ec801ae140b0a1679` |

本次已保存87个注册工作树的 HEAD；非忽略 WIP 为62226条状态记录，其中大量是旧 smoke 工作树的缺失文件状态，不能当作新增成果数量；实际去重内容3745份，全部内容哈希核对通过。Git bundle 的校验收据在冻结之后生成，属于行政记录，不是新的数学进展；本地备份目录另存其独立副本。

所有 worktree 共用原 Git 仓库；没有为暂停另造互不相关的仓库。精确 worktree/branch/HEAD、非忽略 WIP 清单、恢复内容哈希和排除项位于本次备份目录。**不把各作者分支强行合成 integration**，也不把未独审候选伪称已验收；checkpoint 通过 refs 保存各分支状态。

本地备份目标是 Git 历史与研究 WIP，不是操作系统镜像。构建缓存、Lean/Mathlib 下载副本、外部嵌套参考仓库和账号凭据不随 WIP 备份复制；原目录不删除。环境文件仍含原绝对路径，换机器后需恢复相同路径或明确重建环境。查看备份排除清单，不要声称它是可在任意机器直接全库编译的发布包。

## 3. 最短阅读路径（避免重读全项目）

1. 本文件。
2. [终端原类型的逐字副本](/Users/zeng/Lean4D-worktrees/integration/coord/checkpoints/20261024-paused/evidence/ActualProductEndpointUniverse.lean)。只有约四十行，先看仍缺的 `product`。
3. [Codex 最后报告](/Users/zeng/Lean4D-worktrees/integration/coord/checkpoints/20261024-paused/evidence/original-disk-native-report.md)及同目录 `OriginalDiskNativeTarget.lean`。
4. [Claude 最后报告](/Users/zeng/Lean4D-worktrees/integration/coord/checkpoints/20261024-paused/evidence/corner-report.md)及 `CornerStage2Target.lean`。
5. [穿刺光滑化限定 L3 记录](/Users/zeng/Lean4D-worktrees/integration/coord/checkpoints/20261024-paused/evidence/puncture-smoothing-scoped-L3.json)。注意它的范围和未集成标志。
6. 若接 Casson / handle 上层，读 [2026-10-23 决策 checkpoint](/Users/zeng/Lean4D-worktrees/integration/docs/CLAUDE_CHECKPOINT_REVIEW_20261023.md)，再只开其中相应原始目标和提交。
7. 最后才按实际 consumer 需要检索 `docs/PROOF_DAG.md`、`coord/lead/tasks/` 和目标的直接 imports。旧目录/任务状态仅是历史，不是恢复授权。

以上证据副本有 `evidence-index.json` 记录原路径和 SHA256；副本是阅读快照，不是新的开发分支。

## 4. 最终定理到底缺什么

当前可直接检查的终端：

`Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`

原文件：`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean`。

它从 `M ≃ₕ Sphere4` 和 `p : M` 出发，导出本题穿刺空间的兼容光滑化，**仍要求显式输入** `product`。该输入对原开集 U、图册和真实配边的光滑性、第二可数、单连通、无穷远单连通、两端等价及精确边界条件量化，最后给出：

```lean
Nonempty (CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ
  ({p}ᶜ : Set M) × unitInterval)
```

这段只是输入的末端，不能省略完整类型里的其他条件。**实际 `product` 尚未供应。** 由明确函数参数写出的零-sorry 条件归约不是无条件原题。

语义依赖简图（箭头包含未证接口，不表示已有完整 Lean import 闭包）：

```text
同伦四维球面 M
  └─ 去点 P、题目特定兼容光滑化、实际 W = CappedCylinder U
       └─ 同一 W 的 Morse/柄数据、真实四维中层及工作群/几何对偶数据
            ├─ 原有限 Casson 几何、规定标架、受控重嵌入 4.3–5.1
            │    └─ 无限 Casson / design / gaps+ / Edwards 受控收缩
            └─ 浸入盘 → 规定标架下嵌入且互不相交的 Whitney 盘 / DET
                 └─ 实际 Whitney move → 原 attaching/belt 几何消交
                      └─ 无条件 2/3 柄消去
                           └─ proper 局部有限无限装配 → 同一 W 的乘积
                                └─ 最终同胚与完整依赖、Kernel、公理和语义验收
```

## 5. 已闭合的限定成果与尚缺终端

下表“已证”只指指定范围；不意味着相关整章或整模块完成。各项工作量不能相加或平均。

| 分支 | 可追溯的已证范围 | 仍缺的实质接口与难点 |
|---|---|---|
| 外围识别 | 去点、单点紧化、条件识别接口 | 消除实际 product 输入、统一最终导入闭包 |
| 光滑化 | 本题原 universe 穿刺空间兼容光滑化，`5359cc33`；集成 `ad585e0e`，限定复核 `57f7bf4c` | 不是一般四维光滑化定理；该 L3 记录明确 canonical 最终闭包未集成、无人类语义确认 |
| proper / 初始 W | proper 同伦、实际初始配边和所需端控制的既有契约 | 不包含 W proper 同胚于 P×I |
| Morse / 附着实现 | 原 Morse 数据的可数附着实现、多个实际局部/有限层带 | 消去所需原始几何前提及无限局部有限拼接尚未全部供应 |
| §9 收缩 | Thm 9.1 及既有相对/countable-null 契约 | 不是对原 design 的 Thm 8.1/8.3 完整应用 |
| 任意有限 Stage | 原拓扑边界、角点、完整相对映射柱；Codex `a46667d9a`，Claude 前置注入/接缝 `6898962dc`/`71a2a46e9` | 同一对象的规定光滑/Kirby 零标架、受控重嵌入、与原填充/环面手术的全部标记兼容 |
| 原 C3 几何 | 同一紧源、真实盘粘合、保留交点、局部 native 横截、child 内点光滑浸入 germs | 原柱/接缝的全局正则化、有限一般位置和完整对偶球面输入 |
| 完整 4.3–5.1 | 多个有真实原对象的局部生产者 | 完整受控重嵌入终端未证；必须一次供应上层全部量化输入 |
| 无限 Casson / design | 有限原型、相对收缩及部分无限工具 | 任意 Casson handle 标准性、残余集延拓、全层相容及受控收缩终端未证 |
| Whitney / DET | 原边界、法向/标架与若干清交/浸入准备；未声称已造完整嵌入 Whitney 盘 | 指定边界标架、局部平坦嵌入、相互分离、真实工作群和几何对偶条件必须同时成立 |
| 2/3 柄消去 | Claude `afb918990`/`bd364c4d1`：同一实际 upperSublevelSpace 到原 lowerSet 的有限条件相对消去；Root X4a `a6c267caa` | 仍有 ψ/Psi、单柄、gap 等输入；setwise 两端及深处双向点固定，不等于所有端点处 pointwise 固定 |
| proper 乘积 / 总终端 | 外层接口存在 | 同一 W 无条件 proper 无限消去与乘积未证；完整原题没有交付 |

## 6. 最后一轮精确交接

### Codex：真实闭盘上的局部 native 图

Scope：`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_c3_transverse_assembly/`。

- 冻结 `9f96c67bd`，证明 `c2c567daf`，交接 `ce0899257`。
- 最终声明：`Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskNativeTarget_holds`。
- 用同一个真正粘合的闭盘 `OriginalExpandedDisk T w`、同一个原映射 f，构造原保留交点的 `OpenPartialHomeomorph` ψ，逐点给出原 collar 读数，导数行列式正，并把 native 光滑横截 germ 转运到同一个 f∘ψ。
- quotient chart 的关键不是“限制到某片单射”，而是每个 chart target 点在整个源中的纤维唯一；这保证开集饱和及商图开放。原 t>0 排除 disk/cylinder 双重接缝，实际半径等式给其余唯一性。
- 4 份最终 Lean 4.35 收据零警告；owned 累计100、private0、generated36、closure89887；std3/safety/exact-raw 检查通过。
- **状态 AUTHOR_VERIFIED；新包独立数学语义复核未完成。** 不扩张之前对早期包的复核范围。
- 没有证明全盘/柱/接缝光滑浸入、有限一般位置、规定 Whitney framing、DET 或无限标准性。

前置真实盘粘合：`388a16cf3` / `5d4b24c4f`。原 child disk 与 t≤1/4 圆柱通过 `inl x ↦ x`、`inr(t,z) ↦ (1+t)z` 映到实际放大闭盘；已证商/连续/紧/同一映射下降及原交点，不是另选有同样像的模型。

### Claude-Q：原参数角点诊断，已完成且停止

Scope：`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_c3_corner_formula/`。

- 契约 `510c6e18c`，Git ACK `f57b85ab7`。
- 阶段1冻结 `4d30e5cf3`、证明 `7dddb35fb`；阶段2冻结 `1d7e8c31c`、证明 `d0f565b1d`；最终交接 `c4b91ed01`。
- `Poincare4D.ActualC3CornerFormula.cornerFormulaTarget_holds`：正号 plumbing（代码 sign=false）、原所有允许 t 以及 0<r<1/4，原 `thirdCoreTrack` 在原 `radialSource` 的实际 closedRealization 为：

```text
((1−t)/8 + (1+t) max(1/8−r,0),
 (1−t)/8 + (1+t) max(r−1/8,0))
```

  两个坐标再乘原固定 crossing angles。等式覆盖左侧、中心与右侧。
- `physicalCornerTarget_holds`：在 t=1/8、r=1/8 的左右速度为 `(-(9/8) a₁,0)` 与 `(0,(9/8) a₂)`，非零且不成比例；原物理参数曲线不可微。
- `nativeCornerTarget_holds`：同一个 `ieFamily` 的原 left-port chart 读取上述曲线加常量，故原 native 曲线在该点不是 `MDifferentiableAt`。
- 5 份最终 Lean 4.35 收据零警告；ALL69（含25 generated）、closure83246、std3、17 direct suppliers、原 frozen raw consumers 与 safety 通过。
- Root 只核对提交、报告及源/日志/对象/环境收据绑定；**没有新增独立数学语义验收，也没有重复全库编译。**
- 作者在 HANDOFF 和原桌面会话最终回复明确停止；没有领取后继。
- 限定：只覆盖正号；导数诊断只在 t=1/8 切片。不是排除光滑重参数化的定理，更不是原始 Freedman 结论的反例。

Claude 上一包 `2c2d671b8`/`a09ddf691`：原 child core 所有内点（含 kink 两支和 port 过渡）的 native 光滑浸入 germ，ALL20/std3；不包含整个 cylinder/seam。

## 7. 若未来恢复，最接近的未完成义务

以下只是记录，不是现时分派。先由新模型复核语义和真实 consumer，再冻结精确目标。

### A. 原 C3 柱的源坐标修复（未启动）

已证物理半径像在固定相位的实二维平面里。候选逆坐标为：

```text
m = min(a,b)
t = 1 − 8m
r = 1/8 + (b−a)/(2−8m)
```

代数上利用 `8min(a,b)=1−t` 和 `b−a=(1+t)(r−1/8)`。Root 曾考虑原 `0<t<1/4, 0<r<1/4` 对应 `3/32<min(a,b)<1/8` 且 `max(a,b)<1/4` 的开区域。

**这些逆坐标、开域、全局单射、source chart 相容及光滑 germ 尚无本轮 Lean 证明；没有为它新建目标或源码。** 它可能解决特定正号内部角点，不能自动解决负号、圆柱端点、原 child seam、整个源的兼容光滑结构、一般位置或规定标架。不要偷偷改变原映射/源对象来制造成功。

### B. 从局部原几何到 Freedman Lemma 4.2 的实际输入

原文入口：`research/sources/freedman1982.txt`，印刷 pp.385、388。需要在实际定向四维空间中使用原环面、原浸入曲面、一次横截、环面 π₁ 映入为零及受控一般位置，产生上层所需的代数对偶。当前局部光滑/唯一交点与同一 S 的账本不是整张浸入曲面的证明。

尚需明确供应完整光滑浸入、紧支撑/相对控制、有限 generic cap 相交及符号数据。不要把“存在一个有限账本”加入目标前提后再声称完成生产者。

### C. 把已得生产者真正接到上层

优先问“哪个未证原 consumer 的哪个输入因此被消除”，而不是还能增加多少包装引理。4.3–5.1、无限 Casson、规定 framing→嵌入 Whitney/DET、实际几何柄消去各是独立大义务。若现有局部包没有供应上层全量化契约，保持未完成状态。

## 8. 定义和审查中反复踩到的坑

1. `p+3≤n` 若放在前件/结构字段，n=4、p=2 接口可能空泛真。投入前必须有真实实例/非空泛检查。
2. 可缩的是穿刺 P，不是原紧 M；M≃ₕS⁴ 不推出 M 可缩。
3. W 单连通不推出受保护障碍补空间单连通；不能自动给 DET 的工作群条件。每换 complement/exterior 就重新记录实际工作空间和群。
4. 代数对偶球面、几何对偶球面、framed immersed disk、locally flat embedded disk 不能互换；DET 的修正前提要核原始出处，不靠关键词命中。
5. 任意自由 frame 不等于指定 Whitney frame；整数差/归零、端点相对控制必须证明。
6. 边界环面不等于显式 isotopy 移入内部的环面；setwise 像相同不等于逐点全参数标记相同。
7. 有限消去不自动给局部有限 proper 无限消去；实际中间层、W 和所有 marking 要保持同一对象。
8. 原连续 SDR 的 min/max 公式不能未经证明当作 C∞；现在已有角点诊断。局部 retained germ 不等于全局浸入。
9. 一个上层定理把深结论作为显式函数参数是合法条件归约；只有消掉该参数才算关闭深节点。编译/std3 不会替你证明输入存在。
10. 允许 `propext`、`Classical.choice`、`Quot.sound`；禁止 `sorry/admit/sorryAx`、自定义未证公理、unsafe 替换。还需检查定义忠实、前提没有偷强、真 consumer 有调用；模型共识不是人类语义确认。

## 9. 环境、构建与 Git 恢复方法

原主目录（同一 Git 仓库）：
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182`。
其中 `sources/` 是只读同步材料，禁止修改。旧 canonical/stable435 与 research 分支并非全部自动相互导入；研究目录内的编译成功不表示 canonical 终点已接入。

最后包使用各自 `environment/environment.json` 中固定的 Lean 路径及 LEAN_PATH。恢复前先检查依赖目录和既有对象是否存在，不要顺手升级 Lean/Mathlib。允许未来显式恢复后，用原封存包的构建器重验对应源：

```bash
cd /Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_c3_transverse_assembly
python3 environment/build.py OriginalDiskNativeTarget
python3 environment/build.py OriginalDiskNativeCore
python3 environment/build.py OriginalDiskNativeMain
python3 environment/build.py AuditOriginalDiskNative

cd /Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_c3_corner_formula
python3 environment/build.py CornerTarget
python3 environment/build.py CornerFormula
python3 environment/build.py CornerStage2Target
python3 environment/build.py CornerStage2
python3 environment/build.py AuditCornerFormula
```

这些命令需要已有 supplier objects；不是从空缓存重建整个项目的承诺。构建器每次创建新收据，旧失败日志保留，超时/内存限制不删除。已核对的9份最后收据见 `final-receipt-binding-check.json`；没有为了暂停重跑数学证明。

Git 恢复原则：先检查 `git worktree list` 和现有未提交修改；用 tag/manifest 指定的提交建立新隔离 worktree，或沿用原作者目录。不要 reset/clean 覆盖 WIP，不要把 checkpoint 中复制的阅读源当作另一个主库。备份中的 `worktrees.json`、`wip-manifest.json` 和 `RESTORE.md` 给出确切恢复方法；所有远程推送本轮均未进行。

## 10. 作者归属和协作经验

- Codex 主控及多条 Codex CLI/subagent 提供了大部分框架、实际原对象桥接与主线实现；每项应按具体 SHA 归属，不从作者名猜具体模型/思考档位。
- Claude 从早期方向建议转为实质作者，提交了原商/接缝、有限相对柄消去、补空间 π₁、C3 同一原对象控制/内点 germs 及最后角点诊断。方向建议多次撤回；具体有界语义核查和有明确输入/输出的证明较有效。
- DeepSeek 提供过 PHE/光滑化链的若干前置及许多有界工程引理；近期最后已知原作者 HEAD `4fe45cc35` 保留，暂停轮没有新调用。它的历史提交不能重复计成今天进展。
- 不给全项目模型百分比：难度、复用、共同修补和未集成状态没有可靠统一分母。最近局部包数量比例不能代表整个证明贡献。
- 大量并发适合边界明确、独占范围、接口冻结的任务。难处是原对象/量化/标记的规格与真正的消费，而不是缺少终端数量。不要为维持“所有模型忙碌”派无真实 consumer 的任务。
- 消息排队不等于 ACK，READY 不等于开始，PID 不等于证明进展。作者编译候选可供后继开发；重大装配或具体缺陷才做独立审查，避免日常重复验收成为瓶颈。
- 多轮相同失败要收紧到一个原始未证接口；不能把更大的模糊 goal 当作解决办法。新模型首先验证本手册最短阅读链，再决定值得继续的阶段。

## 11. 停止状态与未来决策

用户选择暂停，不是证明失败被伪称完成。停止时可确认：作者任务已交接，定时模型触发已停，未创建新证明/新模型，不改变账号、订阅、支付、全局安全或作者读写/Git权限。

之前“7天全盘完成低于5%”只是未校准的主观工程判断，不是数学定理正确率，也不是未来模型的预测。长期所需工作量未知。已有成果值得保存；是否恢复由未来用户和模型基于精确未证接口决定，不能因为已有投入大就自动续跑。

**恢复前第一句话应是确认人类确实要求恢复。恢复后第一步应是选一个上层原契约、核对其所有前提和已有生产者，不是恢复所有历史自动队列。**
