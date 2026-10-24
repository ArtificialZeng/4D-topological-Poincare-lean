# Freedman 4D Lean：2026-10-25 最后一轮 checkpoint / 新模型入口

**当前：所有最后任务已正式交接，项目已暂停。原定理尚未完成。** Claude 最后证明0582887e3、停止交接e7d369480已收入integration（8edce7a58/3f5a82eb2）。本文件记录真实证明和剩余缺口，不授权新一轮任务。Git tag为`checkpoint/freedman4d-paused-20261025`；最终备份校验见CHECKPOINT.json及BACKUP_RECEIPT.json。

## 先读一分钟

- 原目标：Freedman 四维**拓扑**庞加莱，无条件、无 sorry 的 Lean 证明。不是光滑四维庞加莱。
- 用户明确要求百分比：本轮工程估计 **48%（35–60%）**；七天完成信心 **3%（1–5%）**，低于60%停工阈值。逐模块/模型份额及算法见 [PROGRESS.md](PROGRESS.md) 和 [PROGRESS_ESTIMATE.json](PROGRESS_ESTIMATE.json)。它们是主观预算估计，不是Kernel测量或剩余时间比例。
- 此次恢复真正关闭了：原C3全像有限光滑覆盖；原整张闭盘受控浸入；新浸入对向盘的帽盘准备；有限开集控制；两侧实际源坐标交点对有限性。不存在“整盘已经嵌入”结论。
- **仍缺：完整受控重嵌入、无限Casson/design/Edwards收缩、规定标架的嵌入分离Whitney盘/DET、无条件实际2/3柄消去、同一W的proper乘积。**
- 不复活旧READY/ACTIVE任务、旧无限goal或旧heartbeat。只有新的明确人类恢复指令才能启动。
- 所有源码、WIP、旧checkpoint、权限和历史保留。不得reset/clean、强制覆盖、公开push或切换付费账户。

## 最短读取次序

1. 本 README 和 PROGRESS.md。
2. evidence/ActualProductEndpointUniverse.lean：40行左右的实际最终条件消费者，**product仍是输入**。
3. evidence/OriginalNativeImmersionTarget.lean，以及原整盘报告和独立审查。明确同一g/H/ψ以及外边界可移动的范围。
4. evidence/ImmersedOpposingCapTarget.lean 与cap报告：是针对新g重新构造的cap，不是旧map的ledger。
5. 对应最后分支的HANDOFF，再按其精确import读取直接依赖。不要通读整个coord历史或扫描所有克隆。

所有证据副本来源与SHA256见 evidence-index.json；原开发路径以下列scope为准。

## 原终点及依赖

终端：
`Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`

源：
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean`

它从原 M≃ₕSphere4、p:M 出发，内部供应题目特定穿刺光滑化，但仍消费实际原对象的：

```lean
Nonempty (CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ
  ({p}ᶜ : Set M) × unitInterval)
```

完整输入的图册、光滑性、边界、单连通和端条件不能删。它是明确函数参数的条件归约，不是原题的无条件证明。

依赖路线（箭头含未证明的接口）：

```text
M同伦S⁴ → P=M\{p}、特定光滑化、初始实际W
 → 原Morse/柄/中层数据
 → 原有限Casson几何和规定framing、4.3–5.1受控重嵌入
 → 无限Casson/design/gaps+、8.1/8.3收缩
 → 规定标架下嵌入且分离Whitney盘 / DET
 → 实际Whitney move与原attaching/belt几何消交
 → 无条件实际2/3柄消去
 → proper局部有限无限装配、同一W乘积
 → 原题最终统一Kernel/公理/语义验收
```

## 最后成果入口

前缀：
CD=/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/
C2=/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/
C3=/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/
C4=/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/
CQ=/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/

| 作者 / scope | proof / handoff | 实际结论与验收 |
|---|---|---|
| Root actual_full_c3_image_cover | c095cd588 / 43419fef0 | 原full-C3有限光滑像覆盖、SAME-sphere终端；ALL33；独立限定装配审查33beb82c9明确披露曾写junction供应者。 |
| Root actual_original_controlled_immersion | b4fc16570 / edae455e4 | 原整闭盘rank、ONE H全时刻原torus交点/参数唯一、同一正向ψ与native germ/transverse；六最终零警告，ALL18/std3。 |
| C2 actual_original_immersion_review | 30262f592 / 9d2a99382 | PASS_WITH_SCOPE；44份相关成功回执绑定；本人未参与root或六个新供应者。没有重新全库编译。 |
| C3 actual_immersed_opposing_cap_preparation | 3b755b870 / a9ee50196 | 新g下完整泛性cap、真实领口避交、全盘有限cap源hits；六模块零警告、ALL12/std3。 |
| C4 actual_cross_finite_open_controls | da5c5a83f / 708833d49 | 同一β保任意有限Bj→Oj，保原collar与finitehits；九模块零警告、ALL19/std3。 |
| Root actual_immersed_cross_pair_finiteness | 8a59877ae / 2aeb15270 | 紧浸入g的全fiber有限；有限cap源hits→真实Y×ℂ全部交点对有限；四模块零警告、ALL5/std3。 |
| CQ actual_original_opposing_boundary_curve | b8c1bd4b3 / 9c0c85059 | 任意新g原边界的全实光滑曲线、完整像等式、紧闭；原incidence推出whole torus不交；ALL12/std3。 |
| CQ actual_opposing_boundary_avoiding_cap | 0582887e3 / e7d369480 | 同一β保完整cap正则性与领口/闭外环带避交，并避开整个g原边界；三模块零警告、ALL11/std3/closure88928。已明确ACK_STOP_AFTER_CURRENT并停止。 |

关键imports/namespace：
- `OriginalNativeImmersionMain` / `Poincare4D.ActualOriginalControlledImmersion.originalNativeControlledImmersionTarget_holds`。
- **`ImmersedOpposingCapMain`** / `Poincare4D.ActualImmersedOpposingCapPreparation.immersedOpposingCapPreparationTarget_holds`。
- `CrossFiniteOpenMain`、`CollaredFiniteOpenMain` / `Poincare4D.ActualCrossFiniteOpenControls`。
- `ImmersedPairsMain` / `Poincare4D.ActualImmersedCrossPairFiniteness.compactImmersedCrossPairsTarget_holds`。
- `OppBoundary` / `Poincare4D.ActualOriginalOpposingBoundaryCurve.opposingBoundaryCurveTarget_holds`。
- `BoundaryAvoidCap` / `Poincare4D.ActualOpposingBoundaryAvoidingCap.opposingBoundaryAvoidingCapTarget_holds`；完整目标、报告、交接与环境说明已复制到evidence/。

## 未完成工作的最小续接规格

这些是未来恢复候选，**不是当前派单**。

1. **同一原新g的最终cap装配。** 从 b4fc16570 只取一次同一见证g，实例化3b755b870的新cap，调用Claude0582887e3得到避开整个g原边界的新β，再保持该开条件并调用C4 finite-open controls恢复finitehits，最后调用8a59877ae取得完整两侧sourcepair。不能分别调用存在性定理后偷偷认定两个见证相同；Claude的修改未证明保留旧finitehits。这一最终组合尚未编写。
2. **额外交点的真正混合横截性与符号。** finitehits/finitefiber仅保证有限，不保证每一个extra pair横截、混合无三重点、正确符号或几何对偶。新g并未假设self-transverse。先锁定原consumer的完整签名，再给实际生产者。
3. **新球面与相对边界。** 旧truncC3Map的SAME-sphere ledger不能自动搬到被修改后的g。整盘浸入构造允许外边界移动；若后续需原framed attaching boundary，必须证明保留/运输，不能沿用旧账本。
4. **原规定framing。** 自由法向frame≠指定Whitney边界frame。必须对同一最终盘保实际法向管和完整边界障碍；局部twist/绕数不能当全边界归零。
5. **真正DET与工作群/几何对偶。** P可缩或W单连通不使受保护exterior自动单连通。代数对偶≠几何对偶；核对工程既有PRT2025修正审计，仅用正确前提。
6. **无限Casson与收缩。** 有限每层、残余集补集同胚、商同胚都不是跨残余集的环境延拓或可收缩性。必须补原design/gaps+几何控制、六阶重嵌入和8.1/8.3应用。
7. **实际柄消去与proper乘积。** Claude有限相对消去afb918990真实，但ψ/Psi/单柄/gap仍是输入，且两端setwise并非全点固定。需供应前提并完成局部有限无限装配；外层终端的product才会消失。

这些是Lean中尚未形式化的已知数学/接口，不宣称人类数学开放或Freedman错误。

## 原有独立可复用基础

外围识别、题目特定穿刺光滑化、proper同伦/实际初始W、原Morse可数附着、§9相对/countable-null收缩、有限Stage拓扑图册/映射柱均有既有契约。光滑化限定L35359cc33、集成ad585e0e、复核57f7bf4c明确标注：canonical最终闭包未整合、无外部人类原题语义确认。不要将其重新宣布为零，也不推广成一般四维光滑化。

历史模型归属：Codex/GPT主导；Claude有真实困难证明；DeepSeek历史供应者（最近deepseek-4为4fe45cc35）保留，本轮未启动。Git作者只是来源证据，不是能力排行榜。

## 环境、复现和常见陷阱

- 同一共享Git，I=/Users/zeng/Lean4D-worktrees/integration，branch integration；作者各自worktree/branch，精确清单在worktrees.json。
- 原仓库H=/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182；sources/只读。
- Lean4.35.0：H/toolchains/lean-4.35.0-darwin_aarch64/bin/lean；Mathlib pin56a005855ea17e0b0958f73ec801ae140b0a1679。不是本次网络确认的最新版。
- 每个scope内environment/build.py、environment.json、build/*.json、源快照记录实际构建。启动方式：在对应作者worktree执行 `python3 research/git_codex/<scope>/environment/build.py <Module>`；Claude scope在git_claude。只重编有变化模块/新consumer。
- std3=propext/Classical.choice/Quot.sound。ALL门禁覆盖自有公开/私有/generated声明，检查安全和exact raw；不能代替对原数学定义和显式假设的语义检查。
- **同名模块碰撞是真故障。** 新ImmersedCapTarget曾与Claude旧同名模块互相依赖造成RSS；已改为唯一ImmersedOpposingCap*，保留失败收据。不要恢复旧名。
- flat/canonical ProperCoreExtension等路径顺序也可能碰撞。成功环境是固定证据；不要凭名字拼接路径或静默混用不同定义。Claude最后cap任务采用一条symlink覆盖和固定路径顺序：88928依赖中88920对照旧侧表达式hash一致，另8个为自有声明；24个迁移常量、27/27完整表达式检查通过。说明见evidence/boundary-avoiding-cap-environment.md。上游撞名债仍存在，加入新依赖须重新核对，不可静默拼路径。
- 收据验证是源/日志/olean绑定；作者候选、限定独审、source-integrated、最终原题完成是四种状态。本轮没有全项目fresh rebuild或外部专家确认。
- 不重复reprove已存在producer；先找真实consumer还缺哪一个输入。不为保持agent忙碌增加包装层。先冻结准确raw target，再做证明与消费。

## 停止与未来恢复

本次用户阈值已触发。所有最后作者现已交接并停止；App heartbeat已PAUSED，旧launchd禁用/未加载。应用与服务进程可保留，不代表证明任务仍运行。不要撤销作者权限或删除历史。新模型恢复必须等新的人类明确指令，然后：
1. 核对README、CHECKPOINT、各HEAD和dirty paths；不覆盖WIP。
2. 核对最后实际未证consumer；只读其直接依赖。
3. 选择一个明确原对象目标，真实非空假设、精确输出、独占scope、来源文献和验收标准。
4. 按固定环境编译raw/实际消费者和公理审计；里程碑独立语义复核。
5. 保留原数字作为“主观估计记录”，不要以增加文件数自动上调。

本地备份保存Git refs/各worktree HEAD及非忽略WIP内容，非完整机器镜像；缓存、toolchains、Mathlib克隆、忽略runtime与凭据留原地而不打包。迁机需重建路径/依赖。恢复说明见RESTORE.md。

