# 深层目标审计：Casson 标准性、六到七阶重新嵌入及当前弱 Whitney 终端

日期：2026-10-17。仅写本文件；其余源码、配置、旧报告和冻结证据均只读。没有新增 Lean 命题、证明或公理，没有运行新的编译/门禁，也没有进行全库扫描。本次核对限于下列明确核心文件、它们的相关实际接口，以及原文指定段落。

**结论：当前没有任意几何 Casson handle 的标准对定理，也没有六阶塔内重新嵌入七阶塔的 Lean 定理。最新 `HalfDiskWeakWhitneyMove` 是真实的、已验证的单盘消费者，但尚未被形式化组合成 Freedman Lemma 3.1，更没有形成通往 4.4/5.1 的 Lean 依赖链。`critical-path.json` 中相应 consumer 箭头是研究路线登记，不能当作已经存在的定理调用。**

## 1. 任意 Casson handle 的标准对：现在哪里真的有陈述

`CandidateTargets.lean:75–89` 有且只有当前 raw 模型上的如下候选目标：

```text
CandidatePairStandard T :=
  ∃ h : CandidateCassonSpace T ≃ₜ StandardOpenHandle T,
    h '' range(attachingMap T) = range(standardAttachingMap T)

candidate_cassonHandle_standard :=
  ∀ T : LevelTree, NoTerminalVertices T → CandidatePairStandard T
```

它们是 **`def ... : Prop`，没有目标的证明**。`CandidateMarkedStandard` 另要求整个附着参数逐点相同，是更强目标，不能由原文 setwise pair 结论免费升级。`CandidateTargets` 唯一实际诊断定理 `raw_attachment_on_corrected_mark` 证明的是现有粘合的完整参数公式，不是标准性。

该候选的标准对象形状是正确的：闭底盘乘**开**法向盘，附着区是其底盘圆周乘开法向盘。`retainedSet` 删除其它物理边界并保留开放 root attaching region；它既不是原始整个 `Limit`，也不是删掉全部边界的 `Interior.Space`。但集合定义本身不构成其与任意几何 Casson handle 的认证。

本次核对的核心 Lean 文件没有给出独立的“任意 smooth geometric CassonHandle”类型及其向此候选的分类/相对微分同胚。仍缺：

1. **完整零标架附着认证。** 当前 `BranchingData.frontierPort` 和 `FiniteKinkActualChildren.attachMap` 实际用 `FiniteKinkGeneratorTubes.tube`。其上游 `BoundaryPeriodicTube` 从只保留嵌入、中心和内部开嵌入的存在命题中同时选择半径和整个 `G`；没有原 periodic-family 整盘公式。整数法向 fiber twist 保持这些公开性质，因此这些性质不能确定所需标架。此处不是宣布当前 choice 必然错误，而是它没有被证明正确。
2. **旧管与最新显式管的完整相对比较。** `SingleKinkCancellation` 消费的是 `ExplicitPeriodicTube` 及其缩径全管，不能由中心圈相等直接代入旧 `FilledParent`/`Stage` 的类型。
3. **子块外标记匹配。** `FiniteKinkMarkedAttachment.childMark` 用 raw `outerMark`。现有严格公式为 `child(correctedMark a) = parent(attachMap(markingTwist a))`，不是 `parent(attachMap a)`。尚未证明 correctedMark 就是原文所需 Kirby 零标架，也没有证明忽略该整盘 twist 合法。
4. **有限几何塔认证。** 当前 `Stage` 是真实 TopCat adjunction，已有 C⁰ 图册/边界/紧致性等结果；仍未给原文重嵌入所需的 smooth zero-framed handle tower、实际低阶脊与 mapping-cylinder 子集及其相对正规邻域比较。不能从一个 C⁰ 四维图册直接调 smooth Casson moves。
5. **无限认证与深证明。** 还须把任意有限分支无终端符号树对应到实际零标架塔，处理所保留的根附着对，再执行 5.1、design 和 §6–§9 shrinking 的实际几何。这不是现有单连通性或逐 stage 杀 π₁ 的推论。

本轮也检查了旧报告可能过时之处：`core_explicit_cancellation/CoreExplicitCancellation.lean:91,109` 已有实际单 kink 父块到独立 dotted complement 的同胚和整个显式管公式；`core_reference_cancellation/SingleKinkCancellation.lean:164,174` 已有填充后到 bidisk/B⁴ 的实际同胚。因此“连单 kink 的未标记 B⁴ 同胚也没有”现已不准确。**这些定理仍没有完整原 outerMark/correctedMark 到标准不打结附着实心环面的公式**，且其源是显式管填充 `RestrictedFilled`，不是可无证明替换的旧 `CandidateTargets.FilledParent`。`OuterCutBands` 已给原外标记在 cut-ball 中的完整位置，尚未证明取消后的整个球对标记。

## 2. 六到七阶与 5.1 必须分开

依据本地原始论文 `research/sources/freedman1982.pdf`，OCR 定位如下；闭盘/开盘和上标以 PDF 为准，旧 `FREEDMAN_5_1.md` 已核扫描：

| 原文 | 精确目标 | 本地文本定位 |
| --- | --- | --- |
| 1.1，印刷 p.361 | 任意 CH 作为 attaching-region pair 同胚于标准开二把手；不是任意预选 marking 逐点固定 | 187 起；Addendum A 215 起 |
| Lemma 3.1，p.382–383 | 紧连通定向曲面浸入有实际 algebraic dual ⇒ 有限 Casson pair births 后的浸入之补包含诱导 π₁ 同构 | 1059–1107 |
| **4.4**，p.386；证明 p.391–392 | 在给定旧 **T₆ 内**嵌入新 T₇，保留前三阶脊；`π₁(T₆ \ T₇) → π₁(T₆ \ C₁)` 同构；整附着区遵守前文相对边界约定 | 1242–1245；1472–1484 |
| 4.5 Mitosis，p.392–393 | 六阶内构造十三阶，带相对 agreement/补空间控制；不是仅外附七层 | 1485 起 |
| **5.1**，p.393；证明 p.396–397 | 某个真实 Shapiro–Bing 紧化把手 K 的相对嵌入；整个附着区相等、其余前沿不碰旧边界、规定的光滑性、前四阶脊相等 | 1552–1559；1673–1720 |

因此“Thm5.1 六→七阶”不是准确名称；六→七阶是其上游 **Theorem 4.4**。5.1 还需要 mitosis 迭代、固定整个旧边界的实际 diffeomorphisms，把上部各分量装进互不相交且直径趋零的四球，以及端部/Whitehead decomposition 对的连续识别。其输出不是任意抽象无限塔的闭包。

**现有 Lean 状态：**`CandidateTargets.lean` 没有 4.4、4.5 或 5.1 的命题定义。在本次受审 `core_casson_target`、`core_reembedding` 与补空间终端内，未找到这些定理或其真实六阶/七阶相对嵌入声明；`FREEDMAN_5_1.md` 是原文核验与失败义务说明，不是 Lean statement。当前 `BranchingTower.step` 仅给旧 stage 到新外附商的嵌入，方向和几何要求都不同于新七阶回嵌旧六阶。其层编号从 0 开始；也不能未经核对把 `Stage T 6` 直接叫六阶塔。

可实际复用的已证部件包括：具体 signed plumbing、显式完整管、上述未完成外标记的单 kink cancellation；真实 compact/source-supported Casson pair births、相对全源正规移动及 normal-double-data 保持；给定实际几何对偶/normal atlas 的补空间 π₁ 定理；以及当前有限清盘与单盘 weak move。**没有一个现成部件输出新 T₇→旧 T₆ 的 map，或 Lemma4.1 所需的指定补空间计算及 dual tori/spheres，或 5.1 的 shrinking-ball 嵌入。**

## 3. 最新 weak move 到 Lemma3.1/5.1：有类型兼容性，尚无完整形式组合

已实际验证的调用链为：

```text
连续 filling + raw σ/band + 原 stationary normal immersion
  → HalfDiskWholeInteriorFilling
  → actual StartData + actual BandExit
  → HalfDiskActualPosition
  → SingleDiskClearing / HalfDiskActualClearing
  → HalfDiskWeakWhitneyMove
  → ClearedBoundaryTransfer
  → 实际 BoundaryData 与该单盘的 D.exists_move
```

新终端确实闭合了这条链，不再以 desired StartData/ExitData/Position/cleared interior/BoundaryData 为原始输入；本次之前的独审证据在 `whitney_exit/actual-clearing-peer-review/`。但它仍输入真实 smooth/injective/immersive σ 边界模型、raw band/full fibers/角符号、原 stationary 的 proper/normal 数据，以及 moving source chart。其环境是显式 C²，且是一个辅助盘。输出移动 stationary 的 proper regular chain；随后 moving map 的 weak homotopy 只有连续性，不声称它为浸入或 ambient isotopy。

另一条已证终端为 `WeakWhitneyComplement.complement_bijective_of_cleared_whitney_disks`：它实际消费**同一 stationary range**上的有限族 `BoundaryData`、其 moving patches 两两不交、留下恰一个交点、以及受保护的完整 normal-disk patch，再构造几何对偶并证明补包含的 π₁ 映射双射。其源码只 import `NormalImmersionComplement` 和 `FiniteWhitneyCancellation`，没有调用新 `HalfDiskWeakWhitneyMove`。在本次受审核心目录内，也没有找到把新终端组合进去的 theorem。

两者在 `BoundaryData` 类型上可对接，**这不等于已存在组合**。还须从任意原 algebraic dual 的 π₁ 配对/nullhomotopies 真实构造边界模型和有限盘族；选互不相交 moving patches 并保护保留的 normal disk；对所有盘使用同一个最终 stationary map，保持其它边界和清盘成果；搬运到原四维流形并处理原曲面的边界。不能逐盘分别得到不同的 `kᵢ` 后直接作为同一 `range k` 的族喂给补空间定理。

更上游的 Lemma3.1 必须从实际 algebraic dual 出发；目前没有完整入口 theorem 消去上述 raw band 和 finite-family 几何输入。因此没有“新 weak move 已在 Lean 中证明 Lemma3.1”的结论，更没有“已由 Lemma3.1 实例化 4.1→4.4→5.1”。`critical-path.json` 的 `casson_pi1_improvement`/`six_stage_geometric_control` 为 open 与此一致；其中较旧 remaining 列表有已被新单盘终端解决的子项，不能把列表更新当作最上层证明。

## 4. 建议直接立项的一个最高核心目标

**直接做原文 Theorem 4.4 的完整相对重新嵌入，不再扩展当前单盘消费链。** 目标固定为：

```text
输入：实际 smooth、零标架、标准生成元附着的有限六阶几何塔 T₆，
      带其原拓扑、整个 attaching region 和实际前三阶脊 C₁₋₃。
构造：真实七阶零标架塔 T₇ 及实际 embedding e : T₇ → T₆，
      e 在整个 attaching region 按原参数相容，保留 C₁₋₃，
      并证明包含 T₆\e(T₇) → T₆\C₁ 在每个实际补空间基点上诱导 π₁ 同构。
```

输入只能是几何塔的实际 handle/attachment/framing 数据，不能含 desired reembedding、补空间同构、可任意升阶或“某个后继 move 存在”的字段。输出必须在同一个旧 T₆ 内，不能用 `Stage.step` 外附的新空间冒充。

这是一个原文核心定理目标，不是为了通过检查新造的局部引理。它现在可以作为直接证明工程开工，但不能声称已经有可直接填洞的 Lean 声明：**首先必须把其真实几何塔输入、低阶脊和零标架规格落为对象，并证明所选具体模型满足这些规格。** 当前可用 `BranchingTower` 作底层实际空间，但其缺失的零标架/旧管比较不能隐去。原文 394 脚注 8 的完整 marked finite cancellation 是这项规格认证里的实际证明义务，而不是可当作新字段绕过的结果。已证单 kink 显式 cancellation 给了真实起点，完整外附着球对仍是该起点上明确未完成的工作。

若选择从原文证明推进，此同一目标的首个实质证明项应是 **4.1 的实际指定补空间计算与代数对偶构造**（1223–1245、原文 pp.387–388），继而真正实例化 Lemma3.1；不是再次证明一个无新 T₇ map 的单盘坐标性质。若这项几何无法构造，应保留 4.4 未证，不能把其完整输出放入中间结构后宣传 5.1 已可调用。

即使 4.4 最终完成，仍须完成 4.5、5.1 的控制与 S–B 识别、design/shrinking 和原空间实现。recognition 也没有免费落下：`recognition_reduction/RecognitionReduction.lean` 的最终定理仍把 recognition 明确作为函数参数，未证明该参数本身。

## 读取范围与依据

完整读取：`CandidateTargets.lean`；当前五个 exit/clearing/weak 终端；`WeakWhitneyComplement.lean`；`SingleKinkCancellation.lean`；`CoreExplicitCancellation.lean`。相关定义/终端读取：当前 `BranchingData`/`BranchingTower`、`FiniteGeneratorTubes`、`BoundaryPeriodicTube`、`FiniteKinkMarkedAttachment`、children 附着、compact Casson move 和 finite cancellation。另读原 `MODEL_AUDIT.md`、`FREEDMAN_5_1.md`、`ORIGINAL_SPACE_BRIDGE.md` 及 blueprint/critical-path 的相关部分；没有重审全部旧辅助证明。

主文献是本地完整 Freedman (1982), *The topology of four-dimensional manifolds*, JDG 17, 357–453，`research/sources/freedman1982.pdf`/`.txt`。本报告使用上表限定原文段落及 394 脚注8；不根据 OCR 把开法向盘改为闭盘，也不把 4.4、4.5、5.1 混为同一结果。本文件是依赖与定理合同审计，不是新的深定理证明证据。
