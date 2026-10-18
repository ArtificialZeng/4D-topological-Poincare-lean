# 独立核对 Claude 关键路径指导

审阅范围：只读 `research/claude_guidance/GUIDANCE.md`、`CriticalPath.lean`、其记录，以及下列实际 canonical/reference 接口。没有修改 Claude 文件、canonical、参考源码或原先冻结证明。本报告区分已证代码、条件归约和仍缺失的几何。

## 1. §1.1 的“紧集吞并不足以构造嵌套”判断错误

`GUIDANCE.md` §1.1 与 `CriticalPath.lean:129–149` 忽略了每次**先缩小所选开胞腔**。若紧 K 被整个 R4 开图 φ 含住，φ 的逆把 K 变成欧氏紧集；取足够大的有限半径闭球 C，再令 U=φ(ball C)。U 同胚 R4，而其闭包包含在紧集 φ(closedBall C) 中。无需要求原先未经缩小的整个 range φ 有紧闭包。

这不是新缺失的几何：`DifferentialGeometry/Topology/Cellular/CellNeighborhood.lean:9` 的 `exists_embeddedClosedCell_in_openEmbedding hφ hK hKφ` 已证明紧 K 包含于实际嵌入闭胞腔的内点，且整个胞腔留在图像内；`EmbeddedClosedCell` 的 carrier 为紧集。递归选取 K_(n+1) ∪ carrier(c_n)，再应用同一个紧集吞并接口，得到 U_n ⊆ carrier(c_n) ⊆ U_(n+1)。覆盖由原紧穷竭保证。因此无需把更强的“任意完整开胞腔 ∪ 紧集可同时吞并”提升为必要目标。

原文关于“一个任意未经缩小的开胞腔闭包可能不紧”本身正确，错误发生在由此断言所有递归均不可能。

## 2. Brown 端点与现成更短消费者

在当前 Mathlib、qinz 参考 Topology 和 canonical 中，按 Brown/monotone-union/open-cell/direct-limit 等名称及相关接口检索，**未发现**仅凭单调开 R^n 胞腔覆盖就直接输出全空间 R^n 同胚的完整现成端点。`DirectLimit/Basic.lean:142–195` 提供真实开包含、覆盖、紧集因子化与 σ紧性；`DirectLimit/Manifold.lean` 提供图册，不能直接把“流形极限”当“欧氏空间极限”。已有 Brown Schoenflies / cellular collapse 结论也不是这个同名端点。这里是受限检索结果，不是宣称整个参考工程无任何可辅助的引理。

已实际阅读全文的 Uspenskij《A short proof of a theorem of Morton Brown on chains of cells》§2 给出可复用思路：取一点紧化、压缩各胞腔补集得到球面逆系统，使用近同胚的逆极限定理。该论文确认所需 Brown 陈述，但不使 Lean 实现自动成立。[原文](https://arxiv.org/html/math/0404372v1)。

对**当前紧的原题 M**，不必先完成这条一般 Nat 并合定理：现成 `Topology/Sphere/TwoOpenCells.lean:11` 的 `nonempty_homeomorph_sphere_of_two_open_cells`，对 n≥1 的紧度量空间，只需两个真实 R^n 开嵌入及完整覆盖，就构造 S^n 同胚。取 p 处开图 u，K=M\range u 紧且避 p；在实际 puncture 中仅吞并这个 K，即得第二开胞腔。两图已覆盖 M。`Manifold/EuclideanCellCover.lean:12` 提供 u；`PunctureLocalPrerequisites.lean:78–81` 提供由原题假设导出的可度量性。新 `research/compact_engulfing_endpoint` 只对此做显式条件消费者，不证明所需四维紧集吞并。

因此 Brown 是一个有效且可独立研究的工具，不能据现有指导认定它是当前原题识别的必经下一步。

## 3. 外链骨架的准确状态

`CriticalPath.lean` 诚实标明不纳入提交构建、含有有意的缺口；三处 `sorry` 正在行 71、127、149，分别为 recognition、Brown 单调并、强化吞并。root 在本目录 `evidence/claude-recheck.json` / `.log` 已真正独立重编并记录恰三条 sorry 警告。

`poincare_4d_topological_of_recognition`（85–99）确实正确接起已有紧性、二可数、去点可缩、无穷远单连通和一点紧化端点；其**证明体是一个完整的条件归约**，但所得 Lean 常量仍依赖 `sorryAx`，不是无缺口原题证明。`recognition_R4` 是这条选定外链的未证输入；把全部深内容打包进一条命名定理并不证明它是唯一不可再分的数学缺口。

Layer 2 到 recognition 的递归只在 151–165 的注释中描述，未写成 Lean 定理，更未从两个真实已证子定理导出 recognition。原“不可嵌套”的解释还需按 §1 更正。“任意该吞并证明就是 DET 证明／绝无更短路线”的绝对等价或不可能性判断没有在本骨架中证明，也未给出精确的双向文献归约；可保留为深度风险判断，不能作为已证事实。

## 4. 两项“缺失桥”其实已有精确接口

- `GUIDANCE.md` §2.1 / §6 T4 所称 puncture atlas 桥，canonical 已有 `PunctureCWBridge.punctureChartedSpace`，见 `PunctureLocalPrerequisites.lean:97–101`。它是可显式 `letI` 的定义，不一定由骨架当前四个 imports 自动搜到。相邻 103–117 行已有局部紧性、强局部可缩等消费者。新增一个同义 instance 可以方便 elaboration，却不是填上全工程原本不存在的数学桥。
- §2.2 的 one-ended 应用事实已由更强的 `EndNeighborhoods.exists_compact_superset_simplyConnected_compl`（125–155）提供：实际任意紧集有紧超集，补集单连通，故连通。不必重建一次 punctured chart end 论证才获得这一应用条件。

## 5. 基础设施与文献范围

“Mathlib 本身没有某类基础设施”不推出“整个已接入工程为 0%”。参考源实际已有 `Topology/Morse/Cancellation/Flow/CancelFlow.lean:214–254` 的真实完整流、逆时间及联合光滑性接口，并有 `Topology/Handle/{Manifold,SmoothStage}.lean`，以及 `PiecewiseLinear/IsSmoothHandleStageAdjunctionZero.lean:18` 等具体句柄阶段结果。它们是否满足四维 proper/relative 消去的最终合同仍须逐项核对；本审阅没有新编译整个 Morse/handle 库，也不将源码存在等同完整可直接应用。

关于 pair 必须保留附着区域、内部抽象同胚不足替换、抽象塔单连通不等于受控环境实现、可缩不等于 R4、零框架必须在独立比较背景中校准、含 sorry 的骨架不能进口主构建，这些提醒正确且与当前 checkpoint 范围一致。建议消费点和缺口台账也有工程价值；但“所有模块均没有 consumer／完整库没有上述基础设施／任一新骨架是无条件可发表成果”等断言不由该文件给出证据，不能照搬为验收结论。

## 结论

保留指导中的诚实缺口标记和 pair/环境控制纪律；修正 §1.1 与已有接口漏检。核心未证四维几何仍是紧集吞并／受控 Casson 实现一类深步骤。已有代码允许把原题的外层消费进一步缩为“实际 puncture 紧集吞并 ⇒ 两开胞腔覆盖 ⇒ S4”，不必先新增一般 Brown 单调并。
