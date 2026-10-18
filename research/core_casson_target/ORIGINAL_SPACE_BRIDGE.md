# 原空间到 Casson 相对标准化：尚缺的实际桥

审计日期：2026-10-17。范围是原 benchmark 的 `M`，以及如何在其相关实际空间内使用 Casson 相对标准化；不是又一个独立 plumbing 模型的定义。本文没有修改 canonical、reference、冻结研究源或配置，没有新增 Lean 公理、结构字段或证明。当前主线仍为 527 模块检查点。

**结论：已有局部商空间、标记和同伦计算，并未给出 Freedman 对原 `M` 所用的光滑 proper 5 维 h-cobordism。qinz 确实已有实质 Morse/handle 证明，不能笼统说这些库不存在；但其现成自动 h-cobordism 消费者受 `6 ≤ n`、紧带和已有光滑结构限制。最末端消去引理虽不要求 `6 ≤ n`，却仍须真正构造梯度流的唯一交轨和非退化数据。**

## 1. 原文究竟断言什么

主要依据是 Freedman, *The topology of four-dimensional manifolds*, J. Differential Geometry **17** (1982), 357–453。以下页码为印刷页码；[本地完整主文 PDF](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.pdf)，[文本](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt)。p.366 的关键假设另以原扫描图核对，见 [p.366 图像](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/evidence/freedman-366.png)。

- **Corollary 1.2，p.366：**输入是与 `ℝ⁴` **proper-homotopy equivalent** 的拓扑 4-manifold `V`，输出 `V ≃ₜ ℝ⁴`。正文的证明不是“contractible 直接等于欧氏空间”：先用 smoothing theory，再构造 proper h-cobordism，最后用 proper h-cobordism theorem。
- 其 smoothing 步引用原文 [32]、[33]（Kirby–Siebenmann）：非紧流形的拓扑切微丛分类映射须提升到 `BO(n)`；在所用 contractible 情况下无该提升障碍。这是一个真正的光滑化定理步骤，不能由已有 `ChartedSpace E4 P` 或沿已知同胚搬运结构替代。本文只核对 Freedman 对它的使用，**未独立审计这两部参考的完整证明或形式化**。
- Corollary 证明给出的候选是
  `W = (VΣ × [0,1)) ∪ (int B⁴ × {1}) ⊂ VΣ × [0,1]`，
  两个端为 `VΣ × {0}` 和 `int B⁴ × {1}`。`int B⁴` 是 `VΣ` 内真实光滑球的内部；不是把待证的整个 `V` 先假定为球。
- **Theorem 10.3，完整陈述 p.435：**`(W⁵; V,V')` 是 simply connected 的 **smooth proper h-cobordism**，`W` simply connected at infinity；若侧边 `C = ∂W \ (V ∪ V')` 非空，须已经给定 `C ≅diff (C∩V)×I` 的乘积结构。结论是 `W ≃ₜ V×I`，并延伸给定侧边乘积。它不是一般非紧空间的普通 hEq 识别，也不声称 diffeomorphic product。
- 原文 p.366 证明引用编号“10.4”，但所用 proper h-cobordism 定理在 p.365 的预告及 p.435 的完整陈述均编号 **10.3**；§10 也有同样旧编号残留。报告按实际陈述定位，不据此发明另一个已证 API。

**应避免把原文括号缩写当更弱的形式化输入。**p.366 的扫描写的是 `π₁(V)=0, H₂(V;ℤ)=0` 及 SCI，`H₂` 不是 OCR 可自行改成的全部约化同调；而 p.436 特别说明 SCI 允许多个端，例如 `S³×ℝ`。该例也有 `π₁=0,H₂=0`，所以不能不加解释地将这段括号当作对任意开 4-manifold 的完整 recognition 合同。安全消费对象是 Cor1.2 的主假设 proper-hEq；对于本项目更强的 contractibility 与 cofinal connected complements，仍须证明它们通往所需 proper 几何的实际桥。

## 2. 从当前原题出发，哪些数据已真正得到

原 benchmark 的数据是 `M` 的 `T2Space`、`ChartedSpace Euclidean4 M` 和 `h : M ≃ₕ Sphere4`；不能额外假定光滑 `M`、已知 handle decomposition 或目标 homeomorphism。

已独立核验的 [RecognitionReduction](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/recognition_reduction/RecognitionReduction.lean) 使用现有 canonical 结果，对所选 `p:M` 的 `P=M\{p}` 导出：

1. 原拓扑的开子空间 4 维图册、Hausdorff/second countable；
2. `ContractibleSpace P`；
3. `SimplyConnectedAtInfinity P`；
4. 对每个 compact `K⊂P`，存在 compact `L⊃K`，`Lᶜ` **IsConnected**。此项直接来自现有 simply-connected-complement 定理，不需要再做 annulus 猜测。

该 reduction 仅在把 recognition **明确作为函数参数**时推出原题，未证明 recognition 本身。普通 contractibility/hEq 没有把 proper 同伦自动交出来。

有一个非常具体的警告：对上述候选 `W`，朴素投影 `W→VΣ` 不是所需 proper retraction。取球外固定 `x`，`(x,1−1/m)` 在 `W` 没有极限，却全被投影到 compact singleton `{x}`；因此不能把 `t↦(1−s)t` 的普通回缩直接包装成 proper h-cobordism 数据。

## 3. Casson 标准化在原证明中的实际使用位置

原文 §10 不是在任意抽象 Casson 商上得到一个 homeomorphism 后直接结束原题。它需要如下有环境、有标记的链条：

- p.436 的 Lemma10.1 对实际光滑中间 4-manifold 内的**两族有限紧 immersed surfaces**施行 Casson moves；两族须分别 `π₁`-negligible，有实际几何对偶球，交点在基本群上配对。单个 immersed disk 的整数交点和或父 inclusion 的 `π₁` 零映射不是这组输入。
- pp.437–439 的 Theorem10.1 从实际 immersed surfaces、几何对偶球、偶自交、实际 Whitney loop 及 `M⊂M₁⊂…⊂M₆` 每步 `π₁` 零映射，构造在指定补空间中嵌入的 **π₁-negligible 6-stage Whitney tower**。这里的“multiple death”必须发生在原环境的这些嵌入空间上，不能用一个独立 tower 的抽象同伦类型替换。
- p.439（紧 5 维热身 Thm10.2）和 pp.448–451（proper 情形）用 Theorems5.1、1.1，把相对 attaching region 的 topological 2-handles **thread through 这些真实 towers**。需要圆盘边界/附着 collar 与原 Whitney 数据匹配，尤其首层 framing 由对偶/偶性交代；不能把目前“边界绕数修正”径直称 Kirby 零标架。
- 随后是原中间 level 上的 **ambient topological Whitney isotopy**，沿 Morse gradient 移回正确 level，并向上 taper 成恒等。它把 ascending/descending spheres 改成实际几何 `δᵢⱼ` 配对。只知道附着映射自由同伦、整体 map 零伦、商空间 hEq 或 intrinsic ball homeo，均未提供这个环境操作。
- pp.440–451 的 proper 证明还要受控 exhaustion、局部有限的 slabs/blocks 和多次 `π₁` death。最后的块已是拓扑范畴；p.451 明确用拓扑 Morse cancellation。产品线从不穿越超过两个 `Zᵢ`，这是整条非紧乘积构造的控制，不能用任意无限复合替代。

因此，相对 Casson 定理的“原空间消费者”应输入**在实际中间 4-manifold 中构造出的 tower embedding、附着标记和 framing/collar 兼容性**，输出同一环境中的 Whitney replacement / isotopy，最终进入 proper 5 维分块消去；不能只输出独立 quotient 的 unmarked homeomorphism。

## 4. qinz 库的真实可复用接口与阻断处

这里的维数 `n` 是 ambient smooth `M` 的实维数；5 维 cobordism 必须取 `n=5`，不能把其 4 维中间 level 或额外坐标任意改成 `n=6`。

| 现有接口（reference 内相对路径） | 真正已证明的可复用输出 | 在本目标处仍须构造/不满足的输入 |
|---|---|---|
| `Topology/Cobordism/HCobordism.lean:14` `hcobordism_strip`；`:66` inclusion-hEq 版 | 紧 regular strip 的 ambient **diffeomorphism**，搬运两个 sublevels/levels | 显式 `6≤n`；已有 smooth boundaryless ambient `M`、smooth `f`、compact strip、regular ends、strip/levels SC、相对同调消失。不是 proper 5D 定理。 |
| `Morse/Handle/MiddleHandles.lean` `product_of_middle_indices`，`Middle/MiddleStep.lean:14` `exists_middle_cancel_step` | 有限 critical-point 消去归纳 | 同样 `6≤n`。其自动构造消去对的下游 Middle/Whitney 链也带此维数条件，不能给 5D 填 `by omega`。 |
| `Morse/Strip/Existence.lean:12` `exists_morseStrip` | 给定光滑函数的**紧** regular band 内 Morse 修改，保留带外数据 | 不产生原拓扑空间的 smoothing；不直接产生非紧空间的 proper Morse exhaustion。 |
| `Morse/Existence.lean:253` `exists_morse_function` | 已有光滑结构的 **CompactSpace** 上存在 Morse function | `P` / proper `W` 非紧；要另做 proper exhaustion 及受控修改，不能漏掉 CompactSpace。 |
| `Morse/InteriorCellAttachment.lean:18`（及 `CellAttachment`） | 单 critical point 带的 cell-adjunction **HomotopyEquivUnder** | 已有真实 smooth function、Morse 非退化/index、紧带、唯一 critical point 和相关内部条件。cell hEq 不是 thick-handle embedding/homeo。 |
| `Morse/RelativeHandleAttachment.lean:194` `exists_morseHandleAdjunction_homeomorph_roundedSublevel_on_set` | **真实 thick handle adjunction** 与 rounded sublevel 的 homeomorphism，附着及带外点式公式 | 已给 actual MorseChart 和若干正半径/rounding inequalities。这是可复用几何消费者，但没有从当前 anonymous filled quotient 得到该 chart。 |
| `Morse/HandleEmbedding.lean`；`Morse/HandleCollar.lean:513,610` | 对给定 Morse 模型/图册，实际 cocore attaching embedding 与 collar 的光滑几何 | 仍先要实际 Morse 数据和尺寸约束；现有 C0 边界领圈不自动升级为它们。 |
| `Handle/SmoothStage.lean:15` `IsSmoothHandleStage` | 其指定类别的光滑 stage 及沿已知 homeo 的运输 | **硬编码 `EuclideanHalfSpace 3`、`𝓡∂3`**。这不是本项目 4 维 stage 的 smoothing 定理。 |
| `Handle/Manifold.lean:20,38` `chartedSpaceOfHomeomorph` / `isManifoldOfHomeomorph` | 沿**已经给定的** homeomorphism 搬运 charted/smooth 结构 | 若用它获得当前缺失 homeomorphism 就是循环。本文只读 transport section 与选择的 attachment endpoints，未审全文件。 |
| `Ends/ProperMaps.lean` | `IsProperMap` 与 ends 的若干接口 | 不是 proper deformation-retraction / proper-h-cobordism 识别定理；不能以文件名替代所需 uniform 控制。 |

### 不受 `6≤n` 限制的末端消去，究竟还缺什么

完整读取了 `Morse/Cancellation/{FirstCancellation,CancellingPair,CancelPair}.lean`：

- `FirstCancellation.exists_cancel_pair`（line12）在已给 `isCancellingPair I f a' b' p q` 时，真正构造取消 critical points 的 smooth function；其签名**不含 `6≤n`**。所以不能说整个库“所有 cancellation 都不能用于 5D”。
- 但 `CancellingPair.lean:18` 的 `isCancellingPair` 不是代数交点条件：它要真实 `MorseStrip`、恰好两个 critical points、相邻 Morse indices、`GradientLikeStrip`、图册小球/分离/中间 level 条件，以及 `sardMap` 的一个零点 `w₀`；其**全部零点均为 `w₀` 的正实倍数**，且该点 `fderiv` **surjective**。这是唯一连接流线（除正参数化）和横截非退化性的精确信息。
- `CancelPair.exists_cancel_pair_index_zero` / `_strip` 给的是另一条真实 `GradientLikeStrip` + `goodPair` 输入接口；也没有把任意拓扑商声明为一个 cancel pair。
- 当前 `FilledParent` 或已算的 `π₁` 杀灭没有给 `W,f,p,q,D,sardMap`，更没有证明唯一零射线与其微分满射。调用这个末端引理前，缺的正是这些实际对象和证明；不能新增一个“cancellation certificate”字段把它们当已取得。
- 特别是 Freedman 的 Whitney replacement 之后只有拓扑 handles/ambient isotopy，未必继续拥有参考库要求的 smooth gradient flow。应证明相应的**拓扑** handle cancellation 消费者，或严密证明足够的额外平滑兼容；不能把 topological product 误装成 reference 的 diffeomorphism 输出。

## 5. 最短、非循环的原空间 consumer 合同

下面是待证的真实证明步骤，不是新增假设，也不是以它们为字段宣告完成。

**入口：**只取原 `M,h`，用既有结果取得 `P` 的上述四项性质。之后选择同一 `P` 上与原拓扑相容的光滑结构，并选真实 smooth embedded ball。必须交付兼容 chart 的存在证明；不能先给 `P≃ₜℝ⁴` 再 transport。

**proper 几何桥：**在实际 `PΣ×I` 的上述子空间定义 `W`，识别两个端与可能侧边，并从 `P` 的 contractibility/受控端性质证明它确实满足 Thm10.3 输入。具体要得到 proper 的端映射及 proper 同伦：对每个 compact `K⊂W`，存在同一个 compact `L⊂W`，使整个时间区间的同伦均不把 `W\L` 送入 `K`。还要证明 `W` 的 manifold/smooth-boundary 结构、SC、SCI 和侧边 product；ordinary `HomotopyEquiv` 不能代替这些断言。若采用“先证 `P` proper-hEq `ℝ⁴`”路线，则该 proper-hEq 本身也是待证桥，不能从普通 contractibility 推断。

**真正的 5D 中间 level 桥：**给 proper Morse exhaustion，建立局部有限 2/3-handle 分块；在原 level 内提取两族几何球和 dual/Whitney data，并证明 multiple-death 环境。把相对 Casson 标准化用于这些**嵌入且标记相符的 towers**，得到环境 Whitney isotopy，然后执行拓扑消去与受控块间产品拼接。参考库现有 compact/high-dimensional 部分可提供部件，不能替代这整个 5D 环节。

**出口：**取得实际 `W≃ₜP×I` 的端/侧相容产品后，限制到另一端得到 `P≃ₜℝ⁴`，再调用已有 puncture endpoint 回到 `M≃ₜS⁴`。这条出口不需要重新证明原题的 puncture contractibility，也不需要把另一套独立模型的 atlas 数量当作进度证据。

优先的下一实质交付应是上述 **proper 几何桥的实际构造/定理**（含 uniform proper 同伦和端相容），或 5D proper-handle 路线中第一个真实环境 Whitney-tower 消费者。若它们做不出，应精确保留为未证；继续给独立 plumbing 增加 intrinsic 图册、map nullity 或定义一个目标 Prop，不会自动缩短原 `M` 的这个缺口。

## 6. 与当前模型目标的关系与审计边界

[CandidateTargets.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean) 把有限填充的完整 marked ball-pair、无终端分支树、以及仅保留开 root attaching region 的 trim 明确列为 **candidate obligations**。这些是可检验目标，**不是已证 framing/model 识别**。即使其有限目标将来证明，也仍须把相对标准化接到上节 actual middle-level geometry。原文 Thm1.1 的 pair statement 不能无证明升级成任意逐点 attaching parameter 的固定结论。

本报告是源码合同和 primary proof-chain 的只读审计；没有宣称新 fresh Lean/axiom gate，也没有复核整部 qinz 的全部传递依赖。精确已读文件、各自 SHA256 和读取范围见 [read-source manifest](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/evidence/original-space-read-sources.json)。大文件的未读辅助证明、Kirby–Siebenmann smoothing 原证明、proper Morse/exhaustion 全存在性和原环境 Casson embedding 仍明确未核验/未形式化。未编辑任何被冻结的数学源码。
