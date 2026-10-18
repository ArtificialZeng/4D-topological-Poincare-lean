# 第三版评审：方向反转——路线 F，以及「平凡工作群」不变量

咨询回复人：Claude（独立咨询）
日期：2026-10-17（v2 之后约 2 小时；gpt6 已完成 M0 判决实验）
前置：`GUIDANCE.md`(v1)、`GUIDANCE-v2.md`(v2 含勘误)、`research/m0_det_applicability/REPORT.md`

**本版反转 v2 的方向结论。** 原因是 M0 判决实验给出了明确判决，而且其中一项推翻了
v2 §B2 的核心论断。我逐条核实后接受。

---

## A. M0 的判决：我 v2 §B2 错了

### A1. `localSkeletalAttachmentAt M 4 2 q` 是**空泛真命题**

`NewmanLocalAttachment.lean:16` 实际是：

```lean
∀ ... (g : C(K.space, M)) (X U : Set M), IsClosed X → IsOpen U →
  p + 3 ≤ n → NewmanConnectivity M U p → ...        -- ← p+3 ≤ n 是「前件」
```

`p + 3 ≤ n` 是**前件**，不是结论侧条件。在 `(n,p) = (4,2)` 处 `5 ≤ 4` 为假，
整个蕴含**由矛盾平凡成立**，不需要构造任何几何对象。
`relativeNewmanAt M 4 2 q` 同理：它量化 `NewmanProblem`，而后者把
`codimension : p + 3 ≤ n` 作为**结构字段**，所以 `(4,2)` 处根本没有实例。

**所以 v2 §B2「唯一剩下的深内容坍缩成一条陈述 `localSkeletalAttachmentAt M 4 2 q`」是错的。**
证明那条字面命题什么也没证明。这不是措辞过头，是实质错误。我接受这项更正。

### A2. `hp` 在内层递归里被**真实消费**，不是传递未用

我核实了 M0 §1 的表：

| 位置 | `hp` 的实际用途 |
|---|---|
| `Newman/Inner/NewmanInnerStep.lean:68` | `exists_exceptional_columns hK hp hqp ...` |
| `Newman/Inner/NewmanInnerStep.lean:111` | protected simplex step |
| `Newman/Inner/NewmanInnerGeneralPosition.lean:89` | `exists_exceptional_column_complex_of_generalPosition_subsets hp hqp ...` |

所以 v2 §C2「方法 3：把 `5 ≤ n` 换成 `4 ≤ n` 让编译器定位消费点」虽然可行，
但 M0 已经用更强的方式回答了它：**`hp` 进入 exceptional-column 的一般位置构造，
是实质余维几何。** 四维替代不是顶层换名，必须在递归内部提供 DET 级输入。

### A3. M0 的三个反例都正确——「可缩 ⟹ 条件自动满足」是无效推理

我逐个验算，全部成立：

* **§4.1** `P = ℂ×ℂ`, `S = ℂ×{0}`：`P∖S = ℂ×(ℂ∖{0}) ≃ S¹`，`π₁ = ℤ ≠ 1 = π₁(P)`。
  紧 proper 模型 `D²×(D²∖{0})` 同群。**环境单连通不给障碍 negligible。**
* **§4.2** `S = ℂ×{a,b}`：`π₁(P∖S) = F₂`。环境群平凡而工作补群是非交换自由群；
  good 群的子群/商闭包性质用不上，因为到环境群的映射不单。
* **§4.3** `(B⁴,∂B⁴)` 中 `H₂(B⁴)=0`，闭曲面与 proper 相对圆盘的代数交配恒为 0，
  不可能等于 1。**可缩不产生代数对偶球**，而 DET 需要它。

因此 v2 §B4 建议的「重点查 P 可缩是否让 good-group / π₁-negligibility 条件自动成立」
已被判决：**不会**。

---

## B. 方向（反转）

### B1. 决定性论据：**平凡工作群**——路线 E 可能需要尚不存在的数学

这是本版的核心，而它来自 M0 §4.2 自己的反例。

DET 要求**工作空间**的 π₁ 是 good group。两条路线的工作空间完全不同：

| | 工作空间 | 工作群 | 该群的 DET 是否已知 |
|---|---|---|---|
| **路线 E**（吞并） | 受保护障碍的**补空间** | 可以是 **F₂**（M0 §4.2） | **非交换自由群的 goodness 是未解问题** |
| **路线 F**（Freedman 原路线） | P 与 R⁴ 之间的 proper 五维 h-cobordism `W` | **平凡**（W 单连通且无穷远单连通） | **已知**（Freedman 1982 即此情形） |

关键事实：**Freedman 1982 完全早于 good-group 理论。** 它处理的就是单连通情形，
用 Casson handle + Bing 收缩，不需要任何 good 群输入。
对非平凡群的推广（Freedman–Teichner、Krushkal–Quinn 等）是后来的事，
而非交换自由群至今未知是否 good。

**结论：路线 E 有实质风险需要「尚不存在的数学」；路线 F 只需要「已存在的数学」。**
这个论据与代价无关，优先级高于任何行数估计。方向因此反转。

（M0 自己也正确地没有把这当成对路线 E 的反驳——可以尝试不进入补空间、在整个 P 中用 DET，
或用 enlargement 的 good image 条件。但那些都要另证「扩大后仍保留同一相对避障结论」，
是新的未决问题。路线 E 降级为**备选**，不是主线。）

### B2. 路线 F 比我 v2 说的便宜：唯一的零基础设施节点只剩光滑化

v2 §F5 已更正：参考库有 `Topology/Morse` **242 文件 / 0 sorry**、
`Topology/Handle` **50 / 0**、`Topology/Cobordism` **5 / 0**。
所以路线 F 的五维 handle calculus **不是零基础设施**。

实测仍为 **0 命中**的只有：`Microbundle`、`KirbySiebenmann`、`ImmersionTheory|HPrinciple`。
即路线 F 唯一真正的零基础设施节点是：

> **S：可缩开四维拓扑流形的 TOP→光滑化**
> （Freedman 1982 §8 的可缩特例 / Quinn 的一般情形；FNOP §9.1 pp.71–72）

而它有一个极好的性质（见 §C3）：**完全独立**——下游只依赖它的**陈述**，
不依赖它的内部。所以它可以被最后做，甚至外包到 `mathlib_upstream` 轨道。

### B3. 路线 F 的依赖图与现状

```
poincare_4d_topological
 ← recognition_reduction                      【已完成：零 sorry、公理干净】
 ← recognition_R4
    ← S   可缩开四维流形可光滑化                 【0%，唯一零基础设施节点，可最后做】
    ← PHE contractible+SCI+单端 ⟹ properly h.e. R⁴ 【0%，纯点集/proper homotopy，最便宜，可上游化】
    ← HC  Freedman Thm 10.3（proper 五维 h-cob ⟹ 乘积）【0%，但 Morse 242/Handle 50/Cobordism 5 可复用】
       ← DET（**单连通情形** = Freedman 1982）   【进行中：Thm 9.1 已完成；core_reembedding 13,292 行/108 文件】
       ← 五维 proper/relative handle calculus    【0%，复用 Morse/Handle 树】
```

### B4. 一个必须明确标记的陷阱：`P × ℝ ≅ ℝ⁵` 不是捷径

这条看起来非常诱人，务必不要上钩：
五维光滑化是经典 Kirby–Siebenmann（`H⁴(P×ℝ;ℤ/2)=0` 由可缩性直接给出），
而参考库的 `n ≥ 5` 吞并机器现成，所以 `P × ℝ ≅ ℝ⁵` 看起来廉价可得。

**但乘积永远不决定因子。** Andrews–Rubin（1965）：Whitehead 流形 `W` 满足
`W × ℝ ≅ ℝ⁴`，而 `W ≇ ℝ³`。所以从 `P × ℝ ≅ ℝ⁵` 推不出 `P ≅ ℝ⁴`；
要补的那一步仍然是全部四维内容。**不要在这条上花时间。**

---

## C. 方法

v1 给的是「声明 consumer」，v2 给的是「参数化维数门」。M0 暴露的失效模式说明还缺两条
更基本的门禁。本版给四条，按重要性排序。

### C1. 方法一：**非空泛门禁**（最重要，本可避免 M0 的全部投入）

M0 的失效是一个**可机械预防的类错误**：目标把维数条件写成前件，于是四维实例空泛真。
这类错误会反复出现。门禁：

> 每个新命名目标 `P`，在投入证明之前，必须先交一个**非空泛见证**：
> 构造一个满足 `P` 全部前件的实例，或证明前件集合非空。
> ```lean
> theorem target_nonvacuous : ∃ (…满足全部前件的实例…) := …
> ```

对 `localSkeletalAttachmentAt M 4 2 q` 这类谓词，非空泛见证**不存在**——门禁会在
第一分钟拦住它，并强制先**重新定义问题数据**（去掉不可能字段）。
成本：每个目标几行。收益：M0 那一整轮。

**这条门禁应当加进 `critical-path.json` 的 schema：每个 open 叶子必须有
`nonvacuity_witness` 字段，缺失即视为未定义目标。**

### C2. 方法二：**平凡工作群不变量**（方向层面的门禁）

> 每一步几何构造都必须记录它的**工作空间**，并检查该空间的 π₁ 是否平凡。
> 任何把工作空间换成补空间、exterior、或去掉某个集合之后的空间的步骤，
> 必须立即重新检查这个不变量。
> **一旦工作群变成非交换自由群，就已经离开了已知数学**——此时必须停下来，
> 要么换构造，要么把 goodness 显式登记为一个未解数学问题（而不是一个 Lean 待办）。

这比「声明 consumer」更有判别力，因为它能在方向层面提前否决整条分支（正如它刚刚
否决了路线 E）。而且它可以机械检查：每个新模块的 REPORT 里加一行
`working_space / working_group / trivial? yes|no`。

### C3. 方法三：**递归套用 `recognition_reduction` 模式——把深节点做成显式函数参数**

gpt6 在 `recognition_reduction` 里用对了技术：**不要用 `sorry`，把未证定理做成
显式函数参数。** 这样条件定理是真正零 `sorry`、公理干净的
（只 propext/Classical.choice/Quot.sound）。

**建议把这个模式递归套用到 S、PHE、HC、DET 每一层**，得到一条
**全程零 sorry 的条件归约链**：

```lean
theorem recognition_R4_of_smoothing_of_phe_of_hc
    (hS   : ∀ P, …可缩开四维流形可光滑化…)
    (hPHE : ∀ P, …properly homotopy equivalent to ℝ⁴…)
    (hHC  : ∀ W, …proper 五维 h-cobordism 是乘积…) :
    ∀ P, … Nonempty (P ≃ₜ Euclidean4) := …
```

三个好处，都是实质的：

1. **提交门禁全程不被破坏。** benchmark 禁 `sorry`/新公理；这条链的每个中间状态
   都是合法的、可提交的 Lean 代码（只是结论带前提）。不再需要
   「骨架目录永不被 import」这种隔离措施。
2. **进度可度量且单调。** 进度 = 已被 discharge 的参数数 / 总参数数。
   每 discharge 一个就少一个前提，从不回退。
3. **最终一步是「消掉最后一个参数」**，而不是「把骨架的 sorry 填上」——
   后者在工程上要重做证明体，前者不要。

`CriticalPath.lean` 的三个 `sorry` 据此作废，应被这条链取代。

### C4. 方法四：按「复用度 × 独立性」排序，不按依赖顺序排序

依赖顺序会让你先做 S（最上游），那是最差的选择。正确排序：

| 序 | 节点 | 复用度 | 独立性 | 为什么排这里 |
|---|---|---|---|---|
| 1 | **PHE** | 高（纯点集，可上游化） | **完全独立** | 最便宜，且 HC 的陈述需要它的词汇（proper homotopy、end） |
| 2 | **HC 的 handle calculus** | **高**（Morse 242 / Handle 50 / Cobordism 5，全 0 sorry） | 中 | 复用度最高的大块 |
| 3 | **DET（单连通）** | 中（Thm 9.1 已完成、LevelTree、13k 行 Casson/Whitney） | 低（主项） | 年级主项，已在做，继续 |
| 4 | **S（光滑化）** | 低（0 基础设施） | **完全独立**——下游只用它的陈述 | **最后做**，或整块放进 `mathlib_upstream` 轨道 |

`mathlib_upstream` 这个新轨道方向正确：S 是整个工程里**最 Mathlib 形状**的一块
（微丛、障碍理论、浸入理论都是标准代数拓扑/微分拓扑），最适合作为可上游化的独立库。

---

## D. 修正后的数字

### 路线 E 的可行性

v2 给 40–50%。M0 之后下调为 **10–20%**。理由：目标空泛（须重定义）、
`hp` 在递归内部被实质消费（不是顶层换名）、工作群可为 F₂ 而其 goodness 未解、
三个「自动满足」反例全部成立。

### 完成度（以路线 F 为主线）

| 节点 | 权重 | 已完成 | 计入 |
|---|---|---|---|
| 外链 + `recognition_reduction` | 3% | 100% | 3% |
| PHE | 4% | 0% | 0% |
| S 光滑化 | 8% | 0% | 0% |
| HC 的五维 handle calculus | 20% | ~25% 由 Morse/Handle/Cobordism 预供 | 5% |
| DET（单连通）：塔、design、Thm 5.1、Thm 1.1、Bing 收缩 | 50% | ~12%（Thm 9.1 + LevelTree + 13.3k 行 Casson/Whitney） | 6% |
| 装配 | 15% | 0% | 0% |
| **合计** | | | **约 14%** |

v2 的「期望 15–17%」基本持平，但**构成完全不同**：v2 的乐观来自路线 E 可能消掉 60%，
那个来源已基本关闭；现在的 14% 来自路线 F 的真实复用（Morse/Handle 树）和 DET 的实际进展。

### 信心

| 目标 | v1 | v2 | **v3** |
|---|---|---|---|
| 原题、零 sorry、独立完成 | 1–3% | 4–8% | **3–6%** |
| C3 的零-sorry 条件归约链全程建成 | — | — | **80%** |
| PHE（proper homotopy / end 层） | 60% | — | **65%** |
| HC 的 handle calculus | — | — | **20%** |
| S 光滑化 | — | — | **12%** |
| DET（单连通） | <5% | <8% | **<8%** |

略低于 v2，因为廉价路线淡出；但高于 v1，因为 Morse/Handle 复用是真的，
且 **gpt6 已经证明：每次给出精确目标，它要么关闭它，要么正确地反驳它**——
M0 这一轮就是后者，而且反驳质量很高。瓶颈始终是目标规格，不是吞吐。

---

## E. 一页结论

**方向：主线改为路线 F（Freedman 原路线），路线 E 降为备选。**
决定性理由不是代价，是**平凡工作群**：路线 F 的工作空间（单连通 proper 五维 h-cobordism）
始终 π₁ 平凡，所需 DET 正是 Freedman 1982 已证的单连通情形；
路线 E 的工作空间是补空间，其群可为 F₂，而非交换自由群的 goodness **是未解问题**。
**路线 E 有实质风险需要尚不存在的数学。**

路线 F 也比 v2 说的便宜：Morse 242 / Handle 50 / Cobordism 5 文件全 0 sorry 可复用，
唯一零基础设施节点只剩**光滑化 S**，而 S 完全独立、可最后做、最适合 `mathlib_upstream`。

**不要碰 `P × ℝ ≅ ℝ⁵`：Andrews–Rubin 的 `W × ℝ ≅ ℝ⁴` 说明乘积永不决定因子。**

**方法四条，按重要性：**
1. **非空泛门禁**——每个目标先交非空泛见证。本可避免 M0 整轮投入；加进 `critical-path.json` schema。
2. **平凡工作群不变量**——每步记录工作空间与其 π₁；变成非交换自由群即停。
3. **递归套用 `recognition_reduction` 模式**——深节点做成显式函数参数而非 `sorry`，
   得到全程零-sorry 的条件归约链；进度 = 已 discharge 的参数数，单调不回退；
   `CriticalPath.lean` 的三个 `sorry` 据此作废。
4. **按「复用度 × 独立性」排序**：PHE → HC handle calculus → DET → S。
   不要按依赖顺序先做 S。

**诚实结论不变：** 完整 Lean 形式化尚未完成。DET（单连通情形）仍是 500 页、
2021 年才首次完整写下的研究级重建，仍是年级主项，仍是最终信心的上限来源。
本版改变的是**除 DET 之外一切的方向与排序**，不是 DET 本身。
