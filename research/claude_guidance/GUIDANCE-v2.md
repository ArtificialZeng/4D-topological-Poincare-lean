# 第二版全面评审：最快全盘形式化的方向与方法

咨询回复人：Claude（独立咨询）
日期：2026-10-17（v1 之后约 1 小时，gpt6 已有实质方向变化）
前置：`GUIDANCE.md`（v1）、`CriticalPath.lean`、`critical-path.json`

**本版的核心是一个新发现的结构事实（§B1），它改变方向结论。** v1 的 §1（吞并接口必须嵌套）
和 §7（陷阱清单）仍然有效；v1 的 §3 依赖图和 §8 规模估计被本版**修正**。

---

## A. 状态更新：v1 之后发生的三件事

1. **`research/recognition_reduction/` 采纳并改进了 v1 的骨架。**
   它把 recognition 定理做成**显式函数参数**而不是 `sorry`，于是
   `poincare_4d_topological_of_recognition` 是真正零 `sorry`、公理干净的
   （只 propext/Classical.choice/Quot.sound）。并且 v1 §2.2 建议的单端性假设
   被 `cofinalConnectedComplements_puncture` **从原假设证明**了。
   这比我的版本好。外链自此正式闭合。

2. **核心工作已 pivot 到真正的 DET 内核。** `research/core_reembedding/`：
   91 文件 / 11,019 行，内容是 Whitney 一般位置、finger move、Casson 正则同伦、
   transverse dual sphere、有限清除。头号结果 `exists_finite_clearing`：
   对 `ncard` 做强归纳，每步是紧支撑光滑正则同伦，严格减少内部交点，
   最终 `interiorHits = ∅`。这是 finger/Whitney 机器的实质一块。

3. **关键：这些几何是在 `Ambient := ℂ × ℂ` 里做的。**
   （`core_reembedding/ImmersedRegularData.lean:14`）
   ℂ² = ℝ⁴ **自带标准光滑结构**。gpt6 独立收敛到了"把四维几何局部化进图内，
   让光滑性免费"这个方向。这一点比它自己 REPORT 里强调的任何东西都重要——原因见 §B。

另外：`*TerminalAxioms.lean` 不是 `axiom` 声明，是 `#print axioms` 审计文件。纪律干净。

---

## B. 方向

### B1. 决定性发现：参考库那条 sorry-free 吞并链**是拓扑的**，PL 数据全在图内

我逐层读了参考库的 Newman 吞并树。实测事实：

```lean
-- NewmanLocalData.lean:64
structure BufferedChart (M : Type*) [TopologicalSpace M] (n : ℕ) where
  chart : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))   -- 纯拓扑图
  center : EuclideanSpace ℝ (Fin n)
  innerRadius outerRadius : ℝ ...

-- NewmanLocalData.lean:94
structure AdaptedPiecewiseLinearChart (K L : SimplicialComplex ℝ E) (g : C(K.space, M))
    (X : Set M) (n p : ℕ) extends BufferedChart M n where
  fixed_affine : ...        -- 要求的是「映射 g 在该图里是仿射的」
  obstacle : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n))   -- 障碍在图的像里是单纯复形
  obstacle_contains : chart '' (X ∩ toBufferedChart.core) ⊆ obstacle.space
```

`M` 的类型类只有 `[TopologicalSpace M]` / `[MetricSpace M]`。
**整棵吞并树不要求 M 有任何全局光滑或 PL 结构。** PL 性质全部存在于
(a) 源单纯复形、(b) 映射在某个**拓扑图**里的读数、(c) 障碍在同一张图像里的读数。

而维数条件在整棵树里只有**一个**：

```lean
codimension : p + 3 ≤ n        -- NewmanProblem 的字段；localSkeletalAttachmentAt 的假设
```

终局也已查实，**而且是维数无关的**：

```lean
-- Sphere/TwoOpenCells.lean:11
theorem nonempty_homeomorph_sphere_of_two_open_cells {n : ℕ} (hn : 1 ≤ n) ...
    (hcover : range φ₀ ∪ range φ₁ = univ) :
    Nonempty (X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
```

`1 ≤ n`。**在 n = 4 直接可用，一行不改。**

### B2. 由此得到的路线 E，以及它消掉了什么

```
poincare_4d_topological
 ← recognition_reduction                        【已完成，零 sorry，公理干净】
 ← 「两个开胞腔覆盖 ⟹ 球面」                     【参考库已有，只需 1 ≤ n，n=4 直接可用】
 ← Connell 归约：吞并 ⟹ 两个开胞腔                【参考库已有，但带 5 ≤ n，需在 n=4 重走】
 ← relativeNewmanAt N 4 2 q                      【← 唯一深节点】
    ← 整棵 Newman 吞并树                          【参考库已有，98 文件，0 sorry，拓扑的，可直接实例化】
    ← localSkeletalAttachmentAt M 4 2 q           【← 真正要证的那一条，在 BufferedChart 里，即在 ℝ⁴ 里】
       ← DET-in-chart：Whitney/Casson 工作于 ℂ×ℂ  【core_reembedding 进行中，11k 行】
       ← Freedman Thm 9.1                         【已完成】
       ← LevelTree / InfiniteBranchingTower       【已完成】
```

**这条路线整条链上不需要：**

| 被消掉的节点 | 原估计权重 | 为什么不再需要 |
|---|---|---|
| P 的光滑化（微丛、TOP(4)/O(4)、浸入理论、KS） | 6% | 吞并树是拓扑的；PL 数据在图内 |
| 五维 proper/relative handle calculus | 35% | 不经过五维 cobordism |
| Freedman Thm 10.3（proper h-cobordism 乘积） | 15% | 同上 |
| proper homotopy / end 理论 | 4% | 不需要 proper homotopy equivalence |
| 紧支撑同调 / 拓扑流形 Poincaré 对偶 | — | 单端性已由 `cofinalConnectedComplements_puncture` 解决 |

**合计约 60%。** 并且我实测确认：参考库**没有**微丛、没有 Kirby–Siebenmann、
没有浸入理论/h-principle（`Microbundle` 0 命中、`KirbySiebenmann` 0 命中、
`ImmersionTheory|HPrinciple` 0 命中；`Smoothing` 的 308 个命中全是三维 Moise 链的 PL 光滑化）。
所以这 60% 不只是"量大"，是**零基础设施**——消掉它们是方向层面最大的一次收益。

**唯一剩下的深内容坍缩成一句话：把 `p + 3 ≤ n` 在 `(n,p) = (4,2)` 处的失效，
用 DET 补上。** 而那个失效点位于 `localSkeletalAttachmentAt` 里、
在一个 `BufferedChart` 内部、即在 ℝ⁴ 里——**正是 `core_reembedding` 现在工作的地方。**

### B3. 必须说清的风险：这一个节点不在文献里

这是本版最重要的诚实声明，不可省略：

* **Freedman 没有走吞并路线。** 他走的是光滑化 + proper 五维 h-cobordism + Thm 10.3。
* **"四维吞并 via DET" 没有被发表过。** 它不是可转写的结果。
* 最接近的文献是 Freedman–Quinn《Topology of 4-Manifolds》里的
  **π₁-negligible embedding** 概念——它正是余维 2 处"一般位置"的四维替代品，
  而这恰好就是 `localSkeletalAttachmentAt` 需要的那种输入。所以路线 E **合理但未经证实**。
* 若 `localSkeletalAttachmentAt M 4 2 q` 为假、或需要额外假设（很可能需要某种
  π₁-negligibility 或 good-group 条件），这一支就死，必须退回路线 F，
  而路线 F 的光滑化与五维 handle calculus 是零基础设施。

**两条路线的真实权衡：**

| | 路线 F（Freedman 原路线） | 路线 E（吞并） |
|---|---|---|
| 数学确定性 | **确定**（1982 已证） | **未证**（无文献） |
| Lean 代价 | ~40–80 万行 | ~15–30 万行 |
| 可复用的现成 sorry-free 资产 | 少 | **98 文件吞并树 + 维数无关终局** |
| 需要的零基础设施节点 | 光滑化、五维 handle、proper homotopy | 无（除 DET 本身） |
| DET 本身 | 两条都要 | 两条都要 |

注意最后一行：**DET 是两条路线共同的、不可消去的主项。** 路线 E 消掉的是"其他一切"。

### B4. 方向结论：先做一个有界的判决实验

不要现在就押注。**接下来几天最高杠杆的事是一个判决实验**，成本是天，收益是省下十万行量级的错误投入：

**判决实验（JE）**
1. 在 Lean 里把目标写出来（免费，纯陈述）：
   ```lean
   theorem localSkeletalAttachment_four_two :
       DifferentialGeometry.Topology.Engulfing.localSkeletalAttachmentAt M 4 2 q
   ```
   以及由它到 `relativeNewmanAt M 4 2 q` 的那一步（参考库已有
   `singleSimplexNewmanAt_of_localAttachment`，看它是否对 `p = 2` 仍成立，
   或 `p+3 ≤ n` 在哪里被真正消费）。
2. **在纸上**判定 DET 是否供得上这条局部附着：读 Freedman–Quinn 第 9–10 章
   关于 π₁-negligible embedding 与四维 thickening 的部分，确定
   (i) 需要什么形式的嵌入圆盘输入，(ii) 是否需要 good-group / π₁ 条件，
   (iii) 在 P 可缩（π₁ = 1）这个特例下这些条件是否自动满足。
   —— P 可缩这一点可能正是让条件免费成立的关键，值得重点查。
3. 脚本化定位 `5 ≤ n` 的**每一个真实消费点**（见 §C2 方法 3）。

**JE 的三种结局与应对：**
* **成立** → 全力压路线 E。完成度与信心都要大幅上调（§D）。
* **需要额外条件、而 P 可缩时自动满足** → 同上，但要把条件显式写进接口。
* **不成立 / 查不出** → 保留路线 F 为主线，但**仍然**先做 §C1 Track 3
  （Brown 单调并 + Layer-2 装配），因为它在两条路线上都有用。

**不要在 JE 之前继续扩大 `core_reembedding`。** 它现在 11k 行、方向正确，
但它的 consumer 到底是 `localSkeletalAttachmentAt`（路线 E）还是
Casson handle 标准性（路线 F），决定了它该证什么形状的结论。
这正是 v1 §5.1 "必须声明 consumer" 的具体兑现时刻。

---

## C. 方法（方向定了之后）

### C1. 三条并行轨道与明确接口

**Track 1 — 吞并树的 n = 4 实例化（新设，最高优先）**
* 产出：`relativeNewmanAt M 4 2 q` 的完整假设清单，以及
  "除 `localSkeletalAttachmentAt M 4 2 q` 之外全部可证"的机检证据。
* 做法：把参考库吞并树在 `n := 4, p := 2` 实例化，让 Lean 告诉你哪些地方报错。
  **编译器就是最便宜的审计员**——比读纸快一个量级。
* 这条轨道**不需要任何新数学**，只需要工程。它会直接产出 JE 的第 3 步。

**Track 2 — DET-in-chart（gpt6 现在在做的，继续）**
* 产出：按 Track 1 给出的形状，证明局部附着所需的嵌入圆盘输入。
* **必须加目标陈述。** 现在 `core_reembedding` 的 91 个文件仍然没有声明 consumer。
  在 Track 1 产出接口之前，先把 v1 §6 T2 的 `cassonHandle_standard` 写下来作为临时靶。

**Track 3 — 保险轨道（两条路线共用）**
* `brown_monotone_union`（v1 §6 T1）：三页经典论文，维数无关，机器已在手。
* 它在路线 E 里是备用终局（若 Connell 归约在 n=4 走不通，就用
  "单调并 ⟹ 开胞腔" 代替 "两胞腔 ⟹ 球面"）。在路线 F 里是 Layer-2 的一半。
* **两条路线都用得上的东西，应该先做。**

### C2. 四条具体方法建议

**方法 1：把维数门从字段参数化成可插拔输入。**
`NewmanProblem` 现在把 `codimension : p + 3 ≤ n` 作为**结构字段**。
建议重构成一个可插拔的输入类型：
```lean
structure LocalAttachmentInput (M : Type*) [MetricSpace M] (n p q : ℕ) where
  attach : localSkeletalAttachmentAt M n p q
-- 高维实例：由 p + 3 ≤ n 与一般位置提供
-- 四维实例：由 DET 提供
```
这样 n = 4 的实例只需提供**一个**输入，吞并树其余部分零修改。
**这是整个重构里性价比最高的一步**：它把"四维失效"从一个贯穿全树的不等式
变成一个单点依赖注入。

**方法 2：不要重写吞并树，实例化它。**
98 个文件、0 sorry、已被 `poincare_high_dim_topological`（236 模块闭包，0 sorry）
消费验证过。重写它是纯损失。

**方法 3：脚本化定位 `5 ≤ n` 的真实消费点。**
对吞并→两胞腔链上的每个引理，机械地做：把 `hn : 5 ≤ n` 换成 `hn : 4 ≤ n`，
编译，记录报错位置。报错点就是真实消费点；不报错的说明 `hn` 只是被传递。
这比人读源码快得多，而且结果是机检的。预期产出一张十几行的表。

**方法 4：`core_reembedding` 的结论形状必须由 Track 1 决定，不能反过来。**
现在它在证"有限清除内部交点"。但 `localSkeletalAttachmentAt` 需要的是
"给定 membrane 和障碍，造出紧支撑同胚 `G : M ≃ₜ M` 使 `X ∪ g' '' C ⊆ G '' U`"。
从"清除交点"到"造紧支撑同胚"之间还有一整段推送（push）论证。
**先把那段的接口写下来，再决定清除定理要什么形状的输出。**

### C3. 里程碑重排（取代 v1 §8）

| 里程碑 | 内容 | 代价 | 两条路线都需要？ |
|---|---|---|---|
| **M0** | **判决实验 JE**（§B4） | **天** | 是（决定方向） |
| M1 | Track 1：吞并树 n=4 实例化 + `5 ≤ n` 消费点表 | 周 | 是 |
| M2 | 方法 1 的参数化重构 | 周 | 路线 E |
| M3 | `brown_monotone_union` | 周 | 是 |
| M4 | `localSkeletalAttachmentAt M 4 2 q` 的完整接口 + DET 输入形状 | 周–月 | 路线 E |
| M5 | DET-in-chart：Casson handle 标准性 | **年** | 是 |
| M6 | 装配 ⟹ 原题 | 月 | 是 |

**M0 → M3 是现在就该做的，全部是周级，而且在任何方向下都不浪费。**
M5 仍然是年级的主项，这一点没有改变。

---

## D. 修正后的完成度与信心

### 完成度

v1 给的是约 8%。本版修正为**条件估计**：

| | 路线 E 成立 | 路线 E 不成立 |
|---|---|---|
| 外链 + 终局 + 吞并脚手架 | 13%（已有，待 n=4 实例化） | 3% |
| DET 内核（Thm 9.1 + LevelTree + core_reembedding 11k 行） | 8% | 5% |
| 其余 | 0% | 0% |
| **合计** | **约 21%** | **约 8%** |

我给路线 E 成立的概率 **40–50%**（DET 正是为余维 2 设计的，π₁-negligible embedding
正好是这种形状，且 P 可缩可能让条件免费；但无文献）。
故期望完成度 **约 13–15%**。

v1 的 8% 偏低，原因是我当时没有读透吞并树的拓扑性与图内 PL 性——那是 v1 的实质错误。

### 信心

| 目标 | v1 | v2 |
|---|---|---|
| **原题、零 sorry、独立完成** | 1–3% | **3–7%** |
| M0 判决实验出明确结论 | — | **85%** |
| M1 吞并树 n=4 实例化 + 消费点表 | — | **75%** |
| M3 Brown 单调并 | 70–80% | 70–80% |
| M4 局部附着完整接口 | — | **55%**（条件于 E 成立） |
| M5 DET-in-chart（Casson 标准性） | <5% | **<8%** |

上调的理由：(1) 约 60% 的零基础设施节点可能被整条消掉；(2) 外链已真正闭合；
(3) 98 文件吞并树可直接复用；(4) gpt6 已 pivot 到正确的工作面（ℂ² 里的 DET 内核）。

**没有上调的理由：DET 本身一行没少。** 它是 500 页、2021 年才首次完整写下、
至今依赖几何图像的研究级重建。那仍然是年级主项，也仍然是最终信心的上限来源。

---

## E. 一页结论

**方向：** 走路线 E（吞并 + 图内 DET），但**先花几天做判决实验**，
确认 `localSkeletalAttachmentAt M 4 2 q` 能由 DET 供上。
理由：参考库那条 98 文件、0 sorry 的 Newman 吞并树**是拓扑的**，
PL 数据全在图内，终局只要 `1 ≤ n`——这让 P 的光滑化、五维 handle calculus、
proper h-cobordism、proper homotopy 这约 60% 的零基础设施工作**整条消失**，
而剩下的唯一深节点正好落在 gpt6 已经在工作的 ℂ² 图内。
风险是这一个节点无文献；所以要先判决，不要先投入。

**方法：** 把 `p + 3 ≤ n` 从贯穿全树的字段参数化成单点可插拔输入（方法 1）；
用编译器而不是人眼定位 `5 ≤ n` 的真实消费点（方法 3）；
不要重写吞并树，实例化它（方法 2）；
让 Track 1 的接口决定 `core_reembedding` 该证什么形状（方法 4）。
M0–M3 全部周级、两条路线通用，现在就做。

**诚实结论不变：** 完整 Lean 形式化尚未完成。DET 是 500 页研究级重建，
是年级主项。本版改变的是"除 DET 之外的一切"的代价，不是 DET 本身。

---

## F. 勘误：接受 `claude_guidance_review/REPORT.md` 的四项更正

gpt6 的独立复核找到了 v1 的真实错误。我逐项核实后**接受以下四项**，并据此修正本文件。

### F1. v1 §1.1「紧集吞并接口不能链接」——**我错了**

gpt6 的反驳正确：递归可以**先缩小所选胞腔**。若 `K ⊆ range φ`，则 `φ⁻¹(K)` 是欧氏紧集，
取足够大闭球 `C ⊇ φ⁻¹(K)`，令 `U := φ(ball C)`。则 `U ≅ ℝ⁴` 且
`closure U ⊆ φ(closedBall C)` 是紧集。于是递归取 `K_{n+1} ∪ closure(U_n)`（紧）作为下一个
被吞并的紧集，即得 `U_n ⊆ U_{n+1}`。

而且这一步**已经是库里的定理**，不是新缺失的几何：
`Topology/Cellular/CellNeighborhood.lean:9`
`exists_embeddedClosedCell_in_openEmbedding hφ hK hKφ`
给出 `∃ c : EmbeddedClosedCell n X, K ⊆ c.interiorSet ∧ c.carrier ⊆ range φ`，
`carrier` 是紧的。我已实际读过该证明。

我原文"任意未经缩小的开胞腔闭包可能不紧"本身正确，**错在由此断言递归不可能**。
因此：**不需要把嵌套形式提升为必要接口**；非嵌套的
`∀ K compact, ∃ φ, IsOpenEmbedding φ ∧ K ⊆ range φ` 就够。
`CriticalPath.lean:125–149` 的 `engulfing_R4` 文档注释据此作废。

### F2. Brown 单调并**不在关键路径上**——v1 的首要建议作废

gpt6 指出更短的终局，我核实正确：对**紧的**原题 `M`，
`Topology/Sphere/TwoOpenCells.lean:11` 只需 `1 ≤ n` 和两个 ℝⁿ 开嵌入全覆盖。
取 `p` 处开图 `u`，`K := M ∖ range u` 紧且避开 `p`；**只需吞并这一个紧集**即得第二个胞腔。
两图覆盖 `M`，完。不需要任意 ℕ-索引单调并定理。

所以 v1 §6 **T1（Brown 单调并）从"最高优先"降级为"可选工具"**。
本文件 §C1 Track 3 和 §C3 的 M3 相应降级。
（Uspenskij 的三页短证明仍是有效参考，但不再是必经步骤。）

### F3. 「任意吞并证明就是 DET 证明」是**判断，不是已证事实**

gpt6 的批评正确：v1 §1.2 和本文件 §B3 把它写得过于绝对。
我给出的余维-2 / Whitney trick 论证说明**标准证法**在此失效，
但没有给出双向文献归约，也没有证明不存在更短路线。
应读作**深度风险判断**，不得当作已证的不可能性结论。本文件 §B3 的措辞据此降级。

### F4. 两个「缺失桥」其实已有精确接口——v1 §2.1 / §2.2 的发现不成立

* `punctureChartedSpace`：canonical 已有
  `PunctureCWBridge.punctureChartedSpace`（`PunctureLocalPrerequisites.lean:97–101`）。
  我新写的那条只是便于 elaboration 的同义 instance，**不是填上原本不存在的数学桥**。
  v1 §6 T4 作废。
* 单端性：已由更强的
  `EndNeighborhoods.exists_compact_superset_simplyConnected_compl`（125–155）给出
  （紧超集 + 补集单连通 ⟹ 连通）。不必重建 punctured-chart end 论证。

### F5. 我自己的一项更正：参考库**有** Morse / Handle 基础设施

v1 §4 的清单只查了 Mathlib（文中已标明），但由此推出的工程级结论过头了。实测参考库：

| | 文件 | 含 sorry |
|---|---|---|
| `Topology/Morse` | **242** | **0** |
| `Topology/Handle` | **50** | **0** |
| `Topology/Cobordism` | **5** | **0** |

所以**路线 F 的 handle calculus 节点并非零基础设施**，§B2 表中 `HANDLE5` 的
35% 权重被显著高估。路线 F 真正的零基础设施节点只剩**一个**：
P 的 TOP→光滑化（微丛 / Kirby–Siebenmann / 浸入理论，这三项实测仍是 **0 命中**）。

**这一项反而缩小了路线 E 与 F 的差距。** 修正后的方向判断：

* 路线 E 的收益从"消掉约 60%"下调为**"消掉约 25–30%"**（光滑化 6% + Thm 10.3 15% +
  proper homotopy 4%，以及 handle 节点的一部分）。
* 但 §B1 的结构发现（吞并树是拓扑的、PL 数据在图内、终局只要 `1 ≤ n`）**不受影响**，
  而且被 F2 进一步强化（终局比我以为的还短）。
* **§B4 的判决实验仍然是最高杠杆的下一步**，而且现在更便宜：因为 F2 把"吞并 ⟹ 结论"
  这一段缩短成了"吞并一个紧集"。

### 修正后的数字

| | v2 原值 | 勘误后 |
|---|---|---|
| 完成度（路线 E 成立） | 约 21% | 约 **23%**（终局更短、桥已存在） |
| 完成度（路线 E 不成立） | 约 8% | 约 **11%**（Morse/Handle 已有） |
| 期望完成度 | 13–15% | **15–17%** |
| 原题独立完成信心 | 3–7% | **4–8%** |

主项仍然不变：**DET 本身一行没少。**
