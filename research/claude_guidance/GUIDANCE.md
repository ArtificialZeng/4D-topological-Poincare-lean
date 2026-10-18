# 四维拓扑庞加莱 Lean 形式化：关键路径指导

咨询回复人：Claude（独立咨询，不属于 gpt6 流水线）
日期：2026-10-17
针对：`research/checkpoint-consultation.md`、`checkpoint.md`（canonical 511/8571 PASS）

## 0. 这份文件的定位

本文件**不新增任何已证结论**，也不修改任何既有文件。它做三件事：

1. 回答 `checkpoint-consultation.md` 的咨询问题，并指出其中一个**真实的形式化缺陷**；
2. 交付一个**已在 Lean 4.35.0 实际编译通过**的关键路径骨架 `CriticalPath.lean`，
   把"外链还差多少"从散文估计变成可机检的 Lean 事实；
3. 给出依赖图、基础设施清单、关键路径纪律，以及四个确定在关键路径上的下一目标。

**诚实声明**：完整 Lean 形式化**尚未完成**。这是已有 Freedman 数学证明的形式化任务；
数学定理本身早已被证明（Freedman 1982），缺的是 Lean 实现。本文件不把任何缺失的
几何结论包装成新公理、structure field 或原题额外前提。

验证记录：`verification.json`（`lake env lean`，exit 0，无 error，恰好三条
`declaration uses 'sorry'`，源文件 SHA-256 已记录）。

---

## 1. 直接回答咨询问题

咨询问的是：能否给出"把任意紧集装进一个实际四维开胞腔"的最小缺失几何定理。
回答分三层。

### 1.1 咨询提出的接口有一个真实缺陷：缺嵌套

咨询 §"请 Claude 重点解决的问题"给出的接口是

```lean
-- 咨询原文的接口
∀ K ⊆ P, IsCompact K → ∃ φ : EuclideanSpace ℝ (Fin 4) → P,
  IsOpenEmbedding φ ∧ K ⊆ Set.range φ
```

并说"结合真正紧穷竭，可递归得到递增开四胞腔覆盖，再以 Brown 开胞腔链定理完成识别"。

**这一步递归是走不通的**，不是技术细节问题，是接口本身不够强：

Brown 的单调并定理要求 `U n ⊆ U (n+1)`。设紧穷竭 `K₀ ⊆ K₁ ⊆ ⋯`，取
`U₀ := range φ₀ ⊇ K₀`。要造 `U₁ ⊇ U₀`，必须把 `U₀` 一起吞并进去；但
`U₀ ≅ ℝ⁴` 在 `P` 中的闭包**不必是紧的**，所以 `U₀` 装不进任何 `K n`，
上面那条接口永远吞不到它。退一步只取 `U₀` 的某个紧块 `C ⊆ U₀` 并吞并
`K₁ ∪ C`，得到的 `U₁` 包含 `C` 但不包含 `U₀`，序列不嵌套，Brown 定理不适用。
把 `U₀ ∪ U₁` 并起来也不是胞腔。

**正确的接口必须自带嵌套**：

```lean
-- 正确形式：开胞腔也被吞并
∀ (U : Set P), IsOpenCell U → ∀ (K : Set P), IsCompact K →
  ∃ V : Set P, IsOpenCell V ∧ U ∪ K ⊆ V
```

这正是 Stallings / Newman 吞并定理在文献中的真实形状（吞并的是"开集 ∪ 紧复形"，
而不是单独一个紧集）。`CriticalPath.lean` 里的 `engulfing_R4` 用的就是这个形状，
配套的 `brown_monotone_union` 与递归构造也写在那里。**请据此修正
`checkpoint-consultation.md` §"请 Claude 重点解决的问题"中的中间目标陈述。**

### 1.2 "最小缺失几何定理"不存在：四维吞并 ⟺ 圆盘嵌入定理

咨询希望找到一条比 Freedman 更短的中间几何定理。**这条路没有。** 精确理由：

在 `n` 维流形里吞并一个紧集，标准做法是吞并它的脊（spine）。Newman/Stallings 吞并
要求被吞并的复形维数 `≤ n - 3`，因为证明里要靠一般位置把推移迹（trace of the push）
的自交解开。`n ≥ 5` 时紧集的脊可取到维数 `≤ n - 3 ≥ 2`，够用。

`n = 4` 时需要吞并的是**二维**复形，余维恰好是 **2**。余维 2 的一般位置不存在，
解开自交要靠 **Whitney trick**，而 Whitney trick 在四维恰好失效——这正是
Freedman 的圆盘嵌入定理（Disc Embedding Theorem, DET）要解决的问题。

你们自己的审计已经记录了这个维数不等式的另一面：
`research/checkpoint-consultation.md` §"为什么现有三维／高维代码不能直接填上" 第 1 条，
`Engulfing/ConnellFromNewman.lean:46–58` 在四维时关键不等式退化成 `3 ≤ 2`。
那不是一个可以绕开的技术条件，它就是 DET 的位置。

**结论：`engulfing_R4` 的任何证明都是一个 DET 的证明。** 它不能作为比 Freedman
更弱的中间目标；但它仍然有价值——见 1.3。

### 1.3 那么 Layer 2 还值得做吗？值得，但理由不同

`engulfing_R4 + brown_monotone_union ⟹ recognition_R4` 这条分解不降低深度，
它是一次**重构**。它的真实收益是：

* **它把四维内容压缩成一条只谈"开嵌入 ℝ⁴"的陈述**。不涉及光滑结构、handle 分解、
  proper h-cobordism——而 Freedman 原路线（§1.4 路线 F）要把这三样都形式化。
* **它留下的另一半 `brown_monotone_union` 是一篇三页的经典论文，现在就能做完，
  而且你们已经有配套机器**。这是目前唯一一个"确定在关键路径上 + 确定可完成"的目标。
  详见 §6 T1。

所以建议：**两条路线都登记在依赖图里，但不要再花时间寻找"更短的中间几何定理"。**
剩下的工作量是三本书级别的深定理加上 Mathlib 完全缺失的基础设施（§3、§4）。

---

## 2. 已编译的骨架：外链已闭合

`CriticalPath.lean`（本目录，已编译，exit 0）证明了：

```lean
theorem poincare_4d_topological_of_recognition
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) : Nonempty (M ≃ₜ Sphere4)
```

**无任何额外假设**，只用 `recognition_R4`（= Freedman 1982 Cor 1.2）一个 `sorry`。
中间全部用你们 canonical 库里的真实定理：

| 步骤 | 已有定理 |
|---|---|
| `CompactSpace M` | `BasicTopology.compactSpace_of_homotopyEquiv_sphere4` |
| `SecondCountableTopology M` | `BasicTopology.secondCountableTopology_of_homotopyEquiv_sphere4` |
| `ContractibleSpace {p}ᶜ` | `PunctureContractibility.contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4` |
| `SimplyConnectedAtInfinity {p}ᶜ` | `EndNeighborhoods.simplyConnectedAtInfinity_compl_singleton_of_homotopyEquiv_sphere4` |
| `{p}ᶜ ≃ₜ ℝ⁴ ⟹ M ≃ₜ S⁴` | `Endpoints.nonempty_homeomorph_sphere_of_euclidean_puncture` |

**可机检的结论：`recognition_R4` 是外链唯一剩余缺口。** 这给出一条客观的
关键路径判据（§5）：任何新模块若无法追溯到 `recognition_R4`（或其 Layer-2 细化）
的某条假设，就不在关键路径上。

### 2.1 发现一个真实缺失的 instance

canonical 库里没有"charted space 的开子集是 charted space"这个桥。
没有它，`recognition_R4` **根本无法应用到 puncture 上**——`{p}ᶜ` 拿不到
`ChartedSpace Euclidean4` 实例。Mathlib 里现成可用：

```lean
instance punctureChartedSpace {M : Type u} [TopologicalSpace M] [T1Space M]
    [ChartedSpace Euclidean4 M] (p : M) :
    ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
  TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
```

（`TopologicalSpace.Opens.instChartedSpace` 在
`Mathlib/Geometry/Manifold/HasGroupoid.lean:284`。已验证可编译。）
建议尽快把这一条（以及"开子流形"层的其余小引理）并入 canonical 库。

### 2.2 建议给 `recognition_R4` 加一条"在应用处免费"的假设：单端性

Freedman Cor 1.2 的文献假设是"properly homotopy equivalent to ℝ⁴"。
从 `contractible + simply connected at infinity` 推到 proper homotopy equivalence
需要**单端性**（one-ended）。若要从 contractible + s.c.at∞ *证明*单端性，
得走紧支撑同调与 Poincaré 对偶——**Mathlib 完全没有这套东西**（§4 已核对）。

而在原题的应用处，单端性是**免费**的：`P = M ∖ {p}`，`p` 处的 chart 球去心后
同胚于 `S³ × (0,1)`，连通，且这族邻域是 end 的 cofinal 族。你们的
`EndNeighborhoods.lean` 已经 import 了 `ClosedBall/OpenAnnulus`，机器就在手上。

所以建议把 `recognition_R4` 改成

```lean
theorem recognition_R4 (P : Type u) [TopologicalSpace P] [T2Space P]
    [SecondCountableTopology P] [ChartedSpace Euclidean4 P] [ContractibleSpace P]
    (hinf : SimplyConnectedAtInfinity P)
    (hend : ∀ K : Set P, IsCompact K → ∃ L : Set P, IsCompact L ∧ K ⊆ L ∧ IsConnected (Lᶜ : Set P)) :
    Nonempty (P ≃ₜ Euclidean4)
```

这**符合**你们 `problem.md` 的规矩（"若在辅助引理中添加这些前提，必须另外从上面的
原假设证明它们"）：`hend` 可从原假设证明，而且很短。这一步能省掉整个
"拓扑流形的紧支撑同调 + 对偶"子项目，收益很大。

---

## 3. 两条路线的完整依赖图

记号：`[DONE]` = canonical 库已有；`[0%]` = 没有任何代码；`[PART]` = 部分。

### 路线 F（Freedman 1982 原路线，文献忠实）

```
recognition_R4  (Cor 1.2, 印刷页 366)                               [0%]
├── S   光滑化：可缩开四维拓扑流形可光滑化                            [0%]
│       Freedman 1982 §8（可缩特例）/ Quinn（一般开流形）
│       依赖：tangent microbundle、vector bundle reduction、
│             Lashof–Rothenberg smoothing theory
│       须做：核对 FNOP §9.1 pp.71–72 + KS，钉死到底用的是哪条经典定理
├── PHE contractible + s.c.at∞ + one-ended ⟹ properly homotopy equiv ℝ⁴ [0%]
│       依赖：proper homotopy 理论、end 理论（Mathlib 无）
│       注：单端性见 §2.2，建议作为假设输入
└── HC  Theorem 10.3（印刷页 435）：单连通、无穷远单连通的光滑 proper
        五维 h-cobordism 是拓扑乘积                                  [0%]
        ├── DET Theorem 1.1（印刷页 361）：Casson handle 作为
        │       attaching-region pair 是标准的                        [PART]
        │   ├── §2–§4 towers / designs / gropes                      [PART]
        │   │       你们的 FiniteKink*、TwoKink*、GlobalPlumbing*、
        │   │       Branching*、InfiniteBranching*、dumbbell* 在这里
        │   ├── Theorem 5.1（印刷页 393）：六阶塔含受控 Shapiro–Bing handle [0%]
        │   │       ← §9 完成之后的**直接下一个**目标
        │   └── Theorem 9.1（印刷页 432）：flat 奇异值的球面满射可由同胚逼近
        │                                                            [DONE]
        │       = AlternatingShrinking.nearHomeomorphism_of_flat_singularValues
        └── 五维 proper/relative handle calculus                      [0%]
                依赖：带边光滑流形、handle 附着、Morse 理论、横截性、
                      浸入与 Whitney disk、framing（Mathlib 全无，见 §4）
```

### 路线 E（Layer 2 重构，见 §1.3）

```
recognition_R4
├── engulfing_R4（嵌套四维吞并）                                      [0%]
│       深度 = DET。证明仍要穿过上面 DET 子树
└── brown_monotone_union（Brown 1961，三页）                          [0%]
        ← **推荐立刻做**，见 §6 T1
```

### 三个必须说清的判断

1. **DET 不是终点。** 即使 Theorem 1.1 完成，Cor 1.2 还差 `S`、`PHE`、
   `HC` 的 handle calculus。按篇幅算，§10 + 光滑化这两块**很可能比 §1–§9
   剩下的部分更多**。目前它们是 0%。
2. **你们当前的 dumbbell / collar / 局部平坦工作大体是在 DET 子树里**
   （塔的阶之间需要双侧领口、环境局部平坦、whole chart 拉直才能做 Bing 收缩），
   所以不是白做的。但它**没有声明的 consumer**，这是真正的风险，见 §5。
3. **Theorem 9.1 已完成是一个实质成就**，并且它恰好是 DET 子树里最"点集拓扑"、
   最适合 Lean 的那一块。这说明接下来应该优先推进同一风格的部分（Theorem 5.1、
   Brown 单调并），而不是先去碰需要 handle calculus 的部分。

---

## 4. 真正的瓶颈是基础设施，不是 Freedman 特有的内容

我在你们钉住的 Mathlib（`56a0058`）上实际检索了一遍。结论：

| 需要的东西 | Mathlib 现状 |
|---|---|
| 带边/带角流形模型 | **有** `EuclideanHalfSpace`、`IsManifold`、`ModelWithCorners` |
| bordism 的壳 | 有 `Mathlib/Geometry/Manifold/Bordism.lean`（singular manifold / bordism 群） |
| handle 附着、handle 分解 | **无** |
| Morse 理论 | **无** |
| 流形横截性（transversality） | **无** |
| 浸入、Whitney disk、framing | **无** |
| grope、Whitney tower | **无** |
| cell-like decomposition / Bing 收缩 | **无**（你们自己建的那套是目前唯一的） |
| proper homotopy、end 理论 | **无** |
| 紧支撑同调、拓扑流形 Poincaré 对偶 | **无** |

**判断：剩余工作的绝大部分是通用基础设施，不是 Freedman 特有的论证。**
这既是坏消息（量极大）也是好消息（可并行、可独立复用、可上游化到 Mathlib）。

建议的工程策略：**把基础设施按层立项，每层先写 interface 再写实现**，并优先做
那些"不依赖 handle 理论"的层（点集拓扑、decomposition space、proper homotopy），
因为 Freedman 的 Bing 拓扑那一半只需要它们。handle calculus 那一半（§10）
应当明确标记为"长期项"，不要让它阻塞 Bing 一半的推进。

---

## 5. 关键路径纪律：对 515 模块现状的诊断

现状：`stable435/formal/Poincare4D` 有 515 个模块、8618 条公理查询全过、
`research/` 下 750 个目录。但**没有一个模块声明它为哪条缺口的哪条假设服务**。
后果是：进度无法度量，而且无法发现"整合了但永远不会被消费"的模块。

建议立即引入三条纪律：

### 5.1 每个新模块必须声明 consumer

在每个新模块的 module docstring 里加一行机器可读的标记，例如：

```lean
/-! consumer: Poincare4D.CriticalPath.engulfing_R4 / DET / Freedman Thm 5.1 (印刷页 393)
    role: 提供塔的相邻两阶之间的双侧领口，供 Bing 收缩的 hole bookkeeping 使用 -/
```

无法填这一行的模块，就是不在关键路径上——这不等于它错，但要进"探索"区而不是
canonical 区。

### 5.2 维护一份 `critical-path.json`

格式建议（放在 `research/claude_guidance/` 或你们自己的位置）：

```json
{ "gaps": [
  { "id": "R",   "lean": "Poincare4D.CriticalPath.recognition_R4",
    "source": "Freedman 1982 Cor 1.2, p.366", "status": "open",
    "children": ["S","PHE","HC"] },
  { "id": "9.1", "lean": "Poincare4D.AlternatingShrinking.nearHomeomorphism_of_flat_singularValues",
    "source": "Freedman 1982 Thm 9.1, p.432", "status": "done" }
] }
```

进度 = 已 close 的叶子 / 全部叶子，而不是模块数。**不要再用模块数估计完成度**
（你们的 consultation 已经自己提了这一条，但缺一个可替代的度量，这就是它）。

### 5.3 骨架先行（top-down skeleton first）

每打开一个新子树，先写它的 `*.Skeleton.lean`：把该子树的目标定理写成带 `sorry`
的签名，并**把父节点从它推出来的那一步真正证完**。这样每个子树一开始就有：
一个确定的目标陈述、一个确定的消费点、一个可机检的"还差什么"。

放在**独立目录**、**永不被 `Poincare4D.lean` import**、`verification.json` 里
显式记 `imported_by_submission_build: false`（`CriticalPath.lean` 就是这个样板）。
这样既不污染 canonical 的零-`sorry` 性质，又能度量进度。

---

## 6. 四个立刻可做、且确定在关键路径上的目标

### T1（最推荐）Brown 单调并定理

```lean
theorem brown_monotone_union {P : Type u} [TopologicalSpace P] (U : ℕ → Set P)
    (hmono : Monotone U) (hcell : ∀ n, IsOpenCell (U n))
    (hcover : ⋃ n, U n = Set.univ) : Nonempty (P ≃ₜ Euclidean4)
```

* 文献：M. Brown, *The monotone union of open n-cells is an open n-cell*,
  Proc. Amer. Math. Soc. **12** (1961), 812–814。**三页**。
* 维数无关，零四维内容。建议直接对一般 `EuclideanSpace ℝ (Fin n)` 陈述。
* 证明走 Brown 自己的 inverse-limit 逼近定理（*Some applications of an
  approximation theorem for inverse limits*, PAMS 1960）——**你们已经有配套机器**：
  `ClosedRelation.lean`、`FiniteShrinking.NearHomeomorphism`、
  `AlternatingShrinking`、以及 vendored 的 `Topology/Cellular/CellularShrinking`
  里的 `exists_shrinking_limit`。
* 注意（你们 blueprint §"A smaller concrete core" 已记录，务必保留）：极限构造
  必须让**正、反两向**的纤维直径都趋 0；只有同胚的一致极限会塌陷纤维。
* 顺带两个 routine side condition（`CriticalPath.lean` 末尾已列）：
  "每点落在一个开胞腔里"（chart ball + `OpenPartialHomeomorph.univBall`）、
  "`P` 有 `CompactExhaustion`"（`ChartedSpace ⟹ LocallyCompactSpace`，
  加 `SecondCountableTopology ⟹ SigmaCompactSpace`，再 `CompactExhaustion.choice`）。
* **为什么值得先做**：它是整个工程里唯一一个"确定在关键路径上 + 确定能完成 +
  不依赖任何缺失基础设施"的定理。做完它，Layer 2 只剩 `engulfing_R4` 一个节点。

### T2 给 DET 写下目标陈述（你们 500 个模块现在没有目标）

Casson handle 的标准性**必须是 pair 的**。建议的目标形状：

```lean
/-- Freedman 1982, Theorem 1.1 + Addendum A。 -/
theorem cassonHandle_standard (CH : CassonHandle) :
    ∃ F : CH.space ≃ₜ (Euclidean2 × Euclidean2),   -- D² × ℝ² 的模型按你们的约定取
      Set.MapsTo F CH.attachingRegion standardAttachingRegion ∧
      Set.MapsTo F.symm standardAttachingRegion CH.attachingRegion
```

关键点（与你们 blueprint "四个陷阱" 第 2 条一致，这里给出可形式化的形状）：
结论必须保留 attaching region（`S¹ × ℝ²` ↔ `S¹ × D²` 的对应），
**不能**把"作为 pair 同胚"悄悄强化成"在每个预先给定的 marking 上逐点恒等"。
要替换一个已参数化的附着，必须复合 marking 或证明相对延拓。

没有这条陈述，`FiniteKink*`/`TwoKink*`/`GlobalPlumbing*`/`Branching*`/`dumbbell*`
这几百个模块就没有收敛目标。**建议把它作为下一个 `*.Skeleton.lean` 立项。**

### T3 Freedman Theorem 5.1：§9 之后的直接下一步

```
六阶塔（six-stage tower）包含一个几何受控的 Shapiro–Bing handle，
且保留前四阶的 spine。               —— Freedman 1982 Thm 5.1, 印刷页 393
```

这是 §9（已完成）在 DET 子树里的**直接上游消费者**。你们的
`FiniteKinkCoreTower`、`BranchingTower`、`InfiniteBranchingTower`、
`TowerLimitConnectivity`、以及正在做的 dumbbell 领口/局部平坦，
都应该在这条定理的假设里找到自己的位置。建议先写它的 Skeleton，
然后反向检查：现有哪些模块真的被它消费，哪些没有。

### T4 开子流形层（小，但现在就卡住了 recognition 的可应用性）

`punctureChartedSpace`（§2.1，已验证可编译）＋ 开子集的
`T2Space / SecondCountableTopology / LocallyCompactSpace / SigmaCompactSpace`
传递引理。半天的工作量，但没有它 `recognition_R4` 用不上 puncture。

### T5（并行、无依赖）proper homotopy / end 的定义层

`PHE` 节点和 `hend` 都需要它，而且它是纯点集拓扑，Lean 很擅长。
内容：proper map、proper homotopy、end 空间、end 的 cofinal 邻域族、
`SimplyConnectedAtInfinity` 与 end 的 `π₁` 的关系。
这一层做完可以直接上游化，与 DET 子树完全解耦。

---

## 7. 陷阱清单（新增，针对当前正在做的工作）

1. **不要在 `recognition_R4` 的假设里加紧性、光滑结构、handle 分解或吞并性质。**
   每一条都必须另从原假设证明。唯一我建议新增的是 `hend`（§2.2），因为它可证且很短。
2. **`engulfing_R4` 必须是嵌套形式**（§1.1）。非嵌套版本是个死胡同。
3. **Casson handle 标准性必须保留 attaching region**（§6 T2）。
   "内部抽象同胚"不能证明"可以在另一个流形里做替换"。
4. **抽象塔的单连通性 ≠ 原空间里的受控环境实现。** 你们 consultation §"已经不用
   重做的部分" 末尾已经写对了这一条，请保持；形变收缩与局部领口也不等于环境手柄消去。
5. **可缩 ≠ ℝ⁴。** Mazur 流形的内部是可缩的，但不满足无穷远单连通。
   你们 blueprint 陷阱 1 已记录，保持。
6. **Brown 逼近的双向纤维条件**（§6 T1）。
7. **zero framing 的比较背景必须是独立 B⁴ 的 S³ 边界**，不是实际 parent 的补。
   你们 `after_dumbbell_kirby_audit` 已记录这一点，并且已经识别出"要求平行圈在
   parent 去掉生成圆后零伦"会错误地消掉 parent 的非平凡 π₁。这条判断是对的，务必保留。
8. **`Fin 4` 的歧义。** `frenzymath/PoincareConjecture` 里的 `Fin 4` 是 S³ 的
   环境维数（三维结论）。你们 `research/frenzymath_audit/audit.md:9–27` 已审清，保持。
9. **骨架文件绝不能被提交构建 import。** benchmark 禁止 `sorry`/`admit`/新公理；
   骨架是度量工具，不是结果。`verification.json` 里显式记
   `imported_by_submission_build: false`。

---

## 8. 规模与里程碑：诚实的期望管理

必须说清楚，因为它影响策略选择：

* Freedman 的圆盘嵌入定理，现代完整写法（Behrens–Kalmár–Kim–Powell–Ray,
  *The Disc Embedding Theorem*, OUP 2021）约 **500 页**稠密几何拓扑。
* 加上 §10 的 proper h-cobordism 与光滑化，Cor 1.2 的完整链是**三本书级别**。
* 而 Mathlib 缺掉了几乎全部前置基础设施（§4）。
* 可比参照：sphere eversion project（Gromov 开稠密 h-principle）约 3 万行、
  一年半、核心作者数人；Liquid Tensor Experiment 为单个定理用了半年多。
  本课题的数量级明显更高。

因此建议的里程碑（每一步都有独立价值，不必等到全部完成）：

| 里程碑 | 内容 | 价值 |
|---|---|---|
| M1 | `CriticalPath.lean` 并入流程，`critical-path.json` 上线 | 进度可度量 |
| M2 | T4 + T5（开子流形层、proper/end 层） | 可上游化到 Mathlib |
| M3 | T1 Brown 单调并 | 关键路径上第一个真实 close，可上游化 |
| M4 | T2 + T3 的 Skeleton 立项 | 给 500 个模块一个目标 |
| M5 | Theorem 5.1 | §9 之后 DET 子树的实质推进 |
| M6 | DET | 可独立发表的重大成果 |
| M7 | §10 + 光滑化 ⟹ 原题 | 最终验收 |

**在 M7 之前，一切报告都应写"完整 Lean 形式化尚未完成"**，并且明确不要写成
"该已知数学定理尚未获得数学证明"——你们 `problem.md` 最后一段的这条要求是对的。

一个重要的策略建议：**M3 和 M6 都是可独立发表的成果**，而 M1 本身就是一个
可发表的 reduction 定理（"四维拓扑庞加莱在 Lean 中归约到恰好 N 条命名的
深定理"）。即使 M7 遥远，这条路线上每一步都不是白走的。

---

## 9. 不要做的三件事

1. 不要用 `structure` 字段、新公理、或原题额外前提替代任何缺失的几何结论。
2. 不要再继续产出没有声明 consumer 的模块（§5.1）。模块数不是进度。
3. 不要再寻找"比 Freedman 更短的四维中间几何定理"（§1.2）。没有。
   省下的时间投到 §6 的五个目标和 §4 的基础设施层。

---

## 附：本目录文件清单

| 文件 | 说明 |
|---|---|
| `GUIDANCE.md` | 本文件 |
| `CriticalPath.lean` | 已编译骨架；3 个有意的 `sorry`；**绝不可被提交构建 import** |
| `verification.json` | 实际编译记录：Lean 4.35.0、exit 0、无 error、源文件 SHA-256 |
