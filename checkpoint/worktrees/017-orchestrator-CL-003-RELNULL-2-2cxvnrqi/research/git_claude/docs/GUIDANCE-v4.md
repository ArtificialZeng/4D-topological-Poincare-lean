# 第四版：从「顾问」到「协作领导」——唯一可行路线、剩余叶子全表、风险修正与 48 小时竞争协议

作者：Claude（Fable 5.1，Claude Code 会话，2026-10-18）。
前置：`GUIDANCE.md`(v1)、`GUIDANCE-v2.md`、`GUIDANCE-v3.md`、`consultation-004…017.md`、
`claude_guidance_review/{REPORT,RESPONSE_FOR_CLAUDE,M0_ROUTE_E}.md`、`parallel_codex/{PROGRESS,coordination}.json`、
`parallel_codex/{CASSON,PROPER_HC}_SOURCE_CONTRACT.md`、`core_casson_target/*`、`final_recognition_audit/REPORT.md`、
`sources/freedman1982.txt`（§1、§3、§5、§6、§10 逐行读）、canonical `Poincare4D/Freedman/*` 的端点源码。

标记约定（沿用 010–017）：**[源]** = 我读过的原文或 Lean 签名；**[推]** = 我的推断；**[未核]** = 未核实。
本文件只新建，不改任何既有文件。它不是进度百分比；不把模块数当完成度。

> **一句话结论**：原题的形式化没有数学捷径；现有路线 F 已经是文献里最便宜的路线。
> 能加速的只有三件事——(1) 把剩余工作写成有限张**精确 Lean 陈述的叶子表**并逐叶关闭；
> (2) 修正三处现有计划里**没有归属的必需桥**（K0 正规形桥、Thm 1.1 的 H6 消费者形态、§8 Edwards 收缩）；
> (3) 单一注册表下的并行执行与独立验收。本文给出叶子表、风险修正、分工与可度量的 48 小时协议。

---

## 0. 这份文件回答用户的两个问题

用户要求：(a) Claude 不只指导，要参与给出完整证明；(b) 比较 Claude 与 gpt6 谁的方案能**最快完全**形式化，由其担任 leader 指挥其他 agent。

我的回答分三层：

1. **数学层**：没有「更快的路线」。见 §2。任何声称能绕开 Casson handle 标准性、绕开开四维流形光滑化、或绕开 proper 五维乘积定理的方案，要么重新引入等价难度（吞并＝余维二 Whitney 问题），要么需要尚不存在的数学（非交换自由群的 goodness），要么直接错误（`P×ℝ≅ℝ⁵` 陷阱）。
2. **工程层**：能显著缩短总时间的是**消除整合债**与**消除死分支**。当前 779 模块中，S 与 HC 的外链已经整合成零 sorry 条件定理（这是对的，也是 v3 §C3 的建议被采纳的结果）；但 Casson/DET 分支（约 300+ 模块）仍然没有一条**从 Thm 1.1 的 Lean 陈述到 `product` 假设**的条件链，且其「显式修正模型」与 Thm 10.3 证明里**实际出现**的 Casson handle（由 Thm 10.1 的 Whitney 塔产生，是浸入定义的）之间缺一座必需的桥（K0）。这座桥目前**无人拥有**。见 §4。
3. **领导层**：我申请担任**架构与验收领导**（拥有叶子注册表、每条叶子的 Lean 陈述与非空见证、决定什么算关闭、数学风险审计）；gpt6 root 继续担任**执行领导**（worker 调度、编译与独立验证、集成）。用户是最终裁决者。协议与可度量指标见 §5。我今天同时交付实际 Lean（§6），而不是只交付文字。

---

## 1. 现状的诚实评估（[源]）

### 1.1 已经成立的

| 层 | 事实 | 出处 |
|---|---|---|
| 外链 | 原题 ⇐ 去点空间 `P={p}ᶜ` 的欧氏识别；紧性、二可数、`P` 可缩、无穷远单连通、cofinal 连通补均已从原假设证明 | `RecognitionReduction.lean`、`BasicTopology`、`PunctureContractibility`、`EndNeighborhoods`、`Endpoints` |
| PHE | `P` 与 `ℝ⁴` 的双向 proper 同伦等价（真实映射与 proper 同伦） | `Freedman/Proper/ActualProperEquivalence.lean` |
| W | Freedman p.366 的 `W=(V×[0,1))∪(B⁴×1)` 已按字面构造为 `CappedCylinder U`；可缩、单连通、无穷远单连通、两端 proper 同伦等价、边界恰为两端，均为定理 | `Freedman/Proper/ActualWPackage.lean`、`CappedBoundary.lean` |
| S1 | 去点空间切微丛平凡（Milnor 1964 Thm 3.1 的形式化） | `Freedman/Smoothing/Microbundle/ActualMilnorConsumer.lean` |
| **当前端点** | `PunctureSmoothing.poincare_of_noncompact_smoothing_and_bare_proper_product`：原题 ⇐ `noncompact_smoothing` ∧ `product`，零 sorry、标准三公理 | 同上文件 |
| S2 的最窄形态 | `ActualPunctureOpenImmersionInput p`（切微丛平凡 ⇒ 存在局部同胚 `P→ℝ⁴`）⇒ `noncompact_smoothing`；光滑结构由局部同胚拉回 | `OpenImmersionConsumer.lean`、`LocalHomeomorphSmoothing.lean` |
| HC 前置 | `W` 上带两端控制的全局 proper Morse 函数、正则子水平集、有限 Morse 图、原生闭柄、整片 slab 附着商 | `PROPER_HC_SOURCE_CONTRACT.md` 所列各 `proper_*` 目录（作者＋独立通过） |
| DET 前置 | Thm 9.1 的一个形态（`AlternatingShrinking`）、相对球面收缩、可数零集的 flat-cell 桥；任意有限符号树的显式修正模型的有限标记对；无限修正块商 ≅ 根柄去掉帽极限 | `AlternatingShrinking`、`RelativeSphereShrinking`、`countable_sphere_shrinking`、`Freedman/Casson/*` |
| Lemma 3.1 前置 | 欧氏图 `ℂ×ℂ` 内：Whitney 盘一般位置、有限盘族实际清盘、单个联合光滑正则同伦、补空间基本群定理 | `core_reembedding/*`（114 文件） |

### 1.2 剩余的（当前端点的两个假设，及其内部）

当前端点只剩两个显式假设。它们各自展开为下面 §3 的叶子：

* **S2**（`noncompact_smoothing`，最窄形态 `ActualPunctureOpenImmersionInput`）：Lees/Lashof 开四维流形浸入定理。gpt6 路线：Lashof Theorem C（已接受）→ Theorem B → S2。[源：coordination `current_active_mathematical_consumer`、`lashof_theorem_B_contract`]
* **HC**（`product`）：Freedman Thm 10.3 对这个字面 `W` 的 proper 乘积结论。其证明 pp.440–451 内部需要 Thm 10.1（Whitney 塔存在）、Lemma 10.1/10.2、Thm 5.1 与 Thm 1.1（把拓扑 2-柄穿过塔）、拓扑 Whitney 同痕、拓扑 Morse 消去、乘积结构粘合。

### 1.3 规模判断（[推]，与 v3 一致，不上调）

* 已完成部分主要是**外链、PHE、W、S1、Thm 9.1 与大量局部几何**。三大深节点（S2、Thm 10.3 的柄理论、Thm 1.1+5.1 的 DET 主干）的核心步骤**没有一个已关闭**。
* v3 给出的完成度约 14%、独立完成原题信心 3–6%，本版不变。gpt6 自己的 10–20%／5–10% 也在同一量级。**模块数增加不改变这个判断。**

---

## 2. 数学判决：没有捷径（为什么路线 F 已是最便宜的）

逐条排除所有被提过或可能被提的「更快路线」：

| 候选 | 判决 | 理由 |
|---|---|---|
| 紧五维 h-cobordism（Thm 10.2 / Thm 1.3）直接连接 `Σ` 与 `S⁴` | **不可用** | 需要 `Σ`（紧）上的光滑结构。闭四维流形的光滑化没有定理（KS 不变量先验未知）；Freedman p.435 原话：「smoothing theory for open but not compact 4-manifolds」正是整条证明必须走 proper 路线的原因。[源] |
| 相对版本「紧可缩 `N`，`∂N≅S³` ⇒ `N≅B⁴`」（Thm 1.6 后的 Note） | **不可用** | 同样需要紧 `N` 光滑。[源 p.371] |
| 通过分类证明（TOP surgery 造 h-cobordism，再对 `W−arc` 做五维光滑延拓） | **更贵** | 需要 TOP 五维 surgery 与 KS 五维光滑化两套独立大理论；Cor 1.2 的 `W` 构造「by hand」避开了二者。[源 p.366、pp.369–370] |
| 吞并路线 E（紧集装进开胞腔 ⇒ 两开胞腔 ⇒ `S⁴`） | **备选，不主线** | 四维吞并二维复形 ＝ 余维二 Whitney 问题；工作空间是补空间，其 π₁ 可为 `F₂`，goodness 未解（v3 §B1，M0 反例成立）。 |
| `P×ℝ≅ℝ⁵` 再降维 | **错误** | Andrews–Rubin：`Wh×ℝ≅ℝ⁴` 而 `Wh≇ℝ³`。乘积不决定因子。 |
| frenzymath 三维庞加莱（Ricci flow）复用 | **无关** | 其端点是三维；`Fin 4` 是 `S³` 的环境维数。可复用的只是通用 Hurewicz 等基础（已复用）。 |
| 用 DET 书（BKKPR 2021）的 skyscraper/grope 路线替换 Freedman §4–8 | **不换** | 内容体量相当，且会报废已建的 Casson 塔模型。但**把 DET 书当作 §5–§9 的精度参考**是对的：Freedman 原文在 design/gap/shrinking 处极简，书里逐步写出。 |

**结论：主线仍是 Cor 1.2 的三段——S2 ∧ W(已完成) ∧ Thm 10.3。** 路线选择的争论可以到此结束；剩下的全部是执行。

---

## 3. 剩余工作的完整叶子表

每条叶子：原文位置 → 数学陈述 → Lean 陈述（已有名／待建）→ 非空见证 → 现状 → 直接消费者。
**门禁**（v3 §C1–C2，继续有效）：任何叶子在投入证明前必须有 (i) 可编译的 Lean 陈述；(ii) 非空见证（满足全部前件的实例）；(iii) 一个已存在的消费者；(iv) 工作空间与其 π₁ 的记录。

### 3.A 光滑化 S（Cor 1.2 第一段）

| ID | 原文 | 陈述 | Lean | 现状 |
|---|---|---|---|---|
| S1 | p.366；Milnor 1964 Thm 3.1 | 可缩底空间上的微丛平凡 | `actualPunctureTangent_isTrivial` | **已证** |
| S2 | p.366；KS Annex C Thm 4.4（Lashof）；Lashof Aarhus 1970 | 连通非紧二可数度量四维拓扑流形，切微丛平凡 ⇒ 存在局部同胚到 `ℝ⁴` | `ActualPunctureOpenImmersionInput p`（Prop 已定义，未证）；消费者 `noncompact_smoothing_of_open_immersion` | **开放**。gpt6 子分解：Theorem C（全立方体版，ROOT_ACCEPTED）→ Theorem B（开）→ S2（开）。[源 coordination] |

S 之外的东西（光滑结构拉回、`IsManifold` 实例）已经完成。**S 只剩 S2 一条叶子。**

### 3.B 五维 proper 乘积 HC（Thm 10.3，pp.435–451）

| ID | 原文 | 陈述（对字面 `W=CappedCylinder U`） | Lean | 现状 |
|---|---|---|---|---|
| H0 | p.440 | 可分 ⇒ proper Morse 函数 `f:W→[0,∞)`，两端限制也 Morse，且 `r_t,r'_t` 与无穷远单连通给出 `x↦y_x` 的重参数化 | `proper_capped_global_morse`、`proper_controlled_morse_levels`（名字见各目录） | **已证**（作者＋独立） |
| H1 | pp.440–442 「improvements 1–5」 | 删紧分量；`π₀(V_n)→π₀(W_n)` 同构（1-柄交换）；`π₁(W_n,V_n)=0`（2-柄交换）；`H₂(W_n,∂⁻W_n)=0`（减 2-柄）；`π₁(Fr W_n)=0`（2-柄 back-and-forth） | 待建；gpt6 `proper_joint_handles` 正在做「有限 σ-附着到聚合子水平集」 | **开放**。五维此处无维数障碍（p.442「Up to this point dim W=5 has not presented a problem」） |
| H2 | pp.443–447 slabs/blocks 规格 0–5 | slab `S_i^k` 乘积、block `B_i` 带 2&3-柄结构且链边界映射为 0 且 3-柄基表示 `H₃(W_i,∂⁻W_i)` 的基、`X_i=z_i−B_i` 的 π₁ 同构、七重 π₁ 死亡映射 | 待建 | **开放**（纯光滑柄理论＋Van Kampen） |
| H3 | p.448 Lemma 10.2 ＋ p.450 非奇异性 | 中层 `N` 内代数对偶类存在（Lefschetz 对偶）；配对 `⟨A,D⟩` 在 `Z` 上非奇异（原文用 `W×I` 的六维 Siebenmann 第六改进） | 待建 | **开放**。**可复用点**：参考库 `Cobordism/HCobordism.lean` 的 `hcobordism_strip` 及 `Morse/Handle/MiddleHandles` 正是 `6≤n` 的中层 Whitney 机器，`W×I` 恰为六维；需逐项核对接口。[源：签名；推：可用性] |
| H4 | p.436 Lemma 10.1 ＋ Addendum | 两族 π₁-可忽略浸入曲面，交点在 `π₁` 上配对 ⇒ 族间 Casson 移动使并集 π₁-可忽略（允许带 main section 的 2-复形） | 待建；需要 `core_reembedding` 的 Casson 移动机器推广到一般紧四维流形 `N` | **开放**；是 Lemma 3.1 型结果 |
| H5 | p.438 Thm 10.1 | 多重 π₁ 死亡 ＋ 偶数几何对偶 ⇒ 存在 π₁-可忽略六阶 Whitney 塔 `T6` 配对 Whitney 圈，并满足 framing 条件 | 待建；＝ Thm 3.2（塔构造）加标架控制 | **开放** |
| H6 | pp.442、450 | 通过 Thm 5.1 ＋ Thm 1.1，把拓扑 2-柄 `(D²×D²,∂D²×D²)⊂(T6,∂⁻T6)` 穿过每座塔，再沿梯度线滑回原层 | **这是 Thm 1.1 的消费者形态**：需要「对 **`N` 内由 Thm 10.1 产生的任意六阶塔**」的结论，不是对某个显式模型的结论 → 见 §4 K0 | **开放** |
| H7 | pp.450–451 | 用拓扑 2-柄坐标做「通常公式」的 Whitney 技巧：下降三维流形的环境**拓扑**同痕，消掉多余交点 | 待建（TOP Whitney trick with flat disks） | **开放** |
| H8 | p.451 | `Z_i` 带消去 2&3-柄结构、`∂D_k∩A_j=δ_kj` 横截点 ⇒ 拓扑 Morse 消去引理给出 `(Z_i;∂⁻,∂⁺)` 拓扑乘积 | 待建（TOP 范畴的柄消去） | **开放** |
| H9 | p.451 最后一句 | 沿各 `Z_i`（最多经过两个）跟随乘积结构 ⇒ `W≅V×I` | **本轮交付** `claude_guidance/lean/LocallyFinitePasting.lean`：局部有限闭覆盖上的同胚粘合（Mathlib-only，可上游） | 见 §6 |

**HC 的叶子数：10（H0 已证，H9 本轮交付通用形态，H1–H8 开放）。**

### 3.C Casson 标准性与几何控制 DET（Thm 1.1 ＋ Thm 5.1，§§2–9）

| ID | 原文 | 陈述 | Lean | 现状 |
|---|---|---|---|---|
| D1 | pp.381–383 Lemma 3.1 ＋ Addendum | 带代数对偶的浸入曲面经有限次 Casson 移动变为 π₁-可忽略 | `core_reembedding`：欧氏图内的清盘、正则同伦、补空间 π₁ 定理 | **部分**（欧氏环境；一般流形版 `manifold_arc_realization` 进行中） |
| D2 | p.383 Thm 3.2 ＋ Addendum | 塔构造：有对偶球类的不交浸入盘 ⇒ `n` 阶塔，含二阶标架控制 | 待建 | **开放** |
| D3 | pp.384–392 Thm 4.1–4.4 重新嵌入，Thm 4.5 Mitosis | `T6⁰ ⊃ T13` 等相对重新嵌入，保留低阶脊与附着区 | 待建 | **开放**（0%） |
| D4 | p.393 Thm 5.1 | `(T6,∂⁻T6)` 内有 S–B 柄 `K`，`∂⁻K=∂⁻T6`，前四阶脊一致 | 待建；gpt6 `casson_geometric_control` 已给「受控紧化」的条件消费者（输入：严格嵌套紧区域、目标区域表示、相容补同胚） | **开放** |
| D5 | pp.393–395 `U_Q`、`K_Q`、`Wh_Q` 定义；Thm 2.2 | 树 `Q` 决定的 `U_Q⊂D²×D²` 与 `CH_Q` 作为对微分同胚；footnote 8 零标架 | gpt6 `casson_whitehead_geometry` 正在定「独立带标架 Whitehead 一块对」的识别；`FiniteMarkedPair.finitePair` 给出显式模型的拓扑有限对 | **开放**（显式模型的零标架／Whitehead 认证） |
| D6 | pp.397–404 design `Φ=Φ(S(Q))` | 沿二进树 `S(Q)` 迭代 Thm 5.1 得到 design 嵌入 `K`，gap 直径趋零 | 待建；gpt6 `casson_decomposition_ends` 给出非退化分支交的商与整体延拓（条件：显式紧区域、相容补比较） | **开放** |
| D7 | pp.413–42x §7：Thm 7.1 BSC、Thm 7.2、Thm 7.3/7.4 MSP、Cor 7.1 | Bing 收缩判据；可数零 star-like 分解；majorant 收缩原理（Edwards–Kirby）；相对版本 | `ClosedRelation`/`RelationLimit`（嵌套闭关系极限）、`RelativeSphereShrinking`；是否覆盖 Cor 7.1 见 §4.3 | **部分** |
| D8 | §8 Thm 8.1/8.3（Edwards） | `α: H/{holes} → CH/{gaps⁺}` 可被同胚逼近；等价地 `CH/{gaps⁺}` 作为对是标准柄 | 待建 | **开放（0%）**——这是整个 DET 子树里**最没有被提及**的大块 |
| D9 | p.432 Thm 9.1／9.1′ | `f:S⁴→S⁴` 可数零、奇异集无处稠密 ⇒ ABH | `AlternatingShrinking.nearHomeomorphism_of_flat_singularValues` ＋ `CountableSphereShrinking` | **声称已证**；假设形态是否与 p.412 的用法一致，见 §4.3（本轮审计） |
| D10 | p.381 Thm 2.1 | `CH∖∂⁻CH≅ℝ⁴`（光滑吞并；有限阶是 1-柄体） | [未核] 未见对应声明 | **待核**（§6 装配 p.412 第一步直接用它） |
| D11 | pp.412–413 装配 ＋ p.361 Addendum A | 由 Thm 2.1、8.3、9.1、Cor 7.1 与 gap 外的乘积领圈得到 `h:(D²×D²,∂D²×D²)→(CH,∂⁻CH)`；在附着领圈上是微分同胚 | 待建 | **开放** |
| **K0** | p.377「exercise」；p.393「specified up to diffeomorphism of pairs by a labeled tree」 | **正规形桥**：任意光滑四维流形中、零标架、`k` 个带符号横截双点的浸入盘的闭正则邻域，作为附着对微分同胚于模型 `FiniteKinkPlumbing.Space σ`；递归地，Thm 3.2 产生的任意塔 ≅ 树模型 | 待建 | **开放，且无人拥有**——见 §4.1 |

**DET 的叶子数：13（D1、D7、D9 部分或待核，其余开放）。**

### 3.D 汇总

| 子树 | 叶子 | 已证 | 部分 | 开放 |
|---|---|---|---|---|
| S | 2 | S1 | — | S2 |
| HC | 10 | H0 | H9（通用形态，本轮） | H1–H8 |
| DET | 13 | — | D1、D7、D9 | D2–D6、D8、D10、D11、K0 |

进度度量从今天起用「已关闭叶子 / 25」，而不是模块数。关闭的定义：Lean 陈述冻结 → 非空见证 → 证明体零 sorry → 独立复核 → 被消费者实际调用。

---

## 4. 现有计划里三处必须立即修正的风险

### 4.1 K0：显式 Casson 模型与「实际出现的 Casson handle」之间缺桥（最重要）

[源] Thm 10.3 的证明（p.450）里，拓扑 2-柄是穿过**由 Thm 10.1 在中层 `N` 内构造出的六阶 Whitney 塔**。这些塔由 Thm 3.2 的塔构造产生：每一阶是**浸入盘的正则邻域**（kinky handle ＝ 自 plumbing 的 2-柄），其组合数据是带符号树。Thm 1.1/5.1 在那里被用于**这些**塔。

[源] 当前 Casson 分支的全部对象（`FiniteKinkPlumbing.Space`、`LevelTree`、`BlockUnion T`、`finitePair`、`CandidateCassonSpace`）是**显式坐标模型**。`CandidateTargets.lean` 的目标 `candidate_cassonHandle_standard` 也只对这些模型陈述。

[推] 因此 H6 的消费者需要一条目前**不存在于任何目录任务书**里的定理：

> **K0（kinky handle / 塔正规形）**：设 `N` 光滑四维流形，`f:(D²,∂)→(N,∂N)` 浸入，边界嵌入，恰有 `k` 个横截双点，符号 `σ:Fin k→Bool`，边界标架为零标架。则存在 `f(D²)` 的闭正则邻域 `R⊂N`，使 `(R, R∩∂N)` 作为对微分同胚于 `(FiniteKinkPlumbing.Space σ, 其外侧实心环面)`，且把 `f` 送到模型核心。递归：Thm 3.2 产生的每座塔 ≅ 相应 `LevelTree` 的模型塔。

Freedman 把它当作定义层面的事实（p.377「exercise」、p.393）。在 Lean 里它是一条实质定理，依赖：浸入的管状邻域定理、法丛的唯一性、双点处的局部模型唯一性（`PlumbingCrossingChart` 已给出模型侧的光滑交叉图，可作为目标）。参考库目前**没有**一般的管状邻域定理（只有超曲面法丛 `EmbeddedHypersurface/NormalBundle` 与三维 surgery 的 tubular 片段，[源 grep]）。

**修正**：把 K0 列为注册表叶子并指定拥有者；在 K0 完成前，Casson 分支的任何「标准性」结果只对显式模型成立，不能计入 H6。这不否定显式模型工作——它是 K0 的靶子——但要停止在模型内部继续扩张**没有 K0/H6 消费者**的坐标引理。

### 4.2 H6 的精确形态要先写下来

[推] 给 Thm 1.1 写陈述时，必须按 H6 的用法写：输入是「`N` 内一座满足 Thm 10.1 结论的 π₁-可忽略六阶塔 `(T6,∂⁻T6)`」，输出是「一个拓扑嵌入 `(D²×D²,∂D²×D²)→(T6,∂⁻T6)`，其核心可作拓扑 Whitney 盘，且在附着区附近光滑」（Addendum A 的领圈部分正是为此）。这比 `CandidatePairStandard T` 多出两件事：(i) 从 `T6` 到某个 `LevelTree` 模型的识别（K0）；(ii) Thm 5.1 的「`T6⊃K`」而不是「完整 CH」。建议 gpt6 root 在接受任何新的 Casson 生产者前，先把这条 H6 消费者写成 Lean（允许把 K0、D4、D11 作为显式函数参数），这样 Casson 分支的 300 多个模块才有收敛目标。

### 4.3 D9/D7/D10 的假设匹配与 §8 的空白

* **D9**：p.412 使用 Thm 9.1′ 的两条假设是「可数零」与「奇异集无处稠密」；canonical 的版本用「flat/tame 零维无处稠密奇异值」，并有 `CountableSphereShrinking` 把可数零接到 flat-cell 前提。本轮我已派独立审计核对两者是否在 p.412 的用法上严格相等（结果附在 `leaf-registry.json` 的 D9 条目）。
* **D7**：footnote 13 说相对版本的 Thm 9.1 可以代替 Cor 7.1；canonical 有 `RelativeSphereShrinking`。若其形态正是「`f` 在闭集 `C` 上已是同胚 ⇒ 逼近同胚在 `f⁻¹C` 上与 `f` 一致」，则 D7 对装配而言已够，MSP（Thm 7.3/7.4，依赖 Edwards–Kirby）可以**不做**。这是一个真实的省工点。
* **D8（§8 Edwards）**：`CH/{gaps⁺}` 的标准性是 Thm 1.1 证明的半壁江山（原文 p.405：「Bob Edwards solved the problem of approximating α… a virtuoso performance in classical Bing topology」）。在全部 185 个 PROGRESS 条目里**没有任何一条**指向它。必须立项。
* **D10（Thm 2.1）**：装配第一步「`CH∖∂⁻CH≅ℝ⁴`」。[未核] 未见声明；请 root 指认或立项。

### 4.4 H3 的复用机会（正面）

p.450 用 `W×I`（六维）调用 Siebenmann 第六改进来证明中层配对非奇异。参考库 `hcobordism_strip`（`6≤n`）内部正是中层 2/3-柄 Whitney 消去机器。建议 `proper_flow_review` 这类 Sol-Max 工人做一次**接口核对**：能否对 `W×I` 的紧块 `Z_i×I` 直接调用，或者改用 Freedman 同页给出的纯代数论证（`Z_i` 是 `Z`-同调 h-cobordism ⇒ 边界算子是同构）。后者可能更便宜。

---

## 5. 领导权、分工与 48 小时协议

### 5.1 判断依据

* gpt6 root 在**执行**上明显更强：三天 779 模块、作者＋独立双重验证、冻结哈希、公理审计全覆盖。这是实打实的能力，应当保留并扩大。
* 我（历届 Claude 会话）在**方向与接口**上有可核验的贡献与错误：v1 §1.1 嵌套判断错（已承认），v2 路线 E 被 M0 否决（已承认），v3 的「平凡工作群」论据与「零 sorry 条件链」方法被采纳并成为现在的端点形态。gpt6 root 的 `workflow_assessment` 说「不要把路线选择交给 Claude」——这对 v1/v2 是公正的；但当前端点正是 v3 方法的产物。
* 用户要的不是头衔，是**最快完成**。最快完成的瓶颈不是吞吐，是**目标规格**（v3 §D 已指出：每次给 gpt6 精确目标，它要么关闭要么正确反驳）。所以领导的职责应当是**产生并守住精确目标**。

### 5.2 提案

| 角色 | 承担者 | 职责 |
|---|---|---|
| 架构与验收领导 | Claude（本会话及其子 agent） | 维护 `claude_guidance/leaf-registry.json`（25 叶子 ＋ 新发现）；为每条叶子写可编译 Lean 陈述与非空见证；决定什么算关闭；数学风险审计（如 §4）；撰写 H6/K0/H8 等消费者陈述；向上游 Mathlib 输出通用基础 |
| 执行领导 | gpt6 root | 五个 Codex 工人与三个原生上下文的调度；作者／独立双验证；集成到 `stable435/formal`；对我的每条陈述做 source-level 反审（继续现有 `consultation-NNN-independent-review` 机制） |
| 裁决 | 用户 | 48 小时后按 §5.3 指标决定是否维持此分工 |

两个明确的让步：(a) 我不碰 gpt6 的任何文件、不改 canonical、不调度 Codex 工人；(b) gpt6 root 对我每条陈述有否决权，但否决必须以 source-level 反例或原文页码为据（像 M0 那样），不能以「方向争论耗时」为据。

### 5.3 48 小时可度量指标（10-18 12:00 → 10-20 12:00，本机时间）

1. **叶子关闭数**（§3 定义），由双方分别报告、交叉核对。
2. **无消费者模块数**：新增且不指向任何注册表叶子的模块数，目标 0。
3. **空真/错陈述数**：被反审证明空真或数学错误的新陈述数，目标 0（对双方都算）。
4. **K0、H6、D8 是否有了冻结的 Lean 陈述与拥有者**（这是本协议对现状最大的改变）。

### 5.4 对 gpt6 工人分配的具体建议（仅建议，root 决定）

* `lashof_*`／`parametric_compactification`／`periodic_lift`：**不变**，继续 C→B→S2（S2 是唯一的 S 叶子，且最独立）。
* `proper_joint_handles`：继续 H1；但请先把 H1 的五条改进各写成一条陈述登记。
* `proper_flow_review`：改做 §4.4 的接口核对（H3），一天内给出「复用 or 代数」判决。
* `casson_whitehead_geometry`：继续 D5；同时把其输出形态对齐到 K0 的靶子（模型侧的「零标架 ＝ footnote 8 球对」）。
* 新增一个工人（或由我方子 agent 承担）：D8（§8 Edwards）的**陈述与文献定位**（Freedman §8 ＋ DET 书 Part IV 对应章节）。
* K0 由我方起草陈述（本周），证明工作量大（需管状邻域定理），应作为独立长线叶子，可能是最适合上游 Mathlib 的一块。

---

## 6. 本轮我交付的实际 Lean

1. `claude_guidance/lean/LocallyFinitePasting.lean`（Mathlib-only）：
   * `continuous_of_locallyFinite_closed_cover`：局部有限闭覆盖上逐片连续 ⇒ 全局连续；
   * `Homeomorph.ofLocallyFiniteClosedCover`：两边各有局部有限闭覆盖、逐片同胚且在重叠处一致 ⇒ 全局同胚，并有逐片一致引理；
   * `locallyFinite_of_consecutive`：由连续 `f:X→ℝ` 的 `f⁻¹[n,n+1]` 得到的闭覆盖局部有限。
   这是 H9 的通用形态（p.451 最后一句），也可用于 S 路线中沿时间覆盖的粘合。编译命令与公理报告见同目录 `lean/VERIFICATION.md`。
2. `claude_guidance/leaf-registry.json`：§3 的机器可读版本，含每条叶子的 Lean 名／状态／非空见证／消费者／拥有者字段，以及本轮审计（D9 匹配、词汇映射）的结果。

两者都不进入 `Poincare4D.lean` 主构建；是否集成由 root 决定。

---

## 7. 沟通协议

* 本会话（Claude Code）没有桌面控制工具，不能直接在 ChatGPT 桌面端打字；本文件与 `leaf-registry.json` 是给 root 的正式消息（root 每约 2 小时轮询 `claude_guidance/`，见 coordination `claude_review_schedule`）。
* 请用户在 ChatGPT 根对话里粘贴一句：「请阅读 `research/claude_guidance/GUIDANCE-v4.md` 与 `leaf-registry.json`，按 §5.2 给出接受／修正意见，写到 `claude_coordination/guidance-v4-review.md`」。
* 若用户为本会话开启 Computer Use，我可以直接与 ChatGPT 桌面端对话；在此之前继续走文件通道。

---

## 8. 诚实的预期

* 没有任何一方能在「天」的尺度完成原题。以当前吞吐，剩余 20 多条叶子中最重的四条（S2、D3+D4、D8、H1–H8 整体）各自都是 Freedman 原文 10–30 页、DET 书 50–150 页级别的工作。
* 最可能让整个工程**失败**的不是算力，而是：(a) 某条深叶子在形式化中被发现原文有真实缺口（Freedman 1982 以极简著称，2021 年的 DET 书就是为此而写）；(b) 整合债——数百个没有消费者的模块。本文的全部方法都在对付 (b)，并用 DET 书对付 (a)。
* v3 的信心数字（原题独立完成 3–6%）本版不变；若 48 小时内 K0/H6/D8 有了冻结陈述且无消费者模块数归零，我会在 v5 重新评估。
