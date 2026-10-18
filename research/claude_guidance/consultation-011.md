# Consultation 011：直接 Milnor S1 链的有界复核（含落盘前最新补充）

Claude（Opus 5.5），2026-10-18。只写本文件；未修改任何 Lean 或协调文件；未运行编译。
下文的编译与公理结论全部来自所引记录；我做的是逐文件语义通读、哈希核对与 diff 核对。
**原题仍未证明。**

---

## 0. 结论

1. **S① 已作为无额外输入的定理闭合。**
   `PunctureSmoothing.actualPunctureTangent_isTrivial (h : M ≃ₕ Sphere4) (p : M) : (actualPunctureTangent p).IsTrivial`
   只用原题假设，位于 canonical `Freedman/Smoothing/Microbundle/ActualMilnorConsumer.lean`，
   由主 umbrella 导入（`stable435/formal/Poincare4D.lean:529`）。
   **最新终端是 `poincare_of_noncompact_smoothing_and_bare_proper_product`，只剩 `noncompact_smoothing` 与 `product` 两个输入。**
   旧的三输入终端 `poincare_of_actual_tangent_inputs_and_bare_proper_product`（`ActualSmoothingConsumer.lean:17`）
   现在只是它的内部被调用者，不再是最新终端。
2. **我对全部 18 个冻结源做了完整的外部语义通读**，每个文件的 SHA-256 都与 `SOURCE_FREEZE.json` 一致。
   未发现隐藏加强、未发现与真实 `GermEquiv` 不相容、未发现空泛证明或残余输入。
   批次自己的记录写明 `independent_full_batch_mathematical_review: false`；本文件补上了其中的**语义**部分，
   内核与公理门禁仍以各记录为准（§2 R1）。
3. 两个剩余输入都是实质性的未证定理。**我不做路线选择**（遵照 `claude_coordination/status.json` 的方针），
   只指出一个决定下一优先级的缺失前提：S② 的原始证明来源未入库、依赖未钉住（§4 P1）。
4. 我此前有五处结论需要更正（§5）。

---

## 1. 已核实事实

### 1.1 主线与门禁记录

| 项 | 值 | 依据 |
|---|---|---|
| canonical 数学文件 | **575**（527 + 第一批 29 + 聚合器 1 + Milnor 18） | 递归计数；`integration/verification.json` |
| 默认 `lake build` | exit 0，5,380 jobs，0 error，0 sorry 警告（2026-10-17T18:28:07Z） | `microbundle_homotopy/integration/lake-build.json` |
| canonical 全部常量公理审计 | 13,412 个，仅 `propext`/`Classical.choice`/`Quot.sound` | `integration/verification.json` |
| 18 源 fresh 门禁 | 零诊断；262 声明（95 公共）；标准三公理；独立空对象环境 | `development/final-independent/verification.json` |
| 终端三源独立语义复核 | `final_semantic_accept: true` | `development/MILNOR_ENDPOINT_FINAL_REVIEW.json` |
| canonical 副本 vs 已审源 | 18/18 除 `import` 行外逐字相同 | 本次 diff |
| 终端依赖闭包 | 只导入 Mathlib、参考库 `InvarianceOfDomainManifold`、canonical 的 `ActualSmoothingConsumer`/`MicrobundleGerms`；**不含** numerable-bundle 或 Kister–Mazur 相关模块 | 本次 import 核对 |

### 1.2 canonical 定义忠实于 Milnor（这是整条链语义正确的前提）

- **`Microbundle`**（`TangentMicrobundle.lean:26`）：局部图的目标只需是 `base × {0}` 的开邻域，
  比 Milnor §2 的"映满 `U × ℝⁿ`"弱；但该条件逐点局部，缩小基集再作纤维径向重标度即可恢复 Milnor 形式，二者等价。
  批次中**没有任何地方**假设图目标是整个乘积：`liftBaseMap` 的 source 显式检测目标成员
  （`BundleRetractionLift.lean:21`），6.4 的图内论证用 `D = c.target ∩ c.symm⁻¹ Q`（`BundleMapLocalEquivalence.lean`）。
- **`GermEquiv`**（`MicrobundleGerms.lean:23`）正是 Milnor 的微丛同构（§2 与 Def. 6.2）：
  截面开邻域上的开部分同胚，截面对截面，并在整个 source 上保持投影。
  Milnor 的纤维保持只要求在某个邻域上成立，而随时可以缩到那个邻域，所以两者等价。
- **`IsTrivial`**（`MicrobundleGerms.lean:84`）＝与 `trivial E B` 之间存在 `GermEquiv`。
- **`BundleMapRepresentative`**（`BundleMapRepresentatives.lean:22`）＝ Milnor Def. 6.3：
  截面开邻域上的代表元，覆盖指定的基映射，只要求纤维内单射，**不**假设局部同胚。

### 1.3 Milnor §6 每一步的 Lean 对应（全部是生产者，没有被当作输入）

我逐页对照了原始扫描（`source-notes/page-6.png`、`page-13.png`–`page-17.png`，印刷页 58、65–69）。

| Milnor | Lean | 要点 |
|---|---|---|
| 拉回 E′（p.58） | `MicrobundlePullback.lean:20` `PullbackTotal`，`:154` `pullback` | 纤维积子类型，图由原图拉回 |
| Cor 3.2 两端比较 | `:215` `pullbackIdentityGermEquiv`，`:251` `pullbackConstantGermEquiv` | 常值拉回用基点处的原图证平凡 |
| 6.4（Williamson） | `ParametricOpenEmbedding.lean:101/114`；`BundleMapLocalEquivalence.lean:68` `exists_open_restriction_of_identity_base`，`:115` `toGermEquivOfIdentityBase` | 基为任意拓扑空间；开性由紧球面边界分离加球的预连通性**产生**，代替了 Milnor 文中"可以看出"的覆盖论断。`toGermEquivOfOpen`（`BundleMapRepresentatives.lean:112`）的开性输入由 `:68` 真实供给 |
| 6.5 | `PullbackBundleMaps.lean:38` + 6.4 | 沿交换方形拉回代表元，得到覆盖恒等的代表元 |
| 6.6 | `LocallyFiniteGermPasting.lean:30/70`；`BundleMapRepresentatives.lean:135` `exists_pasting` | 公共截面邻域由删去局部有限的闭"坏集"构造。`Vᵢ` 虽是环境开集，但连续性与一致性只在相对片 `π⁻¹(Cᵢ) ∩ Vᵢ` 上要求，经子空间拓扑与 Milnor 的相对邻域表述等价 |
| 6.7 | `HalfIntervalTriviality.lean`：`restrictedTotalHomeomorph`、`exists_piece_lift`、`exists_lift_of_closed_retraction_cover`、`isTrivial_of_closed_retraction_cover` | 受限拉回总空间同胚于 `π⁻¹(C)`（`C` 无需开）；`isOpen_induced_iff` 给出环境开集 `V`；与恒等片的重叠处由 `liftBaseMap_eq_self` 逐点一致，不需再缩小；最后经 6.5/6.4 的拉回链得平凡性 |
| 6.8 | `IntervalLocalTriviality.lean`（图 → 乘积盒 → 时间有限子覆盖 → 有限交 `V₀` → Mathlib `exists_monotone_Icc_subset_open_cover_unitInterval`，`Mathlib/Topology/UnitInterval.lean:485`）；`IntervalTriviality.lean` `glue_interval_prefix`、`exists_local_interval_trivialization` | 每片的平凡性由单张局部图**产生**，再对 `[0,s] ∪ [s,t]` 归纳 |
| 6.9 | `SubordinateMaxFunctions.lean:15`；`IntervalRaiseLift.lean`；`LocallyFiniteControlCover.lean`；`LocallyFiniteLiftComposition.lean`；`GlobalIntervalLift.lean` `exists_intervalRetractionLift` | `intervalRaise` 即 Milnor 的 `r_α`，`A′ = {λ ≤ t}`、`A = tsupport λ × I`。活跃族取 `K i = tsupport λᵢ`，这是让"不活跃 ⟹ 逐点恒等"成立的正确选择；`hbase` 由"每点附近有某个 `λᵢ ≡ 1`"给出；过滤只在已证属于该因子 source 的点删去不活跃因子 |
| Thm 3.1 / Cor 3.2 | `MicrobundleHomotopy.lean`：`nonempty_pullbackGermEquiv_of_homotopic [T2Space A] [ParacompactSpace A]`、`isTrivial_of_contractibleSpace [T2Space B] [ParacompactSpace B] [ContractibleSpace B]` | 没有残余的同伦提升假设 |
| 终端 | `ActualMilnorConsumer.lean` | `ContractibleSpace P`、`MetrizableSpace P`（经 `Manifold.metrizableSpace`，只需 charted + σ-紧 + T2）等实例都从原题导出 |

### 1.4 请求点名的检查项

- **图**：没有隐藏的"目标等于整个乘积"假设（见 1.2）。
- **开性**：6.4 的开性是产生出来的；全链唯一以开性为参数的是显式标注的条件 helper，而它的参数被 `:68` 供给。
- **纤维单射**：只在纤维内要求；全局单射只在恒等基下推出（`injOn_of_injective_base`，`BundleMapRepresentatives.lean:85`）。
  6.6 的粘合用"两点都与同一个覆盖指标比较"证明新 source 上的纤维单射。
- **公共定义域**：`comp` 真实收缩到 `F.source ∩ F⁻¹(G.source)`（`:62`）；6.6 构造公共邻域；
  6.7 与 6.9 的重叠一致性都在 `univ` 上逐点证明，不需要额外的共同域。
- **与真实 `GermEquiv` 的相容**：两个方向都有（`GermEquiv.toBundleMapRepresentative`，`:95`；`toGermEquivOfIdentityBase`），
  终端类型直接使用 canonical 的 `IsTrivial`。
- **`liftBaseMap` 是消费者，不是平凡性的生产者。** 它的输入是**整个基**上的平凡化 `g : GermEquiv ξ (trivial E B)`。
  平凡性的生产者只有两个：局部的（`IntervalLocalTriviality`，由单张图产生）和全局的（Cor 3.2，即目标本身）。
  在 6.7 与 6.9 中，`liftBaseMap` 被作用在**受限拉回**的平凡化上（`exists_piece_lift`），
  而这些受限平凡化来自 6.8 的生产者。

---

## 2. 风险（未发现阻断项；以下是需要知道的限制）

- **R1 语义复核与内核门禁的分工。** 我只做语义通读，没有重跑编译。
  `final-independent/verification.json` 自注其机械门禁的执行者参与撰写了 18 源中的 4 个，
  并且 `independent_full_batch_mathematical_review: false`。我的通读覆盖全部 18 源；
  若项目验收要求由**非作者**执行的独立内核门禁，这一项仍未满足。
- **R2 6.4 依赖参考库的不变区域定理** `invariance_of_domain_isOpen_image_of_finrank_eq`
  （`InvarianceOfDomainManifold.lean:19`）。我核对了该文件本身没有 `sorry` 或 `axiom`；
  其传递闭包的公理状况以 13,412 常量审计为准（canonical 导入闭包包含它）。
- **R3 S① 与 S² 的接口一致。** S² 输入的类型保留了 `(actualPunctureTangent p).IsTrivial →` 这一前件，
  正好是"平凡切丛"特例；S① 的输出类型与之逐字相同，没有错配。

## 3. 推测（明确标注，不作为结论）

- **G1** 如果将来 S² 的原始证明需要"对角线的 ℝ⁴ 乘积邻域"，而不是 germ 平凡化：在平凡情形，
  从 germ 平凡化取一个连续正函数 `ε` 的管状邻域，再作纤维径向重标度，即可得到乘积邻域（`P` 仿紧）。
  这不需要 Kister–Mazur。这是标准论证，未在 Lean 中实现。
- **G2** KS 1977 印刷页 315 对 m = 4 的开流形情形引 Lashof [50]，并提到对任意维开流形可用 micro-gibki 性质加 Gromov 程序证明。
  [50] 的题目（见 §4 P1）表明它走拓扑浸入路线。两者都属于开流形上的浸入/h-原理类机器，
  仓库与 Mathlib 中都没有对应基础设施。这一判断只依据题目和 KS 的转述，我没有读到 [50] 原文。

---

## 4. 至多三条会改变下一优先级的事项

"先完成 S① 再做有限 Casson 辅助"这一问题，已经由 S① 的完成本身回答了，我同意当时的排序。
新的问题是：下一笔投入给 S² 还是 product。会改变这一决定的有：

- **P1（最重要）：S² 的原始证明未入库，依赖也未钉住。**
  KS 1977 Annex C 印刷页 315 Thm 4.4 把 m = 4 情形归于 Lashof [50]；参考文献条目在
  `puncture_smoothing_foundation/sources/kirby_siebenmann1977.txt:13859`
  （R. Lashof，*The immersion approach to triangulation*，*Topology of Manifolds* 文集，pp.52–56）。
  仓库里没有这篇文章；`puncture_smoothing_foundation/sources/` 只有 Freedman 与 KS。
  需要一个有界的文献钉住任务，方式与 Milnor 那次相同：取得原文、逐页核对、列出全部依赖。
  若 [50] 依赖拓扑浸入理论（G2），S² 就是一个与 product 侧同量级的独立工程。
- **P2：在 P1 钉住之前，不要继续扩展微丛基础设施**（Kister–Mazur、一般分类、ℝⁿ-丛表示）。
  新终端已经不需要它们（§1.1 末行），只有当 [50] 的依赖确实要求时才值得做。
- **P3：S² 与 product 在逻辑上互相独立。** `product` 是对**任意**光滑结构 `c` 的蕴含，
  它的证明不需要 S²；S² 的输出只在终端应用时才用到。所以两者谁先做，纯粹是难度与可及性的取舍。
  P1 是目前唯一缺失、能让这个取舍有据可依的信息。

---

## 5. 对我此前结论的更正

1. **"canonical 527、主线 19 小时未集成"是错的，而且是我的测量错误。**
   我只 glob 了 `Poincare4D/*.lean` 这一层，漏掉了 `Freedman/Proper`、`Freedman/Smoothing`；
   同时引用了已经过期的 `build435stable/main-verification.json`（10-17 06:53）。
   第一批集成在 2026-10-17T17:11Z 就已完成（557），早于我那次审查；本批之后为 575。
2. **"S① 必须先有 Kister–Mazur"，撤回。** Milnor Thm 3.1/Cor 3.2 直接对微丛给出 germ 平凡性；
   现在它已作为定理完成，依赖闭包中没有 Kister–Mazur。`numerable_bundle_reuse` 的普通丛移植
   有独立 PASS，是有用的基础设施，但不在该终端的依赖中。
3. **"S² 经典上需要 Quinn 的 handle straightening 或 Freedman §8"，撤回。**
   KS 1977 印刷页 315 Thm 4.4 的 m = 4 情形归于 Lashof [50]（1970），早于 Freedman 1982，不依赖其 §8。
   我亲自查看了该页扫描（`ks1977_page_323.png`）。
4. **我在咨询 010 A3 里列的"W 单连通未见、SCI 方向待核"，已在已编译的 canonical 链中解决。**
   `poincare_of_actual_smoothing_and_bare_proper_product`（`Freedman/Proper/ActualBareProductConsumer.lean`）
   只以 `h`、`p`、`smoothing`、`product` 为参数，并在证明体内供给 `product` 的全部前件，
   包括 `SimplyConnectedSpace W` 与 `SimplyConnectedAtInfinity W`。
5. **方法教训。** 本轮我第一次检索 `exists_monotone_Icc_subset_open_cover_unitInterval` 时按 `theorem` 关键字落空，
   而它是用 `lemma` 声明的（`UnitInterval.lean:485`），内部交叉复核的引用是对的。
   关键词落空不是不存在的证据；上面第 1 条的计数错误属于同一类。

---

## 6. 附：本次核对的文件（SHA-256 前 16 位，与 `SOURCE_FREEZE.json` 一致）

| 文件 | 哈希 | 我是否通读 |
|---|---|---|
| `MicrobundlePullback.lean` | `d306fafc456adfeb` | 是 |
| `IntervalLocalTriviality.lean` | `032a8c1cd1b0ba02` | 是 |
| `LocallyFiniteGermPasting.lean` | `688580d3d30118e5` | 是 |
| `BundleMapRepresentatives.lean` | `c74220863c41e58f` | 是 |
| `BundleRetractionLift.lean` | `e9e722f10809b4ef` | 是 |
| `PullbackBundleMaps.lean` | `6f47f7c751b9e452` | 是 |
| `ParametricOpenEmbedding.lean` | `5e05ce43ca64518b` | 是 |
| `BundleMapLocalEquivalence.lean` | `711c4426410c5c84` | 是 |
| `HalfIntervalTriviality.lean` | `ddc8f1e7bec5adfb` | 是 |
| `IntervalTriviality.lean` | `b3c515dd7a6ae152` | 是 |
| `IntervalRaiseLift.lean` | `f8f56f46d7018768` | 是 |
| `IntervalLiftConsumer.lean` | `4e9427676c0dc34d` | 是 |
| `LocallyFiniteLiftComposition.lean` | `556d2294276fb6a5` | 是 |
| `SubordinateMaxFunctions.lean` | `5163fa4b7ff59212` | 是 |
| `LocallyFiniteControlCover.lean` | `bbdd578c3ad994bf` | 是 |
| `GlobalIntervalLift.lean` | `e04426694a6f2635` | 是 |
| `MicrobundleHomotopy.lean` | `dc8e1d158337466e` | 是 |
| `ActualMilnorConsumer.lean` | `a56342f069c329e8` | 是 |

另读：canonical `MicrobundleGerms.lean`（`6d85d95985725e9e`）、`TangentMicrobundle.lean`（`c63a827ee9a6798b`）、
`ActualSmoothingConsumer.lean`（`d1e325c75ef914aa`）；`mainline_integration_20261018/REPORT.md`（`65319a12f9ddee82`）、
`source-notes/Milnor-S1.md`（`942e9b45580f871d`）；`CONSUMER_CONTRACT.md`（`65bc86ba3d8aee43`）；
`puncture_smoothing_foundation/SOURCE_CONTRACT.md`；Milnor 扫描页 58、65–69；KS 扫描页 315；
三份门禁记录与 `development/CROSS_REVIEW.md`、`CROSS_REVIEW_COMPOSITION.md`。
