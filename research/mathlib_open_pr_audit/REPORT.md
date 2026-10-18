# Mathlib 开放 PR：面向当前四维形式化缺口的只读审计

本次最有价值的发现是 **#44404 指向的外部 numerable-bundle 库已有真正的同伦不变性和可缩基底平凡化证明**。这能供应 smoothing 路线的一段 bundle 理论；它没有自动给出当前实际 tangent microbundle 的 bundle 表示，也没有给出非紧四维流形的光滑化。未发现可直接关闭当前原始层带的保边界流/handle crossing、proper h-cobordism 或 Casson shrinkability 的开放 PR。

本地已有 actual tangent microbundle/germ 和原 P 的 proper homotopy equivalence 都作为已存在的输入认真对照；这里的“未找到”不是把本地基础计为零，也不是对整个参考库的不存在证明。

## 1. 搜索范围与可核对证据

- 仓库：`leanprover-community/mathlib4`。2026-10-17 16:27 UTC（北京时间 10 月 18 日）完成滚动抓取。
- REST `pulls?state=open&per_page=100&sort=created&direction=asc` 的 Link 指定 **32 页，3,171 个不同开放 PR**；全部标题、正文、draft、labels、head/base SHA 均已保存。不是搜索 API 的前 1,000 条截断结果。
- `COLLECTION.json` 和 `open_prs_metadata.json`：精简完整 metadata 的 SHA256 为 `d61f1e9bf59deb4c79d7786ee571094e26dd8c65e4d495fa3107a11ceb5f59c3`。`metadata_pages/` 保留全部响应与 headers。
- 初筛包括所有标题/正文的定向检索、152 个宽关键词候选，以及全部 **340 个带 topology / algebraic-topology / differential-geometry 标签的 PR 标题**的补充审查。`CANDIDATE_INDEX.md` 是初筛索引，不是已验定理清单。
- 对 **56 个**更相关候选取得完整 diff，保存于 `diffs/`；`DIFF_INVENTORY.json` 逐项记录。对这些 diff 的全部实际改动 Lean 文件另取 **metadata 中固定 head SHA** 的原文件和该 head 的 `lean-toolchain`，存于 `sources/`、`SOURCE_FREEZE.json`。
- `DIFF_HEAD_CONSISTENCY.json` 用 Git blob SHA 校验 diff 的新 blob 与固定 head 原文件一致。不同 PR 的相同路径分别保存，绝不混成一个可编译库。
- 对 8 个重点 PR 实际查询该 head 的 GitHub check runs；`ci/` 是原响应，`CI_SUMMARY.json` 是精简结果。CI 成功不代表无 `sorry`，更不代表已在本项目的 4.35 重编。
- 此项 **没有运行 Lean、没有移植 PR、没有接触维护者、没有修改任何 PR 或原源码**。下文“源码核对”指 actual diff、声明及所列关键证明阅读；不冒称人审了 3,171 份全部证明，也不将历史 CI 当独立 kernel gate。
- 抓取时有一次分页解析错误，把 `per_page` 误当页码，额外访问了已知末页之后的空页并最终触及匿名 REST 限额；完整 32 页已先保存。解析已修正，最终汇总只用 1–32 页；错误日志保留。后续源码/diff 下载没有重复枚举开放 PR。

## 2. 优先级最高：numerable bundles 的真正同伦不变性

### 2.1 开放 PR 本身实际做了什么

[#44404](https://github.com/leanprover-community/mathlib4/pull/44404) `σ-locally finite families of sets` 的正文明确说明该 API 被用于 numerable covers 的 stacking lemma，再用于外库的 homotopy invariance。

它的实际 diff 只定义/处理 `SigmaLocallyFinite`、point countability、重编号和相关集合运算，**没有**在 Mathlib PR 中给出 bundle homotopy theorem。

[#44216](https://github.com/leanprover-community/mathlib4/pull/44216) `IsCozeroSet` 来自同一外库。其 `IsCozeroSet.image/coimage` 输入已给定的 **proper 且 open map**，并非产生 proper map/homotopy。它们是 numerable-cover 基础，不是 proper recognition 或 smoothing 终端。

### 2.2 已查看的外库真实源码

仓库：[peabrainiac/classifying-bundles](https://github.com/peabrainiac/classifying-bundles)。固定 commit：

`233dd24b6b8e69c0dd083cab1744cba3f7f34810`。

完整原仓库 Lean 源有只读快照：`external_classifying_bundles/repository/`，来源 tar/hash 在 `REPOSITORY_FREEZE.json`。工具链 **4.31.0**，Mathlib 固定 `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`。没有声称当前 4.35/4.36 兼容性已验。

`ClassifyingBundles/NumerableBundle.lean` 的关键真实声明：

```lean
-- :34，真实 fibre bundle + paracompact Hausdorff base ⇒ numerable
instance NumerableBundle.of_paracompactSpace
  [∀ b, TopologicalSpace (E b)] [IsFiberBundle F E]
  [ParacompactSpace B] [T2Space B] : NumerableBundle F E

-- :532，实际同伦的两个 pullbacks 真正同构
lemma NumerableBundle.pullbackIsoPullback
  [∀ b, TopologicalSpace (E b)] [IsFiberBundle F E]
  [NumerableBundle F E] {f₁ f₂ : C(B', B)}
  (h : f₁.Homotopic f₂) :
  Nonempty (f₁ *ᵖ E ≃ₜᶠ[F, F] f₂ *ᵖ E)

-- :572，真正可缩基底平凡化
lemma IsTrivial.of_contractibleSpace
  [∀ b, TopologicalSpace (E b)] [IsFiberBundle F E]
  [NumerableBundle F E] [ContractibleSpace B] : IsTrivial F E
```

相应证明链确实使用 `NumerableBundle.coveringHomotopyLemma` (:513)，后者由 :223 `coveringHomotopyLemma_of_prop` 的数值 cover/bump 逐层拼接产生，不以最终 bundle isomorphism 为输入。:223 允许一个可复合的纤维性质 `P`，由实际局部 trivializations 的 transition 符合该性质，输出同样符合它的全局同构。普通 `pullbackIsoPullback` 的注释明确不保证额外线性/群作用结构。

**依赖范围很重要**：该外库的 `GBundle.lean` 和 `IsUniversalBundle.lean` 有未完成证明；不能把 README 的整库目标当已验。`NumerableBundle` 的实际递归研究 import 闭包只有 **14 源**，不包括这些未完成分支。`NUMERABLE_IMPORT_SCOPE.json` 记录剥离嵌套注释后的 14 源无 active `sorry`/`axiom`；这只是文本/依赖检查，**不是 kernel 检查**。

### 2.3 与当前 actual tangent germ 的精确接口差距

已读本地 `puncture_smoothing_foundation/{STATUS.md,SOURCE_CONTRACT.md,SmoothingDependency.lean}`：已构造 `actualPunctureTangent p`、真实 germ equivalences，以及原 h,p 到条件 smoothing consumer。所欠第一输入是实际 `τP.IsTrivial`，不是抽象普通 bundle 的 triviality。

上述外库定理可以直接供应：**一旦**已把该 tangent microbundle 表示为 actual numerable `ℝ⁴` fibre bundle 的零截面邻域，其在当前可缩、可度量/旁紧 P 上的全局 triviality。

普通 fibre-bundle 同构不保零截面本身不是新的深障碍：若 `h:E≃ P×ℝ⁴` 是 fibrewise homeomorphism，且 `s:P→E` 是实际连续截面，可用纤维平移

`(p,v) ↦ (p, v - snd (h (s p)))`

把它正规化为保零截面，再限制到 germ。**本次没有形式化该平移消费者**。

仍必须真正证明：

1. actual 微丛 germ 的 `ℝ⁴` bundle-neighborhood representation（Kister/Milnor–Holm 型桥）；不能从总空间写成 `P×P` 推出。
2. 该 representation 与已定义 `Microbundle.GermEquiv/IsTrivial` 的精确连接。
3. 非紧 rank-four unstable smoothing existence。普通 fibre bundle homotopy invariance 不包含它。

完整外库 30 源中搜索没有发现 `Microbundle`、Kister/微丛表示或 smoothing 的实际声明。这里只对这个固定仓库快照下结论，不据此断言其他库绝无相关证明。

**建议下一步**：先独立验证该 14 源最小闭包和 :572 的公理依赖；再以微丛表示为明确 producer 缺口安排工作。不要为使用 :572 而整包信任 universal/classifying-space 代码。

## 3. 当前 Morse / 保边界流最相关的 PR：精确可用范围

| PR | head 工具链 / CI | actual 源合同与用途 | 没有消掉的输入 |
|---|---|---|---|
| [#26394](https://github.com/leanprover-community/mathlib4/pull/26394) | 4.30.0；head Build success；有 merge-conflict 标签 | `exists_mem_nhds_isMIntegralCurveOn_Ioo_of_contMDiffAt`：C1 场、`hx:I.IsInteriorPoint x₀` ⇒ 共同时间的邻域积分曲线及 joint continuity。完整新增证明已读。可供应选定内点局部流。 | native boundary 上的存在/保界；紧支撑相切场生产；actual family 参数导数抵消。 |
| [#26395](https://github.com/leanprover-community/mathlib4/pull/26395) | 4.29.0-rc3；draft/WIP；head Build failure | `exist_global_flow_of_compactSpace` 的真实终点是 `∃γ:ℝ→M→M,∀x,γ 0 x=x∧IsMIntegralCurve(γ · x)v`，要求 compact + boundaryless。可供应完整轨道存在。 | 该终点本身甚至未打包 `Flow` 或 joint smoothness；不能把非紧且带边的 actual W 填进去。 |
| [#44680](https://github.com/leanprover-community/mathlib4/pull/44680) | 4.35.0-rc4；非 draft；head Build success | `LipschitzWith.exists_forall_hasDerivAt`、`LipschitzWith.flow`，Banach E 上 actual 全局 Lipschitz autonomous field ⇒ 真 continuous `Flow ℝ E`；有实际 Grönwall 界。完整 diff 的关键构造已读。 | 不是 native manifold-with-boundary 的流；不生产本项目所需 field；没有给 smooth/nonautonomous/保双端边界。 |
| [#34288](https://github.com/leanprover-community/mathlib4/pull/34288) | 4.30.0-rc2；awaiting-author；未另查 head CI | implicit-function 构造积分曲线对初值的 Cn 依赖。正文和实际 diff 明确不是完整 joint local flow theorem。 | 不能把这个局部初值结论当 native W 全局相切流。参考库已有更强 smooth-dependence 线，本轮没有新关闭的几何输入。 |
| [#34005](https://github.com/leanprover-community/mathlib4/pull/34005) | 4.35.0-rc4；blocked；head Build failure | `isLocalDiffeomorphAt_of_isInvertible_mfderiv`，原 map 在 open A 上 Cn、`hp:I₁.IsInteriorPoint p`、actual derivative invertible ⇒ actual local diffeomorphism。完整 IFT 主体已读。 | TODO 明确留下 boundary point 情况；不适用于误加 Boundaryless W。可减少普通内点 chart 包装，当前实际 IFT/handle charts 已有参考实现。 |
| [#43042](https://github.com/leanprover-community/mathlib4/pull/43042) | 4.35.0-rc4；未另查 CI | `Bundle.Trivialization.contMDiffOn_symm_const`；`ContMDiff*.clm_bundle_of_apply` 从作用于实际光滑截面的判据得到 Hom-bundle 光滑。实际 diff 全读。 | 对下一相切场局部 frame 的形式化有用，但没有自动 tangent field、normal boundary 或 global flow。 |
| [#44352](https://github.com/leanprover-community/mathlib4/pull/44352) | 4.35.0；未另查 CI | quadrant 的 closure/frontier、`𝓡c n` 与 range/interior/frontier 精确公式，实际小 diff 已读。 | 纯模型集合 API；不生产 actual W 的边界 Morse crossing。 |

参考库已实际存在 `Analysis/ODE/Flow/CompactSupport.lean` 的 `exists_uniform_localFlow_on_compact`、`exists_globalIntegralCurve_of_compactSupport` 以及 smooth dependence。它们已有相应 Boundaryless 条件。开放 PR 的存在不消除这个当前 consumer 的边界差距，也无需重写已验内部流基础。

## 4. 光滑化、整闭球、边界与局部正规图

- [#42885](https://github.com/leanprover-community/mathlib4/pull/42885)，head `ad93537…`，4.34.0-rc1，非 draft、head Build success：完整 196 行新 `Instances/Disk.lean` 已读。实际 `DiskInteriorChart` 的 source 是 `‖z.val‖<1`，外加 `unitOr` 的连续/缩放公式。文件明确把 boundary charts、`ChartedSpace`、`IsManifold` 留给后续。**不是**整闭 D4 的已完成 native smooth atlas，更不是任意 TOP4 puncture 的 smoothing。可重用 interior chart/clamp 原公式。
- [#31351](https://github.com/leanprover-community/mathlib4/pull/31351)，4.25.0-rc2，draft/WIP/merge-conflict、head Build failure：`HasSmoothBoundary.lean` 实际存在未完成 proof，如 fixed-head :151–178 的 halfspace boundary map 与 :304 `of_Euclidean_halfSpace := sorry`。`prod_Icc` 和后面的另一版 `BoundaryManifoldData` 也未闭合。不能用于替换已验 CappedBoundary 的整个两端 atlas，更不提供 collar existence。
- [#33714](https://github.com/leanprover-community/mathlib4/pull/33714)，4.34.0-rc2，head Build success：actual `exists_riemannian_metric` 源已闭合 positive-definite/boundedness 证明（正文旧的“one step remains”已不适用于 head）。但其实际 hypotheses 包含 `[IsManifold IB ω B] [ContMDiffVectorBundle ω F E IB]`，所以不可只看“smooth”标题就代入本项目仅给定 C∞ 的 atlas；没有 completeness 或 chosen geometric flow 结论。
- [#28905](https://github.com/leanprover-community/mathlib4/pull/28905)，4.31.0-rc2、merge-conflict：`IsImmersionAtOfComplement.exists_nbhd_restr_isEmbedding` 输入真正的 chart-defined immersion，输出实际 local embedding。其全文新增证明已核；不能只凭 `Injective (mfderiv f x)` 而跳过 split/normal-form 输入，更不排除远处 third sheet。本项目已有 properness 排除远源片的完整 normal-chart producer，故不是当前深节点的新解。
- [#36770](https://github.com/leanprover-community/mathlib4/pull/36770) actual IoD diff 需要 `[BrouwerFixedPoint E]`，且其他新增引理仍有 `sorry`。这是 conditional IoD 发展，不应覆盖当前已验实际 IoD consumer。
- [#42847](https://github.com/leanprover-community/mathlib4/pull/42847) 从已有 homeomorphism pull back charted space/groupoid。其前提已有要转移的结构及 homeomorphism；不是 smoothing 任意拓扑四流形的 producer。

## 5. 其余 bundle / quotient / homotopy 候选的消费界限

已查实际 diff/公开合同，不只用标题判定：

- #17627：pullback bundle 的 universal-property 连续/光滑判据；#38056：真实 continuous fibrewise-linear homomorphisms/equivalences；#40703：普通 fibre bundle 的连续 sections。没有 contractible-base triviality 或 microbundle representation。
- #27024 / #27694：对已有 bundle metric 和 sections 的 Gram–Schmidt/连续性；#27025 仍有未完成部分。它们不是 normal-bundle existence、正交平凡化或 tangent microbundle smoothing。
- #41772 是 **一般范畴的** `TrivialBundleWithFiber` 和给定 pushout/pullback 上的 gluing；不是 geometric numerable fibre-bundle classification。其名字不能直接供 S 输入。
- #30392 的 `IsPullbackQuotientMap` 真实证明 pullback/product 稳定和 quotient 性。适用于已有对应映射；不生产 Casson decomposition 的 closed relation/细分控制/near-homeomorphism。当前 actual quotient 大多已由 proper/closed compact source 构造，不直接减少最深输入。
- #29790 是 coherent cover 上已有相容 continuous maps 的全局拼接；#41916 的 whole-union homeomorphism 要求各片有排除所有其他片的邻域，且实际把 union 识别成 disjoint sigma。不能拿来粘接本来在端口重合的页面。
- #29792 / #30109 是已给定 RelCWComplex 的 skeleta-colimit/subcomplex-lattice 发展，不能从 actual Morse slab 数据自动产生 CW/handle attachment。
- #44183 / #44184：真实 path tubes、homotopy-trivial neighborhoods、semilocally SC 与 path-cover subdivision。不是 ambient tubular product，不是 proper homotopy，也不把 arbitrary immersed surface complement 的 π1 改善当已证。本地有更强的 actual normal-chart/meridian consumer。
- #44028（4.35.0-rc4，head Build success）`Homeomorph.Isotopy` 是 joint continuous homotopy 且每时 slice 为 homeomorphism，附 refl/symm/trans/comp 和 mapping class group。实际 diff 已读。可作包装 API，但不生产 isotopy、不要求/证明 whole-cylinder properness或固定端标记；不能把 ordinary homotopy equivalence 升级 proper HC。
- #28246 / #37480 分别供应标准高维球 SC / contractible-space singular homology。前者的实际 sphere theorem 已读，当前参考库已有对应球 SC；后者不是 compact-support/Borel–Moore homology。
- #21616 的 countable path concatenation 要求实际终点接续及趋向控制；它不会产生 Casson end 的 shrinking/受控极限条件。
- #6277、#41676、#44411 等是维数/可度量/旁紧性基础。可以辅助某个已明确的 point-set 输入，但本项目可缩 P 的 metrizability/second countability/旁紧性已经有实际链，不能据标题把它们算成 recognition。

`TARGETED_METADATA_SEARCH.json` 包含完整正文针对 homotopy invariance、numerable/Milnor、proper homotopy、compact-support homology 的单独查询结果。`homotopy lifting property` 等词组中的 `proper...` 偶然匹配不计 proper homotopy 定理。没有发现普通 open PR 直接声明微丛表示、非紧 rank4 smoothing、proper HC、Morse boundary crossing 或 compact-support homology producer；这个结论限于此次完整 metadata 与所选 actual diffs，不是对 3,171 份任意隐藏 helper 的穷尽语义判定。

## 6. 与准备投稿的 CompactImmersion 两条是否重复

全部开放 metadata 对 anti-Lipschitz、lower-Lipschitz、紧族 injectivity/perturbation 的专项筛查未找到对应候选。另核 #23349（紧集上局部 Lipschitz 升 uniform Lipschitz）、#38168（finite-dimensional source 上 CLM 的 topology）、#40380（GL inclusion）实际 diff；它们没有提供本次的紧族统一正下界或统一扰动 injectivity 结论。

已存在的原生基础必须明确：

- `Mathlib/Analysis/Normed/Module/FiniteDimension.lean:232` `LinearMap.exists_antilipschitzWith`，单个有限维源 injective map 的 anti-Lipschitz 界。
- 同文件 :264 `ContinuousLinearMap.isOpen_injective`，单射连续线性映射组成开集。

因此首条新增的是 **紧族的统一定量下界**；第二条是原生 openness 的紧族统一化，不应宣传为新证明单射 openness。适合放在该文件附近，不应因当前 proof 文件后两条而带上 `MeanValue` calculus 导入。一般化到 complete nontrivially normed scalar field 可由已有单算子界加紧覆盖实现；F 不必有限维/完备。投稿代码由 root/cell 负责，本审查没有改 clone。

## 7. 建议的实际取用顺序

1. **最高新价值**：隔离核验外库 NumerableBundle 的 14 源最小闭包，准备直接服务 actual tangent-germ 的 representation 后 consumer；微丛表示与 rank4 smoothing 仍分别列为 producer。
2. **低风险小 API**：在确有调用点时移植 #43042 / #44352；按固定 head 和当前 Mathlib 工具链逐个验，不为追赶 PR 扩散大库。
3. **流相关**：#26394 / #44680 可作为参考，但当前 whole W crossing 真正剩的是 boundary-tangent field 与保边界积分，不能以这两个 PR 的内点/Banach 结论替代。
4. 不导入 #31351/#31350/#26391 或整个外部 classifying-space umbrella 来填洞。没有发现一个可直接代替 Freedman 4D 核心输入的现成开放 PR。

原题没有因本次审计获得新的已编译终端；已冻结 full-slab 模型成果完全未改。此报告交付后停止，不自行开启移植或新证明任务。
