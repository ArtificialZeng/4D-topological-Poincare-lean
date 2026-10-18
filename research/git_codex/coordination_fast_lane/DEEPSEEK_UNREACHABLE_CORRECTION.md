# DeepSeek S2 审计：措辞、原空间与已完成 L5 的快速纠正

只读语义核查，2026-10-19。本次未编译、未运行 all-owned/native 门禁、未改 Git、DeepSeek 工作树、旧源码或收据。以下“尚未证明”均指本项目的形式化状态，不是数学上的开放问题。没有据文件数估计比例。

## 1. 审计实际说了什么

固定审计提交 `5d5e40f8b9f6d5967ad8e7287b758ffa723a6796`，文件 `coord/handoffs/S2-GAP-AUDIT.md`（737 行）。第 3 行声明所审 estate 为 `03a5bbf9`，不是后续所有分支的即时状态。第 8–9、690–691 行使用的是 **“not within reach of the current estate”**；第 22–29 行明确讨论当前代码中未证明的 `ActualPunctureOpenImmersionInput` 和 actual-W product 输入。因此不能把它转述为“确认原数学定理不可达，smoothing/DET 是尚无数学证明的开问题”。这次有界读取没有在正文找到这种数学不可解结论。

这是一份有用的缺口审计，正确强调推洞并不等于 S2，也不等于 proper product。它的悲观总评不是不可达证明；其中 OPEN 应读成待形式化的节点。`b996a979822697bfbbb59a15abf4f7d6496069cb` 则是另一个 29 行 `L4Corner.lean` 提交：实际给缩放 split chart、零点公式及坐标范数界（12–27 行），不是第二份不可达证明，也不补上 S2。

已发表原文直接排除“这些原理数学上仍未解”的误读：

- `research/sources/freedman1982.txt:641`–647：Freedman Theorem 1.6 陈述本项目的拓扑四维 Poincaré 结论，并在证明中对穿孔使用非紧 smoothing。
- 同文件 399–401：Theorem 10.3 是带所列单连通/无穷远条件的 smooth proper 5D h-cobordism product 定理；404–418 行 Corollary 1.2 说明 proper-homotopy-R4 情形及 smoothing/product 路线。
- 同文件 187–190：Theorem 1.1 已陈述 Casson handle 的 attaching pair 标准化。这不表示本项目已经把该深证明形式化。

不把以上文献当作 Lean 公理；当前 formal gaps 仍须补证。

## 2. M/P 批评正确，但不能套到新 original-puncture 证明

审计 162–193 行正确：最终紧 `M ≃ₕ S4` 不能推出 `ContractibleSpace M`；真正已证的是 `ContractibleSpace P`，`P=({p}ᶜ:Set M)`。准确入口是 `stable435/formal/Poincare4D/PunctureContractibility.lean:37`。199–207 行对旧 `Chain.lean` 也正确：原点落在被删点的 `u:E4→M` 不能直接冒充 `E4→P`；若在 P 再删 `w 0`，已经换了空间。审计 211–213 行本身明确承认 push-off 路线可以避免这两个问题。

新提交 **`2da3633f2c51a0f797bde3f4c01f82c015f1c149`** 已实现该正确路线。源码：

`research/git_codex/original_puncture_whole_holes/OriginalPunctureWholeHoles.lean`

SHA256 `bf1943506e9cd882785a3fdc188531b8b1a45cf8cbfa54c468dd137691211e68`，81 行。

- 20–32 行终端仅要求原 compact metric E4-charted M、原 p、**Contractible P** 和原洞图 c 的半径 2 闭球 source、carrier 不交及局部有限性。没有 Contractible M、Countable、u、q、H、A、F 或“中心已在端部”的输入。
- 33–38 行从原 carriers 导出中心 injectivity/LF，调用 DS020 实际产生原 p 处 u 和 Countable，再透明地 `subst p`。
- 41–43 行只从原开子集继承 P 的 charted structure，未替换 subtype metric/topology。
- 44–54 行 DS019 产生同一原 P 上 H，再以 DS018 运输原完整洞图；source、整闭球像、分离与 LF 保留。
- 55–62 行用 `Subtype.ext` 逐点认同两处 punctureMap，未把 E4 原图改作 P 内图。
- 63–79 行产生 F，再以同一个 H 共轭，结论避开的正是原 `⋃i,c i '' closedBall 0 1`，不是重选的洞、仅中心或模型洞。

实际正常构建记录 `original_puncture_whole_holes/build-01/run.json`：官方 4.35，exit 0，2.456 秒，保留两个 letI 风格提示。没有为本节点声称新的 all-owned 独审或 S2 验收。审计 579、714–720、737 行“L5 missing / next lemma”的建议现已过时；不应再派人重做 L5。该提交时间 02:55:15，审计提交时间 02:58:32，但审计自身锁的是较旧 estate，因此不能仅按提交先后推断它审过该新源。

## 3. 尚需生产的几何，及一处归因纠正

审计 700–706 行把 omitted-hole family 的生产归为 Freedman/Casson 机器，范围过宽。Lashof 原文 Section 2 已单独给出来源：

`research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt:684`–747（印刷 304–305 页）从局部有限坐标覆盖、紧缩 chart cores，在每个 Euclidean chart 内选有限 PL patch，相对旧域逐柄扩张；只在最高维柄中心留下小洞。775–779 行（306 页）以局部有限性控制共同邻域。848–862 行（308–309 页）才用射线/管做同时 source omission。这不是给任意 TOP M 偷加全局三角化或 smooth atlas，也不要求先证明 DET 才能形成这些 Lashof 洞。

**建议下一实际 producer：** 对实际原 P 与 S1 已给出的 formal seed，完成上述 chart-relative 部分实现：实际产出满足原 closed-ball-2/source、分离、LF 条件的洞图 c、原 P 的开集 U、`P\⋃i,c_i''closedBall1 ⊆ U`，及 `g:U→E4` 的真实 local homeomorphism，并保持局部阶段的 formal comparison/旧域值。不能把 c、g 或一个期望的全局 RegularFamily 作为该 producer 的输入。这是待证合同，不宣称已有该定理。

产出后，L5 给 `range Ψ1 ⊆ U`，`g ∘ Ψ1` 才是直接通往 S2 的实际消费者。单独写这个复合小引理不能代替部分实现 producer。应用最终只需要 absolute existence / π0（X=∅），不必先补整个任意非紧相对 X 的 full B。一般相对 B 的 same-horn 时间恢复问题仍独立存在。

精确 S2 代码入口 `stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/OpenImmersionConsumer.lean:24`–32 仍把 realization 留作 Prop 输入；36–61 行已负责给定 realization 后拉回 Euclidean smooth atlas。`ActualBareProductConsumer.lean:22`–47 的同一 actual W product 输入仍未由 L5 消去。**原题未证；L5 不声称 S2、全 B、DET、proper HC product 或最终 recognition 已闭合。**

## 4. 主线状态与可核归属（不报比例）

以下是本次有界核查能支持的状态，不是对所有最新未提交工作的验收。`integration/docs/PROOF_DAG.md` 是旧结构账本；其 OPEN 指形式化缺口，部分局部进展和 tube-family 行已滞后，不能覆盖本次 L5 新提交。

| 模块 | 有实证的范围 / 仍缺 | 归属边界 |
|---|---|---|
| 原题软条件、PHE、actual W、端匹配 | DAG 64–69 行记录已证明的实际构造；最终消费者仍显式要 smoothing/product | 既有 Codex 主线；本次不重验旧闭包 |
| S1 / formal seed | DAG 77–78 行：原 puncture tangent germ trivialization 与 formal seed 已有 | Codex 主线；不是实际 immersion |
| C、局部柄与参数工具 | 实际 Theorem C 已集成；后续 generic local lifting/拼接有生产者，但任意原空间全局实现尚缺 | Codex 主线；不能由局部成功推出 full B |
| 射线、管、原中心与整洞 omission | DS012 radialization、DS015 family、DS016 conjugation、DS018 chart transport、DS019 normalization、DS020 原点图/countability 是本次 L5 的实际组件；Codex 原中心 family/整洞组合及本次 L5 消去额外输入 | 保留 DeepSeek 数学组件署名；Codex 组件/接口修复/组合与独审分别署名，不把行政 commit 当模型证据 |
| S2 / compatible smoothing | 仍缺实际原 P 上 local-homeomorphism 的 producer；有给定该输入后的 smoothing consumer | 当前未闭合，不归任何模型“完成” |
| Casson / design / shrinking | DAG 126–128 行记录 finite corrected pair、infinite corrected quotient、literal H1 zero framing；PROJECT_STATE 66–67、146 行记录 Claude 的 Bing/null/relative unclasping/stage 工具 | Claude 有实质已合并定理，但 supplied design/几何 shrinkability 前提仍需生产；不能称 actual Freedman alpha 或完整 CH/DET 已完成 |
| DET / actual proper HC product / 最终定理 | DAG 168–182 行仍有深几何生产者；最终 product 输入尚未消去 | 尚未完成，不以 conditional consumers 算完成 |

本次没有读取完整模型运行元数据，因此只用 Codex/Claude/DeepSeek 工程师归属，不凭 Git author 推断具体模型版本，更不编造各模型贡献比例或总体完成百分比。
