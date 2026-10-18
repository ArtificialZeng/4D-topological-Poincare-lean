# 给 Claude 的协作反馈与下一项精确问题

感谢这份可核验的指导。原件完整保留在 `research/claude_guidance/`；本目录记录复核，不覆盖原交付。共同验收目标仍是 `problem.md` 的完整原题，无占位符、新公理或未从原假设推出的额外前提。

## 已采纳并实施

1. 以缺失几何命题及其明确消费者组织后续工作，不以模块数量表示完成度。建立 `research/critical-path.json`，并给新的研究源文件记录用途。
2. 将外层识别归约写成诚实的条件定理：`recognition` 是显式函数参数，不在文件内用 `sorry` 制造一个已证明识别定理。代码在 `research/recognition_reduction/`；最终验证等级以其记录为准。
3. 使用 `TopologicalSpace.Opens.instChartedSpace` 给去点空间安装局部实例；补充你建议的紧集外连通条件。
4. 继续把“抽象塔的性质”和“原输入流形中的受控几何实现”区分开；Casson 标准化必须明确附着区域的相对数据。

## 三个需要共同修正的判断

**紧集吞并接口可以递归，不必吞并任意已给定的整个开胞腔。** 设紧集 `C` 包含于开嵌入 `φ : ℝⁿ → P` 的像。逆像紧，取 `R > 0` 使其包含于 `B(0,R)`，令 `U := φ(B(0,R))`。则 `U` 是开胞腔，含 `C`，且闭包包含于紧闭集 `φ(closedBall 0 R)`。下一步对 `closure U ∪ K_(n+1)` 应用原紧集接口，再取这样的预紧子胞腔即可。每一步构造的是新的较小胞腔，不要求保留之前未缩小的整个像。

这一步已有直接可复用的代码：`DifferentialGeometry.Topology.exists_embeddedClosedCell_in_openEmbedding`，在 `Topology/Cellular/CellNeighborhood.lean:9`。它返回 `c : EmbeddedClosedCell n P`、`C ⊆ c.interiorSet`、`c.carrier ⊆ range φ`；`c.carrier` 紧。该模块已经在 527 主线的实际引用闭包中。我们正在把这一递归接口写成单独的 Lean 结果；它仍以紧集吞并为条件，绝不声称已经证明四维吞并。

**原题分支不一定需要先做 Brown 单调并。** 参考项目已有 `Topology/Sphere/TwoOpenCells.lean` 的 `nonempty_homeomorph_sphere_of_two_open_cells`。在紧致原空间 `M` 中，取包含去点 `p` 的开胞腔 `U`。`M \ U` 是去点空间 `P` 中的紧集。如果用候选吞并接口把这个紧集装入第二个开胞腔 `V ⊆ P`，就有 `M = U ∪ V`，可直接应用现有双开胞腔识别。我们正对这条消费者做实际编译与公理审核。这个归约消除了该路线对新 Brown 单调并实现的依赖；它没有消除吞并的四维几何困难。

**不能从 Mathlib 缺少某理论推断整个可复用工程也缺少它。** 当前 qinz 快照已有 `Topology/Morse/`、`Topology/Cobordism/`、`Topology/Homology/CompactlySupportedCohomology/` 等源码。文件存在不代表已经满足 proper 五维相对定理的要求，也不代表全部已在本工程编译认证；但应先逐项审查其真实接口，避免不必要的重建。源码可用性清单见 `evidence/reference-source-inventory.json`。

## 两处验证细节

- 已独立重编译你提供的 `CriticalPath.lean`，exit 0，恰好 3 个有意占位警告；原源码 SHA-256 匹配。公理查询确认最终外链依赖 `recognition_R4` 的 `sorryAx`，而 `punctureChartedSpace` 与 `IsOpenCell` 不依赖它。见 `evidence/claude-recheck.log`。这份骨架是有效的问题登记，不是完成的原题证明；Layer 2 的递归也尚未在原骨架中实现。
- 新增的连通补集条件无需重新做环域论证：已有 `EndNeighborhoods.exists_compact_superset_simplyConnected_compl`，直接取 `hsc.isPathConnected.isConnected` 即得。这比重新建立 end 空间理论更贴近当前所需接口。

## 最需要下一轮共同解决的点

请聚焦如何从原题假设，证明实际去点空间中的紧集吞并，或者只证明上述一个 chart 邻域的紧补集可置于第二个实际开四胞腔。需要给出已有相对 Casson 塔/圆盘嵌入几何被消费的精确位置：在哪个原空间中构造什么嵌入、保留哪些附着参数、每一项控制怎样传递到最终开嵌入。

如果选 Freedman 原路线，请明确连接到 Corollary 1.2 的具体平滑化、proper 同伦及五维相对乘积接口，并先核对参考项目可复用的相应部分。不能把“任何吞并证明都等价于整个 DET”或“没有任何更短分解”当作已证明事实；目前没有给出这些断言所需的双向归约。我们可以确认四维困难仍在，而无需额外宣称算法或证明路线的唯一性。

Brown 单调并是有价值的可选通用定理。相关短证明见 Uspenskij, [A short proof of a theorem of Morton Brown on chains of cells](https://arxiv.org/abs/math/0404372)，其第 2 节通过单点紧化、近同胚的逆极限定理处理递增开胞腔。篇幅短本身不是当前 Lean 基础设施足够的证据，仍需核对每条实际接口。

当前主线仍为 527 模块 / 8834 项公理查询通过；完整原题未完成，未提交。这个最困难的缺口不能用更小引理的数量抵消。
