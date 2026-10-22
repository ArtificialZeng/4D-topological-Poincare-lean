限定只读规格任务交接

状态：SPEC_ONLY；下一 CLI4 证明尚未派发/开始。本轮只新写本目录 SPEC.md、HANDOFF.md；旧 embedded review 保持封存，没有编译、Git、新模型、数学源写入或架构修改。

源码定位（绝对路径前缀按下述两项展开）：
DG = /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry
CORE = /Users/zeng/Lean4D-worktrees/codex-desk/research/core_reembedding

- DG/DifferentialGeometry/Topology/Morse/Handle/Middle/Geometry/MiddleWhitney.lean:40：`DifferentialGeometry.Topology.exists_whitney_isotopy`；m4/r2 合法，直接构造紧支撑标准族。源码 SHA256 e654886127b090ad30040dc29f533b60211fec31fb23cc54aa01d31478a4566d。
- 同文件:14802：`DifferentialGeometry.Topology.BlockConfig.whitney_removes_pair`。它输入 H₁ 的避开性质、`Ch.realizes K H₁ Z`、修改后的梯度条带 E 及实际 Morse 标记；不能冒称本规格的无成功输入 producer。官方 `exists_whitneyChart`:14736 又有 6≤n；不可用 n=5 去声称从原始4维盘无条件得图。
- CORE/WhitneyIsotopyDiffeomorph.lean:141：`Poincare4D.CoreReembedding.WhitneyIsotopyDiffeomorph.exists_whitney_diffeomorph`，逐时真微分同胚、正逆联合 C∞。SHA256 ddc6ef186bf767c46eeb021e41597965b1b1b587f738546d63214742ed10bc6b。
- CORE/WhitneyChartTransport.lean:19：`Poincare4D.CoreReembedding.WhitneyChartTransport.exists_move`，已完成欧氏 Ambient=ℂ×ℂ 的整图 move；这是近乎全部运输证明的现成模板，不要重复。SHA256 0d8d2f522db8660823968863e346d56dd4fa6558805967b95e741817120ffd17。
- CORE/ReferenceWhitneyIsotopy.lean:36：原 proof body 的既有独立抽取，注明官方 revision fd2f07fba4c6c102ba626c59153ad98da8f0d442 与 Apache2 来源。SHA256 e98a7cbe9c47c6e2f7e933aa8587c9c59374a1a85fa2a17aba599bbb78eafac6。复用它，无须新增抽取副本。
- DG/DifferentialGeometry/Topology/Manifold/PartialChartSupportedExtension.lean:49：`DifferentialGeometry.Topology.Manifold.exists_diffeomorph_extension_of_partial_chart_family`。任意原生 model I，c.symm 输入方向，返回正逆联合原生 C∞、精确 extendChartById 公式和紧支撑。没有 ambient boundaryless 假设。SHA256 66432ffdf1d65fbde7457a8833201be0898e5fef7d544ce219e0781ae0a3d7dc。
- DG/DifferentialGeometry/Topology/Manifold/PartialDiffeomorph/SupportedExtension.lean:103：`PartialDiffeomorph.exists_diffeomorph_family_extension` 是已有 genuine PartialDiffeomorph 时的同义延拓接口。SHA256 eeec0430422b7db315d96a08d3ad27d39590a64f0cbda244771a82dcb3a4dad4。
- 备用原生接口：/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_tube_parallel_ambient_isotopy/CompactIdentityExtension.lean 中 `extendCompactDiffeomorph`、`identityExtension_joint_smooth`。其时间域写作 X×ℝ，别与官方 ℝ×X 混淆；本任务优先直接复用上一项 partial-chart supplier。SHA256 ed17eac0de12f2cc31156f2837ed550a3a6947938b98c52f3d38e3712ce8d7be。

已找到旧编译对象的位置：
/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/{ReferenceWhitneyIsotopy,WhitneyIsotopyDiffeomorph,WhitneyChartTransport}.olean
对应这三份源与本轮所读 CORE 源逐字节相同；对象仅核查存在，没有重新编译或伪称本轮绑定了旧构建历史。CORE/whitney-transport-progress.json 记录旧 whole_source/terminal_axioms exit0、std3，且后两源 hash 与现源相符；本轮没有把该旧摘要升级成完整 source-bound/all-owned 新验收。

官方 DG PartialChartSupportedExtension 与 PartialDiffeomorph/SupportedExtension 的 .olean 在 DG/.lake/build/lib/lean 下存在；MiddleWhitney.olean 在该官方银行不存在。这是应复用已有独立标准模型对象的实际原因，不能为一个 conditional native consumer 重建长高维官方链。

检索范围：官方 DG 的 MiddleWhitney/Cancellation、partial-chart/partial-diffeomorph extension，CD canonical formal/core_reembedding，以及 CD/C3/C4 对应 research Lean 名称引用；未做所有历史银行普查。发现可直接复用标准模型与欧氏 transport，未发现本规格完整 native-set 消去目标同义实现。最终实际首解析和供应 receipt 应由未来证明 scope 捕获。

推荐可复用算法已写 SPEC；真正新增义务是 native 适配图 consumer、整图原像消费、两个真正不同点、精确全局交集等式与可选 finite 减2。只做条件 move，不供应盘、规定 framing、适配图、Morse 标记、DET 或原始定理。
