# Actual finite-depth design：独立语义审查

日期：2026-10-21。结论：**PASS（有限深度、三维边界结论）**。未发现需要修正的重大语义缺陷，也未发现本包声称已证明而实际留作几何假设的有限深度义务。此结论不包括重新编译、全依赖审计或源码/对象绑定的再次认证。

## 范围与证据

受审包位于 `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design`。读完五个新模块、四份作者 receipt、四份严格 owned gate 源码与已有 gate 输出；并按必要接口读取原 `LevelTree`、`nodeEmbedding`、实际 cap/coface 参数、MC3/MC4、target block 边界及 receipt-99 quotient gluing 的定义/签名。未运行 Lean、未扫描依赖库、未改数学源码、未执行 Git 修改；未重复逐文件或逐对象哈希审计。

通过 `git rev-parse` 得到本次标识：

| checkpoint | full commit |
|---|---|
| CP0 | `5b240dd3d2df4b678e7c6f27c1b06adebed2ce00` |
| CP1 | `650cc720b4acb0775f4eadb615e734b61b391cbd` |
| CP2 | `a22f5fa46fde24f52fb8ee32a7c13ad4bc62828d` |
| CP2a | `f792ba63282dde6a5031d180fc1fa35274551290` |

本报告审查这些 checkpoint 所指包的精确数学接口和现有严格门禁的覆盖；不把工作树到对象的绑定重新核实包装成已完成的新认证。

## PASS：原对象与无条件输入

1. **原 LevelTree 未被替换。** 原 `BranchingData.lean` 的 `LevelTree` 只有有限层宽、根宽为 1、每顶点 kinkCount/sign 和
   `children d : Fin(width(d+1)) ≃ Σ v, Fin(kinkCount d v)`。新 `actPath`、`stdPath`、`ancestor` 和 `relStd` 全用同一个原 `T.children`；没有改用线性树、重新选择 child incidence 或假设每个顶点有孩子。
2. **实际 nodeEmbedding 绑定是证明，不是定义性冒充。** [DepthDesignContract.lean:74](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthDesignContract.lean:74) 按原 `nodeEmbedding` 的实际 cap 递归归纳，使用 MC3 的 `cap_cofaceParam` 与 MC4 的 `cofaceParam_patternAct`，证明
   `nodeEmbedding(cofaceParam a) = cofaceParam_root(actPath a)`。
   原 cap 使用 child's own kinkCount；MC3 的 base-radius rescaling 证明在整块 coface 参数上消去该 kinkCount，因此不存在只证明 zero-kink child 却冒充任意 child 的缺口。
3. **所有相关 hPhi 均有实际供给。** [DepthActualInputs.lean:39](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthActualInputs.lean:39) 的 `fullProduct s` 直接调用
   `TargetWindowSignedQuadrantPasting.actualFullProductExists s`。
   其读取到的源码签名只保留 `s : Bool`，用同一个 positive-cell product 的 five laws 和既有 signed pasting 产出原 `FullProductExists s`。新的 one-child checkpoint、localPsi、multiChildFramed、counts/tree、nodePattern/tree_nodePattern 全将此 `fullProduct` 代入旧条件定理；没有把 `hPhi` 改名后留下，也未新增几何公理。
4. **参数边界与父 attaching solid torus 不混淆。** `Parameters = Angle × closedBall(0,2)`；`cofaceParam` 的 Angle 是 normal circle，闭 disk 是缩放后的 base disk。新 `boundaryP` 是整个参数边界 `Angle × sphere(0,2)`。父 `parentOuterN` 则允许 base outer circle 上每一点及任意 closed normal-disk 参数，故是完整三维 attaching solid torus，不只是 generator circle 或二维 seam。

## PASS：CP0 的纠正合同与退化情况

- [DepthDesignContract.lean:133](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthDesignContract.lean:133) 的 `DepthDesign` 在同一个 `G` 上合取四律：外边界逐点固定；所有 `d ≤ D` actual tube setwise 到标准 tube；所有这些 tube 的参数边界 marking 精确；仅最深层 `D` 保留全参数 pointwise 公式。没有把 intermediate setwise 偷换成 pointwise。
- `forced_pattern_eq` 是严谨的消去引理；`pointwiseDepthDesign_forces` 只给出错误旧合同会强迫 actual/standard child patterns 相等的必要条件。它没有证明某个具体 pattern 不相等，也没有给出该旧合同的反例。本报告不把 failed controls 当反例。
- **`D=0`：** 原根唯一，两个 path 都是 id；`depthDesign_zero` 给出 identity。深度 0 的标准 tube 并集为全 Parameters，故 CP2 的 outerPiece 为 empty；增量的 tube 公式仍正确，此时就是根 nodeP 的作用。CP1 的 `frontier_stdTube` 在此是相对空间中 univ 的 empty frontier，不会误断言根 tube 位于开 solid torus。
- **`n=0` / leaves：** 新定理不要求正 kinkCount。所有 child 量词的 `Fin 0` 域为空；由原 children equivalence 得到相应后继为空。若某一整层为空，`stdTubes` 为空，`increment_off` 逐点使增量为 identity。无孩子时所选 nodeP 可以是任意 rel-boundary homeomorphism，合同并未要求它必须等于 id；这不影响所证四律。后继存在时的所有 interior 结论才实际使用 child index。

## PASS：CP1 的真实 tubes

- [DepthTubes.lean:47](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthTubes.lean:47) 将 `patternStd` 展开为实际 `multiTarget`，用实际 target block 的严格 base bound，再乘正的 `2/outerRadius n`，得到整个闭 child tube 位于开 solid torus。不是从一个外加的 frontier/interior certificate 推出。
- `disjoint_stdPattern` 由实际 `disjoint_targetBlocks` 得到完整闭 tube 不交。`disjoint_stdPath` 沿原 child equivalence 归纳：同父消去 injective standard parent 并用 sibling 不交；异父使用上一层不交。因此证明的是同层不同顶点整块标准 tube 的不交。
- `stdPath_ancestor` 给出明确复合分解，`stdPath_range_subset_ancestor` 给出嵌套；`nested_or_disjoint` 与该 subset 引理合用才是完整 nesting-or-disjoint 结论。严格 deeper relative path 落在开参数 solid torus，配合 injectivity 得到 `boundary_not_mem_deeper`；祖先 tube 的整个参数边界不碰任何严格后代 tube。
- **Frontier 真有证明。** `torusRev`/`torusInv` 在 open solid torus 和 `ℂ × ℝ` 的显式 open revolution region 之间互逆；逆映射的 arg 连续性只在已证明非零的 region 使用。随后用三维 invariance of domain 得开像，经 radial clamp 传到 Parameters。最后 compact range 为闭集，interior 参数像是开集，推出
  `frontier(range stdPath) ⊆ stdPath '' boundaryP`。
  [DepthTubes.lean:363](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthTubes.lean:363) 没有额外 frontier 假设。这里 frontier 是相对于 Parameters，正好是 CP2 外部 piece 所需的 frontier。

## PASS：CP2 quotient seam、双射与逐律归纳

- `Pieces = outerPiece ⊕ Σ w : Vertex T D, Parameters` 是紧空间：outerPiece 是紧 Parameters 的闭子集，Vertex 是有限 Fin，Parameters 也是紧的。位置 `posE` 与值 `valV` 都连续、满射。
- [DepthPasting.lean:94](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthPasting.lean:94) 用 `outerPiece = closure(stdTubesᶜ)` 证明与 tube 重叠的位置在该 tube 的相对 frontier，再由 CP1 进入完整 boundaryP image。并非假设外部 piece 与 tube 不交。
- `compat` 分四种 pair：外/外直接；外/tube 用 frontier 和 nodeP boundary fix；同 tube 用 path injective；不同 tube 用同层不交。`sep` 反向逐项证明，混合项使用 nodeP inverse 也固定 boundary，避免只证明下降却没有证明 injective 的漏洞。
- receipt-99 的 `exists_glue` 精确前提是 compact `K`、Hausdorff `Y` 上的 continuous surjective `E` 及 fiber compatibility；`glue_injective` 另外需要反向 separation。新调用满足这些前提，并另用 `valV` 满射证明 descended map 满射，最后 compact-to-Hausdorff 得 homeomorphism。没有只得到 continuous map 就称 homeomorphism。
- **target coordinates 正确。** [DepthPasting.lean:182](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthPasting.lean:182) 的公式是
  `Δ_D(stdPath_D,w b) = stdPath_D,w(nodeP_D,w b)`。
  不是在 actual tube 里作共轭。`designMap_succ` 的 `G.trans Δ` 表示 `Δ ∘ G`；`designMap_support` 真的是
  `G_(D+1)(G_D⁻¹(y)) = y` 对 `y ∉ stdTubes_D`。支持条件是 target 坐标，未误用 next-depth tubes。
- [DepthPasting.lean:273](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthPasting.lean:273) 的有限归纳逐律闭合：
  1. deepest：旧 deepest 把实际 parent path 变为标准 parent path，increment tube 公式与 nodeP pattern 法则标准化新 child；
  2. outer：旧 outer 后接 increment boundary；
  3. 较浅 setwise：旧 setwise 后接 increment 对 ancestor tube 及其逆的 mapsTo，故是等号；新 deepest 层由 pointwise 公式取 range；
  4. 较浅 marking：旧 marking 后接 increment_marking；严格 ancestor boundary 由 boundary_not_mem_deeper 保持，同层 boundary 由 nodeP_boundary 保持；新 deepest 层直接使用 deepest。
- `depthDesignFamily` 及 explicit 版本把同一组 `G` 和 `P` 的所有 retained laws 合取，含 `G 0 = id`、每个有限深度的完整合同、tube step 及 off-tube support。没有量词重排成“每一律各有不同 G”。

## PASS：CP2a 同一 boundary homeomorphism 上的全部五律

- [DepthRootLift.lean:134](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthRootLift.lean:134) 的 `exists_lift` 对任意 `n` 和 rel-boundary `G`，用 `AttachPart n ⊕ Parameters` 再做 compact quotient gluing。整个 AttachPart 恒等，整个 coface 按 `cofaceMap ∘ G ∘ cofaceMap⁻¹`；交集参数由 base outer equality 推得 boundaryP。`lift_compat` 与 `lift_sep` 都证明，surjectivity 两边分别证明。
- [DepthRootLift.lean:161](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthRootLift.lean:161) 的 `actualPoint` 字面上包裹原 `nodeEmbedding T d w(cofaceParam _ a)`；`actualPoint_eq` 使用 CP0 证明，而非改定义成 stdPath。
- [DepthRootLift.lean:174](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthRootLift.lean:174) 先对各 D lift 同一个 `designMap T D`，然后一次 `choose H hA hC`。最终在同一 `H : ℕ → BoundarySphere(rootN) ≃ₜ BoundarySphere(rootN)` 上合取：whole parent attaching solid torus pointwise；每层 setwise；每层 boundary marking；deepest pointwise；target-coordinate support。
- support 对整个 boundary sphere 分 attaching/coattaching 两种情况：前者用 H_D、H_(D+1) 都固定 attach（逆也固定）；后者用 cofaceInv 将“在所有标准 root tubes 外”转回 Parameters，显式计算同一个 H_D 的逆再调用 CP2 support。没有省略 attaching 部分。
- root 定理没有单列 `H 0 = id`，但它的 D=0 deepest 法则固定整块 root coface，第一律固定整块 attach，而二者覆盖 boundary sphere，因此所列法则已经蕴含该等式；不构成缺律。root theorem 未单独导出 CP2 explicit 版本的 nodeP tube-step equation，但现有 lift 及 CP2 step 可给该细化，这也不是其宣称五律的缺口。
- 第二位只读审查者已交叉核对 CP2a：同一 H、whole attach、原 nodeEmbedding 与边界支持均无具体问题；未编译、未编辑。

## 现有严格公理门禁覆盖

四个 gate 源码均遍历 owned module 的常量，允许依赖 axiom 仅为 `propext`、`Classical.choice`、`Quot.sound`；遇到 owned axiom、unsafe、partial、implementedBy 即抛错，并要求每个 owned module 非空。读取到的已有输出为：

| gate | covered modules / declaration count |
|---|---|
| CP0 | ActualMultiChildTreeNodes 15 + ActualMultiChildPattern 35 + DepthActualInputs 17 + DepthDesignContract 40 = 107 |
| CP1 | DepthTubes 55 |
| CP2 | DepthPasting 41 |
| CP2a | DepthRootLift 21 |

合计覆盖 224 个 declarations，其中 174 个属于五个新模块，50 个为 MC3/MC4 的一次 strict supplement。已有 terminal axiom 输出中，相关终端定理全在 standard three 范围内；`forced_pattern_eq` 只用 `Quot.sound`。作者 receipt 报告四个严格 gate 成功，本次核对其 gate 逻辑及输出，无重跑。

此门禁证据说明这些受审编译产物所报告的公理/实现状态；它本身不替代语义审查，也不是本次新做的对象溯源绑定、全旧依赖 unsafe 检查或 clean-room rebuild。

## MISSING / 本包不提供的结论

以下是精确 scope 边界，**不是 CP0–CP2a 声称范围内的失败**：

- **MISSING-INFINITE：** 不存在本包给出的无限极限 homeomorphism、统一收敛/Cauchy估计、inverse convergence 或无限复合连续性。`∀ D` 的有限 family 和 target support 本身不推出这些。
- **MISSING-METRIC-CONTROL：** 没有 diameter decay、统一嵌套收缩、六阶段/τ-label control、controlled reembedding 或 smoothness。CP1 的 strict interior 与不交不能替代这些。
- **MISSING-4D-CONSUMER：** CP2a 是三维 root boundary family；它没有在本包中把每一 H_D 延拓成兼容的四维 filling family，也没有与其他有限四维 assembly packet 作新的结合证明。其他包已取得什么不能由本审查自动转移到这里。
- **MISSING-RECOGNITION：** 不提供任意 Casson handle standardness、全局 CH/DET、Poincaré 或任何由有限 family 跨越到无限对象的 recognition 定理。
- **MISSING-NEW-RUNTIME-CERTIFICATION：** 本次未重新编译、未重放 gate、未再次哈希/认证 source–object–environment binding。现有编译/门禁 receipt 与其既有绑定门禁按任务指示保留为输入。

**处置建议：** 可以把 CP0–CP2a 接受为原任意有限分支 signed LevelTree 上，保持完整 attaching solid torus 和完整参数 marking 的无条件有限三维边界设计里程碑。其消费者仍须逐项提供所需的无限控制、四维兼容延拓或识别义务。

