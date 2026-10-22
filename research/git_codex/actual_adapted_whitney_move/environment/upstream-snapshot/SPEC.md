下一 CLI4 精确任务建议：原生适配图中的条件 Whitney move

本文件是源码核对后的待派任务规格，没有新增 Lean 证明、编译或验收。建议证明独占目录为 codex-4/research/git_codex/actual_adapted_whitney_move/；本次未创建该目录。

已有实质供应应复用。官方 `DifferentialGeometry.Topology.exists_whitney_isotopy 4 2 (by omega) (by omega) hη` 已从 η>0 生产标准紧支撑光滑族，其条件是 1≤2 和 2+2≤4；这里不需要高维的 `6≤n`。现有 `Poincare4D.CoreReembedding.WhitneyIsotopyDiffeomorph.exists_whitney_diffeomorph` 已把该族升级为逐时真实微分同胚，并证明正向/逆向联合 C∞。`WhitneyChartTransport.exists_move` 已完成目标为欧氏 Ambient=ℂ×ℂ 的整图运输。不得重造这些证明。限定检索未找到下述原生 X、原始整片集合和精确全局交集等式的完全同义定理。

原始输入必须先完整冻结。令 Std=Fin 4→ℝ，Wη、A42、B42、pt± 使用官方 whitneyDom/whitneyA/whitneyB/whitneyPt，或与它们逐定义相等的现有 ReferenceWhitneyIsotopy 名称。X 保持真实原生四维模型：

- `[TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]`。
- 两个给定实际集合 Σ₀ Σ₁:Set X，η:ℝ，hη:0<η。
- 给定真正的 `c : OpenPartialHomeomorph Std X`，并有 `hc : ContMDiffOn 𝓘(ℝ,Std) JFour ∞ c c.source`、`hci : ContMDiffOn JFour 𝓘(ℝ,Std) ∞ c.symm c.target`。等价地可消费已有 native PartialDiffeomorph；不能只输入同胚并声称光滑。
- `hdom : Wη ⊆ c.source`。
- 对每个 y∈c.source，`c y∈Σ₀ ↔ y∈A42`，且 `c y∈Σ₁ ↔ y∈B42`。这是整个实际 chart 的精确原像等式，不能弱化成局部包含、只在边界上的相切、有限点上的公式或愿望证书。

不输入任何 move、isotopy、标准 D、其逆光滑性、紧支撑实现、移后避开结论或成功的向量场/条带。也不把 X 强设为 boundaryless。设 U=c.target，p±=c(pt±)。建议目标 `actualAdaptedWhitneyMoveTarget` 从以上原始量内部生产一个共同 C:Set X 及 `Φ : ℝ → X ≃ₘ⟮JFour,JFour⟯ X`，逐项给出：

1. IsCompact C，C⊆c '' Wη⊆U，p−≠p+ 且两点均属于 C。
2. `ContMDiff (𝓘(ℝ,ℝ).prod JFour) JFour ∞ (fun q : ℝ×X => Φ q.1 q.2)`，逆族也联合原生 C∞。
3. 所有实时间、所有 x∉C，Φ t x=x 且逆也固定 x；t≤0 时全 X 恒等，t≥1 时等于 Φ 1。
4. 对所有 t，`Φ t '' U=U`，逆亦保 U；图内给出真实公式 `Φ t (c y)=c (D t y)`，其中 D 是内部复用供应者所得，不能成为 raw input。
5. 精确初始局部交集 `(Σ₀∩Σ₁)∩U={p−,p+}`，最终 `Disjoint ((Φ 1 '' Σ₀)∩U) (Σ₁∩U)`。
6. 最关键的全局消费者等式：

   `(Φ 1 '' Σ₀) ∩ Σ₁ = (Σ₀ ∩ Σ₁) \ {p−,p+}`。

   因此图外所有原交点原样保留，图内两个实际交点消去且不产生新交点。若另给有限性，导出最终交集 finite 及 `((Φ 1 '' Σ₀)∩Σ₁).ncard+2=(Σ₀∩Σ₁).ncard`；有限性只用于这个附加计数推论。

几何含义必须保持准确：被改变的是第一片的嵌入/映射，比较对象是原来的第二片 Σ₁。绝不声称 Φ 逐点固定 Σ₁，也不声称同时把两片都用同一个 Φ 运输还能消去交点。后者与微分同胚的单射性矛盾。输出也不等于任意自交盘的全局 source-pair 消去；整盘局部修改/接缝与其余片相容另有义务。

最短证明路线：复用标准 D；由支持 K⊆Wη⊆c.source 和双射性内部证明 D/逆均保持 c.source。用官方 `exists_diffeomorph_extension_of_partial_chart_family c.symm hci hc ...` 得原生 Φ 和共同 C=c '' K。在 U 内使用整图原像等式和标准最终避开；在 U 外用恒等及 U 的双向不变性。A42∩B42 恰为 pt±，由 c 在 source 单射获得真正不同的 p±。两个点必在 C 可由若图外固定则最终仍相交反证。把这些实际结果导入最终等式，不能把消去作为新的输入。

必须有逐量展开的 raw consumer，再有 Σ₀=Set.range f、Σ₁=Set.range g 的同一实际映射 consumer。后者只声称两映射像的交集等式；若提供原生 smooth/immersion/embedding 原始事实，可由逐时真实微分同胚保留各自性质，不从集合原像等式伪造源单射或光滑性。官方/Reference 模型名字的对应应以明示引理闭合，不能混用坐标排列。

以后证明验收：先冻结并实际编译精确原始 Target，再作 proof/逐量展开 consumer；官方435，所有新增 owned（含 private/generated）std3/safety，源/对象/日志/环境/首解析绑定及失败保留。复用现有供应对象，不编译整个 MiddleWhitney 或重建依赖银行。本次规格工作没有执行这些未来验收步骤。

边界：这是从已给 genuine adapted chart 出发的条件 move。它不生产 embedded/framed Whitney disk，不从自由 normal frame 自动得到规定 Whitney framing，不生产 adapted chart，不把给定集合识别成真实 Morse attaching/belt spheres，不完成 marked Morse cancellation、DET 或原始全定理。现有 embedded normal neighborhood 的 SAME H 本身尚不等于本规格的整图两片等式。
