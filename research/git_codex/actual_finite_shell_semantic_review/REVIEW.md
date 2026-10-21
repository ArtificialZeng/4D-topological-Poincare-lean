# Actual proper adjacent shell：独立语义审查

**PASS；接受为一个重大局部里程碑，未发现具体数学缺陷。** 固定作者候选为 `2d51dc6a22f169b161c825040b5c9aa358d778bd`。逐行读取三项数学源码，共373行；其当前字节均与该固定提交一致。另读取直接 DS166 全源码、DS153/DS158、原严格嵌套与前沿图所需签名、两项 changed-cut 源码及现有作者编译/Audit/TerminalTypes记录。没有编译、对象检查、对象或源码哈希普查、全库扫描、数学修改或 Git/index变更。

## 核心结论

载体确为 DS153 原 `actualShell F (n+1) (n+2)`，即同一 `F` 的 `physicalTail F(n+1) \ interior(physicalTail F(n+2))`。没有换尾、换F、重选Q或稀疏重编号。

DS166 的通用内域、前沿并与不交恒等式本身正确，实际所需 `A`闭、`B`正则闭与`B⊆interior A`均由已有实际供应者内部提供。关键偏移已核准：`physicalTail_regularClosed F k` 结论是 `physicalTail F(k+1)` 正则闭，故候选传入 `k=n+1` 恰好证明内层 `n+2`；严格嵌套同样是实际 `n+2 ⊆ interior(n+1)`。

外cut的三类图限制到整个内tail的开补；外frontier确实避开整个内tail。内cut的三类图限制到原外tail的开内部；整个内frontier确实位于此开集。`restrictTarget` 是真实开放部分同胚限制，source要求原source及像落入V，target为原target与V之交。两局部helper从这两个合取条件分别继承完整旧图法律并证明shell会员公式，因此对整个受限source成立，未加入期望的atlas或邻域certificate。

精确 `frontier(shell)=frontier(outer)∪frontier(inner)` 后，两cut各分离物理端的实图、bottom角图、top角图共六类，覆盖每个相对frontier点。角图保留独立的原非负半线物理clock，仅cut normal在内侧反转；own-end iff与opposite-end exclusion均保留。没有漏掉bottom/top角、rim或roof接缝。

`ShellBoundarySource` 是原 `seamSetoid F n` 与 `seamSetoid F(n+1)` 商空间的和。旧seam由实际旧cut/free-face轴向foot关系定义，任意comparison fibers相等是后证定理，不是新quotient的循环定义。新比较在两cut上都是同一个ambient-W点；实际不交证明单射，完整frontier并证明满射，两原frontier的实际紧性与目标Hausdorff性给出真实同胚。

同一个 `shellMarkedBoundaryHomeomorph` 确实消费两项原 `changedCutHomeomorph`，再复合该恒等值sum比较。terminal对两个完整 `ChangedSource` 的每个点给出原 `changedComparison` 值，同时保持两项在H之前独立定义的原几何bottom/top商标记。没有只保seam或零clock子集，也没有为两项法律分别选择不同H。

## 已有验证记录的范围

已读 LocalCharts001、Boundary001、MarkedBoundary002、Audit001、TerminalTypes003，均记录官方Lean4.35成功退出。Boundary/Marked最终日志为空；LocalCharts仅有两个私有泛型限制helper的unused-section-variable警告。Audit实际列出41个自有声明（13/4/24），检查全部传递公理仅在`propext`、`Classical.choice`、`Quot.sound`，拒绝自有axiom/unsafe/partial/implementedBy，并附29项显式print-axioms。

LocalCharts原receipt指向后来增加DS166前缀的environment路径。作者另保留重建的local-charts-environment及补充binding；本次只读比较确认除恰好一个DS166对象bank前缀外，其余586个根及所有非LEAN_PATH字段一致。此项是有说明的既有作者证据，没有将其包装成此次重新复现的历史编译。TerminalTypes最终输出完整ambient、F、n及chart/H类型，未发现额外的期望几何certificate binder。

## 接受范围与后续缺口

这里的“整个边界”精确指ambient `CappedCylinder/W` 中的 `frontier S`；bottom/top标记是此frontier与两物理端的交。它不是已经构造的whole-shell manifold之完整intrinsic manifold boundary，也没有把物理端面内部另外升级为边界。

本次接受一个里程碑：同一W中原完整相邻紧壳层的精确前沿、穷尽的局部TOP配对图、两项原changed-cut的同一全源双标记比较。它不证明全局shell ChartedSpace/IsManifold兼容性、光滑rounding、relative exchange/trace、2/3消去、内部或proper乘积、无限Casson标准性、DET或原Poincaré结论。下一消费者仍需真实的兼容trace/handle机制与必要的支撑、物理端和光滑供应。

逐项24项核查及精确依赖提交见 `REVIEW.json`。并行的只读局部图复核也未发现六类覆盖、索引或source/target限制缺陷。
