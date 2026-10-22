# 原始 relative mixed-position 重大装配里程碑独立审查

结论：**限定 PASS**。提交 `843bb868336bdd108da35d9d1eb4fa8a6de5f597` 真正证明了冻结的 `Poincare4D.ActualNativeDualClearingNext.originalRelativeMixedPositionTarget`。本次逐项语义复核未发现具体缺陷。该结论只覆盖原几何数据下的有限 mixed-position producer，**完整原定理仍未完成**。

审查者是本轮新启动、未参加该 producer 实现的独立 Codex 子 agent。只向本目录写入审查结果；未改数学源码、其他作者工作树或共享任务资料；未启动模型或 GUI。审查取当前字节与不可变提交比对，复用已有实际 Lean receipts，未进行新的 Lean 编译或全库 hash/rebuild。

## 审查对象与供应来源

- 冻结命题：`actual_native_dual_clearing_next_spec/source/OriginalMixedPositionTarget.lean:69–98`，文件 SHA256 `f91629652bd6c6696a5323adc06044107b688f72cc7716d883deb36b42cc7605`；原文件提交 `a296953ad1ae4730736d227b9ff7b654d7810b4b`。
- 主证明：`actual_original_mixed_position_assembly/source/OriginalMixedPositionMain.lean:10–14`，上述 proof commit。
- 保护性 fixed-sheet preparation：`b18486ebf665d6ced57ac22383cfcfc5760d887c`。
- 真正全局 protected mixed-triple exclusion：`248274fa66fab6cbc0d98093c76f0c905d6b1df8`。
- boundary/compact consumer：`5a9448e66a199c34796fdcfaa13725cdec46cf21`；原 collar isolation：`75071813e`。
- 用到的精确有限覆盖接口：`92eaa08388758748f51eff2004c439f0c8f6ed76`；有限选择：`08f91e94474f7e8231d2154eb9567d2228fa3629`；mixed stability：`377f6255421490f63837de65e4644be9e23de37b`。

这里及下文的短路径均相对 `research/git_codex/`。C2 的有限覆盖和若干历史相对同伦供应模块只读使用其环境实际解析到的源文件，并比对相应提交；没有向 foreign worktree 写入。

## 主要数学发现

### 1. 主结论没有剩余成功输入

`OriginalMixedAssembly.lean:25–28` 明确是以两个 producer 命题为条件的装配；不能单独把它当作无条件结果。`OriginalMixedPositionMain.lean:10–14` 随后直接传入两项实际 `_holds`，其声明类型就是原目标常量，未保留额外参数。

`OriginalMixedPositionRaw.lean:20–50` 的完整量词声明与冻结目标逐字匹配（仅将 `def ... : Prop :=` 换成 theorem 声明并补上证明项）。原有 `B`、`RichBoundaryGeometry W`、固定球面同一性与 `SphereSheetArcConclusion` 是原命题本来要求的几何输入；没有新增 `FamilyPosition`、已清空内点、成功参数、构造好的 `Bnew`、mixed-triple-free 假设或几何 dual。

### 2. 原 collar 产生真正的保护区和 compact 残余

`OriginalMixedAssembly.lean:30–47` 使用原 `W`、原 `B` 和原球面弧数据调用 collar isolation，然后令

- `D = planeCoordinates ⁻¹' lens`；
- `Cwork = D \\ V₀`；
- `Afront = planeCoordinates ⁻¹' frontier lens`；
- `U = (planeCoordinates ⁻¹' interior lens) \\ closure V₀`。

`ProtectedMixedRegion.lean:29–68` 产生开集 `V₀`，包含整条 frontier，且 `closure V₀ ⊆ G`。`Cwork` 是真正紧集并位于 lens 内部，`U` 是开集。旧 mixed hits 的可移动性由 `G` 内的原盘避开整张 `normalSlice O T a` 推出；对任何相对 `U` 的替换，全部内部 mixed hits 仍落在同一 `Cwork`。这不是把变化后的 coincidence 集当作输入，也没有假设所有边界点与第一球面横截。

`CollarIsolationCore.lean:33–105` 对 lower arc 使用原 collar 的局部 sheet 识别；对 upper arc 的非端点使用整张 first sphere 的弧避让，对两端点回到 lower 证明。它覆盖原两条边和两个角点。装配没有把球面换成有限点表、切平面或不同模型。

### 3. 第一阶段共同参数族确实保持所需全部条件

`ProtectedPreparationMain.lean:20–95` 从原映射 `B.beta` 的实际 mixed coincidences 产生有限局部数据，再固定 `e`、`ρ` 和 `f = masterFamily e ρ d`。generic master stability、boundary-clean stability 和 finite mixed choice 都使用这一个 `f`。

边界清洁半径 `θ ≤ η` 来自同一个族的 uniform near-diagonal scale `ε` 和紧的 separated boundary/source residual。最终选择 `v` 后，`d = f v` 同时具备 rank、target interior、自横截、无 self triples、boundary cleanliness 和对固定球面的 mixed 横截。没有从另一个参数或另一个族搬用稳定性。

这里的第一个阶段输出 `d` 是第二阶段的输入。两阶段可以有不同有限参数空间；需要且实际成立的是**每一阶段内部**的稳定性、选择和最终映射一致，而不是声称两个阶段使用同一个未经改变的原参数空间。

### 4. 第二阶段两个源点的 movability 由原几何导出

`AssemblyGeometry.lean:29–61` 是本装配关键的新几何桥梁。对于 prepared disk `d` 的一个实际 mixed triple：

1. 两个源点属于整个闭 lens，且不相等。
2. 如果其中一个在 frontier，第一阶段保持的 `boundary_clean` 强迫两点相等，矛盾；故两个点均在 interior。
3. 如果一个点在 `closure V₀`，`RelativeReplacement B.beta d U` 的终端和固定条件给出 `d z = B.beta z`。结合 `closure V₀ ⊆ G`、原 collar isolation 和该 mixed hit，产生矛盾。
4. 对另一点交换两源坐标并传递同值等式，得到同一结论。

因此 **两个**源点都属于同一个允许区 `U`，满足全局 finite-cover producer 的原始输入。这里没有把“无 self triples”误当作“无 mixed triples”，也没有假设第二阶段已经成功。

### 5. 第二阶段 finite cover、共同球与近对角条件无循环

`ProtectedMixedTripleCore.lean:20–49` 先生成 actual finite cover，再生成该 cover 对应的共同球和正 `ε`，最后按这个 `ε` 取 residual。有限覆盖接口在 `MixedTripleCoverTarget.lean:55–69` 保证**每个正分离尺度**的 residual 都紧且旧 mixed-triple-free，所以生成 cover 不需要预先知道后来的 `ε`。

`MixedTripleFiniteCoverCore.lean:17–81` 用有限自交参数和紧球面得到实际 mixed-triple 集的紧性，再取有限子覆盖；不要求整个 mixed-triple 集本身有限，不假设 sphere fibers 离散，允许空集和 `n = 0`。

`ProtectedMixedTripleBall.lean:45–94` 固定同一个 `mixedMasterFamily D`，以 `min ηb ηm` 同时满足 generic stability、boundary cleanliness 和对固定 `g` 的 mixed stability，并保留同一个 `ε`。有限选择输出的 `β = f v` 就是这些条件所控制的最终映射。

当最终出现两个不同且同值的源点，near-diagonal injectivity 强迫 `ε ≤ dist x y`；该 triple 或属于某个 core，或属于上述 compact residual，二者都被同一次 finite choice 排除。因此结论是整个 `D` 上的 `mixedTriples β g D = ∅`，不是只排除旧的有限命中点。

### 6. 原球面固定，同一最终 β，无 self/mixed 混淆

两个阶段的 sphere 参数均是同一个 `normalSlice O T a`，`g` 从未随有限参数变化。`MixedMasterStability.lean:14–30` 的右 joint map 明写为 `fun _v q => g q.2`。第二原球面、`Q/S/b` 与原左右边界参数一直保留在同一个 `W.collar` 类型中；本结论没有声称同时对第二球面获得内部 mixed-position。

`selfTriples β D = ∅` 和 `mixedTriples β g D = ∅` 是不同的输出。前者是盘自身三个不同源点的控制，后者是两个不同盘源点同时落到固定球面。`boundary_clean` 又是 frontier 对整个闭 lens 的唯一源点条件。这三者在构造和使用中分别提供。

`OriginalMixedAssembly.lean:59–67` 从第二阶段最终 β 的 `hβfin`、`hβcomp`、`hβnomix` 构造全部 `originalInteriorSheetPosition`；不复用第一阶段 d 的 finiteness 或 tangent complementarity。随后 `ProtectedReplacementConsumer.lean:78–90` 明确令 `Bnew.beta := β`，最终打包没有再扰动 β。

### 7. 唯一 preimage 是 whole-lens 结论

`MixedTripleConsumer.lean` 的 `unique_disk_preimage_at_fixed_sheet` 将任一竞争源点 `y ∈ D` 与 hit 源点 `x ∈ D` 构成 `(y,x,q)` mixed triple，直接利用全局无 mixed triples 得出 `y = x`。

装配 `OriginalMixedAssembly.lean:65–67` 以 `D = planeCoordinates ⁻¹' lens` 调用该引理。因此最后唯一性量词确实遍及整个闭 lens，包括 frontier，并非只遍及 `Cwork`、所选有限 cores 或内部的某个子集。它是固定球面命中处的唯一性，不能扩张为 β 在整个盘上的嵌入性。

### 8. 两步支持和原 F 同伦正确拼接

`MasterRelativeReplacement.lean:14–43` 从同一参数球上的联合光滑族构造径向路径 `t ↦ f (t • v)`；支持是有限个真实 compact bump support 的并，包含于 `U`。它同时给出 compact support 外的邻域相等与 `U` 外全时间固定。

第一阶段与第二阶段都输出相对同一 `U` 的替换。`RelativeReplacementComposition.lean:21–43` 将实际支持取并、邻域相等传递，并以 `ContinuousMap.Homotopy.trans` 拼接真实端点；装配在 `OriginalMixedAssembly.lean:57–58` 用 `union_self` 仍得到相对 `U`。

最终 `shrink_protected_collar` 选出 `Knew ⊆ interior B.K` 且在 `V₀` 内，`V = planeCoordinates ⁻¹' interior Knew` 满足 `closure V ⊆ V₀`。`protected_disk_of_actual_replacement` 的两次 `relativeReplacement_mono` 方向正确：先让 Knew 被固定以追加原 F 同伦，再将允许区域扩大到原目标所需的 `interior lens \\ closure V`。

`SameRichRelative.lean:60–104` 将 B 的原 `F → B.beta` lens 同伦与实际替换拼接，保持 `interior Knew` 上的全时间固定。`Bnew` 仍是 `ProtectedGenericDisk W.collar F N`，`K_sub` 由原 B 继承；left/right 由同一个 collar map 在原参数 `t` 上的等式获得，没有换边界参数或换填充 F。

本审查只承认这里定义的连续相对同伦；没有把它称为全程浸入的 regular homotopy 或 ambient isotopy。

### 9. 没有偷加 Boundaryless

Main 是冻结目标本身，Raw 对全部 half-space-model `X` 量化，仅有原来的 `T2Space`、`ChartedSpace (EuclideanHalfSpace 4)` 和 `IsManifold JFour ∞`。这两个已编译类型都没有 `Boundaryless` 或全局无边界实例输入。所需 target-interior 条件是原 B 的字段，第一、二阶段继续保持该字段；局部 chart 构造没有把原有边界模型整体替换成无边界模型。

## 实际证据与复用边界

独立运行了 74 项限定字节/命令/receipt 检查，均通过；没有运行作者会改写其 `VERIFICATION.json` 的脚本。检查只覆盖本装配的 5 个当前源模块、冻结目标、两个直接 producer 和列出的几个精确供应接口。

| 当前装配模块 | 使用的真实成功 receipt | 结果 |
| --- | --- | --- |
| AssemblyGeometry | `AssemblyGeometry-001.json` | exit 0，当前 source/snapshot/object/log 匹配 |
| OriginalMixedAssembly | `OriginalMixedAssembly-002.json` | exit 0，当前 source/snapshot/object/log 匹配 |
| OriginalMixedPositionMain | `OriginalMixedPositionMain-001.json` | exit 0，当前 source/snapshot/object/log 匹配 |
| OriginalMixedPositionRaw | `OriginalMixedPositionRaw-001.json` | exit 0，当前 source/snapshot/object/log 匹配 |
| AuditOriginalMixedAssembly | `AuditOriginalMixedAssembly-002.json` | exit 0，当前 source/snapshot/object/log 匹配 |

当前源及 receipt 均与 `843bb868336bdd108da35d9d1eb4fa8a6de5f597` 的对应 blob 一致。两个直接 `_holds` 源、目标、成功 receipt 与指定供应提交一致，实际环境 first-resolved object 与成功 receipt 的 object 一致。各次成功记录没有 warning/error、timeout 或 watchdog failure；记录的官方执行文件实际报告 Lean 4.35.0，commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`。

已经直接阅读 Main/Raw 的实际 `#print axioms` 输出，二者均只有 `propext`、`Classical.choice`、`Quot.sound`。Audit002 的当前源不仅打印标记，还检查 Main 的精确原目标常量类型、Raw 与其 definitional equality、条件装配恰为两项 producer 箭头，按 module origin 遍历 5 项 owned declarations，逐项 collect transitive axioms，并排除 owned axiom/unsafe/partial/implementedBy；实际日志确为 `ALL 5` 和两个通过标记。

这次复核没有声称重新编译或重新逐项数学审计所有下层库。对既有分析引理、局部 Sard/流形工具和历史 supplier 采用已经编译并在本里程碑公理闭包中实际使用的供应证据。未发现需要触发额外 literal-consumer 编译的具体缺陷；已有 Raw001 恰是完整展开的原 consumer。

## 未覆盖结果与下一边界

- 原 theorem 的 B、rich boundary、retained arc 数据仍是本命题的起点。该 producer 不是从任意拓扑四维流形直接给出最终原定理。
- 第一固定球面上的内部交点有限且横截，但**不保证为空**。盘在不命中第一球面的地方仍可有普通 self-double points。
- 不包括真实 clearing、嵌入 Whitney 盘、几何 dual/Whitney move、DET、无限 Casson 控制、实际柄消去或 same-W product。
- 因此只能把 `originalRelativeMixedPositionTarget` 标为本轮限定通过；不能把整体原定理标为已完成，也不能据此更新未经测量的总完成百分比。

机器可读结论、精确当前 receipt/source/object 摘要和未覆盖风险见同目录 `REVIEW.json`。
