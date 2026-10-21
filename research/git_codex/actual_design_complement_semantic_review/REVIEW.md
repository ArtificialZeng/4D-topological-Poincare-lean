# Actual design complement：独立语义审查

日期：2026-10-21。结论：**PASS——原实际 nested coattaching design 的残余集补空间之间，确已构造出一个 homeomorphism，并保留所列全部边界/marking 法则。** 未发现具体数学语义缺陷。本次是源码语义及既有门禁记录审查，不是重新编译或运行时绑定认证。

这项结论已超出“每个有限 D 各有一个设计”的范围：它给出对所有逃逸点定义、正逆皆连续且互逆的**同一个补空间映射**。其定义域和值域仍明确排除各自残余集；不能将它改称为包含残余集的全局 limit homeomorphism。

## 范围与标识

- 证明 commit：`59697c699969780cb8e2b697ed09e6caa29b8bc4`。
- handoff commit：`c96835ec6eeee6b2e1b1d4335cd61b926407b594`。
- 两个 full SHA 通过 `git rev-parse` 获取；读过该 handoff 的具体记录。
- 受审新源码：[ExteriorStabilization.lean](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/ExteriorStabilization.lean)、[DesignComplement.lean](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/DesignComplement.lean)，合计 618 行。
- 已读 `build/RECEIPT-DC.md`、`build/ComplementGate.lean.txt`、`build/gate-complement.txt`、`compile-dc.sh` 及 ACK；旧有限深度输入沿用此前独立 PASS，并以必要直接接口核对本包的使用。
- 未编译、未重放 gate、未扫描依赖库、未重复源码/对象哈希审计、未改数学文件、未执行 Git 修改。仅在本新 review 目录写入报告。

## PASS 1–7：generic stabilization 的假设与证明

**1. 输入没有偷偷假设所求无限结论。** [ExteriorStabilization.lean:37](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/ExteriorStabilization.lean:37) 的 `SupportedFamily X Y` 只包含：

- finite homeomorphisms `G D : X ≃ₜ Y`；
- closed nested sets `A D ⊆ X`、`S D ⊆ Y`；
- 同层 image law `G D '' A D = S D`；
- target-coordinate support：若 `y ∉ S D`，则 `G(D+1)((G D)⁻¹ y)=y`。

没有输入无限 homeomorphism、limit map、pointwise/uniform convergence、nullity、直径衰减或欲证外部连续性。generic 定理甚至不要求 metric、compactness 或 Hausdorff 条件；closedness 在其局部连续性论证中使用。

**2. 正向稳定对任意后续深度成立。** `mem_S_iff` 由同层 image 与 finite homeomorphism injectivity 证明。若 `x ∉ A D`，嵌套性使 `x ∉ A D'` 对所有 `D'≥D` 成立；因此 `G D' x ∉ S D'`，support 逐步给出 `G(D'+1)x=G D'x`。Nat.le_induction 得到任意 later stage 与 D 的值相同。

**3. 逆向稳定也有独立证明，且 choice 无关。** 若 `y ∉ S D`，S 的嵌套性保留逃逸；同一 support 方程经 finite inverse 得到逐步 inverse stabilization。`stable_of_escape` 与 `symm_stable_of_escape` 按两逃逸深度的大小比较，证明任何两个 escape depth 的正/逆值相等。因此 `fwd`、`bwd` 虽各选一个 escape depth，其值在**每一个** escape D 都有 [125/128](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/ExteriorStabilization.lean:125) 的精确公式；没有仅对一个隐含选定 D 成立。

**4. 正逆值确实进入相应补空间。** 残余集先定义为 `⋂ A D`、`⋂ S D`，exterior 是其补集。`exists_escape` 仅由不属于 intersection 得到某个 finite escape。`fwd_not_mem`、`bwd_not_mem` 进一步证明在该同一 D 的目标/源 finite exterior，故不属于另一侧 residual set；这是 `fwd_mem`、`bwd_mem` 的真实证明，不是通过调整 residual 定义获得。

**5. 两个 inverse identities 都闭合。** [ExteriorStabilization.lean:172](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/ExteriorStabilization.lean:172) 的 `exteriorHomeomorph` 显式给 `toFun`、`invFun`、`left_inv`、`right_inv`。每一边先选本点的逃逸 D，再用上一项同层 escape 证明允许在逆方向使用同一个 D；随后正逆值化为同一个 finite `G D` 的两逆。不是只证明 injective 或只证明其中一个 inverse。

**6. 两个 continuity fields 分别证明。** [ExteriorStabilization.lean:150](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/ExteriorStabilization.lean:150) 的前向连续性在任意 `x` 选逃逸 D。`A D` 闭，故 `{x' : extA | x'.val ∉ A D}` 是包含 x 的开邻域；在整个邻域上最终映射精确等于连续 finite map `G D`。`continuousAt.congr` 给该点连续性。逆方向在 `S D` 的开补上用 `(G D).symm` 完整重复。最终 subtype continuity 包装为 homeomorphism 的两侧连续性，无未证极限交换。

**7. finite-exterior image 是等号。** `exteriorHomeomorph_image` 的正包含用 `fwd_not_mem`；反包含使用已定义的最终 inverse 和 `bwd_not_mem`。集合是最终 exterior subtype 中“已经在 D 逃逸”的点集，公式在该类型上准确；它不声称残余集被映射。

## PASS 8–12：参数对象与 actual depth 的真实供给

**8. actual/standard residual sets 不是按最终映射造出的对象。** [DesignComplement.lean:59](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/DesignComplement.lean:59) 首先定义
`actualTubes T D = ⋃ w, range(actPath T D w)`，
`actualEnds T = ⋂ D, actualTubes T D`，
`standardEnds T = ⋂ D, stdTubes T D`，
然后取补集。这里使用前包已审计的原 `LevelTree`、原 child incidence 和 actual path；没有把 A 定义成 G 的某个 preimage 来隐藏实际设计义务。

**9. closedness/nesting 是推论，未变成外加几何输入。** 各层 Vertex 是 finite Fin；每个 actPath/stdPath 连续，Parameters 紧且 Hausdorff，故其 compact range 闭，有限并闭。`actualTubes_succ` 和 `stdTubes_succ` 将 successor range 直接放入原 `T.children D w` 的 parent path range。没有 no-leaves 假设。

**10. generic 的 image/support 参数确从 actual finite family 供给。** [DesignComplement.lean:90](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/DesignComplement.lean:90) 的同层 image 是对 `(designMap_design T D).setwise D le_rfl w` 取 finite union；`designFamily` 的每个字段均明确赋值，support 直接取已证 `designMap_support T`。该旧 support 是
`designMap(D+1)((designMap D)⁻¹ y)=y` 对 `y∉stdTubes D`，
坐标、阶段和复合顺序全吻合，没有未供给的 generic 义务。

**11. 参数 outer boundary 先证明 membership，再由同一个最终映射固定。** `stdTubes_one_interior` 使用 actual standard tube 的严格 interior 定理。若参数 boundaryP 点在 actual depth-one tubes，则 `designMap 1` 的 image law 及其 outer fixing 会把同一点留在 standard depth-one tubes，与严格 interior 冲突。因此整个 boundaryP 在 source 与 target exterior 中。随后 [DesignComplement.lean:149](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/DesignComplement.lean:149) 在 escape D=1 调最终 `designExteriorHomeomorph_apply`，再用同一个 finite `designMap 1` 的 outer law，得到 subtype 层面的逐点固定。

**12. 每层 marking 也先证明逃逸，且由同一最终 homeomorphism 保留。** 对 `a∈boundaryP`，`actualMarking_not_mem` 在 D=d+1 使用该 finite family 的同层 image 及其 depth-d marking，将“实际 marked point 尚在下一层”变成标准 marked point 在下一层；CP1 的 `boundary_not_mem_deeper` 排除此事。于是 `actPath_d,w(a)` 确属 actualExterior。[DesignComplement.lean:171](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/DesignComplement.lean:171) 使用最终正向公式在 d+1 取值，并接 finite marking，得到原参数的精确 `actPath→stdPath` marking；不是换另一个 homeomorphism 来满足 markings。

## PASS 13–17：root 原 nodeEmbedding、完整 attaching torus 与同一 map

**13. root residual 集来自原 nodeEmbedding cofaces。** `rootActualTubes` 字面上为 `⋃ w, range(actualPoint T D w)`。此前已审计的 [DepthRootLift.lean:161](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/depth_design/DepthRootLift.lean:161) 中 `actualPoint` 就是原
`nodeEmbedding T D w(cofaceParam _ a)`
在 root BoundarySphere 上的 subtype。新 `rootActualTubes_eq` 通过已证 `actualPoint_eq` 得到 `rootCoface '' actualTubes`，没有用 standard path 替换 original embedding。target 同样由 standardPoint 定义。

**14. rootMap 的两条有限法律对同一选定 homeomorphism 成立。** [DesignComplement.lean:194](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/DesignComplement.lean:194) 统一定义 `rootMap T D = choose(exists_lift … (designMap_design T D).outer)`；`rootMap_attach` 与 `rootMap_coface` 均取此 same choice 的 conjunction。其 attaching part 是 base outer circle × 整个 closed normal disk；coface part 是原 `cofaceMap` 下的 designMap。

**15. rootFamily 的全部字段均实际推导。** `rootCoface` 的 injectivity 给 source/target tube membership iff；closedness 是 compact finite union 的连续像；nesting 由 parameter nesting 取 image。image law 由同一个 `rootMap_coface` 的函数复合和 parameter image law 得到。support 对整个 boundary sphere 分两种情况：
- attaching 点：rootMap D 与 D+1 及其逆均固定该点；
- coattaching 点：用原 `cofaceInv`，将 `y∉rootStdTubes D` 转回参数 support，显式计算 rootMap D 的逆。

[DesignComplement.lean:283](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/DesignComplement.lean:283) 的 `rootFamily` 因而不另取任何无限或 exterior-map 输入。

**16. 完整 parentOuter membership 与固定同在最终 rootExteriorHomeomorph 上。** `attach_not_mem_rootActualTubes_one` 假定点在 rootCoface image 时，由 base outer equality 得参数 boundaryP，再调用第 11 项；非 coface attaching 点自然不在该 image。target 同理。故所有 `‖base‖=outerRadius(rootN)` 的 attaching solid torus 点均在两 exterior 中。最终 [DesignComplement.lean:339](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/DesignComplement.lean:339) 调同一个 rootExteriorHomeomorph 的 escape D=1 公式及 rootMap_attach，逐点固定。其 [parentOuter 法则:351](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/DesignComplement.lean:351) 量化每个原 `OuterTorus` 参数，包含任意闭 normal disk 点及 normal rim；没有只检查二维交接 seam 或 generator circle。

**17. root map 与 parameter map 被真实绑定，原 root markings 仍由同一 map 保留。** [DesignComplement.lean:370](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/design_complement/DesignComplement.lean:370) 的 `rootExteriorHomeomorph_coface` 对任意 `a : actualExterior T` 选参数逃逸 D，用 tube membership iff 得相同 root 逃逸；随后同 D 的 root eventual formula、rootMap_coface 与 parameter eventual formula 给出最终两 map 的等式。准确范围是**coface 的 residual complement**，不包含 coface residual 点。`actualPoint_not_mem_deeper` 与 `actualPoint_mem_exterior` 又将第 12 项逃逸转回原 nodeEmbedding 点；最终 `rootExteriorHomeomorph_marking` 在 d+1 代入同一个 rootMap/finite marking，保留所有原 root tube-boundary markings。不存在“一律一张不同的最终 homeomorphism”。

## PASS 18：退化情形

- **Parameter depth zero：** 根唯一且 actPath/stdPath_0=id，actualTubes_0=stdTubes_0=univ，故参数点不可能在 D=0 逃逸。theorems 的 D=0 公式带显式 `x∉A0` 前提，不会被误用于 outer torus；实际 outer proof 正确取 D=1。
- **Root depth zero：** root tube_0 是整个 coattaching solid torus，非整个 BoundarySphere。attaching torus 与 coface 的 seam 属于 root tube_0，不能统一声称整个 attach 在 D=0 外；本包完整 attach 的 membership/fixing 统一使用 D=1，避免此错误。
- **零 kink-count / leaves / 空层：** 所有较深 Vertex 量词仍在原有限 Fin 域上，未增加正分支假设。单个 leaf 的 marking 对下层排除由真实 finite law 证明；若某整层为空，后层也空，A/S tubes 为空，residual sets 为空，exteriors 是整个相应空间。support 此后逐点使所有 finite maps 稳定，所以最终映射为某个已经有限构造的 homeomorphism，无额外极限问题。
- **Generic 极端集：** 若 residual 集等于整个空间，相应 exterior 为空，定义只处理该空 subtype；若某 A_D 为空，则同层 image 强迫 S_D 为空，后续 support 全域生效。generic 定理没有偷偷需要 residual 非空、分支无限或 escape 的统一深度。

## 既有严格门禁与作者记录

读取的 `ComplementGate.lean.txt` 遍历全部两 owned modules 的 declarations，包含 private/internal 名称；对非 standard-three axiom dependency、owned axiom、unsafe、partial 或 implementedBy 抛错，并要求每个 module 审计非空。已有输出：

| module | declarations |
|---|---:|
| ExteriorStabilization | 67 |
| DesignComplement | 70 |
| 合计 | **137** |

`#check` 实际输出 generic 与 actual/root terminals 的完整类型，final actual/root theorems 只保留原 `T : LevelTree` 与具体点/escape/marking 参数，没有未供给的 geometric input。12 个 terminal declarations 的 `#print axioms` 输出均为 `propext`、`Classical.choice`、`Quot.sound`。receipt 报告官方 Lean 4.35.0 两源码编译成功且日志为空，严格 gate 成功；本次核对其代码逻辑与已有输出，不重跑、不重新认证对象绑定。

三个 failed-shortcut controls 是作者防误用的失败尝试。本报告不从编译失败推导数学反例。

## MISSING / 仍不能从本包推出

以下是结论的边界，不是本次已宣称目标的缺陷：

1. **MISSING-RESIDUAL-EXTENSION：** 未在 actualEnds/rootActualEnds 上定义 map，也未证明任何跨 residual 集的连续延拓或包含 residual 集的全局 homeomorphism。现有补空间 map 的点值 eventual stabilization 不等于这些延拓。
2. **MISSING-NULLITY-CONTROL：** 未证明 residual components 是点、diameter decay、统一收缩、残余集上的收敛、六阶段/τ-control、controlled reembedding 或 smoothness。证明补空间 map 不需要这些，因此不能反过来声称已获得。
3. **MISSING-4D-PRODUCT：** 原对象是 root 三维 boundary coattaching design 的补空间；本包未给出整个四维 nested handle residual 的识别、兼容四维延拓、proper h-cobordism product、relative exchange 或新的 handle cancellation。
4. **MISSING-RECOGNITION：** 不推出任意 Casson-handle standardness、CH/Whitney/DET 或 Poincaré。
5. **MISSING-NEW-RUNTIME-CERTIFICATION：** 未进行本次 fresh build、gate replay 或 source–object–environment binding/hash 重审。既有 author records 与先前有限深度 PASS 按任务授权作为输入保留。

**接受建议：** 接受为原实际 signed finite-branching LevelTree 的真正无限层 residual-complement homeomorphism 里程碑，且完整外 attaching solid torus、parameter/root markings 与 coface compatibility 都属于这同一个最终映射。后续使用时必须保留“补空间”这一 domain/codomain 限定。

