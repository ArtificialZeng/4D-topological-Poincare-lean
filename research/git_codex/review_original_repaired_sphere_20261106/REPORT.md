# 原始 repaired sphere ledger 独立有界源码审查

结论：**PASS — INDEPENDENT_BOUNDED_SOURCE_SEMANTICS**。本次未发现要求修改这 20 个数学模块的具体语义缺陷。通过的是“从原始 `T/hT/w` 实际供应修复球面及其原标记、单位交点和群标签账本”这一包；**完整四维拓扑庞加莱原题仍未完成**。

审查时间：2026-11-06T00:45:14.699454+00:00。审查者：`/root/review_original_repaired_sphere_20261106`。授权：`/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-ORIGINAL-REPAIRED-SPHERE-LEDGER-20261106/independent_review_sublease.json`，委派 Git `5bb7f26aff4e35cd292b702cf4e80a5c139966f5`。我只写本目录的 `REPORT.md` 和 `REVIEW.json`，未改证明、环境或 Git，未启动编译器或其他模型。

## 实际原始应用

`OriginalRepairedSphereCore.lean:129` 从 `actual_original_group_label_ledger T hT w` 一次取得原有 `F/g/OriginalImmersionWitness` 及全部自横截、三重点、有限性、方向和旧 Ready 字段，再以同一组见证调用 FromWitness。新原始 target 没有把成功修复、一般位置、所需内部性或所需保护集作为额外输入。

FromWitness 从同一完整见证提取 g 的光滑性、真实扩大闭盘上的微分单射以及内部性；cap 的内部性来自旧 Ready；原始环带属于实际 marked chart 的结论由 `incoming_marked_chart_annulus` 给出。正半径来自既有实际 outerRadius。随后实际 selected-sphere interior producer 用同一帽盘/图卡和球面紧性产生较小正半径，未假定新球面已经内部。

我逐项比较新旧 `Original...Ready` 和 `NormalizedRealized...`：在还原定义名称及最终 family 名称后，定义体完全相同。归一化和原始 Core 的 `Exists.imp` / 保留左合取的映射只更换末端 family，保留同一 `F/g/cap/d0/a`、原 normalization/realization、标记、profile、图卡、半径和其余旧字段。

## 参数与新修复的边界

新旧 selected/protected family 的逐字差异只在指定位置添加 `nu > 0`、`nu < etaSign`、小球内全部源点的内部性，以及附加的修复子句。**原来 `forall v : ball 0 etaSign` 未缩小，零参数仍保留**。仅新修复要求 `v ∈ ball 0 nu` 且 `v ≠ 0`。Adapter 仅在这个分支应用旧物理交点单射；没有把零参数当作具有该单射性。

新修复对每个所选非零 v 单独存在。没有证明选择出的 `v ↦ S′/H` 随 v 联合连续；旧族自身的联合连续性继续保留。这个区别是本包结论的边界，不是目标内部的缺陷。

## 真正的几何与标记供应

| 项目 | 独立源码核对结果 |
|---|---|
| 整个修复球面 | 实际 supplier 调用既有 selected-sphere self-cleaning producer，得到光滑、微分单射、内部的 S′、原生微分意义的自横截，以及**整个球面**所有非对角同像源对的有限性。所检查的 direct producer 真正将所有全局自交源对定位到受控平面盘，结论不是只覆盖某个局部图。 |
| H 的原交点 | 对每个时间、球面源点和原完整闭源盘点，`H(t,p)=g(y)` 当且仅当 `(p,y)` 是同一个原 E 的值。原混合足点周围的开集全时固定，并且 H 全时落在内部。 |
| E′ | IncidenceCore 构造保持 subtype `.val` 的等价，再与原 E 合成。得到的是原**源坐标逐点完全相同**，并非只证明物理像相同。 |
| 微分、系数、单位交点 | 固定开邻域给出真正的相等芽及 `mfderiv_eq`；原生第二方向差导数和同一方向系数沿这些等式转移。单位交点原生满射由原单位 singleton 条件实际推出。 |
| 原群标签 | WhiskerCore 用同一 base、同一 source feet、实际固定 tracks 调用 tracked-whisker 定理。需要的单连通性来自球面和源闭盘，不新增 ambient 单连通假设。Supplier 保留同一个旧 L、`L none=1`、配对相等与实际 Finsupp 符号和，并对每个实现旧标签的 L、任意新源路径给出运输。 |
| 旧 consumer | forget 仅舍弃新增字段，返回旧 Ready / 旧 Pair。没有选择另一组无关原始见证替代。 |

## 原始完整 literal

`OriginalRepairedSphereMain.lean:111` 的完整 inline theorem body 与 `originalRepairedSpherePairLiteralTarget` 的定义体逐字一致。`OriginalRepairedSphereLiteral.lean:654` 通过展开本包 target/Ready/normalization/family、真实 repaired property、原生自横截和标签子句，再展开相应定义辅助项，给出定义性等价。

我检查了新增 literal 子树：它展开了原生差导数、全部有限 self-pairs、全时精确交点、E′ 坐标、芽/系数/单位条件和 SAME L 路径运输；原标记边界、实心环面、placement 和 unit-plane 等后续字段没有被删除。这是当前原始包的 literal，不是全盘原题已经完成的证明。

## 审查范围与编译证据的区分

审查对象是 source 下全部 20 个数学模块，排除独立 author gate 文件 `AuditOriginalRepairedSphere.lean`。全部模块名称、最终 SHA256、成功作者回执、快照、日志与 olean 绑定见 `REVIEW.json`。最终核对：**20/20** 当前源码等于成功作者编译快照，回执中的日志及 olean 哈希与现有字节一致，20 个对应最终日志均无 warning。

这是我对已有作者证据的读取核实，**不是我另行独立编译**，也不是对 author Audit、整个依赖闭包或全库的再次验收。20 个新源码中未发现 `sorry/admit/sorryAx` 或新的 `axiom/opaque` 声明；完整公理/闭包门禁仍应按作者 gate 的独立记录表述。

除新模块外，本次针对性读了 selected-sphere self-cleaning 的 Target/Core/Main、实际小半径内部性、native coefficient germ、tracked-whisker/原标签 clause、旧原始 group-label Core、原 marked chart annulus，以及完整原始 immersion/cap witness 的必要字段。其文件与哈希记录在 JSON。本次没有重新审完这些 direct providers 的所有祖先，更没有重做历史环境/缓存认证。

## 必须保留的未证明边界

- S′ 自横截且 self-pairs 有限，不等于 S′ 嵌入，也不等于没有三重点。
- 当前 H 是带指定性质的连续同伦；没有声明全时浸入、正则同伦或 ambient isotopy。
- 逐参数修复的存在性不等于修复选择的联合连续性。
- 物理 Whitney 弧/圈/嵌入盘、规定 Whitney 标架零障碍、DET、无限 Casson 标准性与受控收缩、实际带标记柄消去、同一 W 乘积及完整原题，不因本包通过而宣告完成。

在上述边界内，没有发现阻止后续精确 consumer 使用本包作者编译候选的源码缺陷。
