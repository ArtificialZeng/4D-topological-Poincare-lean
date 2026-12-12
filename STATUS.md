# 四维拓扑庞加莱 Lean 形式化：当前状态

> **当前状态（2026-12-08）：100% 无条件证明完成并通过独立净室根闸门（`ROOT READY`）。**  
> 本状态文档已与 [`README.md`](README.md) 及 [`README_zh-CN.md`](README_zh-CN.md) 同步。

## 最终验证结论（`poincare4d_modern/`，第二代现代 BKKPR 架构）

Freedman 四维**拓扑**庞加莱定理的精确冻结原陈述（见 [`problem.md`](problem.md)）已在 **Lean 4.35.0 + Mathlib4** 下完成**零假设、零 `sorry`、零 `admit`、零自定义公理**的完整机器验证形式化：

```lean
theorem poincare_4d_topological
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  poincare_4d_topological_of_one_pillar_hP1A_SwarmV15
    Poincare4DModern.Core.swFinal99B_hP1A_v3_uncond
    h
```

| 核验项 | 独立净室根闸门实测值 |
| :--- | :--- |
| **根定理全名** | `Poincare4DModern.Final.poincare_4d_topological` |
| **根定理源文件** | [`poincare4d_modern/Poincare4DModern/Final/Poincare4DTopological.lean`](poincare4d_modern/Poincare4DModern/Final/Poincare4DTopological.lean)（`38` 行，`1,534 B`，SHA-256 `28b2d59035fa66a1a3a5531a98d2c6c3be5aea59b4ec5a3cc08f08c5538ddd6d`） |
| **Lean / Mathlib4 版本** | `leanprover/lean4:v4.35.0`；Mathlib4 `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| **精确非 Mathlib 传递源码闭包** | **4,608** 个 `.lean` 文件（共 **2,287,059** 行 Lean 代码，见 [`ROOT_BUILD_ORDER.txt`](poincare4d_modern/coord_lead/W2/ROOT_BUILD_ORDER.txt) 与 [`ROOT_CLOSURE_MANIFEST.txt`](poincare4d_modern/coord_lead/W2/ROOT_CLOSURE_MANIFEST.txt)） |
| **四步静态包络链（`SwFinal_99B`）闭合进度** | **`4 / 4` 步 / `50 / 50` 字段**无条件闭合（`Step0Uncond4D`、`Step1Uncond4D`、`Step2Uncond4D`、`Step3Uncond4D` → `SwFinal_99C_Closer4D.swFinal99B_hP1A_v3_uncond`） |
| **内核常量全图遍历（`walk_root`）** | **`visited = 151,778`**，`unknown = 0 []`，`unsafe_or_partial = 0 []`，`sorryAx_reached = false` |
| **依赖公理集合** | **`[propext, Classical.choice, Quot.sound]`**（严格仅 Lean 三条标准公理） |
| **纯零 Overlay 新鲜度与禁用词审计** | `MISSING_SRC = 0`，`BANNED = []`，`SRC_STALE = 0`，`DAG_STALE = 0`，`EXIT = 0` |
| **独立审计记录** | [`CLAUDE_GATE_RESULTS.md`](poincare4d_modern/coord_lead/W2/CLAUDE_GATE_RESULTS.md)、[`PRE_ROOT_BRIDGE_AUDIT.md`](poincare4d_modern/coord_lead/W2/PRE_ROOT_BRIDGE_AUDIT.md)、[`SWARM_STATE.md`](poincare4d_modern/coord_lead/W2/SWARM_STATE.md) |
| **一键净室复现脚本** | 根目录 [`./verify_poincare4d.sh`](verify_poincare4d.sh)（支持 `--audit-only` / 全量净室重编 / `--gate-only`） |
| **外部榜单提交状态** | 证明已在仓库公开并完成独立净室根闸门验证；截至 2026-12-08 检查，`https://lean-lang.org/eval/problems/poincare_4d_topological/` 对应的官方提交服务 `lean-eval-submission-server.lean-eval.workers.dev` 显示 `production intake is currently disabled.`，尚未向该外部榜单系统提交 |

---

## 历史归档：第一代探索阶段状态记录（2026 年 10 月，已由上述 2026-12-08 完整证明取代）

> 以下保留 2026 年 10 月第一代探索阶段（`stable435/`、`formal435/`、`research/`）的历史进度日志以供溯源；其中“完整原题尚未完成”等表述仅代表当时历史节点的状态，已被上方 2026-12-08 `poincare4d_modern/` 的最终无条件完成状态完全取代。

**原穿孔空间与 ℝ⁴ 的 proper 同伦等价已证明并独立复核。** 在原题的拓扑流形与同伦球面假设下，对任意指定点 p，实际构造 M\{p} 与 ℝ⁴ 的双向 proper 连续映射，以及两条在完整时间柱体上 proper 的逆同伦；没有另加识别、领圈或相对同伦假设。作者统一重编11源、查询62项声明；新增6源/39项独立重编复核通过，前5源亦已分组独审。均为官方 Lean 4.35.0、零源码诊断、仅标准三公理。旧库对象按哈希复用，未作全传递重建或完整4.36迁移。见 [终点源码](research/parallel_codex/proper_recognition/round2/ActualProperEquivalence.lean)、[独立复核](research/parallel_codex/proper_equivalence_peer_review/REPORT.md)。完整原题尚未完成、未提交。

**两路独立 Codex CLI 继续运行并同步。** Casson 路正在同一个真实显式填充商上攻完整附着实心环面对；proper 路在上述已证结果之后推进 Freedman 的实际五维 W 构造及两端 proper 同伦等价。根协调已审成果、无穷远控制与独立验收。实际会话、轮次和任务见 `research/parallel_codex/coordination.json`。proper 同伦等价不作为同胚或 h-cobordism 乘积定理的替代。

**连续填充到实际清盘及弱 Whitney 变形已接通**：给定原始 stationary 边界带及原曲面的正规浸入数据，同一张最终盘的真实入口/出口、完整内部清盘、原边界全部纤维与源 germ 保留，已实际消费成 BoundaryData 和整个 moving 源上的弱连续变形，终态交集有精确删除公式。九源官方 Lean 4.35.0 统一重编零诊断，17项公开公理查询仅标准三公理，分组独立2+2+5源复核全部通过。stationary 正则变形链与 moving 弱连续变形的范围不同；任意原始边界数据、多盘与一般环境、完整 DET/Casson 标准性及原题仍未完成、未提交。见 [本轮实际终端报告](research/whitney_exit/REPORT.md)。具体 raw band 非空实例现已通过作者与独立复核，整源21项公开声明仅标准三公理；其内盘原本无交，只计输入可实现性，不计一般清盘证明。

**同一张盘的整个内部普通位置及参数运输已真正接通**：从连续填充、光滑单射浸入边界及实际 stationary 边界带或整边界不交的外部成员出发，构造同一张最终盘，整个开半盘的外部交点有限、横截、避开自身异常集且外部源纤维唯一，并实际传输全部性质到单位圆盘内部。嵌套捕获和位置调整的修改区域/误差协调缺口已关闭，不再限于指定紧核。六新源在官方 Lean 4.35.0 重新编译零诊断，8主声明及19结构生成声明共27项公理检查仅标准三公理；分组独立重编和语义复核全通过。见 [最新报告](research/whitney_filling_position/WHOLE_INTERIOR_REPORT.md)。原始边界几何、实际清盘出口、原曲面有限正规双点、多盘保护、DET/Casson标准性及原题仍未完成，未提交。沿直径相交的moving sheet未自动纳入当前外部族。下一直接目标见 [出口规格](research/whitney_filling_position/NEXT_EXIT_SPEC.md)。以下为历史快照，以上方最新范围为准。

**连续填充到同一张普通位置半盘的构造已接通，并完成十源联合验证**：从连续填充和给定光滑边界模型出发，构造全闭半盘浸入、有限自身异常集、指定紧核 K 上两侧普通的有限外部交点，并对同一张盘实际完成有限角点参数运输。清盘前全内部交点捕获及其小扰动稳定性也已分别证明。本轮10源在官方 Lean 4.35.0 重新编译零诊断，全部22项公开声明仅标准三公理；根消费者、捕获、曲线避让和普通位置各有明确范围的独立检查。详见 [本轮报告](research/whitney_filling_position/REPORT.md)。稳定捕获给出的较小修改域与误差预算尚需接入同一次普通位置构造，不能把两个存在性结果当成同一张盘。原始边界几何、完整 DET/Casson 标准性和最终识别仍未闭合，原题未完成、未提交；本轮未验证4.36。整体工作量粗估10%–20%（中点15%），独立完成全部目标的主观信心5%–10%。以下段落保留历史范围，未完成事项以上方最新记录为准。

**圆盘—半圆盘的有限角点参数桥已真正消费**：已构造全平面连续、除两个角点外光滑的显式参数，证明闭盘同胚、开内部/整边界像和非角点导数单射，并实际传输有限异常集、全闭盘纤维唯一性及清盘输入。最新 `ParameterizedClearingBoundaryData` 从清盘后的真实输出接到完整弱 Whitney 操作，删去了此前两个未证明的参数图像前提。参数6源统一 fresh 编译零诊断，全部58项公开声明仅标准三公理；Map/all33及3个消费者/all8另有独立检查。清盘整弧传输1源/all2也已作者及独审通过。精确范围与剩余输入见 `research/whitney_boundary_consumer/PARAMETER_CONSUMER_REPORT.md`。原始几何、一般位置及完整 DET/原题仍未完成，未提交；整体完成度不按新增模块上调。

**真实半盘边界数据已接成完整弱 Whitney 操作**：从原连续 clean 半盘、实际光滑边界 germ 和两张曲面的原始源坐标，构造固定边界邻域、统一法向厚度和整个开放移动源片，随后实际调用 `BoundaryData.exists_move`；盘内原映射逐点保留。旧边界带22源及新3源共25源已全部重新编译，全部130项公开公理查询仅标准三公理；新3源/8项另经独立检查。证据在 `research/whitney_boundary_consumer/evidence_bundle/` 与 `peer_review/`。后续清盘边界传输及单位盘到半盘参数桥现已完成，以上方最新记录为准。原始几何输入、任意环境推广和弱操作的新自交记录仍未闭合；原题未完成，未提交。

**Claude 已参与实际协作，角点接口审查已完成两轮勘误**：保留现有“直径＋上半圆”的有角源模型；光滑单位圆参数化的障碍不否定已有边界带构造。审查与反审记录见 `research/claude_coordination/status.json` 和 `research/corner_boundary_consumer_audit/REPORT.md`。新相对光滑化保留闭角点集附近的完整映射 germ；实际双 cutoff 扰动只在光滑区改变映射，新分离定理给所有足够小参数统一的相异同像点距离下界。三个完整源、三项公开公理查询通过官方 Lean 4.35.0 作者验证；光滑化、扰动、通用分离及最后组合消费者均已独审 PASS。原几何的边界 germ、整开盘交点捕获和初始受保护三重交排除仍未构造。

**紧核心上的两侧普通交点已构造并独立复核**：`TwoSidedOrdinaryPosition.exists_relative_two_sided_ordinary_position` 实际构造同一张最终盘，保整闭盘浸入与自横截、紧核心 K 上有限外部横截交点，并使每个交点在整闭盘和该固定 proper 外部曲面的整个源中各有唯一原像。通过新通用 proper 多值像有限性定理，实际提取统一紧目标区域中的有限坏点并由小扰动避开；此前盘侧性质由已证统一 C¹ 阈值保住。完整源与两项公开公理查询经官方 Lean 4.35.0 作者及独立检查通过。结论不包含跨外部曲面索引的联合纤维唯一性；K 外开盘覆盖、原保护区混合避让、Whitney 角点和完整边界领口仍须证明。详见 `research/core_reembedding/TWO_SIDED_ORDINARY_POSITION_REPORT.md`。

**当前优先级：可独立复用、面向 Mathlib 的核心基础**。`research/mathlib_foundations/` 现有十一组 Mathlib-only 基础、32 项公开声明，另有 1 项闭盘应用；同一份 13 源（含统一导入）在官方 Lean 4.35.0 与隔离 Mathlib 版本使用的 4.36.0-rc1 完整编译，全部零诊断，两版各 33 项公开公理查询仅标准三公理。新增 proper 浸入在紧目标区域的多值像有限性已独立复核并被两侧普通位置构造实际消费。新增允许受保护非光滑区域的统一自交分离定理已被实际 cutoff 扰动消费。统一证据见该目录 `verification-435-relative/`、`verification-436-relative/`。尚未提交或合入 Mathlib；原题仍未完成。整体粗估仍为 10%–20%，不因模块泛化或数量增加而上调。

**整闭盘的相对自身位置已通过作者和独立复核**：`FiniteWhitneySelfPosition.exists_relative_finite_self_position` 实际构造自横截浸入、有限异常集以及异常集外的全盘纤维唯一性，保持保护区 germ；两个整源及 13 项公开公理查询通过。该结论仍要求保护区内的源点对原先已横截，且尚未在同一个定理中保留与外部有限曲面片的一般位置；完整初始 Whitney 盘和 Lemma 3.1 仍未闭合。

**连续初始填充的相对光滑化、浸入化与有限曲面片一般位置已闭合（研究分支）**：`ContinuousWhitneyFilling.exists_relative_patch_filling_homotopy` 从欧氏图内的实际连续填充出发，只要求保护区域已有光滑浸入数据，构造任意小的光滑浸入替代、指定紧核心与有限曲面片的有限横截交点，以及保持保护区域 germ 的连续同伦。修改支撑由证明构造。四源官方 Lean 4.35.0 整源无诊断，20 项公开声明公理查询只含标准三公理，见 `research/core_reembedding/whitney-filling-progress.json`；独立完整源码复核也已通过（`research/relative_whitney_filling_peer_review/REPORT.md`）。任意 Whitney 圈的初始填充、有限自身双点、一般环境拼接及完整 Lemma 3.1 仍未闭合，原题未完成。

**四维吞并接口 M0 有界审计已完成（2026-10-17）**：原 `local/relativeNewmanAt M 4 2 q` 的空真已由官方 Lean 4.35.0 机检确认；参考依赖 113 个全部成功构建且源未改。弱连通性界与改取二维骨架的 Connell 条件消费者已编译通过，一般位置的两处真实失败由编译器定位。见 `research/m0_engulfing/RESULTS.md`、`verification.json`。仅凭可缩环境的统一加强版另有 Mazur 纸面障碍，尚非 Lean 反例；原题带标准端部的受限吞并仍未证明。四维吞并输入、Casson 相对标准性、完整 DET 和完整原题均未闭合，未提交。

**有限多张带角盘的实际清盘与单个光滑正则同伦已闭合（研究分支）**：`ActualFamilyRegularHomotopy.exists_actual_family_regular_homotopy` 从实际切平面、普通纤维、边界提升和有限盘族一般位置构造清盘，并将有限 Casson 步接成一个联合光滑、全程 proper/浸入、紧支撑的正则同伦；保留指定边界纤维和源 germ。两根源整源无诊断，三项末端查询仅标准公理，见 `research/core_reembedding/smooth-family-progress.json`。一般紧环境、有边界源模型的有限族及单个正则同伦也已独立编译冻结，见 `research/manifold_arc_realization/verification-manifold-endpoints.json`。初始任意 Whitney 盘、完整边界 collar、完整 Lemma 3.1、Casson 标准性与 DET 仍未闭合。以下较早段落是历史记录。


**整张光滑浸入盘的有限实际清盘已闭合（欧氏环境）**：`FiniteActualDiskClearing.exists_finite_clearing` 从实际有限内部交点、原曲面的 proper 正规浸入和逐点真实端点几何，构造有限条紧支撑 proper 光滑正则同伦，终态与整张盘的内部不相交，指定的完整边界原像全过程固定，并保留正规双点条件。每一步的退出弧、盘半平面坐标、实际变形和交点严格减少均由证明构造，没有把“可清盘”放进输入。官方 Lean 4.35.0 整源无诊断，六项末端公理查询只含标准三公理（`research/core_reembedding/finite-actual-disk-progress.json`）。当前正在从实际导数横截与边界 lift 构造入口端点数据，并接一般环境流形与多张盘之间的保护。现有有限定理仍要求盘全局光滑，尚未覆盖任意带角 Whitney 盘；完整 Lemma 3.1、DET 和原题未完成。


**同一个实际 Casson 变形已同时完成整盘交点删除和正规浸入保持**：`ActualNormalDiskClearing.exists_actual_normal_disk_clearing` 从实际 clean 弧和真实辅助盘半平面源坐标，构造紧支撑 proper 正则同伦。其同一个终态具有精确的整盘交点删除公式、有限正规双点数据和完整正规像图册；原起点像完全消失，包含该点的任意有限盘交点集合严格减少。`FiniteObstacleExitArc.exists_finite_avoiding_exit_arc` 另已从任意盘内点、任意圆周终点和任意有限障碍集，构造全局光滑单射正则退出弧并证明真实边界横截性。两源官方 Lean 4.35.0 整源无诊断、两项末端查询仅标准三公理（`research/core_reembedding/actual-normal-disk-progress.json`）。正在连接实际浸入盘的有限障碍与半平面源图；尚未证明一般 Whitney 数据的有限清盘、Casson 标准性、DET 或原题。

**真实 clean 退出弧的 Casson 操作与正规浸入保持已接成一个定理**：`ActualNormalCassonMove.exists_actual_normal_casson_move` 从实际欧氏退出弧、原曲面的端点纤维及 proper 光滑浸入，构造环境图、源重参、半径、远处曲面排除和整个源上的紧支撑正则同伦；保留全部旧纤维、产生恰好两个新横截双点，并构造终态的有限异常集和完整正规像图册。两个新双点在目标中的像确实不同，且各自原先两点的像不同，已另有证明。官方 Lean 4.35.0 整源无诊断、两项末端公理查询仅标准三公理（`research/core_reembedding/actual-normal-casson-progress.json`）。尚缺一般 Whitney 盘的 clean 弧选择、整盘其他分支的排除与清除、一般环境流形及有限清盘；本结果不是完整 Lemma 3.1 或 DET。

**真实欧氏退出弧已产生整源 Casson 变形**：`ActualArcCassonTransport.exists_actual_whole_arc_family` 从实际弧、两端曲面微分与边界曲线匹配，构造同一个环境坐标、源重参、半径和完整运动范围，再拼成整个原曲面的紧支撑光滑正则同伦；不假设目标坐标或完整轨迹可容纳。该源官方 Lean 4.35.0 整源无诊断，四个末端公理查询仅标准三公理（`research/clean_arc_realization/evidence-actual-transport/verification.json`）。远处曲面与整张辅助盘的排除、一般环境流形及有限清盘仍未完成。

**可任意缩小的 Casson 移动已证明，并接回整源正规图**：新模型的横向支撑半径为 `4r`、纵向越过退出端的长度为 `r²`；联合光滑、全过程浸入、恰好两个符号相反的新横截交点、辅助盘条带的清除均已证明。在实际两片源坐标和完整原像控制下，还证明整个原曲面的精确纤维分类、辅助盘交点删除，并实际构造补空间定理所需的新双点正规坐标。三个源文件官方 Lean 4.35.0 整源无诊断，九项末端公理查询仅标准三公理（`research/core_reembedding/straight-arc-casson-progress.json`）。真实 Euclidean 整弧坐标和半径选择正在接入，任意流形、干净退出弧选择及有限清盘尚未闭合。

**实际 Whitney 盘的相对一般位置已证明**：`WhitneyGeneralPosition.exists_relative_regular_general_position` 由已有欧氏浸入盘、紧支撑截断及 proper 另一曲面，构造全过程保持浸入的联合光滑同伦；指定紧平台内终态交点有限且全部横截，截断为零处逐点固定。有限性、横截性与全程浸入均由证明导出；官方 Lean 4.35.0 整源无诊断，两项末端公理查询仅标准三公理（`research/core_reembedding/whitney-general-position-progress.json`）。任意环境流形的有限坐标拼接、原始 Whitney 盘构造与有限清盘仍未完成。

**实际横截几何对偶的补空间定理已去除正规坐标假设**：`TransverseDualSeed.complement_bijective_of_transverse_dual` 从 proper 曲面的实际普通／横截双点微分数据、有限异常集及唯一横截交点的对偶球，推出实际补空间包含映射的基本群同构；完整正规图和对偶球法向盘片均在证明中构造。四源官方 Lean 4.35.0 整源无诊断、十五项公开声明公理检查通过（`research/core_normal_immersion_atlas/verification-transverse.json`）。Casson 新双点已接到同一微分数据接口（`transported-double-progress.json`）。仍需从代数对偶通过有限几何操作构造这样的几何对偶。

**Casson 变形已接到任意实际源／环境坐标**：`TransportedMarkedCasson.exists_whole_clearing_move_with_fibers` 从整片匹配的实际微分同胚坐标构造整个源上的联合光滑正则同伦，证明紧支撑、辅助盘内部清除、最终全部纤维分类，以及每个时刻和整个紧时间同伦的 proper 性。两个源文件在官方 Lean 4.35.0 整源无诊断通过，四项终端公理查询仅标准三公理（`transported-marked-progress.json`）。任意退出弧的两端整片匹配与远处曲面排除仍需构造；不能据此称一般 Casson 操作完成。

**有限弱 Whitney 消交已接到实际补集基本群定理**：`WeakWhitneyComplement.complement_bijective_of_cleared_whitney_disks` 从有限个已清除内部交点的 Whitney 盘及其边界正规邻域，实际构造几何对偶球，再推出补空间包含映射的基本群同构。内部允许奇点和法向退化，完整保留指定法向盘；不假设全盘非零标架或最终几何对偶球。五个源文件在官方 Lean 4.35.0 整源无诊断通过，六项终端公理查询仅标准三公理，记录在 `research/core_reembedding/weak-whitney-progress.json`。真正未闭合的是：从任意配对交点构造这些边界邻域，并以有限 Casson 变形清除 Whitney 盘内部的交点。尚非完整 Lemma 3.1、DET 或原题。

**几何对偶子情形的全局基本群定理已证明**：`NormalImmersionComplement.complement_bijective_of_geometric_dual` 从连通无边源、有限异常原像、闭像、实际普通／双重点正规坐标，以及一处真实几何对偶球的完整法向盘片，推出实际补空间包含映射的基本群同构。没有假设零伦、长法向管、满射或核结论；像可以非紧。官方 Lean 4.35.0 整源无诊断通过，三项终端公理查询仅标准三公理，记录在 `research/core_complement_meridians/normal-immersion-progress.json`。带边界接入、从微分浸入条件导出正规图，以及代数对偶经有限 Casson 操作和弱 Whitney 消交变为几何对偶，仍待证明。

**完整原题的 Lean 形式化尚未完成，未提交。** 当前已验证的是其辅助工程，
不能据此宣称 `poincare_4d_topological` 已完成。

**基本群的全局核论证已闭合**：`FiniteNormalChartKernel.complement_bijective_of_local_nullity` 从紧致闭曲面集合的正规坐标基与局部子午线零伦，推出实际补空间包含映射的基本群同构。新图加入后扩大重叠区的满射及零伦均已证明，没有把全局核当作前提。官方 Lean 4.35.0 整源无诊断、四项终端公理查询通过；一般浸入曲面从单个几何对偶球导出全部局部零伦仍在证明。

**带边界标记的 Casson 局部操作已证明**：`MarkedCassonMove.lean` 给出真实闭圆盘、初始横截交点、全时光滑浸入、固定整条边界弧、实际退出弧、紧支撑及恰好两个符号相反的新自交。末态整张盘与整个源曲面的交集精确等于固定负分支边界弧；两新自交在弧外。五个根源文件在官方 Lean 4.35.0 无诊断通过，十一项终端公理查询仅标准三公理。整张盘进入实际核心图的范围估计也已证明；任意弧的实现与全局有限归纳待证。

**嵌入圆盘的补空间基本群基例已闭合**：`TubularDiskComplement.lean::TubularDisk.inclusion_bijective` 从真实整套管状坐标与几何对偶球推出实际包含映射的基本群同构。没有把满射、核、连通性或零伦当作结论假设；两源文件及十四项公理查询通过。正将有限坐标邻域和紧致回路的论证接到一般有自交的曲面。原题、DET、§10 仍未闭合。

**整张连通曲面的 Whitney 消交已证明**：`research/core_reembedding/ConnectedWhitneyMove.lean::exists_whole_connected_whitney_move` 给出整个源平面上的联合光滑正则同伦，全时保持浸入、一个源紧集外不变、终态闭嵌入。完整邻域的所有几何条件已对实际整张曲面证明；没有另加“没有第三张曲面”的假设。最终厚化源码冻结后重新整编 Lean 4.35.0，无诊断通过，六项终端公理查询仅标准三公理（`actual-whitney-progress.json`）。这是显式连通 finger 模型；补空间基本群改善、Mitosis、DET 与原题仍未完成。当前直接处理辅助圆盘的交点推出、几何对偶球对子午线的零伦、补空间映射的基本群核。

**实际粘合模型已被消费**：现有带符号闭管粘合商已真实闭嵌入连通 finger 的自交邻域，完整两管和两张核心盘均有逐点公式；实际环境比较的导数行列式为 `32 * |y| > 0`。另已证明自由图与整个旧核心相交的精确判据，用于排除拼接后的额外交点。四源整编无诊断、十二项终端公理查询通过，记录在 `research/core_reembedding/connected-plumbing-progress.json`。下一步是整个旧核心上的相对变形与 Whitney 边界标架/邻域；全局重新嵌入仍未完成。

**最新连通核心构造**：已证明同一张连通圆盘上的实际光滑浸入变形、全部自交的精确判据及两交点相反的导数行列式，并构造内部避开整张浸入像的嵌入 Whitney 圆盘。`ConnectedFingerModel.lean` 与 `ConnectedWhitneyDisk.lean` 均在官方 Lean 4.35.0 整源无诊断编译通过，九项终端公理查询仅标准三公理（`research/core_reembedding/connected-progress.json`）。初态全空间光滑拉直也已证明，正接固定边界的实际核心变形，并核对 Whitney 边界标架。尚未关闭 Mitosis、DET 或原题。

**有限塔的实际消去已接通**：`research/core_reference_cancellation/FiniteSingleCancellation.lean` 的 `cancellationBall` 已将一个真实单自交父柄、沿显式完整生成管附上的零自交子柄所成的商空间，同胚到欧氏闭四维球。两种自交符号、全部闭法向盘参数及完整父子附着公式均已保留；Lean 4.35.0 整源无诊断通过，八项终端公理查询仅标准三公理。仍须证明原外侧附着环面的标准标记，才能关闭相对柄消去；本结果也未声称与旧的弱选择管具有相同标架。

**当前核心证明新增**：已为显式 finger 产生的那对交点构造真实嵌入 Whitney 圆盘，证明其完整边界恰在两张曲面上、内部避开两张曲面，并将盘域同胚到闭单位圆盘。源码 `research/core_reembedding/FingerWhitneyDisk.lean` 在 Lean 4.35.0 无诊断编译通过，五项终端公理查询仅标准三公理。它只处理这个明确局部模型；任意 Whitney 圈的盘、标架、全局基本群改善及六到七阶重新嵌入仍未证明。正把该盘接入原有限商空间的真实图中。

**当前执行**：按最新指令停止打包和 Claude 交接，直接证明核心几何。`research/core_reference_cancellation/ReferenceCancellation.lean` 已构造标准 dotted complement 沿完整参考管填入二柄后的实际四维球同胚，保留整个子柄与父空间公式；Lean 4.35.0 编译与七项终端公理查询通过。正将其接到实际单 kink 模型及完整外侧附着标记，并尝试六到七阶的内部相对重新嵌入。Casson 相对标准化仍未证明，不以这些局部结果上调完成度。

**实际消费已接通**：`SingleKinkCancellation.cancellationBall` 已证明实际单 kink 父块沿完整显式管填充后是欧氏闭四维球，涵盖两种符号和任意较小正管半径；整源 Lean 4.35.0 无诊断通过，七项终端公理查询仅标准三公理。仍未证明外侧附着实心环面的标准标记，故只是无标记消去；正接回有限塔并攻相对标记。这不是完整 Casson 标准化。

**最新转向（2026-10-17）**：根据用户与 Claude 再审，停止局部坐标分支扩张，直接审计 Casson 相对标准化与 Theorem 5.1。见 [核心尝试及失败义务](research/core_casson_target/CORE_ATTEMPT.md) 与 [实际模型上的候选目标](research/core_casson_target/CandidateTargets.lean)。目标文件在 Lean 4.35.0 编译通过，含 16 个定义和 1 个全附着参数诊断定理；**目标定义不是目标证明，本轮没有关闭 Casson / Mitosis / Theorem 5.1 深节点**。现有 raw 塔的零标架校准仍缺，不能直接命名为任意 Casson handle。

Claude 咨询已加入复核流程：[逐条反馈](research/claude_guidance_review/RESPONSE_FOR_CLAUDE.md)与[关键路径登记](research/critical-path.json)。新写的显式参数版识别归约已通过独立编译和全部 4 项公理查询，无占位符；它仍是条件定理，识别输入本身尚待证明。原始咨询中的 3 个 `sorry` 仅留在研究区，不进入主线。以下主线数字保持 527 /8834，不把研究分支计入其中。

当前主工程为 [stable435/formal](stable435/formal/README.md)。全部 **527 个本地
模块**及另列的 **41 个最小参考依赖模块**在核实的官方正式版
**Lean 4.35.0** 中实际构建通过（5330 jobs）。
**8834 项传递公理查询**全部通过，仅出现 `propext`、`Classical.choice`、
`Quot.sound`。本地源码、新增参考依赖及本次适配的参考库源码扫描无 `sorry`、`admit`、
新增 `axiom`；构建与核验期间记录的源码哈希均不变。

[统一记录](research/build435stable/main-verification.json)、
[构建日志](research/build435stable/main-build.log)和
[公理日志](research/build435stable/main-axioms.log)保存实际结果。
构建保留 943 条旧式文件导入新模块系统的提示、6 条旧名称弃用提示，
以及参考库 `External/Schoenflies/InitialPair.lean:1056` 的 1 条冗余 tactic 提示；
没有构建错误；公理查询没有警告。14 份参考库源码和两份本地源码的兼容
适配只在隔离副本进行，原参考库受控源码及 `sources/` 未改。

此前 rc3 工程也已统一验证到 133 模块、4462 jobs、2499 项公理查询，
无警告；[记录](research/build435/main-verification.json)保留作历史快照。
之后新增形式化以正式版为基础。

## 当前 checkpoint：527 模块 /8834 项检查

从已交付的 511 快照起，已完成并合入全 ℝ³ 开图、保持整个原闭球参数的环境拉直，以及实际单 kink 父模型到显式标准两足识别商的同胚。最后一项保留全部折回纤维、共同的完整足部参数和整条法向闭盘管，圆周参数精确为原参数减去 3/4。

独立几何补空间的真实极坐标及 `Circle × D³` 识别也已合入。新完成的 `StandardSliceCut` / `StandardSliceCutBall` 给出它的真实切开四维球、全部折回纤维，以及同一坐标下整足部和整条参考管位于实际 S³ 的证明。`StandardCapAttachment` 将整个径向体同胚到圆柱，并把每个球冠附着盘点精确送到 `(1,w)`，包括盘边缘。`SquareThreeSideStraightening` 另以实际环境同胚把方形三边拉直到一个区间，并逐点固定全部复法向参数。

本次累计新增 **16 源 /263 项公开声明**，均经过作者与独立完整源码复核后合入。统一构建 **5330 jobs**；**527 本地模块 + 41 参考模块 /8834 项公理查询**通过，607 项记录哈希不变。实际参考闭包仍为 733 个 qinz 模块与 41 个 PoincareLib 模块，无必要源码或对象缺失。最新证据见[切开球与方形拉直集成](research/build435stable/standard-slice-and-square-integration.json)、[保留全盘标记的径向体坐标集成](research/build435stable/standard-cap-attachment-integration.json)及[统一核验](research/build435stable/main-verification.json)。

此前研究分支尝试把上述坐标组合成保持所有足部和管参数的标准四维球比较；该分支现已停止扩展并按真实状态冻结。长圆柱的全环境延拓与整个平面的球面中心投影图（2 源 /25 项）已完成作者与独立核验并合入。三角形乘圆盘的径向球坐标已直接编译，完整标记运输仍为未通过候选，均未计入主线。原四维流形的受控几何实现、Casson 相对识别及完整四维定理仍未完成，未提交。模块数量不能换算为整体完成百分比。

以下为保留的历史进展记录；其中“尚未完成”等状态以本段与最新机器证据为准。

## 历史记录：493 模块时的真实边界同胚与完整覆盖

[切开边界同胚](stable435/formal/Poincare4D/FoldBoundaryHomeomorph.lean)将实际三球面去掉两个完整足部后的空间，同胚到原物理边界去掉切面后的空间，正反映射都保留原折回映射。边界判据在所有原商空间代表上证明，不限于连接管。

[完整边界覆盖](stable435/formal/Poincare4D/DumbbellBoundaryCover.lean)证明每个实际球边界点都属于原足部远离附着盘的边界、两个原接缝圆，或严格内部时间处的整个管侧面。没有增加覆盖或局部平坦性假设。

5 份源码、52 项公开声明经作者及独立完整源码复核后合入，原 488 份证明体不变。统一验证通过：**493 个本地模块、41 个参考依赖、5296 jobs、8282 项公理查询**，573 项哈希稳定。见[集成记录](research/build435stable/fold-boundary-and-cover-integration.json)。三球面管侧面图及全边界图的最后连接正在核验，全局领圈及原四维识别仍未完成，未提交。

## 此前维护：整管的真实开放延拓与圆柱边界坐标

[显式生成管](stable435/formal/Poincare4D/ExplicitPeriodicTube.lean)现在从更强的存在性定理选择半径，保留原证明已经构造出的开邻域。新的 `ambientTube` 是实际周期族的开放嵌入，覆盖整个闭法向圆盘，并在所有圆周参数和全部闭盘参数上逐点等于同一个 `tube`。原有 25 个接口的类型保留，新增 16 项公开声明；没有增加所需开放延拓或局部可逆性的假设，也没有声称新旧任意选取的半径数值相等。

这项修改先经作者和独立完整源码核验，再在完整源码副本中重新编译全部 47 个受影响模块，所有消费者正文保持不变，25 个旧接口的类型输出逐字一致。8198 项聚合公理检查通过后才迁入主工程并再次统一验证。见[维护记录](research/build435stable/explicit-periodic-tube-margin-integration.json)。历史弱选择源码保存在此前的 486 模块恢复快照中。

[圆柱边界坐标](stable435/formal/Poincare4D/PeriodicCylinderHalfSpace.lean)另外给出任意正半径、任意圆周位置和任意法向边界相位处的真实局部半空间图，整个图定义域满足闭盘成员判据。该源及 21 项公开声明经过作者与独立完整源码验证。该批完成后统一基线为 **487 个本地模块、41 个参考依赖、5290 jobs、8219 项公理查询**，567 项源码及配置哈希稳定，仅标准三公理。

[实际管侧面图](stable435/formal/Poincare4D/PeriodicTubeSideHalfSpace.lean)已合入：任意圆周位置和整个法向边界圆上均有真实环境半空间坐标，整个图定义域中的管成员性由实际开放延拓的单射性及完整闭盘限制公式导出。该源的 11 项公开声明经作者与独立复核后通过主工程验证。最新基线为 **488 个本地模块、41 个参考依赖、5291 jobs、8230 项公理查询**，568 项哈希稳定。见[集成记录](research/build435stable/periodic-tube-side-halfspace-integration.json)。

当前这一图的环境是原 `BoundarySpace`。切开后的 S³ 边界运输、全局双侧领圈、完整 Kirby 标架比较、Casson 实现和相对标准性仍未完成。**完整四维原题仍未完成，未提交。**

## 此前完成：实际端接圆边界图与远离接缝的足部图

[完整并集成员判据](stable435/formal/Poincare4D/CutSeamUnionMembership.lean)在真实开邻域中识别整个 `sphereBall` 的像；[实际接缝图](stable435/formal/Poincare4D/CutSeamEdgeChart.lean)将每个原端接圆上的点送到零，并在整个图定义域内把并集成员性化成法向坐标非负。[实际标记边界](stable435/formal/Poincare4D/CutSeamEdgeBoundary.lean)进一步将同一个 `sphereBoundary` 精确识别为零坐标平面，环境内部识别为严格正半空间，包含完整的图像等式。

[单位球边界图](stable435/formal/Poincare4D/UnitBallHalfSpace.lean)由真实线性等距反射和显式连续平方根变换构造；[足部环境图](stable435/formal/Poincare4D/FootAwayHalfSpace.lean)将其运输到原三球面，在排除整条连接管及另一足部的开邻域中处理所有离开闭附着盘的原足部边界点。整个源上的成员判据均由实际构造证明，没有把所需图册或局部平坦性作为假设。

相对 477 基线新增 9 份源码、97 项公开声明，均经作者及独立完整源码核验。统一结果为 **486 本地模块、41 参考依赖、5289 jobs、8182 项公理查询**，566 项记录哈希稳定，仅标准三公理。见[整体并集集成](research/build435stable/cut-seam-whole-union-integration.json)、[实际半空间图集成](research/build435stable/cut-seam-edge-halfspace-integration.json)及[边界与足部图集成](research/build435stable/cut-seam-boundary-and-foot-away-integration.json)。

原管侧面的开放延拓已通过上方所述的半径选择维护完成。管侧面到切开三球面的边界运输、全局双侧领圈、完整 Kirby 标架比较、原四维流形中的 Casson 实现及相对标准性仍待完成。**完整原题仍未完成，未提交。**

## 此前完成：原连接管的坐标比较、实际邻域定位与边缘参数模型

[完整原管坐标](stable435/formal/Poincare4D/CutTubeHemisphereRead.lean)保留两个端点、两个符号和整个闭复圆盘参数；[三维接缝开图](stable435/formal/Poincare4D/CutSeamSpatialChart.lean)给出真实开嵌入，并在原端盘上逐点一致。[原管比较](stable435/formal/Poincare4D/CutSeamTubeComparison.lean)进一步证明端点附近整条原管与该图逐点相等，并为每个闭盘参数实际产生正时间邻域和所需的源条件。

[足部单侧判据](stable435/formal/Poincare4D/CutSeamRadialSide.lean)从真实变化半径 `r/L` 推出选定足部的成员性恰为 `s ≥ 1/2`。[实际邻域定位](stable435/formal/Poincare4D/CutSeamLocalization.lean)构造同一三球面中的开邻域，排除整个另一足部和所有不需要的管参数，并证明整个 `sphereBall` 像在该邻域内的精确分解。[圆盘边缘参数坐标](stable435/formal/Poincare4D/CutSeamCornerFlat.lean)另给两个真实三维开嵌入，把参数条件 `s ≥ 1/2 或 ‖u+iv‖ ≤ δ` 化成非负半空间坐标，覆盖每个参数圆周点。

相对 469 基线新增 8 份源码、106 项公开声明，均经作者和独立完整源码复核。最新统一验证为 **477 本地模块、41 参考依赖、5280 jobs、8085 项公理查询**；557 项记录哈希不变，仅标准三公理。参考闭包仍为 733 个 qinz 模块与另列的 41 个 PoincareLib 模块，必要源码与对象齐全。见[管坐标与三维图集成](research/build435stable/cut-tube-and-spatial-chart-integration.json)、[单侧判据、比较与定位集成](research/build435stable/cut-seam-side-comparison-localization-integration.json)、[边缘参数模型集成](research/build435stable/cut-seam-corner-flat-integration.json)。

该批次之后，完整并集成员判据、实际端接圆的环境半空间图及边界零平面识别已在上方所述批次完成。全局双侧领圈、完整 Kirby 标记、四维 Casson 实现及相对标准性仍未完成。**原四维定理的 Lean 形式化仍未完成，未提交。**

## 此前完成：实际球边界识别与接缝坐标

[实际球边界](stable435/formal/Poincare4D/DumbbellBoundary.lean)证明原嵌入三维球的环境内部恰为开球像、环境前沿恰为整个二维球面像，并给出保留原参数的边界同胚；[边界分片](stable435/formal/Poincare4D/DumbbellBoundaryPieces.lean)保留原连接管和两个足部的完整边界判据。

[切面领圈公式](stable435/formal/Poincare4D/CutPlaneRoof.lean)计算真实半领圈逆参数及吸收长度。[全端面平面逆图](stable435/formal/Poincare4D/CutFacePlanarChart.lean)证明原平面映射在整个中间端面、所有实横向参数处都有真正局部逆。[径向坐标](stable435/formal/Poincare4D/CutSeamRadialCoordinates.lean)给出实际开放定义域上的全局同胚；[法向坐标](stable435/formal/Poincare4D/CutSeamNormalCoordinates.lean)保留随长度变化的真实半径 `r/L`，证明相应三维坐标映射为开嵌入。

相对 463 基线新增 6 份源码、101 项公开声明，均经作者和独立完整源码复核。最新统一验证为 **469 本地模块、41 参考依赖、5272 jobs、7979 项公理查询**；549 项记录哈希不变，仅标准三公理。实际引用的 qinz 参考闭包为 733 个模块，另有 41 个 PoincareLib 模块，必要源码与对象齐全。见[边界与平面输入集成](research/build435stable/dumbbell-boundary-and-seam-inputs-integration.json)及[径向与法向集成](research/build435stable/cut-seam-radial-and-normal-integration.json)。

这些结果尚未补齐整个并集的环境局部平坦性、全局双侧领圈、带完整标记的 Kirby 比较，或原四维流形中的 Casson 实现与相对标准性。**完整原题仍未完成、未提交；模块数量不能换算为整体完成百分比。** 对沿当前路线独立完成整个形式化的主观信心仍低于 10%，不是统计校准的概率。

## 此前完成：完整实际附着对归一与实际并集的三维球识别

[完整附着参数归一](stable435/formal/Poincare4D/CocoreStandardAttachment.lean)把原 `tubeCutDisk negative w` 逐点送到整个单位圆柱端面 `(1,w)`，保留每一个原复数法向参数及闭盘边缘。它实际复用了参考仓库的平面闭圆盘延拓，经同一立体投影坐标紧化为球面同胚，再延拓为闭球同胚；所有半径、定义域和极点避让条件均由已构造的图册证明，没有增加想要的标准性或同胚假设。

[实际并集的球识别](stable435/formal/Poincare4D/DumbbellBall.lean)据此把原 `JoiningSpace negative` 的完整商拓扑识别为 `[0,3] × Disk negative`，再识别为真实欧氏闭三维球。`dumbbellBall` 给出原两足与连接管的**整个几何并集**（原子空间拓扑）到该球的同胚；`sphereBall` 是同一三球面中的闭嵌入，保留原完整管和足部的参数公式。这一内在三维球识别现已证明。

相对 451 基线新增 12 份源码、230 项公开声明，经作者与独立完整源码复核后合入。统一验证为 **463 本地模块、41 参考依赖、5174 jobs、7878 项公理查询**；543 项记录哈希不变，仅标准三公理，无 `sorry`。当前真正引用的 qinz 参考闭包增至 729 个模块，另有 41 个 PoincareLib 模块，必要源码与对象齐全。见[参考平面延拓实编译审计](research/planar_extension_reuse/REPORT.md)、[实际并集独立复核](research/cocore_standard_attachment_peer_review/REPORT.md)和[最新集成](research/build435stable/actual-dumbbell-ball-integration.json)。

剩余的是这个嵌入球的环境边界局部平坦性、补空间及完整标记的标准位置、Kirby 零标架，以及原四维流形中的 Casson 实现和相对标准性。内在球识别不自动给出这些结论。**原四维拓扑庞加莱定理的 Lean 形式化仍未完成，未提交。**

## 此前完成：实际球面标记与完整余核心的环境球图

[切开四维球](stable435/formal/Poincare4D/CutParentBall.lean)保留原完整余核心、生成管和折回纤维；[球面生成管](stable435/formal/Poincare4D/SphereCutTube.lean)证明整个管位于同一三球面。[实际粘合空间](stable435/formal/Poincare4D/CutDumbbell.lean)与两足及连接管的真实并集同胚，该批尚未识别为三维球，本轮已在 `DumbbellBall` 中补齐。[球面嵌入](stable435/formal/Poincare4D/DumbbellSphere.lean)保留完整端盘参数。

[余核心球](stable435/formal/Poincare4D/CocoreBall.lean)及[环境球图](stable435/formal/Poincare4D/CocoreBallNeighborhood.lean)证明：每一个实际足部是一个完整闭三维球在三球面中的像，同一开放环境图将开球和二维球面分别映到其在整个三球面中的内部及前沿。[附着高度](stable435/formal/Poincare4D/CocoreAttachmentHeight.lean)另证明原端盘的高度函数是全实轴同胚。这些结果保留完整参数，但尚未证明两个足部与连接管的同时标准位置或 Kirby 零标架。

相对 440 基线新增 11 份源码、224 项公开声明，均经作者与独立完整源码复核后合入。统一验证为 **451 本地模块、41 参考依赖、5016 jobs、7648 项公理查询**；531 项记录哈希不变，仅标准三公理，无 `sorry`。参考闭包为 qinz 的 591 个模块和另列的 41 个 PoincareLib 模块，必要源码与对象齐全。见[最新集成](research/build435stable/cocore-ball-neighborhood-integration.json)和[统一验证](research/build435stable/main-verification.json)。

完整原题仍未完成、未提交。2026-10-17 对沿当前路线自主完成整个工程的主观信心仍低于 10%；这不是经过校准的概率，也不涉及已知数学定理是否成立。

## 此前完成：切开模型的实际闭交叉同胚与完整生成管

[半空间领圈](stable435/formal/Poincare4D/HalfOutsideCollar.lean)给出保留完整端口参数的实际同胚。[切开模型比较](stable435/formal/Poincare4D/CutParentCross.lean)据此把实际单 kink 切开空间识别为扩大的闭交叉模型，全部粘合关系及覆盖已证明。[闭交叉到四维球](stable435/formal/Poincare4D/ClosedCrossBall.lean)另行给出显式径向同胚，包含原点连续性和全部边界。[切开生成管](stable435/formal/Poincare4D/CutGeneratorTube.lean)把原完整生成管提升为闭嵌入圆柱，精确保留两端余核心圆盘和全部交集。

本次累计新增 13 份源码、196 项公开声明，经作者与独立完整源码复核后合入，原 427 份证明体不变。统一验证通过：**440 本地模块、41 参考依赖、5005 jobs、7424 项公理查询**；520 项记录哈希不变，仅标准三公理。参考闭包为 qinz 的 591 个模块及另列的 41 个 PoincareLib 模块，必要源码和对象齐全。

该批之后，`CutParentBall` 已完成作者与独立复核，并合入上面所述的 451 模块基线。实际标记的同时标准位置、父 Kirby 零标架、环境 Casson 实现及相对标准性仍未完成。原题最终同胚没有闭合，未提交；无法由模块数量估算整体完成百分比。

## 此前完成：实际余核心、整管切面与切开商空间

[实际余核心](stable435/formal/Poincare4D/ParentCocore.lean)给出单 kink 父模型中完整闭三维积的闭嵌入、精确商映射原像及相对边界。[整管切面](stable435/formal/Poincare4D/GeneratorCocore.lean)证明整个生成圆管恰在原正向圆周参数 3/4 处穿过该余核心，保留完整法向盘公式，并计算实际正向参数导数。[切开商空间](stable435/formal/Poincare4D/CutParent.lean)构造紧 Hausdorff 空间及折回映射，证明折回的全部非平凡纤维恰为同一余核心参数的两份副本。

3 份源码、82 项公开声明经作者及独立复核后合入，原 424 份证明体不变。统一验证为 **427 本地模块、41 参考依赖、4991 jobs、7228 项公理查询**；507 项记录哈希不变，仅标准三公理。见[集成证据](research/build435stable/actual-parent-kirby-bridge-integration.json)。切开空间到闭四维球的同胚、实际 Kirby 标架比较及完整原题仍待完成，未提交。

## 此前完成：完整边界标记的零交数截面与标准 Kirby 参考

[有限修正外标记](stable435/formal/Poincare4D/FiniteCorrectedOuterMark.lean)给出整个闭实心环面的实际整数扭转、法向旋转、中心固定及边界保持。[带标记截面](stable435/formal/Poincare4D/FiniteMarkedField.lean)由连续显式公式构造，保留全部孔邻域及正则零点；[完整边界公式](stable435/formal/Poincare4D/FiniteMarkedPushOff.lean)证明整个推离边界逐点等于上述修正标记，包含零法向参数和闭盘边缘，同时导出实际符号交数为零。

[标准 Kirby 参考](stable435/formal/Poincare4D/StandardKirbyReference.lean)在真实单位三球面中构造标准核心圆、整个闭管及补集坐标，证明常值非零法向平行圆在核心补集中零伦，整数扭转平行圆的原生绕数等于扭转数。实际父模型与此参考模型的比较尚未完成。

本轮 7 源、157 项公开声明通过作者与独立完整源码复核，原 417 份证明体保持不变。统一验证通过：**424 本地模块、41 参考依赖、4988 jobs、7146 项公理查询**；504 项记录哈希不变，仅标准三公理，无 `sorry`。见[外标记集成](research/build435stable/finite-corrected-outer-mark-integration.json)、[标准参考集成](research/build435stable/standard-kirby-reference-integration.json)和[带标记截面集成](research/build435stable/finite-marked-section-integration.json)。这些结果未证明全域光滑或环境同位、父 Kirby 零标架、环境中的 Casson 实现、相对 Casson 标准性或原题最终同胚。完整原题仍未完成，未提交。

## 此前完成：有限修正截面、实际坐标符号与零交数

[有限修正截面](stable435/formal/Poincare4D/FiniteCorrectedField.lean)已由明确公式构造，整个孔邻域保持指定非零法向值；它恰有每个 kink 两个正则零点，实际法向指标等于各 kink 符号和的负两倍。[实际坐标读取](stable435/formal/Poincare4D/ChartReadCount.lean)从真正的坐标图逆映射读取两张曲面的导数，证明任取包含实际交点的物理坐标图，得到的符号计数相同。

[修正推离](stable435/formal/Poincare4D/FiniteCorrectedPushOff.lean)进一步证明该实际映射与原核心盘恰有 `4*n` 个不同几何交点，其符号和为零，整个边界法向绕数为各 kink 符号和的负两倍。其他满足已声明条件的有限正则零计数法向场，其真实边界与该构造边界在整个核心补集中同伦。包含零个 kink 和任意非零复法向参数。

本轮 9 源、137 项公开声明通过作者及独立完整源码复核后分两批合入，原 408 份证明体不变。统一验证通过：**417 本地模块、41 参考依赖、4981 jobs、6989 项公理查询**；497 项记录哈希不变，仅标准三公理，无 `sorry`。见[构造与坐标集成](research/build435stable/finite-correction-chart-read-integration.json)及[实际推离集成](research/build435stable/finite-corrected-push-off-integration.json)。这些结果尚未证明首选标架、环境同位、环境中的 Casson 实现、相对 Casson 标准性或原题最终同胚。完整原题仍未完成，未提交。

## 此前完成：有限模型的实际外围同伦

[实际外围曲线](stable435/formal/Poincare4D/FinitePeripheralHomotopy.lean)现已对任意有限 kink 构造为整个真实核心补集中的闭嵌入圆。非零法向值避开整个核心由完整交点分类推出；同伦全过程保留原外圆参数并处在真实补集中。两个符合条件的有限正则法向场，只要实际计数相等，其真实推离边界就在该补集中同伦，特别包含两个计数都为零的情形；无需共同法向基点，包含零个 kink。

本批 1 源、14 项公开声明通过作者及独立完整源码复核后合入；原 407 份证明体不变。最新统一验证为 **408 本地模块、41 参考依赖、4972 jobs、6852 项公理查询**，488 项记录哈希不变，仅标准三公理。[集成记录](research/build435stable/finite-peripheral-homotopy-integration.json)。本结论不包括补集中同伦的逆分类、环境同位或首选标架。完整原题仍未完成，未提交。

## 此前完成：有限 kink 的完整内部图册定向、交点计数及边界绕数

[真实接缝开图](stable435/formal/Poincare4D/FiniteSeamCharts.lean)包含整个粘合接缝，并与原有限商空间逐点对应。[全部图册重叠](stable435/formal/Poincare4D/FiniteOrientationTransitions.lean)穷尽局部、外部和接缝三类图的九种有序组合，证明每个真实重叠上的仿射转换及其行列式为 +1。[完整覆盖](stable435/formal/Poincare4D/FinitePhysicalInteriorCover.lean)证明这些图的像之并恰为整个物理边界的补集，包含零个 kink。[导数运输](stable435/formal/Poincare4D/FiniteFrameTransport.lean)证明两张片同时经过上述真实转换时，有序导数框架的行列式和符号保持。

[有限实际计数](stable435/formal/Poincare4D/FiniteSignedCount.lean)先证明参数到真实交点的一一对应，再在几何交点集合上逐点求和。整个孔区的非零常值条件、非零外边界、有限正则零点均由自然假设提供；零点处完整开邻域及交叉处真实局部公式单独证明，未把图册存在或预期计数作为输入。

[有限边界公式](stable435/formal/Poincare4D/FiniteBoundaryWinding.lean)读取原外标记的整个法向值，证明

`实际符号计数 = 实际边界法向绕数 + 2 × 各 kink 符号之和`。

因此计数为零当且仅当绕数等于上述符号和的负两倍；对同一有限符号族，两个允许的场计数相等当且仅当边界绕数相等。无需共同基点、指定边界相位或相同孔区常值，零个 kink 也包含在内。结论仍属于有界连续、全孔常值且零点有限正则的法向图类。

6 份新源、77 项公开查询经作者及独立完整源码复核后合入，原 401 份证明体不变。统一验证通过：**407 本地模块、41 参考依赖、4971 jobs、6838 项公理查询**；487 项记录哈希不变，仅标准三公理，无 `sorry`。参考导入闭包仍为 qinz 的 590 个模块及另列的 41 个 PoincareLib 模块，必要源与对象齐全。[集成记录](research/build435stable/finite-orientation-count-winding-integration.json)。

此前提出的真实逆坐标读取下的符号比较、一般有限零计数修正截面及核心补集中的有限外围同伦，现已在上述最新批次完成。任意环境扰动不变性、孩子首选经线与父 Kirby 零标架、环境插入、相对 Casson 标准性和原题最终同胚仍未完成。完整原题未完成，未提交。

## 此前完成：一般绕数—计数公式及有限 kink 的实际几何

[球与边界度数](stable435/formal/Poincare4D/BallBoundaryDegree.lean)从真实相对同调连接映射的自然性，证明任意正半径闭球上的连续映射只要整个边界非零，其球度数就等于实际归一化边界球面映射的度数。[复法向场](stable435/formal/Poincare4D/ComplexBoundaryDegree.lean)沿同一个实线性等距坐标运输零点与导数，接到有限正则零点的符号和。

[同调与绕数](stable435/formal/Poincare4D/CircleHomologyAction.lean)由实际正向圆周路径、Hurewicz 满射与自然性、整数系数及约化同调比较推出球面度数等于 Mathlib 原生绕数；没有假设所选同调生成元的正负方向。[任意基点比较](stable435/formal/Poincare4D/CircleDegreeWinding.lean)通过真实平移同伦与原生提升的端点差公式去除目标基点限制，最终得到一般复法向指标等于实际边界绕数。

[实际交点公式](stable435/formal/Poincare4D/BoundaryWindingFormula.lean)证明，在单 kink、有界连续且整个两孔邻域取同一非零值、边界非零并且零点有限正则的法向图类中，真实交点符号和等于真实边界法向绕数加上两个原交叉点的符号。因此计数为零**当且仅当**绕数为正 kink 的 −2 或负 kink 的 +2；无需边界基点取正实数，也无需两个场具有共同基点。[自由同伦](stable435/formal/Poincare4D/FreeNormalLoopClassification.lean)进一步证明同一去零法向盘中，绕数相等的任意两个圆周映射存在实际同伦，并给出整个实际核心补集内的外围曲线同伦。

[有限 kink 推离](stable435/formal/Poincare4D/FiniteNormalPushOff.lean)已对任意有限个 kink 和任意逐个符号构造真正联合连续的推离；零截面等于原核心，整个外边界保留实际法向值。[完整交点分类](stable435/formal/Poincare4D/GeneralFiniteNormalSection.lean)证明上述全孔常值条件下，全部实际交点恰为互不重合的法向零点像和每个 kink 的两个交叉点，包含零个 kink。[真实局部坐标](stable435/formal/Poincare4D/FiniteNormalCharts.lean)与[零点邻域](stable435/formal/Poincare4D/FiniteZeroGerms.lean)给出整个开邻域中的推离及核心公式，交叉项和零点项的导数均来自真实映射。

17 份新源、212 项公开声明通过作者及独立完整源码复核后合入，原 384 份证明体不变。统一构建通过：**401 本地模块、41 参考依赖、4965 jobs、6761 项公理查询**；481 项记录哈希不变，仅标准三公理，无 `sorry`。实际参考导入闭包为 qinz 仓库 590 个模块及另列的 41 个 PoincareLib 模块，必要源与对象均齐全。[集成记录](research/build435stable/degree-winding-finite-push-off-integration.json)。

有限模型全部图册的定向相容及全局有向计数、孩子首选经线与父 Kirby 零标架、任意环境扰动不变性、相对 Casson 标准性及原题最终同胚仍待完成。外围自由同伦不是环境同位。完整原题未完成，未提交。

## 此前完成：边界绕数、实际外围曲线与零计数

[法向环路分类](stable435/formal/Poincare4D/NormalLoopClassification.lean)证明实际去零法向圆盘中的两个带同一基点环路，原生绕数相等当且仅当它们带基点同伦。[实际边界同伦](stable435/formal/Poincare4D/BoundaryNormalHomotopy.lean)通过真正的路径—圆圈对应，把该等式变成整个外源圆上的联合连续非零同伦。

[外围曲线](stable435/formal/Poincare4D/ActualPeripheralHomotopy.lean)是实际外标记中的闭嵌入圆，已证明其像避开整个实际核心盘；绕数相等给出的比较同伦全程位于该核心的补集。[计数消费者](stable435/formal/Poincare4D/BoundaryWindingCount.lean)逐点识别法向场的整个真实推离边界与这条外围曲线，证明共同基点下边界绕数相等足以推出实际交点符号和相等。对正实参考法向参数，绕数等于已计算的修正整数（正 kink 为 −2，负 kink 为 +2）时，每个符合条件的有限正则法向场都有零符号计数，其外围曲线与修正曲线在实际核心补集中同伦。

这条证明使用实际环路分类和边界同伦，不依赖尚未证明的一般球度数—绕数比较。结论仍限于单 kink、两孔整个邻域保持指定非零法向值的法向图类，并保留共同基点或正实参考基点条件；尚未证明环境同位、任意环境扰动不变性或完整的孩子及父侧首选零标架。

新增 4 源、24 项公开声明经作者及独立完整源码复核后合入，原 380 份证明体保持不变。统一核验通过：384 本地模块、41 参考依赖、4945 jobs、6549 项公理查询；464 项记录哈希不变，仅标准三公理，无 `sorry`。[集成记录](research/build435stable/boundary-winding-count-integration.json)。完整原题未完成，未提交。

## 此前完成：一般法向指标与实际交点计数的边界不变性

[复法向指标](stable435/formal/Poincare4D/ComplexNormalIndex.lean)直接复用参考库的局部度数定理，证明有限非退化零点的符号和在边界相等或实际非零边界同伦下不变。坐标、零集及实际导数行列式经同一个复平面—欧氏平面等距映射运输。

[一般法向场推离](stable435/formal/Poincare4D/GeneralNormalSection.lean)在单 kink 模型中给出真实推离：法向场在两孔的整个邻域等于同一非零参数，全部交点恰由法向零点和两个原交点组成。[真实局部坐标](stable435/formal/Poincare4D/GeneralZeroGerms.lean)由连续性、非零边界及孔区条件导出，实际图与核心盘的有序导数行列式等于法向导数行列式。

[实际符号计数](stable435/formal/Poincare4D/RegularPushOffCount.lean)在完整几何交点集合上逐点求和并证明参数唯一，无重复计数。[边界不变性](stable435/formal/Poincare4D/RegularPushOffInvariance.lean)将其识别为法向指标加上两个交叉项，进而证明该法向场类中的固定边界和非零边界同伦不变性。任意满足这些条件、且与已构造修正截面边界相同的有限正则法向场，其实际符号计数均为零。

本批 8 源、104 项公开声明通过作者及独立完整源码复核后合入，原 372 份证明体保持不变。统一核验通过：380 本地模块、41 参考依赖、4941 jobs、6525 项公理查询；460 项记录哈希不变，仅标准三公理，无 `sorry`。[集成记录](research/build435stable/regular-normal-index-integration.json)。实际导入了参考仓库 587 个模块和另列的 41 个 PoincareLib 模块，必要源及对象均齐全。

范围仍限定为单 kink 的上述法向图类；一般有限 kink 的实际计数、任意环境扰动不变性、孩子首选经线与父 Kirby 零标架比较、相对 Casson 标准性及原题最终同胚仍待完成。完整原题未完成，未提交。

## 此前完成：实际四交点、零符号计数与完整边界扭转

[法向截面](stable435/formal/Poincare4D/NormalSectionConstruction.lean)现在是实际有界连续函数：在整个两孔邻域保持原法向参数，在整个外边界给出指定旋转。[精确零集](stable435/formal/Poincare4D/SectionZeros.lean)证明它只有两个指定零点，并在真实邻域中等于显式多项式。

[修正后的推离](stable435/formal/Poincare4D/CorrectedPlumbingPushOff.lean)与原核心盘的全部交点恰为四个不同商点。[实际局部坐标](stable435/formal/Poincare4D/CorrectedOutsideGerms.lean)在整个源邻域内读取真实图册，导数来自实际截面；两个原交点的符号为 plumbing 符号，两个新增交点的符号与其相反。

[图册转换](stable435/formal/Poincare4D/PlumbingOrientationTransitions.lean)证明所有实际重叠的仿射转换行列式为正；[导数运输](stable435/formal/Poincare4D/PlumbingFrameTransport.lean)进一步证明实际复合坐标映射的标架符号保持。[有限计数](stable435/formal/Poincare4D/CorrectedSignedCount.lean)在完整实际交点集合上逐点求和，结果为零，所有四处导数标架均非退化。

[完整边界公式](stable435/formal/Poincare4D/CorrectedBoundaryTwist.lean)把同一真实推离的整个外实心环面参数映射识别为整数扭转，并独立算出实际边界法向环路的绕数。对于这个具体构造，修正前后符号计数之差等于该绕数。尚未把这个具体等式推广成任意允许扰动下的相对交数不变性，也未识别孩子或父生成圆的 preferred framing。

14 份新源码、239 项公开声明经作者和独立完整源码复核后合入，原 358 份证明体保持不变。统一核验通过：372 本地模块、41 参考依赖、4866 jobs、6421 项公理查询；452 项记录哈希保持不变，仅标准三公理，无 `sorry`。[集成记录](research/build435stable/corrected-normal-section-integration.json)。完整原题仍未完成，也未提交。

当时单独探测了参考库的局部度数不变性与导数符号比较定理；两终端模块及其必要依赖已在同一 Lean 4.35.0 环境单独构建通过，三个接口的传递公理查询仅标准三公理，并通过与当前实际推离模块同时导入的兼容检查。该次探测仅认证接口可用；本模型的相对不变性消费者现已在上述最新批次完成。见[实际探测记录](research/relative_normal_index_probe/evidence/verification.json)。

## 此前完成：真实推离交点、局部符号和法向绕数

[全局法向推离](stable435/formal/Poincare4D/GlobalPlumbingPushOff.lean)已在原来的闭片覆盖上构造真实连续映射族，证明零参数严格等于原核心盘、边界严格保持原外标记的法向参数。对于闭法向盘中的任意非零参数，已穷尽全部商空间相等情形：推离与原盘恰有两个不同交点，分别位于两孔中心与对面孔中的显式位移点；不存在额外外部或接缝交点。

[真实局部坐标和导数](stable435/formal/Poincare4D/GlobalPushOffCoordinates.lean)把整个源开盘的映射与真正开放的环境坐标联系起来。结合[实际仿射导数](stable435/formal/Poincare4D/PlumbingPushOffLocalSigns.lean)，两个交点的有序导数均非退化，其行列式均等于 plumbing 符号，和为该符号的两倍。这是实际交点在共同物理坐标下的计算，尚未证明全局相对交数的不变性。

[法向绕数](stable435/formal/Poincare4D/PuncturedNormalWinding.lean)给出删去零点的法向盘的显式极坐标同胚，使用 Mathlib 原生绕数和连续提升，证明实际整数扭转的法向轨迹绕数恰为该整数；已逐点接到实际外环面扭转。它尚未把乘积法向坐标识别为 preferred zero。

另外，[保护后的显式管](stable435/formal/Poincare4D/ExplicitProtectedTube.lean)及[实际有限生成圆管](stable435/formal/Poincare4D/ExplicitFiniteGeneratorTubes.lean)保留整个法向盘的 Re/Im 公式，已证明闭嵌入、分量互不相交、完整物理边界、内部开嵌入及避开整个保留外领圈。中心圆严格等于原生成圆；尚未证明新旧整管的标架比较，未更改冻结的旧附着模型。

9 份源码、169 项公开声明均通过作者和独立完整源码复核后合入。当时统一验证：358 本地模块、41 参考依赖、4852 jobs、6182 项公理查询，438 项核验哈希不变，仅标准三公理，无 `sorry`。[集成证据](research/build435stable/actual-push-off-and-normal-winding-integration.json)。完整原题仍未完成，也未提交。

上述新批次已证明实际图册的正定向相容及该具体扰动的边界绕数关系；一般相对交数不变性和父生成圆的标准 Kirby 标架比较仍待完成。不能用孩子外边界的修正整数替代父生成圆的标架识别，详见[原文和接口审计](research/framing_invariant_audit/REPORT.md)。

## 此前完成：显式法向坐标与整数扭转

[显式管状邻域](stable435/formal/Poincare4D/ExplicitPeriodicTube.lean)只选择半径，映射本身直接由完整周期参数族的 Re/Im 法向坐标定义。已证明整个闭盘管的闭嵌入、内部开嵌入、精确中心圆，以及非零恒定法向推离避开中心圆。

[实际外环面整数扭转](stable435/formal/Poincare4D/FiniteOuterTorusTwist.lean)直接复用参考库 `closedSolidTorusTwist`，通过真实盘与圆坐标运输，证明完整法向旋转公式、正 2π 方向、中心与边界保持、负整数逆和组合加法。这两项没有计算 preferred framing，也没有把新管与旧选择的管认作标架保持同位。[规格缺口审计](research/preferred_framing_audit/REPORT.md)解释了为什么原有中心圆与嵌入规格不足以判断标架。

两源、54 项公开声明查询获作者和独立复核后合入。[集成记录](research/build435stable/explicit-tube-and-outer-twist-integration.json)。当时整体验证为 349 本地模块、41 参考依赖、4842 jobs、6013 项指定公理查询；429 项核验哈希不变。完整原题仍未完成。

## 此前完成：实际无限分支塔的单连通性

[完整阶段循环消灭与无限极限](stable435/formal/Poincare4D/WholeStageKill.lean)已证明：每个实际阶段的基本群在下一阶段消灭，实际无限分支塔单连通。最终 `simplyConnectedSpace_limit (T : LevelTree)` 只有原始树数据参数，没有增加循环消灭、连通前沿或标架假设。

证明使用[真实有限家族附着](stable435/formal/Poincare4D/FiniteAdjunctionGroupGeneration.lean)的 Van Kampen 结果进行阶段归纳，再用精确保留基点的紧循环分解把零伦传到极限。每个父区与孩子区的整个交叠已由真实坐标证明道路连通；空孩子层和零 kink 数均包含在内。

本批 6 源、35 项新增查询全部获作者与独立完整源码复核后合入。统一核验通过 347 本地模块、41 参考依赖、4828 jobs、5959 项指定公理查询；427 项记录哈希不变。[集成证据](research/build435stable/actual-branching-simple-connectivity-integration.json)、[无限塔独立复核](research/branching_whole_stage_kill_peer_review/REPORT.md)、[实际附着独立复核](research/finite_adjunction_group_generation_consumers_peer_review/REPORT.md)。

这个结果没有给出整个阶段映射的零伦、更高同伦群消灭、preferred framing、相对 Casson 标准性、原流形中的环境实现或原题最终同胚。

## 此前完成：实际开覆盖与基本群粘合基础

[高度开覆盖](stable435/formal/Poincare4D/SpanHeightCover.lean)在真实双映射柱上构造父区与孩子区、实际回缩和联合同伦；[中段坐标](stable435/formal/Poincare4D/SpanMiddleCoordinates.lean)证明其整个交叠同胚于附着迹乘开区间。[分量开集](stable435/formal/Poincare4D/IndexedSpanStars.lean)进一步把孩子区分解为两两不交的真实开放分量，避免假设整个孩子并集连通。

[基本群粘合](stable435/formal/Poincare4D/FiniteStarLoopTriviality.lean)从真实 Van Kampen 推出有限星形开覆盖上的循环映射消灭定理，包含零孩子的情形。7 源、124 项公开声明查询已获作者与独立完整源码复核，合入后统一编译通过：341 本地模块、41 参考依赖、4822 jobs、5924 项查询，421 项核验哈希不变。[集成记录](research/build435stable/span-open-cover-and-loop-generation-integration.json)。

每个孩子与父区的交叠、实际普通附着消费者、完整阶段归纳及无限塔单连通性现已在上述最新批次合入。原题仍未完成。

## 此前完成：圆圈附着模型、前沿填充与完整阶段分解

[圆迹化简](stable435/formal/Poincare4D/FiniteTraceCircleReduction.lean)通过实际圆投影、零截面与保纤维的法向盘同伦，把已正规化的完整实心环面附着迹化为逐分量圆圈附着迹。两次真正的联合商下降构造逆同伦，原孩子、父空间及映射柱时间坐标保持规定的精确公式；没有假设任意同伦等价都能直接穿过普通商空间。

[阶段道路连通性](stable435/formal/Poincare4D/StagePathConnected.lean)由实际有限附着递归导出。[前沿填充](stable435/formal/Poincare4D/FrontierBlockNullity.lean)把真实单父块附着模型映射入实际后继阶段，得到每个完整前沿块在下一步零伦及其基本群映射为零；只在第零步用真实根块同胚推出整个阶段映射零伦。

[完整阶段分解](stable435/formal/Poincare4D/WholeStageFactor.lean)进一步把进入无限分支塔的任意紧源连续映射分解到一个完整有限阶段，证明实际极限道路连通，并精确保留基点地提升每条循环。没有假设前沿并集或删除附着迹后的开放阶段道路连通。

这三项增量共 5 源、65 项公开声明查询，经作者与独立全源复核后合入；对应[圆迹及前沿集成](research/build435stable/circle-trace-and-frontier-nullity-integration.json)、[完整阶段集成](research/build435stable/whole-branching-stage-factor-integration.json)及[独立圆迹复核](research/finite_trace_circle_reduction_peer_review/REPORT.md)、[前沿复核](research/branching_tower_connectivity_peer_review/REPORT.md)、[阶段分解复核](research/branching_limit_connectivity_peer_review/REPORT.md)。统一核验实际通过 334 本地模块、41 参考依赖、4814 jobs、5800 次公理查询；414 项记录哈希不变。

开放覆盖基本群粘合、整个阶段循环消灭及无限塔单连通性现已在上述最新批次完成。preferred framing、环境插入、相对 Casson 标准性和最终原题识别仍未完成。

## 此前完成：完整附着同伦与真实无限分支塔

[整体附着模型](stable435/formal/Poincare4D/FiniteAttachmentNormalization.lean)将真实普通有限附着与明确的双映射柱同伦模型比较：孩子侧为保留索引的逐分量常值，父侧为指定正向 pinched 圈。父、子两侧同伦都定义在整个附着实心环面上，并联合连续。正反向公式明确保留实际父空间投影、包含映射及孩子领圈吸收。

[无限分支塔](stable435/formal/Poincare4D/InfiniteBranchingTower.lean)使用真实开放阶段的商拓扑，证明完整紧阶段闭嵌入、递增覆盖、每个紧集落入一个完整阶段，以及原完整阶段族的最终拓扑。[边界](stable435/formal/Poincare4D/InfiniteBranchingBoundary.lean)保留根部完整附着实心环面和叶节点，精确识别 gluing 后保留的物理边界；整个极限具有相容 H4 图册，内部补集具有真实 E4 局部图册，并导出第二可数性。

本批 8 源、122 项新声明查询均经作者和独立完整源码及语义复核后合入；原 321 份证明源码未改。[集成记录](research/build435stable/trace-normalization-and-infinite-branching-integration.json)与统一核验实际通过 329 本地模块、41 参考依赖、4809 jobs、5735 次公理查询；409 项记录哈希不变。复核分别见[孩子同伦](research/finite_child_trace_homotopy_peer_review/REPORT.md)、[父同伦](research/finite_parent_trace_homotopy_peer_review/REPORT.md)、[整体模型](research/finite_attachment_normalization_peer_review/REPORT.md)、[无限分支塔](research/infinite_branching_tower_peer_review/REPORT.md)。

这些结果尚未给出一般分支极限的单连通性、preferred framing、相对 Casson 标准性或最终原题识别。无限分支流形模型不能当作与标准 Casson 柄附着对已同胚。

最新已交付的[交接包](exports/poincare4d-handoff-20261016-201540.zip)保持不变：其中是交付时的 321 模块主工程及 7 份当时未集成的增量，含 Claude 接手说明；本轮集成与新增整体模型没有写回旧 ZIP。

## 此前完成：实际有限分支塔图册与父块替换

[分支塔](stable435/formal/Poincare4D/BranchingTower.lean)从层宽、每顶点 kink 数和符号、后继顶点与端口的对应关系递归构造真实商空间；紧致性、Hausdorff 性、完整前沿及阶段间闭嵌入均由证明得到。新附着的完整轨迹避开整个旧阶段，空后继给出实际同胚。

[前沿开区域](stable435/formal/Poincare4D/FrontierOpen.lean)、真实逐父块商模型及
[字面物理边界](stable435/formal/Poincare4D/BranchingBoundary.lean)进一步给出每个有限阶段的
[完整 H4 图册](stable435/formal/Poincare4D/BranchingAtlas.lean)。图册覆盖所有真实商点，识别递归保留边界为 Mathlib 流形边界，并导出 C0 流形、第二可数性和边界闭性。叶节点和空层均包含在内；没有把图册或边界识别作为树的数据字段。

[同伦附着](stable435/formal/Poincare4D/HomotopicParentAttachment.lean)用真实联合回折收缩和两次商下降，构造附着映射同伦对应的 Span 同伦等价，两个逆同伦固定原孩子与整个父空间。
[实际父块替换](stable435/formal/Poincare4D/FiniteKinkParentReplacement.lean)消费实际父块到核心、核心到轴图的两次强变形回缩和 pinched interval 同胚，得到整个普通有限附着的具体同伦模型。孩子点公式精确包含真实领圈吸收，不声称未吸收的普通领圈逐点不动。

本批 13 源、240 项新增声明查询经独立完整源码编译与语义复核后合入；原 308 份证明体保持不变。见
[分支图册复核](research/finite_branching_stage_atlas_peer_review/REPORT.md)、
[联合同伦复核](research/homotopic_parent_attachment_peer_review/REPORT.md)、
[实际父块替换复核](research/finite_parent_replacement_peer_review/REPORT.md)及
[集成记录](research/build435stable/branching-stages-and-parent-transports-integration.json)。
统一构建通过 321 本地模块、41 参考依赖、4801 jobs、5613 次指定公理查询；401 项记录哈希均不变。
该批之后一般无限分支塔的拓扑与图册已在上述最新结果中完成；所需零标架、受控环境插入和最终 Freedman 识别仍未完成。


## 此前完成：实际一般有限附着的完整流形图册与保留边界

[完整图册](stable435/formal/Poincare4D/FiniteAttachmentAtlas.lean)已为任意有限父块、各自具有
独立有限 kink 数和符号的孩子构造边界相容 H4 图册。所有真实商点都由孩子离迹区、
父块离迹区或完整附着轨迹覆盖；包含正常盘边缘及零父分支、零孩子计数。

证明先在父块真实向内领圈中缩放开放横向坐标，保留孩子完整法向盘，构造两侧共同
开放商空间；再通过已证明的实际单次附着模型运输图册。
[保留边界](stable435/formal/Poincare4D/FiniteAttachmentBoundary.lean)独立定义为原物理边界删去
附着轨迹的严格法向盘内部，证明整个商映射的完整原像与共同坐标下的精确对应，
最后识别为所构造图册下 Mathlib 的流形边界，并得到内部补集、闭性、C0 流形及第二可数性。
没有把图册、全点覆盖或待证边界等式作为前提。

6 源、144 项公开声明经[独立全源和语义复核](research/finite_kink_attachment_atlas_peer_review/REPORT.md)
后合入，原 302 份证明源码不变；
[整合记录](research/build435stable/finite-kink-attachment-atlas-integration.json)
与统一核验实际通过 308 本地模块、41 参考依赖、4788 jobs、5373 次指定公理查询。
本批结果属于一般有限单层附着；完整递归有限分支塔的图册现见上述最新结果。
所需零标架、受控环境插入或 Casson 标准性与完整原题端点仍未完成。

## 此前完成：有限附着的开分支、道路连通性与真实领圈吸收

[开分支与全点分类](stable435/formal/Poincare4D/FiniteAttachmentOffTrace.lean)证明每个实际孩子的离迹部分
及父块离迹部分都是开嵌入，并通过完整商代表分类覆盖所有剩余粘合点。
[实际路径](stable435/formal/Poincare4D/FiniteKinkAttachmentPaths.lean)从真实区间商同伦型构造各块道路，
再经实际外标记将每个孩子分别连接到父块，得到整个有限附着空间道路连通。

[外领圈](stable435/formal/Poincare4D/FiniteChildOuterCollar.lean)具有明确半径坐标 R−t，
初始开条带像严格等于实际商空间的外侧开带。
[单块吸收](stable435/formal/Poincare4D/FiniteChildCollarAbsorption.lean)与
[整个依赖族吸收](stable435/formal/Poincare4D/FiniteChildrenCollarAbsorption.lean)构造真实映射柱同胚，
自由端严格对应完整外标记；[附着比较](stable435/formal/Poincare4D/FiniteChildrenCylinderComparison.lean)
在此基础上将整个普通附着与映射柱附着同胚，并逐点固定父块。
没有把不连通的孩子并集当作整个附着的同伦型。

6 源、75 项公开声明经作者及独立全源与语义复核后合入，原 296 份证明源码不变；
[整合记录](research/build435stable/finite-attachment-paths-and-collars-integration.json)
对应统一通过 302 本地模块、41 参考依赖、4782 jobs、5229 次指定公理查询。
这些结果支持下一步有限分支塔与同伦型计算，未计算一般附着目标的新基本群，亦未证明
所需零标架、Casson 标准性或最终原题端点。

## 此前完成：一般有限附着后整个父块包含映射零伦

[基本群映射](stable435/formal/Poincare4D/FiniteKinkChildrenKills.lean)先由实际子核心盘填充与
已证明的正向基点自由生成元，推出父块诱导的整个基本群同态为零。
[整体零伦](stable435/formal/Poincare4D/FiniteKinkChildrenNullhomotopy.lean)进一步证明整个实际父块
包含映射零伦，父块和各孩子的 kink 数均可独立取任意自然数，包含零。

整体证明逐条收缩完整区间商上的核心圈，核对固定端点、所有桥段及两端尾部，
再经实际商映射下降为联合连续同伦；末态通过具有完整纤维判据的实轴压缩映射
分解到真实可缩像，从而得到全空间收缩。没有从基本群映射为零直接推断整个映射零伦。

6 源、67 项公开声明经作者与独立完整源码检查、语义审阅后合入；
原 290 份证明源码不变，新证明体仅调整必要导入。见
[群映射独立报告](research/finite_kink_children_kills_peer_review/REPORT.md)、
[整体零伦独立报告](research/finite_pinched_nullity_peer_review/REPORT.md)与
[整合记录](research/build435stable/finite-kink-children-whole-nullity-integration.json)。
统一构建通过 296 本地模块、41 参考依赖、4776 jobs、5154 次指定公理查询。
该结论不推出附着目标单连通或可缩；其完整流形图册、所需零标架与 Freedman 最终识别
仍是单独的证明义务。已交付的 ZIP 保持原样，记录的是此前 290 模块加 6 个独立增量。

## 此前完成：任意有限 kink 数的实际基本群与正向基点生成元

[实际递归](stable435/formal/Poincare4D/FinitePinchedRecursion.lean)从已证明的饱和开覆盖、
真实可缩交集及两侧同伦型应用 van Kampen，得到整个有限 kink 空间的
`FreeGroup (Fin n)` 基本群同构。n=0 使用真实无识别区间的收缩，所有基点变化均保留实际路径。

[基点回路](stable435/formal/Poincare4D/FinitePinchedGenerators.lean)和
[正向核心圆](stable435/formal/Poincare4D/FinitePositiveGenerators.lean)进一步证明每个自由
生成元精确等于“实际连接路径—指定正向核心圈—逆连接路径”的基点回路类。
完整圈映射的参数和方向都与实际核心盘一致，没有把自由同伦当作基点等式。

3 源、66 项公开声明经[独立全源复核](research/finite_kink_fundamental_group_recursion_peer_review/REPORT.md)
后合入，原 287 份证明源码不变；
[整合记录](research/build435stable/finite-kink-fundamental-group-recursion-integration.json)
对应统一通过 290 本地模块、41 参考依赖、4770 jobs、5087 项公理查询。
实际一般有限附着的父群同态消灭（1 源/5 项）与整个父块包含映射零伦（5 源/62 项）
现已按上列最新批次完成独立复核与统一集成。这些结果仍不提供所需零标架、
一般分支塔的完整几何或最终 Freedman 识别。

## 此前完成：各子块具有独立有限 kink 数的实际附着

[实际外标记坐标](stable435/formal/Poincare4D/FiniteOuterCoordinates.lean)为每个孩子的
真实外半径构造角坐标和完整法向盘坐标，并把实际核心盘参数化为标准闭二胞腔，证明整个
边界严格等于外标记零截面。[依赖族附着](stable435/formal/Poincare4D/FiniteKinkMarkedAttachment.lean)
使用真实的 Σ 子块和 Σ 轨迹，保留每个孩子各自的 kink 数和独立符号。

[实际有限附着](stable435/formal/Poincare4D/FiniteKinkChildrenAttachment.lean)沿父块每条
实际不交生成管接入一个孩子，证明商拓扑下的紧 Hausdorff、父子闭嵌入和各孩子不交。
每个真实子块核心盘的整个边界恰为被附着的管中心圈，从而每条指定核心圈在新空间中零伦。
父块 kink 数和每个孩子 kink 数均允许为零；没有以流形、标架或同伦结论作为构造输入。

3 源、55 项公开声明经[独立全文与全源复核](research/finite_kink_children_attachment_peer_review/REPORT.md)
后并入主工程，原 284 份证明源码不变，见
[整合记录](research/build435stable/finite-kink-variable-children-integration.json)。
统一通过 287 本地模块、41 参考依赖、4767 jobs、5021 项公理查询。
这一批不声称整个一般父块零伦、新空间单连通、附着空间图册或所需零标架；这些工作及
受控环境插入、最终 Freedman 识别仍待完成。

## 此前完成：任意有限生成管、正向核心圈同伦与双子块整体零伦

任意有限 kink 数的实际不交边界管已全部构造，包含完整闭乘积、实际边界中的开放内部，
以及管中心圈到指定实轴核心圈的正向自由同伦。有限区间商的真实开覆盖、两侧同伦型与
自由群后继代数也已并入；这一批中间引理尚不包含任意有限基本群的最终递归同构。

双子块的实际核心盘填充现已进一步给出整个父块包含映射的零伦。
证明通过完整两对点区间商上的固定端点路径收缩、逐时间商相容及剩余桥区间收缩完成，
没有将“基本群映射为零”直接当作整个映射零伦。

17 源经独立全文审阅、fresh 整文件编译与全部公开声明公理检查后合入。
独立审计补查了原作者扫描因前导空格漏计的两条公开引理，因此新增查询是 243 项；
原 267 份主证明源码保持不变，新证明体只迁移必要导入。
[整合记录](research/build435stable/finite-tubes-and-whole-parent-nullity-integration.json)
和统一核验实际通过 284 本地模块、41 参考依赖、4764 jobs、4966 项公理查询。

另有 `research/finite_kink_children_attachment/` 的 3 源/55 项作者检查通过：
每个孩子可具有不同有限 kink 数和符号，实际外标记坐标、真实商附着、紧 Hausdorff、
父子闭嵌入及每条核心圈填充均已证明；这批现已按上列最新进展完成独立复核和集成。
一般分支塔、preferred zero framing、受控环境插入与最终 Freedman 识别仍未完成。

## 此前完成：真实双子块附着及父块基本群同态消灭

[双子块附着](stable435/formal/Poincare4D/TwoKinkChildrenAttachment.lean)沿父块
两条实际互不相交的生成管，同时接入两个独立符号的真实单 kink 子块。
附着保留真实商拓扑，紧 Hausdorff 及父、子分支的闭嵌入均由证明导出。
两个实际子块核心盘给出完整边界公式，分别填掉被附着的中心圈。
[父块基本群同态](stable435/formal/Poincare4D/TwoKinkChildrenKills.lean)再由
已证明的实际基点自由生成元，推出父块包含映射诱导的整个基本群同态为零。

两源、26 项声明均通过[独立全源复核](research/two_kink_actual_children_peer_review/REPORT.md)，
原 265 份证明源码不变，新证明体仅迁移导入；
[整合记录](research/build435stable/two-kink-actual-children-integration.json)
及统一核验实际通过 267 本地模块、41 最小参考依赖、4723 项公理查询。
该批次不声称新空间单连通、不计算其基本群；整个父块映射零伦已由上列最新批次补齐。
附着空间图册和所需零标架仍未完成，原题完整端点仍未完成。

## 此前完成：任意有限双点的实际核心、整体同伦型及基点管生成元

[有限核心盘](stable435/formal/Poincare4D/FiniteKinkCore.lean)由同一盘上的
2n+1 个实际闭片粘合，外边界严格等于原外标记的零截面；
[完整纤维判据](stable435/formal/Poincare4D/FiniteKinkCoreFibers.lean)证明恰有
n 对不同内部中心被识别，不同双点的像不相交，其余点单射，包含 n=0。
[整体实际回缩](stable435/formal/Poincare4D/FiniteKinkRetraction.lean)在全部
2n 个端口逐时间相容；[完整核心像](stable435/formal/Poincare4D/FiniteKinkCoreRange.lean)
精确识别回缩目标为该核心盘的实际像，且全程固定其每个点。

[核心实轴回缩](stable435/formal/Poincare4D/FiniteKinkCoreGraph.lean)和
[区间商同胚](stable435/formal/Poincare4D/FiniteKinkIntervalQuotient.lean)进一步
给出恰好识别 n 对指定中心的实际区间商；n=0 时明确退化为无识别的区间。
[整个空间的同伦型](stable435/formal/Poincare4D/FiniteKinkHomotopyType.lean)
组合两段构造，逆映射在每个代表上严格等于实际核心盘的实轴参数。

[实际基点管生成元](stable435/formal/Poincare4D/BasedTubeGenerators.lean)
另保留自由同伦中真实移动的基点轨迹，修正进入管中心的桥路径，再证明两条
基点管中心回路精确对应双 kink 基本群的两个自由生成元。

这 8 源、138 项声明经独立完整源码检查后并入：
[有限核心](research/finite_kink_core_peer_review/REPORT.md)、
[核心图与区间商](research/finite_kink_core_graph_peer_review/REPORT.md)、
[整体回缩与组合](research/finite_kink_retraction_peer_review/REPORT.md)、
[基点管生成元](research/two_kink_based_tube_generators_peer_review/REPORT.md)。
原 257 份证明源码不变，新证明体仅迁移必要导入，见
[整合记录](research/build435stable/finite-kink-core-and-based-tubes-integration.json)。
全部 265 本地模块和 41 个最小参考依赖已统一编译，4697 项公理查询通过。
一般有限基本群的指定自由基、任意分支塔的标架、受控环境插入和最终
Freedman 识别仍未完成；同伦型结论不代替正则邻域或同胚识别。

## 此前完成：实际基本群、任意有限图册与边界、管中心圈同伦

[实际基本群](stable435/formal/Poincare4D/TwoKinkFundamentalGroup.lean)证明整个
真实双 kink 空间的基本群同构于 `FreeGroup Bool`；
[实际生成回路](stable435/formal/Poincare4D/TwoKinkGeneratorLoops.lean)逐条识别
自由生成元与明确的桥—核心圈—反向桥回路。开覆盖、交集可缩、两侧圆同伦
等价和正向圈的整数指数均由实际坐标证明，复用参考库 van Kampen 与圆基本群。

[任意有限图册](stable435/formal/Poincare4D/FiniteKinkAtlas.lean)覆盖真实 n 块
局部 plumbing 的整个商空间；[相容边界图册](stable435/formal/Poincare4D/FiniteKinkBoundaryAtlas.lean)
在每张图的整个定义域识别显式物理边界与法坐标零集，并识别 Mathlib 边界和
内部。两者均包括 n=0、全部接缝和外角点；不要求额外流形或边界识别假设。

[管中心圈同伦](stable435/formal/Poincare4D/TubeGeneratorHomotopy.lean)证明两条
实际边界管的中心圈正向自由同伦于指定核心圈，包含所有符号选择及两段的
接点。自由同伦中的基点可以移动；其基点路径修正已由上列新批次补齐。

新增 19 源、273 项声明均经作者及独立完整源码检查：
[基本群](research/two_kink_fundamental_group_peer_review/REPORT.md)、
[有限图册](research/finite_kink_atlas_peer_review/REPORT.md)、
[有限边界](research/finite_kink_boundary_peer_review/REPORT.md)、
[管中心圈](research/two_kink_tube_generators_peer_review/REPORT.md)。
原 238 份证明源码不变，新证明体除必要导入迁移外逐字节相同，见
[整合记录](research/build435stable/finite-kink-atlas-and-generators-integration.json)。
统一检查实际通过 257 本地模块、41 最小参考依赖和 4559 项公理查询；实际
参考导入闭包为 512 个 qinz 模块。一般有限核心已由后续补齐；分支塔、所需零标架、
受控环境插入及 Freedman 识别仍待完成，原题端点尚未给出。

## 此前完成：任意有限扭结商空间与两条实际边界乘积管

[任意有限端口](stable435/formal/Poincare4D/FiniteKinkPorts.lean)对每个自然数 n
在同一个实际盘束中放置 2n 个端口，由显式中心坐标证明分离及全部闭嵌入。
[有限局部块商](stable435/formal/Poincare4D/FiniteKinkQuotient.lean)接入 n 块
独立符号的真实局部 plumbing，导出紧 Hausdorff、各分支的闭嵌入、不同局部
块像不交，以及整个外标记的受保护开邻域。
[完整商代表](stable435/formal/Poincare4D/FiniteKinkRepresentatives.lean)给出
任意分支与轨迹子集的精确完整商前像，并证明 n=0 实际同胚于原盘束。
这些定理不以分离或嵌入结论作为额外输入；一般有限块图册已由上列新批次补齐。

[实际局部端口交换](stable435/formal/Poincare4D/LocalPlumbingPortSwap.lean)
通过真实 signed 物理坐标交换构造局部自同胚，严格保持每个端口的全部环面
参数并交换两侧，同时保持真实局部边界和核心轴。
[两条乘积管](stable435/formal/Poincare4D/TwoKinkGeneratorTubes.lean)由显式
平面压缩、足够大的共同开走廊和真实紧核心缩管构造；没有提供管存在假设。
两管整个像互不相交且各为闭嵌入。
[完整物理边界对应](stable435/formal/Poincare4D/TubeBoundary.lean)保证全部
闭横截圆盘边缘也位于实际物理边界；
[管的内部](stable435/formal/Poincare4D/TubeBoundaryInterior.lean)给出该边界内
真正的圆乘开圆盘嵌入。[两段核心读数](stable435/formal/Poincare4D/TubeCoreCoordinates.lean)
对实际中心圆的两段以及核心变形的每个时间给出精确公式。

[循环群自由积接口](stable435/formal/Poincare4D/CyclicFreeProduct.lean)另由两边
实际泛性质构造任意指标族的整数循环群自由积到相应自由群的同构，并证明
每个实际因子的整数 1 精确送到对应自由生成元。它本身不计算任何空间的基本群。

本批 13 源、230 项声明均有完整独立复核：
[任意有限商](research/finite_kink_ports_peer_review/REPORT.md)、
[局部交换](research/local_plumbing_port_swap_peer_review/REPORT.md)、
[两条边界管](research/two_kink_generator_tubes_peer_review/REPORT.md)、
[代数接口](research/cyclic_free_product_peer_review/REPORT.md)。原 225 份证明
源码不变，新证明体除必要导入外逐字节相同；
[整合记录](research/build435stable/finite-kink-and-tubes-integration.json)与统一检查
记录 238/41/4286 的历史通过结果。中心管同伦与实际核心自由基对应已由
上列新批次补齐；所需零标架和最终 Freedman 识别仍待完成。

## 此前完成：实际双扭结完整图册、物理边界与整体同伦型

[完整 H⁴ 图册](stable435/formal/Poincare4D/TwoKinkAtlas.lean)覆盖同一个实际
四孔 outside 与两块 signed local plumbing 的整个商空间；各端口接缝、
normal=0、normal=r 及外边界角点均包含在证明中。
[物理边界相容图册](stable435/formal/Poincare4D/TwoKinkBoundaryAtlas.lean)
进一步证明：每张图的整个定义域中，法坐标为零当且仅当属于显式保留分支的
实际商像，并与 Mathlib 的流形边界、内部精确一致。完整商预像与闭性也已证明。

[整体强变形回缩](stable435/formal/Poincare4D/TwoKinkRetraction.lean)把实际
四维商空间收缩到已构造的真实核心盘像，所有四端口在全时间相容，核心
每个点全程固定。[核心回缩与区间商](stable435/formal/Poincare4D/TwoKinkIntervalQuotient.lean)
再将核心收缩到实际实轴像，并证明该像同胚于恰好识别两对指定中心的区间商。
[整体同伦型](stable435/formal/Poincare4D/TwoKinkHomotopyType.lean)组合两段构造，
逆映射在每个区间商代表上严格等于真实核心盘映射。
[两条核心圆](stable435/formal/Poincare4D/TwoKinkCoreCircles.lean)另由同一盘中
两条实线段构造，证明各为闭嵌入、整个像不交，且位于真实核心中。

本批 16 源、227 项公开声明经作者检查及独立完整源码审计后并入：
[整体回缩](research/two_kink_retraction_peer_review/REPORT.md)、
[核心与区间商](research/two_kink_core_graph_peer_review/REPORT.md)、
[图册](research/two_kink_atlas_peer_review/REPORT.md)、
[物理边界](research/two_kink_boundary_peer_review/REPORT.md)、
[两圆](research/two_kink_core_circles_peer_review/REPORT.md)、
[整体组合](research/two_kink_homotopy_peer_review/REPORT.md)。原 209 份证明
源码不变，仅重写新源的必要导入，证明体逐字节相同；
[整合记录](research/build435stable/two-kink-topology-integration.json)和统一核验
保存 225/41/4056 的实际通过结果。

此批未包含两条边界管及实际自由基，后续构造已补齐如上；所需零标架、
正则邻域识别、受控环境插入或 Casson 相对标准性仍待完成。完整原题仍未完成、未提交。

## 此前完成：实际双扭结核心盘及完整双纤维判据

[核心盘](stable435/formal/Poincare4D/TwoKinkCore.lean)在同一半径 3 闭盘的
五个真实闭片上粘合，外圆边界严格保持原外标记的零截面。
[完整纤维判据](stable435/formal/Poincare4D/TwoKinkCoreFibers.lean)证明：恰好
两对指定内部中心被分别识别，两个双点像不同，每个完整纤维精确为该两点；
四个中心以外保持单射。每个接缝、所有商代表与不同 kink 之间的不碰撞均有证明。
没有将双点结构作为输入。

两份完整源码及全部 40 项声明经过作者检查和[独立复核](research/two_kink_core_peer_review/REPORT.md)
后并入，原 207 份证明源码不变；[整合记录](research/build435stable/two-kink-core-integration.json)
及统一检查保存 209/41/3829 的实际通过结果。本批本身未包含整体强变形回缩；后续已补齐如上。秩二生成元已由后续补齐；
所需零标架与原题识别仍待证明。

## 此前完成：真实无限线性塔与实际双扭结商空间

[无限线性塔](stable435/formal/Poincare4D/InfiniteLinearTower.lean)从实际有限
plumbing 商空间构造真正的顺序极限。每层只删去下一附着闭轨迹，得到的
过渡映射由完整商预像证明为开嵌入；原来的整个紧阶段仍闭嵌入下一开阶段。
紧集共尾性与[原紧阶段的最终拓扑](stable435/formal/Poincare4D/InfiniteLinearFinalTopology.lean)
均有证明，没有为获得图册而替换原拓扑。

[有限物理边界归纳](stable435/formal/Poincare4D/FiniteTowerBoundary.lean)给出所有
有限层的整张图边界相容性；[无限边界](stable435/formal/Poincare4D/InfiniteTowerBoundary.lean)
再经任意共同阶段的真实商代表比较，证明完整包含预像、闭性与实际流形边界
相等。[开内部](stable435/formal/Poincare4D/InfiniteTowerInterior.lean)通过已有
严格半空间模型获得真实 E⁴ 图册。无限带边界商空间本身的所有紧源映射零伦及
[单连通性](stable435/formal/Poincare4D/InfiniteLinearHomotopy.lean)已证明；没有
将这些结论等同于其开内部可缩、内部与 ℝ⁴ 同胚或带正确标架的 Casson 柄标准性。

[有限多块附着](stable435/formal/Poincare4D/FiniteMarkedAttachment.lean)给出真实
有限 Σ 子块商、紧 Hausdorff 性、各支闭嵌入及未受影响开区域的保持。
[四端口](stable435/formal/Poincare4D/TwoKinkPorts.lean)在同一个半径 3 基盘中
构造四个不同孔，中心为 −1.5、−0.5、0.5、1.5；
[真实双局部商](stable435/formal/Poincare4D/TwoKinkQuotient.lean)把两块独立符号
的实际 local plumbing 分别接到两对孔，证明紧 Hausdorff、实际端口和外边界
标记的闭嵌入，以及外标记的整个开邻域保护。这是向多扭结块的实质推进，尚
未在本批结论中提供核心盘、秩二生成元、完整图册或零标架。

这 11 个新模块、162 项声明经过作者与独立审计后合入，原 196 份证明源码
保持不变；[整合记录](research/build435stable/infinite-branch-two-kink-integration.json)
保存冻结对应关系。统一检查 207/41/3789 全部通过。

[最终识别原文审计](research/final_recognition_audit/REPORT.md)明确指出：原题
识别仍需真正多分支、所需零标架、受控环境插入和 Casson 相对标准性。单分支
模型与两个平行生成圆不能替代任意多扭结阶段；Brown 开胞腔并定理也不会从
可缩性自动产生所需吞并。后续工作优先补真实多扭结核心和几何识别。

## 本轮完成：原题任意去点空间的全局可缩性

[精确原题消费者](stable435/formal/Poincare4D/PunctureContractibility.lean)现证明：
仅由 Hausdorff 拓扑四维流形及其与标准 S⁴ 的给定同伦等价，任意点的补集均可缩。
未增加 CW 型、光滑结构、填充、回缩或可缩性假设。

证明直接复用原参考库已构造的图册盘环带变形与同伦等价，并复用已移植的
一般 Hurewicz 和球面零伦填盘定理。[实际球补集回缩](stable435/formal/Poincare4D/PunctureCoreRetraction.lean)
在盘内使用实际 S³ 边界填充，在盘外使用恒等映射，经闭集粘合构造整个
M 到球补集的连续回缩，严格固定补集每个点。[通用收缩引理](stable435/formal/Poincare4D/RetractionModelContractibility.lean)
再利用所有 S⁴ 到该补集映射零伦及原同伦等价，证明补集身份映射零伦；径向
等价将可缩性传至原去点空间。因此不再需要通过一般 ANR/CW 型定理完成这一步。
[独立复核](research/puncture_contractibility_peer_review/REPORT.md)逐项核对了
边界值、整个闭盖、补集上的严格恒等和两个球面维数。

## 本轮完成：实际一次附着的物理边界识别

[边界相容图册](stable435/formal/Poincare4D/ActualAttachmentBoundaryAtlas.lean)
对实际商空间 `Next` 的所有点构造完整 H⁴ 图，并在每张图的整个定义域证明：
法向坐标为零，当且仅当属于两侧保留边界的实际商像。保留部分明确去掉附着
实心环面的相对内部；完整商预像、边缘极坐标和内部零点均有证明。
所得流形边界与此实际物理边界相等。[独立审计](research/actual_attachment_boundary_peer_review/REPORT.md)
检查了全部八个源码与 51 项声明。

本批 14 个本地模块、83 项公开声明在作者检查和独立复核后并入主工程，原
182 份证明源码不变，仅迁移必要导入；[整合记录](research/build435stable/boundary-puncture-contractibility-integration.json)
及统一记录保存全部证据。最终与 ℝ⁴ 的同胚识别及完整四维庞加莱定理仍未完成。

## 本轮完成：实际有限线性塔的四维图册归纳

[有限塔图册](stable435/formal/Poincare4D/FiniteTowerAtlas.lean)对既有真实商空间
`Stage sign n` 的任意符号序列、任意有限层 n 构造完整 H⁴ 图册，证明第二可数性
及 C⁰ 带边界四维流形结构。递归只保存原商空间与最后子块包含映射。
[最后子块开邻域](stable435/formal/Poincare4D/FiniteTowerOpenChild.lean)导出真正
开嵌入及整个下一附着标记的连续分解；
[图册传输](stable435/formal/Poincare4D/OpenAdjunctionAtlasTransfer.lean)再通过共享
开附着空间与已证两块模型比较。每层图覆盖来自证明，没有流形或覆盖输入字段。
该结果针对有限线性塔，尚不包含一般分支塔、框架或无限极限。

## 本轮完成：原去点空间的真实可数覆盖和局部延拓

[坐标球覆盖](stable435/formal/Poincare4D/CountableChartBallCover.lean)在原题精确
假设下为每个去点空间构造可数、局部有限、开且可缩的真实坐标球覆盖，每球
闭包紧，闭包族亦局部有限。
[从属单位分解](stable435/formal/Poincare4D/NumerableChartBallCover.lean)的每个
权重具有紧支撑。没有声称任意有限交集可缩或直接套用神经复形等价。

[实际闭集延拓](stable435/formal/Poincare4D/TopologicalChartExtension.lean)将落于
单个完整欧氏图中的映射经坐标 Tietze 延拓，再映回同一真实图；一般闭集映射
在每个源点附近也有实际延拓，整个延拓像可留在指定目标开邻域。
正规 T₁ 条件属于延拓测试的环境，未加到原题流形假设中。
全局 ANE、CW 支配未在此模块构造；去点空间可缩性现已由上述直接路线证明。

本批 6 个新模块、53 项公开声明经过完整编译与独立审计后并入主工程，
原 176 份证明源码不变，仅迁移必要导入，见
[整合记录](research/build435stable/finite-tower-numerable-extension-integration.json)。

## 此前完成：通用 Hurewicz 复用与原题全部正次同伦群

从用户指定的 [frenzymath/PoincareConjecture](https://github.com/frenzymath/PoincareConjecture)
精确快照移植了通用 Hurewicz 单射定理的最小 34 源闭包，并用一个真实单纯形
坐标同胚兼容模块适配正式版 Mathlib。35 个模块保留原命名空间、来源与通知；
没有移植或宣称验证整个三维仓库。

[原题消费者](stable435/formal/Poincare4D/GeneralPunctureHomotopy.lean)在原题精确
假设下证明：任意去点空间、任意基点、所有 n≥1 的 πₙ 均平凡；任意正维标准
球面到该去点空间的连续映射均零伦。系数和奇异同调对象与既有对象以 `rfl`
核对相同，再由强归纳应用一般 Hurewicz 单射性，未增加 CW 或可缩性前提。
[独立审计](research/general-hurewicz-puncture-semantic-audit.md)逐一复核了移植
前后的 123 项原公开签名及真实坐标传输。全局可缩性现已由实际回缩路线补齐。

[局部起点](stable435/formal/Poincare4D/PunctureLocalPrerequisites.lean)另已在同样
原题假设下导出度量化、去点空间的可分性和实际 E⁴ 图册，并构造包含于任意
指定开邻域、闭包紧且可缩的真实开坐标球；未把局部可缩当作全局可缩。

另复用同一快照的 6 个一般 CW 胞腔/棱柱模块，证明
[无限骨架连续拼接](stable435/formal/Poincare4D/CWLimitPasting.lean)及
[任意维 CW 源的真实零伦](stable435/formal/Poincare4D/CWNullHomotopy.lean)。
连续性来自真实 CW 弱拓扑，逐层同伦严格保持旧骨架和两个时间端点，未假定
有限维数。[原题应用](stable435/formal/Poincare4D/CWPunctureMaps.lean)证明任意
真实 CW 复形到任意原题去点空间的映射均零伦。CW 条件仅在映射的源，尚不能
将此用于未建立 CW 型的去点空间身份映射。

## 本轮完成：实际一次附着的完整四维带边界图册

[实际边缘邻域](stable435/formal/Poincare4D/ActualEdgeNeighborhood.lean)已把原
`ActualPlumbingAttachment.Next` 的每个实际附着边缘点，与已证四维模型的
真实开子域建立同胚。两侧坐标完整附着轨迹、所有商代表的提升及完整商预像
公式均有证明，开嵌入和逆映射由此导出，没有输入邻域覆盖或流形结构。
[实际内部邻域](stable435/formal/Poincare4D/ActualInteriorNeighborhood.lean)
另覆盖所有附着盘内部点，显式包含法向零点；
[远离附着处的开分支](stable435/formal/Poincare4D/ActualAttachmentOffTrace.lean)
与真实附着轨迹穷尽所有商点。

[完整图册](stable435/formal/Poincare4D/ActualAttachmentAtlas.lean)由此为任意符号
的一次实际附着 `Next` 构造四维半空间图册，证明第二可数性及
`IsManifold (𝓡∂ 4) 0`。没有覆盖或流形结构输入；这是 C⁰ 结论。有限线性塔
图册现已完成；一般分支塔、所需框架与无限 Casson 柄标准性仍待完成。

第一批整合 10 个新本地模块及 35 个最小参考模块，新增 296 项公理查询；
[整合清单](research/build435stable/hurewicz-actual-edge-integration.json)记录全部
冻结源码到主工程的哈希，原 157 份证明源码保持不变，迁移只调整必要导入。
第二批再整合 9 个本地模块及 6 个最小参考模块、新增 119 项公理查询；
[整合记录](research/build435stable/cw-one-step-atlas-integration.json)确认原 167
份证明源码不变，新模块正文与独立审计的冻结研究源码相同，仅必要导入迁移。

## 此前完成：实际边界识别与四维附着边缘模型

[完整边界图册](stable435/formal/Poincare4D/CompactBoundaryAtlas.lean)已为实际
`BoundarySpace` 构造覆盖所有点的 E³ 图册，导出第二可数性和 C⁰ 无边界流形结构。
[相容四维图册](stable435/formal/Poincare4D/PlumbingBoundaryCompatibleAtlas.lean)
证明每张所选图的整个定义域中，法向坐标为零恰好等价于属于实际边界；
Mathlib 的流形边界、流形内部因此分别等于原先的 `boundarySet`、`interiorSet`。

[附着边缘模型](stable435/formal/Poincare4D/AttachmentEdgeHalfSpace.lean)给出
真正四维普通附着商到标准半空间的显式同胚，并识别其未粘合边界。
其中商与局部紧乘积交换的拓扑事实已单独证明，粘合面正半射线上的点
被证明进入内部。其与原实际 `Next` 的边缘坐标匹配及饱和开邻域比较现已完成；
尚未据此宣称所有有限附着阶段都是流形。

[附着内部模型](stable435/formal/Poincare4D/AttachmentInteriorGluing.lean)另已证明：
两个闭半空间沿完整边界的实际普通附着同胚于 E⁴，法向坐标分别取正、负，
三个切向坐标保持笛卡尔形式，包含法向盘中心；其与原实际 `Next` 的局部比较
现已完成，并已用于完整图册。这与边缘半空间模型相配。

此前一批合计新增 10 个模块、226 项公开声明，均有完整编译、公理检查和独立复核。
[整合记录](research/build435stable/boundary-edge-integration.json)确认只迁移
导入路径，冻结研究源码的证明正文不变。

## 此前完成：实际紧拼接空间的完整四维带边界结构

[完整图册](stable435/formal/Poincare4D/CompactPlumbingManifold.lean)已证明：
对每个符号，实际紧自拼接商 `GlobalSelfPlumbing.Space negative` 的任意一点
都有到标准四维闭半空间的真实开局部同胚，并导出第二可数性和
`IsManifold (𝓡∂ 4) 0`。没有把流形结构或图覆盖作为输入。

覆盖包含原有内部、完整侧边界的实际领圈、两个外侧单面及其角点，尤其
包含法向坐标为零的外圆面，以及基底半径恰为 2 的边界接线。显式象限
平方同胚将两面角点展平成半空间。12 个新增模块、306 项新增公开声明
已经逐项检查并独立复核，再经主工程统一构建和公理检查。

[导入迁移记录](research/build435stable/compact-atlas-integration.json)保存冻结
研究源码与主工程的哈希；迁移只改导入路径，证明正文不变。
此结论是单个实际紧块的拓扑结构，已进一步用于有限线性塔图册；所需框架
或无限 Casson 柄标准性仍待完成。

## 此前完成：实际附着同伦与有限塔

[映射柱同伦](stable435/formal/Poincare4D/MappingCylinderHomotopy.lean)构造实际
商空间的联合连续收缩、实际自由端同伦等价和严格回缩。
[同伦延拓](stable435/formal/Poincare4D/MappingCylinderFreeEndHEP.lean)由显式棱柱
回缩证明实际自由端及实际子块外标记的延拓性质。
[相对修正](stable435/formal/Poincare4D/MappingCylinderFreeEndStrong.lean)用矩形
补偿真正保持粘合标记，解决任意逆同伦之间的接缝相容问题。
[双映射柱](stable435/formal/Poincare4D/DoubleCylinderHomotopyEquiv.lean)将这一
相对同伦实际下降到粘合商；没有把粘合同伦不变性作为前提。

[普通附着比较](stable435/formal/Poincare4D/ActualAttachmentCylinderComparison.lean)
利用实际子外领口吸收，逐点识别原普通附着与映射柱附着。
[实际附着同伦型](stable435/formal/Poincare4D/ActualAttachmentHomotopyType.lean)
随后证明：实际子块包含映射本身是整个实际附着空间的同伦等价，新子块的
实际生成圆生成整个附着空间的同伦型。此前实际父包含映射零伦的结论仍保留。
这些结论均有完整编译、公理检查和独立语义复核。

## 原题仍待完成的部分

任务始终是把已有 Freedman 证明形式化，并在最新正式版检查完整原陈述。
[实际有限附着塔](stable435/formal/Poincare4D/FiniteActualPlumbingTower.lean)
已经递归构造：任意符号序列的线性紧商、紧 Hausdorff 性、父子闭嵌入、
末子块同伦等价及上一整层映射零伦均由证明导出，没有相应输入字段。
[通用有领口粘合引理](stable435/formal/Poincare4D/CollaredPushoutHomotopy.lean)
为此提供实际普通附着的严格子包含同伦等价。
已有线性无限塔的实际边界和开内部图册；后续仍需一般分支塔的相应四维结构及框架比较、所需一般无限塔与 Casson handle 的相对
标准性，以及原流形识别。原题去点空间的完整可缩性现已证明；已有标准 S⁴ 上的收缩结果不能
直接替代原流形识别。

## 此前完成：实际生成圆的统一实心环面

[周期拼接](formal435/Poincare4D/ParametricCirclePasting.lean)对任意横向参数空间
证明整个双端面相容的区间族能联合连续下降到圆。
[局部周期带](formal435/Poincare4D/BoundaryPeriodicLocal.lean)以真实三维同胚
构造局部弧族；[外部条带](formal435/Poincare4D/BoundaryPeriodicOutside.lean)
使用实际三次 Bézier 曲线和四次横向修正，证明统一正宽度、完整端面及中心
非退化导数。[联合周期族](formal435/Poincare4D/BoundaryPeriodicFamily.lean)
在实际边界中拼接两族，保留全部横向参数。

[核心嵌入](formal435/Poincare4D/BoundaryPeriodicCore.lean)从实际物理坐标和
粘接碰撞条件证明中心圆闭嵌入；
[生成性](formal435/Poincare4D/BoundaryPeriodicGenerator.lean)证明这个同一中心圆
映入整个实际紧空间是同伦等价，没有把生成元作为输入。
[局部逆](formal435/Poincare4D/BoundaryPeriodicLocalInverse.lean)、
[外部逆](formal435/Poincare4D/BoundaryPeriodicOutsideInverse.lean)与
[弧段比较](formal435/Poincare4D/BoundaryPeriodicInteriorInjectivity.lean)给出
两开放弧段的真实开逆邻域。
[端口逆](formal435/Poincare4D/BoundaryPeriodicPortInverse.lean)以整个横向端面
上的一阶导数相等、连续导数场和实际逆函数定理构造跨缝开图；
[接缝源](formal435/Poincare4D/BoundaryPeriodicSeamSource.lean)与
[接缝比较](formal435/Poincare4D/BoundaryPeriodicSeamInjectivity.lean)证明它们
与同一周期映射逐点相等，补齐两个接缝。

[紧性提取](formal435/Poincare4D/CompactCoreTube.lean)和
[闭盘限制](formal435/Poincare4D/BoundaryPeriodicDiskRestriction.lean)随后
实际应用于全部中心点。
[最终实心环面](formal435/Poincare4D/BoundaryPeriodicTube.lean)给出实际正半径
的 `S¹ × closedBall (0 : ℂ) radius` 到原边界的闭嵌入，圆盘内部限制是开嵌入，
其像包含整条中心圆；中心逐点等于上述已证生成圆。最终结论没有附加管状
邻域、局部单射、局部逆或生成性前提。

十五份新模块均完成全部公开声明公理核验和独立复核。
[最终独立审阅](research/boundary-periodic-tube-semantic-audit.md)及
[接缝独立审阅](research/boundary-periodic-seam-injectivity-semantic-audit.md)
保存实际核验证据。这个乘积管的框架尚未与所需零框架比较；真正四维递归
附着、手柄消去、Casson handle 相对标准性和原流形识别仍未完成。

## 此前完成：生成圆的三维邻域及完整横向转换

[角坐标](formal435/Poincare4D/BoundaryPhaseCoordinates.lean)构造实际短角窗口、
正半径圆的缩放同胚及窗口上的显式逆角公式。
[局部坐标](formal435/Poincare4D/BoundaryLocalFlowbox.lean)以真实剪切同胚处理
负号情形的两个折角，并给出正号直线坐标；零截面及整条原局部路径的内部覆盖
均已证明。[接缝坐标](formal435/Poincare4D/BoundaryPortFlowbox.lean)处理径向段
与水平段相接的两端折角，保留实际带符号交换和完整横向公式。
[外部坐标](formal435/Poincare4D/BoundaryOutsideFlowbox.lean)则证明严格远离
两个孔的真实开图，并给出任意紧中段的统一正宽度横向矩形。

[生成圆邻域](formal435/Poincare4D/BoundaryGeneratorNeighborhood.lean)由这些
实际开嵌入的像组成，在原边界子空间拓扑中开放，包含整条原边界圆，并具有
实际 `ChartedSpace ℝ³`。这只覆盖指定邻域，没有把整个边界预设为三维流形。

[低侧转换](formal435/Poincare4D/BoundaryLocalTransition.lean)在整片严格低侧
重建实际径向差、相位交换及共轭，证明局部边界图与接缝图逐点相等，并从实际
图导出开嵌入、精确像和逆坐标读数。
[高侧转换](formal435/Poincare4D/BoundaryOutsideTransition.lean)给出与外部图
的实际交叠同胚、双向公式及像相等，法向角保持原值。两侧转换保留全部横向
参数，不仅核对中心线。

七份源码均经独立语义、直接内核及关键公理审阅；报告包括
[局部坐标](research/boundary-local-flowbox-semantic-audit.md)、
[接缝坐标](research/boundary-port-flowbox-semantic-audit.md)、
[外部坐标](research/boundary-outside-flowbox-semantic-audit.md)、
[三维邻域](research/boundary-generator-neighborhood-semantic-audit.md)、
[低侧转换](research/boundary-local-transition-semantic-audit.md)和
[高侧转换](research/boundary-outside-transition-semantic-audit.md)。
这些旧坐标转换本身可能混合纵向与横向坐标；本轮另行构造上述联合周期族
和实际实心环面，没有仅凭旧局部图推断乘积结构。历史接口分析见
[周期管状邻域路线](research/periodic-boundary-tube-assembly-gap.md)，实际新路线见
[直接周期构造](research/periodic-boundary-direct-assembly.md)。

## 此前完成：实际边界上的嵌入生成圆

[边界定义](formal435/Poincare4D/GlobalPlumbingBoundaryDefs.lean)取此前开放内部
在实际紧商空间中的补集，并证明其实际两片表示是商映射。
[边界接缝](formal435/Poincare4D/GlobalPlumbingBoundarySeam.lean)使用法向长度
恰等于指定半径的新源，构造开环带乘圆的实际开嵌入；
[局部边界](formal435/Poincare4D/LocalPlumbingBoundary.lean)用开区间乘两个圆
的显式同胚贯穿凹角。两类开性均在整个边界子空间中证明，未从连续单射推断。

[边界环路](formal435/Poincare4D/GlobalPlumbingBoundaryLoop.lean)由实际局部
径向路径、负号情形所需的相位半圈和实际外部路径拼成。它是边界中的闭嵌入圆，
区间参数中恰好只有首尾被识别；所有局部与外部交点均已计算。
[显式圈坐标](formal435/Poincare4D/GlobalPlumbingCircleCoordinate.lean)把整个
局部块送到零，在外部具有精确的实部公式。
[生成元结论](formal435/Poincare4D/GlobalPlumbingBoundaryGenerator.lean)随后
计算两者的复合与圆上的取负同胚同伦，从而证明这个实际边界圆映入整个紧
粘接空间是同伦等价。填充它使整空间映射零伦的结论也由证明导出，没有把
生成性作为模型字段。

独立审阅包括[边界商与接缝](research/global-plumbing-boundary-seam-semantic-audit.md)、
[局部凹角](research/local-plumbing-boundary-semantic-audit.md)、
[嵌入环路](research/global-plumbing-boundary-loop-semantic-audit.md)、
[显式坐标](research/global-plumbing-circle-coordinate-semantic-audit.md)及
[生成元证明](research/global-plumbing-boundary-generator-semantic-audit.md)。
这些旧环路模块本身不构造附着实心环面；本轮新周期核心的管已构造。指定零框架
及完整边界三维图册仍未完成。

## 此前完成：实际开放四维内部

[内部集合](formal435/Poincare4D/GlobalPlumbingInterior.lean)由两侧在实际端口
上精确相容的不等式定义。完整商逆像计算证明它在原商拓扑中开放；原实际
全局同伦始终保留这个内部，并强形变收缩到实际内部核心。

[跨缝映射](formal435/Poincare4D/GlobalPlumbingSeam.lean)以两实际闭片拼接，
保留原端口坐标并证明单射。[开嵌入](formal435/Poincare4D/GlobalPlumbingSeamOpen.lean)
通过任意开源子集的完整商逆像证明，未从单射性直接推断开像。再与两类
[非缝开图](formal435/Poincare4D/GlobalPlumbingInteriorCharts.lean)一起，证明
四张实际图覆盖整个内部，构成原子空间拓扑上的
[真实四维图册](formal435/Poincare4D/GlobalPlumbingInteriorAtlas.lean)。

[开放核心](formal435/Poincare4D/GlobalPlumbingOpenCore.lean)的商拓扑由原紧
核心商映射的开目标限制证明，未把开放盘当作紧空间。
[一般商映射版本](formal435/Poincare4D/PinchedConvexQuotient.lean)随后给出
实际开放内部与实际标记圈的同伦等价，其逆映射逐点就是该圈。这不是
`S¹ × ℝ³` 的同胚识别，也没有把圈同伦等价称为正则邻域或手柄消去。

各源文件均经独立语义、直接内核及关键公理审阅，报告包括
[内部审阅](research/global-plumbing-interior-semantic-audit.md)、
[接缝开图审阅](research/global-plumbing-seam-open-semantic-audit.md)、
[完整图册审阅](research/global-plumbing-interior-atlas-semantic-audit.md)、
[开放核心审阅](research/global-plumbing-open-core-semantic-audit.md)。

## 此前完成的实际模型连接

[实际全局芯盘](formal435/Poincare4D/GlobalPlumbingCore.lean)现在由三个闭片
连续拼接得到。它在真实紧粘接商空间内具有精确的唯一双纤维，外圈逐点等于
指定外标记的零截面，像恰为外部零截面与局部两轴的并。

[局部收缩](formal435/Poincare4D/LocalPlumbingRetraction.lean)在左右带符号
端口都精确缩小法向坐标，因此[全局收缩](formal435/Poincare4D/GlobalPlumbingRetraction.lean)
可以实际下降到商空间，给出整个空间到真实芯盘像的强形变收缩，且在整个
芯盘像上全时间固定。它在外标记上保持基坐标、收缩法向坐标，没有声称固定
整个外实心环面。

[一般双点商构造](formal435/Poincare4D/PinchedConvexCore.lean)适用于任意
Hausdorff 目标中的紧凸源双点商；接入上述真实芯盘后，最终
[全空间结论](formal435/Poincare4D/GlobalPlumbingCircle.lean)证明整个紧商空间
与其实际标记圈同伦等价。逆映射正是实际嵌入的标记圈，并证明填充这个圈
足以使整空间的映射零伦。没有把圈生成性或形变收缩作为模型字段。

[局部坐标比较](formal435/Poincare4D/PlumbingCrossingChart.lean)还把整个真实
紧局部 plumbing 闭嵌入已构造的光滑交叉坐标，保留左右核心分支和端口的
精确公式；实参数与共轭符号仍独立，未无证明地认定其定向或框架对应。
[实际盘填充](formal435/Poincare4D/GlobalPlumbingFilling.lean)将真实芯盘参数化
为闭胞腔，其边界逐点等于真实外标记。因此沿此外标记的实际粘接得到具体
盘填充及相应基本群类的消去。

独立[芯盘审阅](research/global-plumbing-core-semantic-audit.md)、
[全局收缩审阅](research/global-plumbing-retraction-semantic-audit.md)、
[坐标比较审阅](research/plumbing-crossing-chart-semantic-audit.md)、
[最终圈结论审阅](research/global-plumbing-circle-semantic-audit.md)及
[填充消费者审阅](research/global-plumbing-core-consumers-semantic-audit.md)均包含
直接内核检查、公理检查与哈希记录。

## 此前保留并继续通过核验的结果

[实际奇异核心](formal435/Poincare4D/ExplicitKinkCore.lean)及其
[微分](formal435/Poincare4D/ExplicitKinkDifferential.lean)给出唯一横截双点的
多项式球面浸入，并选出保留双点和单射边界的连续闭盘核心。
[交叉坐标](formal435/Poincare4D/KinkNormalCrossingChart.lean)以显式公式证明
环境映射及逆映射都光滑，实际完整核心在目标开柱中恰有两条坐标轴分支。
这里没有把连续盘参数化称为光滑参数化。

[实际环路粘接](formal435/Poincare4D/ActualKinkLoop.lean)沿旧双点环路粘入
另一个真实奇异盘核心，并证明新核心保留自己的精确双点。
[圈收缩](formal435/Poincare4D/KinkCoreCircle.lean)和
[子核心收缩](formal435/Poincare4D/NextCoreRetraction.lean)进一步给出实际
强形变收缩；由此[有限核心塔](formal435/Poincare4D/FiniteKinkCoreTower.lean)
递归构造任意有限层，证明后继映射消去前层全部基本群元素，且每层仍与圈
同伦等价。没有错误地声称有限层自身单连通。

[局部带符号 plumbing](formal435/Poincare4D/KinkyPlumbing.lean)及
[全局商空间](formal435/Poincare4D/GlobalSelfPlumbing.lean)都使用实际坐标
粘接，紧性、Hausdorff 性与外标记嵌入由证明导出。
[外领圈](formal435/Poincare4D/GlobalPlumbingCollar.lean)的像包含整个标记的
开邻域，开性通过完整商逆像计算证明。这仍不是全局四维流形或指定零框架
的证明，也尚未与独立的二维核心塔识别。

[极限单连通性](formal435/Poincare4D/TowerLimitConnectivity.lean)证明真正的
开嵌入顺序系统中，极限单连通与阶段环路最终可填充等价。紧二维核心塔的
闭嵌入不满足该开嵌入输入，当前没有把两者混用。

独立[交叉坐标审阅](research/kink-normal-chart-semantic-audit.md)、
[全局粘接审阅](research/global-plumbing-semantic-audit.md)及
[核心塔审阅](research/finite-kink-core-tower-semantic-audit.md)连同原始检查
记录均保存在本地。以下先前完成的收缩和原题输入结果继续通过统一核验。

[有限收缩](formal435/Poincare4D/FiniteAdmissibleShrinking.lean)现在实际逐个
替换有限胞腔，保持后续胞腔的正规性、完整保护逆像和原矩形界，清除全部
大纤维值，再由精确公共同胚图得到全局右纤维直径界。没有预设收缩步骤。

[无限收缩](formal435/Poincare4D/AlternatingShrinking.lean)实际交替两次有限
收缩和转置，构造双向严格直径控制的闭邻域，再递归生成嵌套闭关系序列。
双向满投影和直径趋零给出真实极限同胚。最终结论：**已经是标准 S⁴ 的
源、靶之间**，连续满射的奇异值满足明确的 `HasFlatCellNeighborhoods` 和
nowhere dense 条件，则该满射可由同胚一致逼近。

[相对收缩](formal435/Poincare4D/RelativeSphereShrinking.lean)进一步保留指定
闭正规目标集上的完整关系图，得到在其完整逆像上逐点等于原映射的同胚。
[补集限制](formal435/Poincare4D/RelativeShrinkingComplements.lean)还证明完整
受保护逆像相等，构造实际补集同胚及单点纤维情形的去点同胚，保持原球面
度量界；没有声称换成欧氏度量后仍一致逼近。

[纤维胞腔性](formal435/Poincare4D/NearHomeomorphismFibers.lean)从实际逼近
同胚构造完整纤维的任意小胞腔邻域，再由完整球面收缩推出每个纤维 cellular。
这里没有把 cellularity 当作普通全局可缩性。

[低阶同伦](formal435/Poincare4D/PunctureLowHomotopy.lean)从原题精确假设
证明任意穿孔空间的 π₂、π₃ 消失及任意 S²、S³ 映射零伦。该模块单独不证明
穿孔空间可缩；此前[接口检查](research/puncture_contractibility_gap/README.md)记录的
可缩性缺口，现已由主工程的直接回缩路线解决。

独立[收缩审阅](research/sphere-shrinking-semantic-audit.md)和
[相对收缩审阅](research/relative-sphere-shrinking-semantic-audit.md)及各模块
构建、公理记录均已保存。显式 flat 条件没有被无证明地认作所有文献中的
一般 tame-zero 定义。

## 已保留的原题输入与真正剩余核心

从原题精确假设已得到紧性、第二可数性、单连通性、穿孔整系数无环性、
穿孔单连通性、穿孔可缩性及无穷远单连通性；原题与存在欧氏穿孔同胚的等价也已证明。

实际四维坐标粘接商与其真实奇异芯盘之间的强形变收缩已完成。新的实际
嵌入生成圆及其统一正半径实心环面也已构造。整个紧商的边界处理、实际
附着商的四维流形识别、递归有限阶段及实际无限分支塔的图册和单连通性
均已完成并合入。仍须完成指定零标架的识别、与所需 Casson 柄附着对的
比较，以及原流形中的受控环境实现。形变收缩不等于可逆环境压缩或手柄消去；
现有四维开放塔的构造和单连通性不等于其相对标准性。

仍须将已构造的无限塔识别为所需的带标架 Casson 柄，完成 design/gap 商及其相对标准性，或
完成另一条严格四维识别路线，最终从原题输入得到 `M \ {p} ≃ₜ ℝ⁴`。
具体下一构造入口见 [Casson handle 源码接口检查](research/casson-handle-core-entry.md)。
历史[附着实心环面接口](research/boundary-generator-torus-entry.md)曾列出管状
邻域义务；实际闭盘管和四维附着现已完成，指定零标架的比较仍须证明。
最新[下一构造缺口](research/after-periodic-tube-next-gap.md)给出实际附着参数化、
父侧领口及零框架比较的分别义务，已重新核对原文第 376–377 页。
当前 Schoenflies 和球面收缩分支的源已经是标准 S⁴，不能循环用于证明一般
同伦球面标准。缺失核心没有被换成公理、结构字段或原题的额外假设。

## 固定基础及验收状态

[原目标](problem.md)不变。参考库固定于
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`，当前正式版主工程的 Mathlib 固定于
`56a005855ea17e0b0958f73ec801ae140b0a1679`。旧工程的
`c55e6e786f49471c72fbddbec5415808896aec1e` 仅为历史版本。`sources/` 没有更改。
只构建了所需闭包，未认证整个参考库。

原高维接口的 `5 ≤ n` 及 h-cobordism 维数条件不能直接实例化为本题，
见[高维审计](analysis/highdim-audit.md)。冻结 Lean 4.32.2 直接兼容探测的
失败日志在 [research/build432](research/build432/)。

目前没有完整候选解，因此未运行完整目标 comparator／nanoda 验收，也没有
上传部分成果。完整结论出现后仍需核验精确陈述、全部依赖和相应版本，再提交。
