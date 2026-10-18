# 可独立复用的微分拓扑基础

这里将四维形式化实际需要的基础抽成只依赖 Mathlib 的小型库。源码不导入
`Poincare4D`、`DifferentialGeometry` 或项目研究分支。当前目标是形成可供上游审阅的
贡献候选；尚未向 Mathlib 提交或合并。

**整包两版本验证均已完成**：同一份 13 个完整源码，含 11 个通用模块、一个应用与一个
统一导入，已在官方 Lean **4.35.0** 与当前 Mathlib 使用的 **4.36.0-rc1** 重新编译，
全部零诊断。每版本共 33 项公开声明，其中通用部分 32 项、应用一项，均只使用标准三公理。
统一作者证据为 `verification-435-relative/verification.json` 和
`verification-436-relative/verification.json`。
先前 12 源 / 32 项的两版本 PASS 完整保留在 `-proper` 目录。
各通用模块和闭盘应用均有已记录的独立源码复核；其中 triple/self 稳定性、proper 双值像
及相对自交分离的独立 fresh 检查使用 4.35.0，不将作者的 4.36.0-rc1 检查冒充为独审。
具体状态见 `progress.json`。这些验证复用对应版本的 Mathlib 依赖缓存，不声称
重新构建整个 Mathlib。

## 数学内容

| 文件 | 独立结论 | 假设与用途 |
| --- | --- | --- |
| `CompactImmersion.lean` | 紧参数族的统一正下界；小扰动保持线性单射；局部距离下界；自身重合点的统一分离半径 | 源为任意有限维实赋范空间，目标为任意实赋范空间；定量扰动只在原紧凸集上控制 |
| `FiniteRegularFiber.lean` | 紧集上纤维的有限性；严格可微且导数单射时的局部单射性 | 纤维有限性只需在纤维点有相对于该紧集的单射导数；无需导数满射、同维或目标完备 |
| `CompactSelfIntersections.lean` | 重合源点对的紧性与有限性；实际有限异常源点集及其外纤维唯一性 | 任意紧源集；有限维源、任意目标；在重合源点对处检验差映射导数单射 |
| `RelativeSmoothGerm.lean` | 在指定开域内精确替换光滑 germ，保留所有原一致点，控制修改支撑 | 有光滑 bump 的任意实赋范源空间；目标维数不限；紧支撑推论另要求源有限维 |
| `CompactRegularStability.lean` | 紧集上原零点处的单射线性数据，在统一小扰动下仍控制所有新零点 | 原数据连续；新数据无需连续；包含实际导数特例 |
| `CoincidenceStability.lean` | 改动一张映射时，保持紧源点对集合上的正则重合 | 使用真实差映射导数的范数估计；新映射仅需在相关源点可微 |
| `CountableImageAvoidance.lean` | 可数族较低维可微映射的像之并具有稠密补集；任意正半径球内可同时避让 | 使用 Mathlib 已有 Hausdorff 维数界；同一有限维实源，维数严格小于目标维数；不是新的 Sard 定理 |
| `CompactTripleAvoidance.lean` | 紧参数集上的非零性稳定；同一映射的两个源值与第三张固定映射的混合三重交避让稳定 | 原映射连续，新映射只需点值一致接近；无需导数条件 |
| `SelfCoincidenceStability.lean` | 同时改动同一映射的两个源值，保持紧源点对集合上的正则自身重合 | 源有限维；真实差映射的导数误差由两投影处误差之和控制；目标无需完备或有限维 |
| `ProperSelfIntersections.lean` | proper 浸入在紧靶集上的双值像有限；避开这些像后，纤维在整个源空间唯一 | 逆像紧性接现有紧源点对定理；检查不同重合对的差导数单射；不承诺紧靶集外的有限性，也不排除三重值 |
| `RelativeSelfSeparation.lean` | 精确保留受保护局部单射片时，正则缓冲区上的统一小导数扰动保持整个紧源集的近对角线单射控制 | 紧源集无需凸；目标无需有限维或完备；不要求角点可微；必须有开保护区与紧正则缓冲区的实际覆盖 |

`Applications.lean` 将通用浸入稳定性接回原四维工程所需的闭盘接口。
`GeometryFoundations.lean` 是统一导入入口。有限异常集结论仍然要求实际的浸入及
差映射导数条件；构造 Whitney 盘或证明圆盘嵌入定理是后续工作。

实际主线消费者 `../core_reembedding/ReusableFiniteWhitneySelfPosition.lean` 已用
这些新基础连接原有的相对自横截扰动构造，得到整闭盘的有限异常集和其外纤维
唯一性；完整源码在 4.35.0 编译通过，独立完整源码编译与末端公理查询也通过
（`../mathlib_foundations_peer_review/report_reusable.md`）。它属于四维工程，
未放入通用库依赖中。此项复核复用已记录的几何依赖缓存。

新增实际主线消费者 `../core_reembedding/SimultaneousWhitneyPosition.lean`
将外部横截位置与有限自身位置接成**同一个最终映射**。其末端从实际连续填充及
光滑浸入保护区出发，利用有限族外部曲面的 proper 性，将所有小扰动后的交点
捕获到紧参数集；得到指定紧核心上、针对外部整个源空间的有限横截交点，
同时保留整闭盘的有限自身异常集与保护区 germ。完整初始 Whitney 圈、所有
开盘交点进入该紧核心、三重交排除和完整边界邻域仍须另证。

该消费者的作者证据见 `../core_reembedding/simultaneous-evidence/verification.json`；
完整源码与三项公开声明的独立复核也已通过，见
`../simultaneous_whitney_position_peer_review/REPORT.md`。

新的主线消费者 `../core_reembedding/OrdinaryDiskPosition.lean` 已通过
4.35.0 完整源码编译、公开声明公理查询与独立复核。它消费新增的避让和稳定性
基础，实际构造同一张盘，保持横截性并使紧核心上的每个外部交点具有整闭盘
唯一原像；受保护分支的初始混合三重交避让仍需输入。证据见
`../core_reembedding/mixed-ordinary-evidence/verification.json` 与
`../mixed_triple_position_peer_review/ordinary-evidence/verification.json`。
该消费者本身不处理外部曲面自身纤维唯一性，也不提供原 Whitney 边界几何。

`../core_reembedding/FinitePointAvoidance.lean` 的 countable 目标避让消费者也已通过
独立 4.35.0 复核，见 `../finite_point_avoidance_peer_review/REPORT.md`；其避让范围只在
指定紧核心，且保留允许开域之外的整 germ。

原 6 源 / 21 项记录保留于 `verification-435/` 和 `verification-436/`，
8 源 / 25 项记录保留于带 `-stability` 后缀的目录，11 源 / 31 项记录保留于
带 `-triple` 后缀的目录；这些都是较早快照。
12 源 / 32 项统一验证保留在带 `-proper` 后缀的目录；当前 13 源 / 33 项采用
带 `-relative` 后缀的新目录。迁移前的五份 bundle 控制文件另存于
`bundle-control-before-relative/`，旧验证目录不被覆盖。

新增相对分离定理解决的是角点一般位置机器所需的统一分析估计：所有扰动共用的
分离半径在扰动之前选定。受保护角点的旧映射局部单射性、精确保留邻域和避角点的
正则缓冲区仍须由真实 Whitney 盘几何提供；该定理不冒充这些几何输入的构造。
详见 `RELATIVE_SELF_SEPARATION_REPORT.md` 和
`../corner_separation_design/REPORT.md`。

最新实际消费者 `../core_reembedding/TwoSidedOrdinaryPosition.lean` 已进一步消费
`ProperSelfIntersections`：在统一紧目标区域提取外部曲面的全部多值点像，再实际
扰动盘避开这些有限坏点，同时保住先前盘侧普通性。该最终盘对每个固定外部
参数化具有整源纤维唯一性；源码与两项公开声明均经 4.35.0 作者及独立检查。
这仍不包含跨参数化的联合纤维唯一性、所有开盘交点覆盖或原始角点边界构造。
详见 `../core_reembedding/TWO_SIDED_ORDINARY_POSITION_REPORT.md`。

## 验证方式

基线为官方 Lean **4.35.0** 和未修改的 Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`。`environment.json` 是本机独立编译环境，
只含本目录、Mathlib 及其依赖和官方工具链路径。

本目录的 `lakefile.toml` 和 `lean-toolchain` 固定相同版本；在具备 Lean 工具链的独立
环境中，可用 `lake update`、`lake exe cache get`、`lake build` 复建。
已执行的逐源编译、公理查询、源码哈希和独立复核以具体 `verification.json` 为准。

当前 Mathlib 主分支另行固定为
`fbc1661a327737928fe9d69b74f7deaa09eecfbc`，使用 **4.36.0-rc1**；隔离 checkout
中的兼容性验证已通过，其 Mathlib 源码未修改。适配仅给 `CompactImmersion` 中
一个回调补充显式类型标注；没有改变任何定理陈述。最终相同源码已再次通过
4.35.0 验证。兼容改动另经独立差分复核、完整源码编译和全部四项公理查询
（`../mathlib_foundations_peer_review/COMPATIBILITY_DELTA.md`）。先前独立证据保留
其原始源码快照；最终依赖下的实际消费者又重新编译并通过公理检查，见
`verification-consumer-final/verification.json`。

在本工作区重现已执行的验证：

```sh
python3 research/mathlib_foundations/verify.py
python3 research/mathlib_foundations/verify.py --upstream
```

脚本清空各版本自己的候选对象目录，逐个重新编译全部 13 个源码，再查询每一项
公开声明的公理依赖；五份新增模块（含 `RelativeSelfSeparation`）的源码同时与其
冻结 manifest 核对，manifest 本身也纳入配置前后哈希检查。
具体版本、源码 SHA-256、配置前后哈希、命令和日志均在两个验证目录中。
本次总检查没有重新扫描或重建全部 Mathlib 依赖闭包。

## 复用与来源

这些是经典数学结果的形式化及 API 整理，不主张新的数学发现。证明复用了 Mathlib
已有的紧集取极小值、Lebesgue 数、反 Lipschitz 估计、均值不等式、孤立纤维与光滑
bump 接口。最新版本的重复项检索见相邻目录
`../mathlib_foundations_peer_review/UPSTREAM_DUPLICATION_AUDIT.md`。

开发来源为本工程的 `whitney_self_position_bridge`、`core_reembedding` 和
`whitney_boundary_realization` 中已核验的具体证明。此处重新泛化了空间、正则性和
维数假设，并移除了项目专用导入。

## 上游准备状态

下一步按数学依赖拆分小贡献，落实 Mathlib 文件位置、命名、作者信息及必要的下游
应用，再接受维护者的设计审查；上游审阅仍可能要求调整命名、文件归属或抽象层级。
源码由 AI 辅助生成，这一来源应公开披露。
Mathlib 的[贡献说明](https://leanprover-community.github.io/contribute/index.html)
要求提交者理解并能独立解释证明及设计，并披露 AI 的使用。现阶段交付的是本地
可检查候选，未代用户发布评论、PR 或作出合入承诺。

新增实际消费者：`../core_reembedding/CorneredSelfSeparation.lean` 已将受保护非光滑区域的统一分离定理用于实际双 cutoff 扰动族；官方 4.35 全源及唯一公开声明通过作者和独立检查。它不声称原 Whitney 边界数据已经构造。
