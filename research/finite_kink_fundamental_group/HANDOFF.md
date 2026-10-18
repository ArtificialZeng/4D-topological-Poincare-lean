# 有限 kink 基本群计算：当前交接状态

当前任务的目标仍未完成：尚未得到 `FreeGroup (Fin n) ≃* FundamentalGroup (FiniteKinkPlumbing.Space sign) actualBasepoint`，也尚未证明该同构将自由生成元送到实际核心圆的指定 based 类。本目录交付四份真实已编译的中间证明，不把它们当作完整基本群计算。

## 已保存并验证的源码

四源仅依赖已验证的 canonical 模块和 Mathlib，不改任何旧源码。官方 Lean 4.35.0（commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`）最终作者门槛：四份完整源码 fresh 编译均 exit 0 / 空诊断 / 零警告；106 个全部公开声明查询通过，仅 `propext`、`Classical.choice`、`Quot.sound`；forbidden tokens 0；完整实际 import-header closure 的 4245 个源码哈希前后不变，无未解析 import。

机器证据：`evidence/verification.json`；公开声明和全部查询：`evidence/declarations.json`、`evidence/AxiomAudit.lean`；逐源原始日志和独立重编译对象：`evidence/`、`evidence/objects/`。冻结哈希和作用域在 `source-freeze.json`。这是作者检查，尚未做这四份新源码的独立 peer review。

- `FinitePinchedCover.lean`，30 个公开声明。对真实 `FiniteKinkCoreGraph.PinchedInterval (n+1)` 构造饱和二开覆盖 `leftOpen n`、`rightOpen n`，切点 `cut n = 4n−2`。`quotientMap_mem_left/right` 精确识别完整原像；`overlapHomeomorph n` 给真正重叠区与 `(4n−2−1/4, 4n−2+1/4)` 的同胚，故重叠可缩且单连通。提供 `basepoint n`（实坐标 0）、`overlapBasepoint n` 和其 membership；`zeroContractible` 实证 `PinchedInterval 0` 可缩。
- `FinitePinchedPrefix.lean`，30 个公开声明。`prefixClamp n s = max (-R_n) (min (4n−2) s)`；`prefixForward`、`prefixRetraction` 是真实商上的连续映射，`prefixOldHomotopy`、`prefixNewHomotopy` 给两侧完整同伦；`prefixEquiv n : PinchedInterval n ≃ₕ leftOpen n`。证明覆盖了原半径 `R_n = 4(n+1)` 到 `R_(n+1)` 的变化以及全部外侧 tails，不要求 `n > 0`。有通用且实际使用的 `descendMotion`/`continuous_descendMotion`，通过真实 quotient×I 论证联合连续性。
- `FinitePinchedCircle.lean`，34 个公开声明。`parameterPoint n k t = 4k−1+2t`，`circlePath` 从 `centerParameter (k,true)` 到相同商点（经 false 端点），明确取正向 true→false。`pinchedCircle` 及其 interval/zero 公式。`lastClamp` 将右侧送到 `[4n−1,4n+1]`，实际商圈坐标、反映射和完整同伦已构造；`lastEquiv n : loopCircle ≃ₕ rightOpen n`，所有旧 pair 的商兼容性已证明。
- `FiniteFreeSuccessor.lean`，12 个公开声明。`SuccessorFactor n false = FreeGroup (Fin n)`，`SuccessorFactor n true = Multiplicative ℤ`。通过真实 universal maps 和双逆证明构造 `freeSuccessorEquiv n : FreeGroup (Fin (n+1)) ≃* Monoid.CoprodI (SuccessorFactor n)`；`successorFromFree_castSucc` 和 `successorFromFree_last` 给精确生成元公式。没有 freeness 或 rank 假设。

所有公开常量的命名空间为 `Poincare4D.FiniteKinkFundamentalGroup`。核心商、源 interval、中心数据来自 canonical `Poincare4D.FiniteKinkCoreGraph` / `FiniteKinkIntervalQuotient`。`CircleGeneratorIndex` 的 `standardCircleLoop`、`standardCircleLoop_index` 仍在旧命名空间 `Poincare4D.TwoKinkFundamentalGroup`，后续应使用全限定名，避免与本目录 `basepoint` 等名称冲突。

## 尚未编写或完成的证明

1. 构造两个实际 open sides 的 `PathConnectedSpace`（可用已证明的 side 同伦和源 interval/circle 路径；不是原题额外假设）。
2. 选取/构造从 overlap 基点到 `prefixForward n (basepoint n)`、`lastCircle n 0` 的真实路径，以及将 overlap 基点送回 `basepoint (n+1)` 的路径；处理 based conjugation。
3. 将 `prefixEquiv`、`lastEquiv` 接到参考库 `DifferentialGeometry.Topology.VanKampen.ConnectorFreeProductCover` 的实际 `fundamentalGroupEquivFreeProductOfHomotopyEquivOfConnectors`，并用 `freeSuccessorEquiv` 和 `coprodIMulEquiv` 递归建立完整同构。`n=0` 的基本群平凡性可从现有 `zeroContractible` 导出；目前尚未写该 group endpoint。
4. 证明 `prefixForward` 将前 n 个正向圈精确送到 successor 对应圈。关键是 clamp 固定每个 `[4k−1,4k+1]`，不只固定端点。接上库的 left/right factor 公式，逐 n 证明自由生成元的 based 公式，而非仅抽象同构。
5. 通过 canonical `FiniteKinkHomotopyType.homotopyEquivPinchedInterval` 的逆传到实际有限 kink 空间，使用 `inverse_quotient_mk` 指明实际基点和实际核心圈。仍须真实证明 factorization 与 based 公式。

不得把上述缺项作为新结构字段或假设包装后称任务完成；不得从 free homotopy 直接推出未经基点变换的 based 类等式。

## 后续核心圆接口

cell_stretching 已在另一独立研究目录冻结：
`research/finite_kink_tube_generators/FiniteKinkCoreCircles.lean`，SHA256 `5092dfd8a118dc92c1dacbf0f4eb59cdf5498eda64a9275150485a1a947305a3`。

命名空间 `Poincare4D.FiniteKinkCoreCircles`：

- `connector (k : Fin n)` 是 actual source disk 上 true→false 的路径。
- `connector_coe k t` 的实际复坐标恰为 `(4k−1+2t : ℝ)`。
- `circleMap sign k`、`circleMap_interval` 给 actual coreDisk 圈。
- 圈在 `doublePoint sign k` 处 based，该点的 false/true 表示已由 actual core fibers 证明相等。

这与本目录 `parameterPoint` 取向一致。当前四源**尚未 import 或消费**该新研究文件，避免交接时跨在途整合链；后续用完整参数公式证明 `actual_circle_factorization` 即可连接，不能只认同方向文字。该 peer 研究目录自身 gate 状态须从其 `source-freeze.json` / evidence 查证。

## 复现

从项目根目录运行：

```text
python3 research/finite_kink_fundamental_group/verify.py
```

脚本使用项目内官方 stable toolchain，以 `stable435/formal` 的实际 Lake 环境为基础，将本研究路径前置；依次 fresh 编译四源到 `evidence/objects`，再查询全部公开声明并复核完整源码闭包哈希。它只重写本研究 evidence，不修改 canonical 或任何 proof source。`check.py` 是逐文件调试工具；已保存的 `*-check.log` 也均对应最终零诊断结果。

没有新增未经编译的 Lean endpoint 文件。交接按 root 最新要求暂停后续研究，所有四份 proof source 保持冻结。此目录不是整项四维庞加莱课题完成或提交成功的证据。
