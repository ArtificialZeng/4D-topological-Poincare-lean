# Freedman 四维拓扑庞加莱定理的 Lean 4 形式化证明

[English](README.md) | **简体中文**

> **当前状态（2026-12-08）：100% 无条件证明完成并通过独立净室根闸门（`ROOT READY`）。**  
> 根定理 `Poincare4DModern.Final.poincare_4d_topological` 已在 **Lean 4.35.0 + Mathlib4** 下从源码完整编译通过：**零未证假设**、**零 `sorry` / `admit`**、**零自定义公理**。在其 **4,608 个源码文件（共 `2,287,059` 行 Lean 代码）** 组成的完整传递证明闭包中，经内核级全常量图遍历（共 **151,778** 个内核常量），严格仅依赖 Lean 的三条标准公理（`propext`、`Classical.choice`、`Quot.sound`）。

---

## 目录

1. [项目概览与核心定理](#1-项目概览与核心定理)
2. [一键复核与从零净室编译命令](#2-一键复核与从零净室编译命令)
3. [代码规模统计：文件数、行数与模块分布](#3-代码规模统计文件数行数与模块分布)
4. [数学架构与模块组合方式](#4-数学架构与模块组合方式)
5. [项目历时与演进时间线（共 52 天）](#5-项目历时与演进时间线共-52-天)
6. [形式化验收纪律与多智能体协作工程](#6-形式化验收纪律与多智能体协作工程)
7. [仓库目录结构](#7-仓库目录结构)
8. [核心数学参考文献](#8-核心数学参考文献)
9. [许可证与署名](#9-许可证与署名)

---

## 1. 项目概览与核心定理

1982 年，Michael H. Freedman 证明了**四维拓扑庞加莱猜想（4D Topological Poincaré Theorem）**：任何与四维球面 $S^4$ 同伦等价的四维拓扑流形必同胚于 $S^4$。与高维流形（$n \ge 5$，Smale）和三维流形（$n = 3$，Perelman）截然不同，四维流形无法通过有限步光滑 Whitney 技巧消去几何自交点，必须依赖无穷受控拓扑构造——带帽探索体（capped gropes）、塔（towers）、Casson 柄以及 Bing–Whitehead 收缩理论——其核心支柱即为**圆盘嵌入定理（Disc Embedding Theorem, DET）**。

本仓库在 **Lean 4（`v4.35.0`）+ Mathlib4** 上给出了四维拓扑庞加莱定理的完整、无条件机器验证证明。证明主干位于 `poincare4d_modern/`，采用 Behrens–Kalmár–Kim–Powell–Ray《*The Disc Embedding Theorem*》（牛津大学出版社，2021）与 Freedman–Quinn《*Topology of 4-Manifolds*》（1990）的现代双尺度受控圆盘嵌入架构。

### 根定理原文（`poincare4d_modern/Poincare4DModern/Final/Poincare4DTopological.lean`）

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

定理在 Mathlib 标准定义下的精确含义：
- `M : Type*` 是跨任意宇宙层级的 Hausdorff（`[T2Space M]`）**四维拓扑流形**（`[ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]`），**不假设 `M` 具有任何光滑结构**；
- `h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1` 是 `M` 与 $\mathbb{R}^5$ 中单位四维球面 $S^4$ 之间的**同伦等价**（`ContinuousMap.HomotopyEquiv`）；
- 结论 `Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)` 给出 `M` 与 $S^4$ 之间存在**同胚映射**（`Homeomorph`），即 $M \cong_{\mathrm{top}} S^4$。

### 独立内核闸门终验指标

| 核验项 | 独立净室实测结果 |
| :--- | :--- |
| **根定理全名** | `Poincare4DModern.Final.poincare_4d_topological` |
| **根定理源文件** | `poincare4d_modern/Poincare4DModern/Final/Poincare4DTopological.lean`（SHA-256: `28b2d59035fa66a1...`） |
| **Lean 编译器版本** | `leanprover/lean4:v4.35.0` |
| **锁定 Mathlib4 版本** | `56a005855ea17e0b0958f73ec801ae140b0a1679`（`v4.35.0`） |
| **非 Mathlib 传递源码闭包规模** | **4,608** 个 `.lean` 文件（共 **2,287,059** 行 Lean 代码） |
| **内核常量图全遍历规模（`walk_root`）** | **151,778** 个内核常量 |
| **依赖公理集合（`#print axioms` & 全图遍历）** | `[propext, Classical.choice, Quot.sound]`（仅三条标准公理） |
| **`sorryAx` / 自定义 `axiom` / `opaque`** | **0**（`sorryAx_reached = false`） |
| **未知常量 / `unsafe` / `partial` 定义** | **0**（`unknown = 0 []`，`unsafe_or_partial = 0 []`） |

---

## 2. 一键复核与从零净室编译命令

任何人在 **macOS** 或 **Linux** 环境下克隆本仓库后，只需运行根目录下的单一脚本 `./verify_poincare4d.sh`，即可自动完成源码完整性审计、工具链与锁定版 Mathlib4 缓存拉取、零预编译遮蔽（Zero-Overlay）拓扑序全量源码编译及 Lean 内核常量图终验。

### 一键完整复核（新机器克隆即用）

```bash
git clone https://github.com/ArtificialZeng/4D-topological-Poincare-lean.git
cd 4D-topological-Poincare-lean
./verify_poincare4d.sh
```

### `./verify_poincare4d.sh` 自动执行的四步闭环流程

1. **`[Step 1/4]` 4,608 模块源码拓扑闭包与禁用词审计（约 15–25 秒）**  
   逐字节核对 `Poincare4DTopological.lean` 中的根定理类型签名与原始冻结规范完全一致；校验 `ROOT_BUILD_ORDER.txt` 中全部 `4,608` 个传递依赖模块的 `.lean` 源文件真实存在、无依赖环、拓扑顺序严格合法且与 `ROOT_CLOSURE_MANIFEST.txt` 的 SHA-256 一致；剥离全部 `2,287,059` 行源码中的注释与字符串后，扫描确认全闭包 **`0` 处** `sorry`、`admit`、`axiom`、`opaque`、`unsafe`、`partial`、`implemented_by` 或 `extern`。
2. **`[Step 2/4]` 自动解析 Lean 4.35.0 工具链与锁定版 Mathlib4 缓存（首次约 30–90 秒）**  
   自动检测 `leanprover/lean4:v4.35.0`（若未安装 `elan` 会自动引导安装），并通过 `lake exe cache get` 自动下载精确锁定提交（`56a005855ea1`）的 Mathlib4 官方预编译 `.olean` 缓存。
3. **`[Step 3/4]` 纯零 Overlay 净室拓扑序全量源码编译**  
   按照严格依赖拓扑序，将全部 `4,608` 个非 Mathlib `.lean` 源文件从零编译至独立净室目录 `poincare4d_modern/.clean_verify_out`（`LEAN_PATH` 严格仅含该净室输出目录与外部 Mathlib4 包，完全隔离任何历史预编译产物）。编译支持**断点自动续编**与上游变更自动失效重编。
4. **`[Step 4/4]` Lean 内核级全常量依赖图遍历闸门（`walk_root`）**  
   直接调用 Lean 4.35.0 内核加载编译后的根定理 `Poincare4DModern.Final.poincare_4d_topological`，输出 `#check`、`#print axioms`，并遍历环境中的全部 `151,778` 个可达常量，验证 `sorryAx_reached=false`、`unknown=0 []`、`unsafe_or_partial=0 []`。

### 常用复核参数与分步模式

```bash
# 极速源码审计模式（约 20 秒）：仅核查 4,608 个源文件的签名、拓扑序、哈希清单与零禁用词
./verify_poincare4d.sh --audit-only

# 手动指定并行编译进程数（默认按本机 CPU 核数与内存自动计算安全并发度）
./verify_poincare4d.sh --jobs 6

# 强制清空已有净室输出目录，彻底从零全量重编
./verify_poincare4d.sh --clean --jobs 6

# 在已完成编译的净室目录上，单独重跑 30 秒内核常量图遍历闸门
./verify_poincare4d.sh --gate-only

# 说明：poincare4d_modern/lakefile.toml 刻意不把 vendor/layer_a2 与 vendor/oai_smooth_sphere 混入同一 Lake 根，
# 因此全量 4,608 模块的权威纯零 Overlay 复现构建请直接使用上方 ./verify_poincare4d.sh
```

> **硬件与耗时说明**：从源码全量编译 229 万行四维微分与几何拓扑代码对内存有一定要求（大型 `Core/` 模块单个 `lean` 编译进程峰值约占 3–4 GiB 内存）。脚本默认将 `--jobs` 自动限制为 `min(CPU核数, 内存GB / 4, 8)`。在 32 GiB 以上内存机器使用 `--jobs 8` 时，首次全量净室冷编译约需 4–7 小时；`--audit-only` 源码全量静态复核仅需约 20 秒。

---

## 3. 代码规模统计：文件数、行数与模块分布

### A. 根定理 `poincare_4d_topological` 精确传递证明闭包（`4,608` 个文件，`2,287,059` 行）

以下每一个模块均被根文件 `Poincare4DModern/Final/Poincare4DTopological.lean` 传递引用（完整拓扑序清单见 `poincare4d_modern/coord_lead/W2/ROOT_BUILD_ORDER.txt`）：

| 子系统 / 目录路径 | `.lean` 文件数 | 代码行数 | 源码体积 | 核心数学职责 |
| :--- | ---: | ---: | ---: | :--- |
| `Poincare4DModern/Core`（支柱 1A 主体与双尺度 DET 核心） | 1,617 | 1,129,141 | 67.65 MiB | Stage 1–4 受控带帽探索体（gropes）、Clifford 法丛提升、Whitney 移动与补全、Casson 柄与星形收缩核心 |
| `Poincare4DModern/Outer`（外层四维/五维管线） | 411 | 384,278 | 23.05 MiB | BKKPR 外层归约管线：穿孔流形光滑化、Kirby 环面浸入技巧、五维受控光滑 $h$-配边、柄消去与领口粘合 |
| `Poincare4DModern/Core`（支柱 1B：`hP1B_v3`） | 395 | 301,016 | 19.58 MiB | 分支探索体到塔（Grope-to-Tower）升维、横截对偶二维球面构造、向内重参数化领口交接（`cdxUltra3A_hP1B_v3_uncond`） |
| `vendor/layer_a2`（微分拓扑与配边基础库） | 1,518 | 258,640 | 12.05 MiB | 带边与带角光滑流形、浸入、横截性、管状邻域与配边基础工具。含项目自研代码及 DifferentialGeometry、PoincareLib（[来源](#9-许可证与署名)） |
| `vendor/oai_smooth_sphere`（光滑四维球面塔基础库） | 462 | 72,381 | 3.57 MiB | 引入并桥接的 `openai/math` 塔类型与四维光滑塔圆盘填充基础设施（`fill_tower_disk`） |
| `Poincare4DModern/Core`（支柱 1A 终局收官链：`SwFinal_*`） | 161 | 63,457 | 4.20 MiB | 四步静态外包络 DAG（`SwFinal_99B`）、通用 $m$-斑内墙坐标卡接口（`SwFinal_98B`）、两阶段径向螺旋滑移与弯曲环面背弧交换微分同胚（`swFinal99B_hP1A_v3_uncond`） |
| `Poincare4DModern/DiffTop`（四维微分拓扑专有层） | 26 | 60,295 | 3.33 MiB | 四维坐标卡拼接、紧支集环境同痕（ambient isotopy）、拐角磨光与局部微分同胚延拓 |
| `Poincare4DModern/Decomposition`（分解空间与收缩理论） | 6 | 14,428 | 0.71 MiB | 上半连续分解（USC）、星形与递归星形集、Bing–Whitehead 收缩定理（`BallToBall`、`BingWhitehead`） |
| `Poincare4DModern/Algebra`（受控代数层） | 2 | 2,970 | 0.14 MiB | $\varepsilon$-受控幺模相交形式与受控链复形折叠（`ControlledUnimodular`、`ControlledChainFolding`） |
| `Poincare4DModern/Final`（顶层宇宙归约与根定理） | 3 | 294 | 0.02 MiB | 宇宙多态归约（`MasterReductionV2`）、单支柱总桥（`Frontier_Swarm_V15`）、根定理（`Poincare4DTopological`） |
| `Poincare4DModern/Accept`（外层步骤闭合封装） | 7 | 159 | 0.01 MiB | 外层管线 Step 1B / Step 2 / Step 3 无条件闭合定理导出（`Swarm_S1B`、`S2`、`Swarm_S3`） |
| **根定理有效证明闭包合计** | **4,608** | **2,287,059** | **134.30 MiB** | **其中自研 `Poincare4DModern` 2,628 个文件（`1,956,038` 行）+ 基础依赖库 1,980 个文件（`331,021` 行）** |

### B. `poincare4d_modern/` 全树规模与第一代历史探索归档

- **`poincare4d_modern/` 目录全量 `.lean` 源码**（含用于证伪过强中间假设的形式化反例/障碍定理，以及历史追踪基线 `Frontier_Swarm_V1..V14`）：共 **5,982 个 `.lean` 文件 | 3,008,966 行 Lean 代码（`178.49 MiB`）**。
- **第一代历史探索归档**（2026 年 10–11 月构建的 `stable435/`、`formal435/`、`research/`、`checkpoint/`）：约 **270 万行 Lean 代码**，完整保留在仓库中供溯源参考。全生命周期累计产出约 **570 万行** Lean 4 形式化源码。

---

## 4. 数学架构与模块组合方式

### 端到端定理组合依赖图

```text
                Poincare4DModern.Final.poincare_4d_topological
           (四维拓扑流形 M ≃ₕ S⁴  ⟹  Nonempty (M ≃ₜ S⁴))
                                      │
                                      ▼
        Frontier_Swarm_V15.poincare_4d_topological_of_one_pillar_hP1A_SwarmV15
                                      │
          ┌───────────────────────────┼───────────────────────────┐
          ▼                           ▼                           ▼
   MasterReductionV2        TwoScaleProp16InterfaceV3      外层管线三大闭合支柱
 (Type u → Type 0 宇宙归约   (双尺度光滑 C^∞ 受控圆盘      • Accept.swarm_step1b_closed
  与 BKKPR20 顶层管线拼接)     嵌入定理跨支柱冻结接口)      • Accept.step2_closed
                                      │                   • Accept.swarm_step3_closed
                         ┌────────────┴────────────┐       (Outer/ + Decomposition/
                         ▼                         ▼        + Algebra/ 共 419 文件)
                 支柱 1A: hP1A_v3          支柱 1B: hP1B_v3
            swFinal99B_hP1A_v3_uncond   cdxUltra3A_hP1B_v3_uncond
              (75,080 个内核常量)          (94,876 个内核常量)
                         │                         │
          ┌──────────────┴──────────────┐          ▼
          ▼                             ▼     分支探索体 → 塔升维
  Stage 1–3 预备探索体、          SwFinal_99B  与横截对偶球面构造
  Whitney 补全 (#2/#4/#5)       四步静态包络链 + vendor/oai_smooth_sphere
  及首轮环面分离 (Sub2.4)        • Step 0 静态外包络与图夹逼
                                • Step 1 内墙斑块与环面背弧交换
                                • Step 2 原始向内经线管构造
                                • Step 3 向外与跨分支对齐封装
```

### 五大架构层级如何逐层啮合

1. **宇宙层级归约与外层四维/五维拓扑管线（`Final/`、`Outer/`、`Decomposition/`、`Algebra/`、`Accept/`）**  
   - `MasterReductionV2.lean` 首先将任意宇宙 `Type u` 上与 $S^4$ 同伦等价的拓扑流形 `M` 归约至 `Type 0` 标准代表，挖去单点得到非紧四维拓扑流形 $M \setminus \{p\}$，并通过 Kirby 环面浸入技巧（Kirby torus trick）与穿孔光滑化赋予其受控光滑结构（`Outer/`）。
   - 随后构造五维受控光滑 $h$-配边（`Accept.swarm_step1b_closed`），利用受控幺模相交代数（`Algebra/`）与光滑受控圆盘嵌入定理消去中间维数柄，结合 Bing–Whitehead 星形分解收缩定理将 Casson 柄收缩为拓扑 2-柄（`Accept.step2_closed`、`Decomposition/`），最终由领口配对定向与 Alexander 锥化技巧（`Accept.swarm_step3_closed`）拼出全局同胚 $M \cong_{\mathrm{top}} S^4$。

2. **跨支柱双尺度圆盘嵌入冻结接口（`Core/TwoScaleProp16InterfaceV3_4D.lean`）**  
   - `twoScaleGenuineSmoothCInfDETStatement_of_v3` 将 BKKPR 第 15–19 章的光滑 $C^\infty$ 双尺度受控圆盘嵌入定理拆解为共享单一冻结几何交接结构 `P1BGeometricHandoffV3` 的两大正交支柱：**支柱 1B（`hP1B_v3`）** 与 **支柱 1A（`hP1A_v3`）**。

3. **支柱 1B —— 分支探索体升塔与横截对偶球面（`hP1B_v3`，395 个自研文件 + 462 个基础库文件）**  
   - 由 `cdxUltra3A_hP1B_v3_uncond`（`OAI_SwarmP1BDirect_Step3_CdxUltra3A_58_FinalPillarBSeal4D.lean`）无条件闭合：从高度 2 的光滑模型探索体出发，完成分支探索体到塔的升维桥接，调用 `vendor/oai_smooth_sphere` 的光滑四维塔填充引擎，并在选定基底穿孔外部构造带精确横截符号（`|manifoldTransverseSign4D| = 1`）的标架对偶二维球面及光滑穿孔归一化内领口重参数化。

4. **支柱 1A 主体 —— Stage 3 预备几何、Whitney 补全与首轮环面分离（`Core/`，1,617 个文件）**  
   - 建立 Stage 1–3 Clifford 模型提升与预备输出，无条件闭合中间层 Whitney 补全（前沿 #2、#4、#5）以及 Stage 4 第一轮环面颈部分离（`Sub2.4`）。

5. **支柱 1A 终局收官 —— 四步静态外包络 DAG 与弯曲环面背弧交换（`SwFinal_*`，161 个文件）**  
   - 在攻克最后残项 `Sub2.5` 的过程中，早期“零碰墙”中间假设（`hZeroWall`，要求穿孔基底帽在 B-搭档分支上完全避开墙障碍集 `v6StepDKbB Qv`）遇到了四维环绕/Alexander 对偶障碍；同时负交点（$\det < 0$）在局部切割坐标卡内存在同调定向障碍（$-\mu_\Sigma \neq +\mu_\Sigma \in H_1(U_{\mathrm{sub}} \setminus \Sigma_p; \mathbb{Z})$）。
   - 项目在不改动任何外层冻结接口的前提下完成了几何破局：
     - `SwFinal_98B_V3BInteriorWallContract4D.lean` 将零碰墙推广为通用 **$m$-斑内墙坐标卡合同**（允许有限 `m x : ℕ` 个受控凸坏斑并严格包含 $m = 0$ 特例）；
     - `SwFinal_99B_ChainDAGToHP1Av34D.lean` 将全部构造压成一条四步静态外包络有向无环链（`hStep0 → hStep1 → hStep2 → hStep3 → hP1A_v3`）：
       1. **`Step0Uncond4D`（`swFinal99B_step0_uncond`）**：无条件构造静态外部障碍包络 $Z_{\mathrm{out,env}}$ 与图夹逼参数；
       2. **`Step1Uncond4D`（`swFinal99B_step1_uncond`）**：在具体穿孔基底帽族 $C$ 上实施两阶段径向螺旋滑移、局部 $\Sigma_p$-拉直坐标变换 $\Psi_\Sigma$ 与竖直下移 $\Phi_{\mathrm{drop}}$，并引入按交点符号 $\tau_u$ 控制的**弯曲潜入环面背弧交换微分同胚** $\Phi_{\mathrm{backSwap}}$（`GroupA0C7C` / `GroupA0B6A`），沿环面外领口 $r_v = 1 + \varepsilon_{\mathrm{back}}$ 的背弧 $[1/2, 2\pi - 1/2]$ 交换 $j_+ \leftrightarrow j_-$，全局翻转负交点处的经线同调定向；
       3. **`Step2Uncond4D`（`swFinal99B_step2_uncond`）**：构造避开静态外包络与基底穿孔的原始向内经线管；
       4. **`Step3Uncond4D`（`swFinal99B_step3_uncond`）**：完成向内与向外经线帽的跨分支对齐组装。
     - `SwFinal_99C_Closer4D.lean` 用单行函数应用组合上述四步，无条件导出 `swFinal99B_hP1A_v3_uncond : Poincare4DModern.Core.hP1A_v3`。

---

## 5. 项目历时与演进时间线（共 52 天）

整个项目从首行提交到最终独立净室根闸门通过**总计历时 52 个自然日（`2026-10-18` – `2026-12-08`）**；其中最终获胜的第二代现代 BKKPR 证明树 `poincare4d_modern/` **从重写到 100% 闭合仅历时 7 天（`2026-12-02` – `2026-12-08`）**：

| 时间区间（北京时间 UTC+8） | 历时 | 阶段演进与关键里程碑 |
| :--- | :--- | :--- |
| **2026-10-18 – 2026-11-09** | 23 天 | **第一代探索（自底向上构造）**：由 Codex/GPT、Claude 与 DeepSeek 构建四维/五维环柄演算、Kirby 阶段流形与收缩库（历史分支累计约 270 万行 Lean），并与开源库 DifferentialGeometry、PoincareLib 共同组成底层微分拓扑基础库（`layer_a2`），但未触及根定理。 |
| **2026-11-10 – 2026-11-25** | 16 天 | **严格账本与接口证伪期**：Claude 接任主控，引入 SHA-256 陈述冻结与逐叶闭包闸门，核定真实进度约 41%，并暴露出若干带全称量词的中间冻结接口在数学上不成立；项目于 `11-25` 暂停以重构顶层路线。 |
| **2026-12-02** | 1 天 | **第二代重构（`poincare4d_modern` BKKPR 现代架构）**：Google Antigravity 按现代 BKKPR 专著自顶向下重写主干（约 20 万行无 `sorry` 代码），将根定理条件归约至双尺度圆盘嵌入定理（严格口径约 50%）。 |
| **2026-12-05 – 2026-12-07** | 3 天 | **多智能体蜂群攻坚与支柱 1B 闭合**：引入 `openai/math` 光滑四维球面塔基础库（`vendor/oai_smooth_sphere`）后重启；16 车道 Antigravity 蜂群（Gemini 4 Neon + Codex CLI）负责全部 Lean 编写，Claude 与 GPT 轮换担任战略主控、红队与独立闸门；闭合全部外层管线、无条件闭合**支柱 1B（`hP1B_v3`，94,876 常量）**，形式化证伪并淘汰 5 个过强中间假设，将支柱 1A 从 7 个残项压至最后 1 个（`Sub2.5`）。 |
| **2026-12-08 00:00 – 13:20** | 0.5 天 | **`Sub2.4` 闭合与环绕障碍定位**：闭合 `Sub2.4`（`72,032` 常量，严格进度达 ~91%），定位 B-搭档分支上 `hZeroWall` 的四维环绕障碍。 |
| **2026-12-08 13:20 – 21:36** | **8 小时** | **终局决胜冲刺（`CLAUDE_LEAD_MSG_40..59`）**：确立主控发令 + 硬时限闸门机制，冻结 $m$-斑内墙合同（`SwFinal_98B`）与四步静态包络链（`SwFinal_99B`），强制执行活跃源码 `≤ 30 KiB` 模块化红线，以环面背弧交换攻克负交点 $H_1$ 定向障碍，同步跑完 `4,608` 模块纯零 Overlay 净室重编；`21:24` 编通无条件 `swFinal99B_hP1A_v3_uncond`，`21:32` 完成根文件接线，`21:36` 通过主控独立净室根闸门（`151,778` 常量，`EXIT 0`）。 |

---

## 6. 形式化验收纪律与多智能体协作工程

超大规模几何拓扑的 AI 协同形式化能否真正收敛，取决于**接口数学真实性**与**独立内核级检验**：

1. **主控/主审与执行层严格分权**：  
   执行层（16 条并行 Antigravity 蜂群车道 + Codex CLI 车道）专职编写和编译 Lean 证明，并严格遵守单文件 `≤ 30,720` 字节模块化上限；主控与红队会话（Claude 与 GPT）不写任何正式证明代码，专职签发带明确验收标准的指令文件（`coord_lead/W2/CLAUDE_LEAD_MSG_01..59.md`）、审查接口可满足性，并在独立沙盒运行内核闭包闸门（记录于 `coord_lead/W2/CLAUDE_GATE_RESULTS.md`）。
2. **形式化反例证伪机制（拒绝用公理掩盖错误接口）**：  
   在 Lean 中，条件定理 `H → Goal` 通过编译仅能证明推导链无误，不能保证假设 `H` 非空可证。项目对中间接口持续开展红队审查：先后有 5 个过强的全称量化中间假设（如 `SwarmW13M1PreHyp`、正亏格 `R2BSub25ChildAShellSpecV2` 等）在 Lean 中被**正式编通反例定理 `¬ H`** 并果断废弃，替换为同一具体几何对象上的存在性见证链。
3. **纯零 Overlay 净室根闸门（`walk_root.lean.part`）**：  
   终局验收严禁混用日常增量编译目录 `.lake/build` 或历史 `.direct` 缓存（混用遮蔽层可能隐藏过期 `.olean` 哈希或匿名类型类实例名漂移）。全部 `4,608` 个传递依赖模块均在纯零 Overlay `LEAN_PATH` 下验证满足源码与依赖 DAG 双重时间戳单调性（`SRC_STALE = 0`、`DAG_STALE = 0`），最后从根定理常量出发遍历全部 `151,778` 个内核常量完成终审。

---

## 7. 仓库目录结构

```text
.
├── verify_poincare4d.sh                         # 跨平台一键净室编译与内核常量图终验脚本
├── LICENSE / NOTICE                             # Apache 2.0 许可证与第三方署名
├── README.md                                    # 纯英文项目主页文档
├── README_zh-CN.md                              # 纯中文项目主页文档（本文件）
├── STATUS.md                                    # 当前最终状态（ROOT READY）与第一代历史归档
├── poincare4d_modern/                           # 第二代现代 BKKPR 证明主干（Lean 4.35.0）
│   ├── Poincare4DModern/
│   │   ├── Final/
│   │   │   ├── Poincare4DTopological.lean       # ★ 根定理：poincare_4d_topological
│   │   │   ├── Frontier_Swarm_V15.lean          # 单支柱总装桥（hP1A_v3 + 已闭 hP1B_v3 + 外层管线）
│   │   │   └── MasterReductionV2.lean           # 宇宙多态归约与 BKKPR20 外层管线入口
│   │   ├── Core/                                # 双尺度 DET 核心：支柱 1A（闭包内 1,778 文件）与支柱 1B（395 文件）
│   │   ├── Outer/                               # BKKPR 四维/五维外层归约管线（闭包内 411 文件）
│   │   ├── DiffTop/                             # 四维光滑流形、拐角磨光与环境同痕（26 文件）
│   │   ├── Decomposition/                       # Bing–Whitehead 与星形分解收缩理论（闭包内 6 文件）
│   │   ├── Algebra/                             # 受控幺模相交形式与链折叠代数（2 文件）
│   │   └── Accept/                              # 外层 Step 1B / Step 2 / Step 3 闭合定理封装（7 文件）
│   ├── vendor/
│   │   ├── layer_a2/                            # 微分拓扑与配边基础库（1,518 文件）
│   │   └── oai_smooth_sphere/                   # 引入的 openai/math 光滑四维球面塔基础库（闭包内 462 文件）
│   └── coord_lead/
│       ├── tools/                               # 净室拓扑序重编脚本与内核常量图遍历闸门工具
│       ├── mathlib_deps/                        # 锁定版 Mathlib4（v4.35.0）预编译缓存拉取清单
│       └── W2/
│           ├── ROOT_BUILD_ORDER.txt             # 根定理精确 4,608 模块拓扑编译顺序表
│           ├── ROOT_CLOSURE_MANIFEST.txt        # 根定理精确 4,608 模块源码 SHA-256 校验清单
│           ├── CLAUDE_GATE_RESULTS.md           # 历次独立内核闭包闸门完整审计记录
│           └── PRE_ROOT_BRIDGE_AUDIT.md         # 零 Overlay 净室闭包与 walk_root 终验审计报告
└── stable435/ formal435/ research/ checkpoint/  # 第一代（2026 年 10–11 月）历史探索源码与检查点归档
```

---

## 8. 核心数学参考文献

1. **M. H. Freedman**, *The topology of four-dimensional manifolds*, Journal of Differential Geometry **17** (1982), no. 3, 357–453.
2. **M. H. Freedman and F. Quinn**, *Topology of 4-Manifolds*, Princeton Mathematical Series **39**, Princeton University Press, 1990.
3. **S. Behrens, B. Kalmár, M. H. Kim, M. Powell, and A. Ray (eds.)**, *The Disc Embedding Theorem*, Oxford University Press, 2021.
4. **R. C. Kirby and L. C. Siebenmann**, *Foundational Essays on Topological Manifolds, Smoothings, and Triangulations*, Annals of Mathematics Studies **88**, Princeton University Press, 1977.

---

## 9. 许可证与署名

Copyright 2026 Zijian Zeng。本项目编写的代码按 [Apache License 2.0](LICENSE) 发布。第三方代码保留各自的版权与许可证声明。

**最终证明中约 89% 的代码行由本项目完成。** 下表统计根定理依赖的 4,608 个文件，不含 Mathlib。

| 来源 | 行数 | 占比 |
| :--- | ---: | ---: |
| `Poincare4DModern`（本项目） | 195.6 万 | 约 85.5% |
| `vendor/layer_a2`（本项目代码与外部库） | 25.9 万 | 约 11.3% |
| `vendor/oai_smooth_sphere`（OpenAI，含少量本项目桥接代码） | 7.2 万 | 约 3.2% |
| **合计** | **228.7 万** | **100%** |

两个 vendor 目录里也有本项目的代码。按实际来源统计如下：

| 实际来源 | 行数 | 占比 |
| :--- | ---: | ---: |
| **本项目** | **2,040,092** | **约 89.2%** |
| [DifferentialGeometry](https://github.com/qinz1yang/differential-geometry)，含 Álvaro Begué、Ayush Khaitan、Bennett Chow、Yuan Liao 等人的工作 | 172,816 | 约 7.6% |
| [openai/math](https://github.com/openai/math) | 68,231 | 约 3.0% |
| [PoincareLib](https://github.com/frenzymath/PoincareConjecture) | 5,920 | 约 0.3% |

来源按目录划分，并与上游仓库逐个比对了文件哈希和路径。行数只反映规模，不代表数学分量：支柱 1B 依赖 OpenAI 的塔圆盘填充定理（`fill_tower_disk`），定理本身由 Freedman 于 1982 年证明。形式化建立在 [Mathlib](https://github.com/leanprover-community/mathlib4) 之上。

完整声明：[NOTICE](NOTICE) · [layer_a2 来源](poincare4d_modern/vendor/layer_a2/NOTICE) · [layer_a2 第三方文件清单](poincare4d_modern/vendor/layer_a2/THIRD_PARTY_FILES.tsv) · [OpenAI 来源](poincare4d_modern/vendor/oai_smooth_sphere/NOTICE)
