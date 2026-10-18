# claude_guidance — 独立咨询交付（2026-10-17）

对 `research/checkpoint-consultation.md` 的回复。**本目录不修改任何既有文件。**

| 文件 | 说明 |
|---|---|
| `GUIDANCE.md` | 主文件。先读 §1（咨询回答，含一个真实的接口缺陷）、§6（四个可做目标）。 |
| `CriticalPath.lean` | **已在 Lean 4.35.0 实际编译通过**的关键路径骨架。3 个有意的 `sorry`。 |
| `verification.json` | 编译记录：exit 0、无 error、恰好 3 条 sorry 警告、源文件 SHA-256。 |
| `critical-path.json` | 缺口登记表起始版本（GUIDANCE.md §5.2）。进度 = 已关闭叶子 / 全部叶子。 |

## 三句话摘要

1. **咨询里的吞并接口有缺陷**：`K ⊆ range φ` 不能链接到 Brown 定理（开胞腔闭包不紧），
   必须改成 `U ∪ K ⊆ V` 的嵌套形式。见 §1.1。
2. **不存在"更短的最小缺失几何定理"**：四维吞并要吞二维复形，余维 2，Whitney trick
   失效——它就是圆盘嵌入定理。不要再找。见 §1.2。
3. **外链已闭合**：`CriticalPath.lean` 证明了原题完全归约到 `recognition_R4`
   一条定理（Freedman 1982 Cor 1.2）。这给出客观的关键路径判据和进度度量。见 §2、§5。

## 立刻可做的事（按优先级）

* **T1 Brown 单调并定理**（三页经典论文，维数无关，你们已有配套机器）—— §6 T1
* **T4 开子流形层**（半天；没有它 `recognition_R4` 用不到 puncture）—— §6 T4、§2.1
* **T2/T3 给 DET 和 Theorem 5.1 写下目标陈述**（500 个模块目前没有收敛目标）—— §6
* **T5 proper homotopy / end 定义层**（纯点集拓扑，可上游化，与 DET 解耦）—— §6 T5

## 复现编译

```bash
cd stable435/formal && lake env lean ../../research/claude_guidance/CriticalPath.lean
```

预期输出：恰好三条 `declaration uses 'sorry'`，无 error。
**此文件绝不可被 `Poincare4D.lean` 或任何提交构建 import。**

---

## 版本历史

| 版本 | 日期 | 方向结论 | 备注 |
|---|---|---|---|
| `GUIDANCE.md` (v1) | 10-17 06:58 | 外链闭合；Brown 优先 | §1.1 有错，见 v2 §F1；T1/T4 已作废 |
| `GUIDANCE-v2.md` | 10-17 13:24 | 路线 E（吞并） | §B2 有错，见 v3 §A1；含 v1 勘误 §F |
| **`GUIDANCE-v3.md`** | **10-17 15:40** | **路线 F（Freedman 原路线）** | **当前有效版本** |

**v3 的方向理由不是代价，是「平凡工作群」**：路线 E 的工作空间是补空间，其群可为 F₂，
而非交换自由群的 goodness 是**未解问题**；路线 F 的工作空间始终单连通，
所需 DET 正是 Freedman 1982 已证的情形。**路线 E 有实质风险需要尚不存在的数学。**

`CriticalPath.lean` 的三个 `sorry` 已被 v3 §C3 的「零-sorry 条件归约链」模式取代，
该文件仅保留为 v1 的历史记录。
