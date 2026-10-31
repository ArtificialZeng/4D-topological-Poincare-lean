# 当前 unit-boundary 的真实 polar room：作者报告

## 已实际证明的精确内容

本包只使用 SAME 当前 `cap : ℂ → X`、SAME 当前物理 partial chart `c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞`、`beta` 与 `theta0 : Circle`。来源与模型仍是旧 `ActualBoundaryTwistStrip.Four` / `ActualNativeTwistRoom.sourceModel`；Four 顺序严格为 `(u,x,v,y)`，旧中心严格为 `![1/2,0,0,0]`。

字面非线性 map 为

`Psi q = (theta0 * exp (I * (q0 - 1/2)) * (1 - q2), beta + (q1 + I*q3))`。

`polarCLE theta0` 是真正连续实线性等价，其 map 为

`L(a,b,d,e) = (theta0*(I*a-d), b+I*e)`，

inverse 为

`L^-1(z,w) = ![(z/theta0).im, w.re, -(z/theta0).re, w.im]`。

`polarLinear_left/right` 真实证明双逆，非假设可逆性。`polar_smooth` 真实证明 literal Psi 为 `ContDiff ℝ ∞`；`polar_hasFDerivAt` 通过 `Complex.ofRealCLM`、真实 phase/exp/乘积 chain rule 证明同一 Psi 在旧 nativeCenter 处的实际导数就是上述 CLE。第一冻结 raw `unitBoundaryPolarJetTarget` 已由 `unitBoundaryPolarJetTarget_holds` 供应。

## 真实局部逆与物理图卡

第二 raw 只接受正的 `a`、原点 `(theta0,beta)∈c.source`、caller U 开且含 `c(theta0,beta)`，以及原来的字面 collar law：当 `abs(norm z-1)<a` 时 `cap z=c(z,beta)`。不输入成功图卡、成功 room、全局 exp 单射或期望导数。

`polar_partial_room` 对同一真实 Psi 应用官方 4.35 的 `ContDiffAt.toOpenPartialHomeomorph`。先由实际导数的连续性与 CLE 开邻域，选择每点真实可逆导数的开集；再与 `Psi^-1 V` 及 `abs(q2)<min(a/2,1/2)` 相交。限制后的实际 open partial homeomorphism 在其整个 target 上逐点用 `OpenPartialHomeomorph.contDiffAt_symm` 证明逆光滑，之后填入真实 `PartialDiffeomorph`。并非仅证明中心逆光滑就冒充整个逆域光滑。

对物理 caller `V=c.source∩c^-1 U`，`PolarRoomCore` 返回 SAME `polar.trans c`。输出有真实 centre/source/range、整个 source 的 clock 界、整个 target⊆U 与所有 source 点值⊆U。总函数公式仍逐字 `chart q=c(Psi q)`；单射及 inverse laws 只由真实局部 source/target 解释，没有声称全局 exp 可逆。

基线用 clock 界给 `1-v>0`，真实计算 `norm(theta0*exp(I*(u-1/2))*(1-v))=1-v`，再用原 collar law 得

`chart ![u,0,v,0] = cap(theta0*exp(I*(u-1/2))*(1-v))`。

规定的 OLD 第一实法向射线保持逐点公式

`chart ![u,r,0,0] = c(theta0*exp(I*(u-1/2)), beta+r)`。

这里没有把第一列改成负号、四分之一转角、自由法向量或径向规范。完整 Four→canonical complex-product 次序的 ambient orientation 未被指定为正；未来实际 orientation factor 必须保留。本文不把源码审阅指出的符号变成额外已编译 orientation theorem。

## 已编译供应者与真实 consumer

公开接口在 `UnitBoundaryPolarMain.lean`：

```lean
Poincare4D.ActualUnitBoundaryPolarRoom.actual_unit_boundary_polar_jet
Poincare4D.ActualUnitBoundaryPolarRoom.actual_unit_boundary_polar_room
```

二者精确供应冻结 raw。Task 的真实后继是在当前单位圆参数下迁移既有 `IntegerFrequencyPatchTarget` / `multiPatch` 和 `FrequencyBottomReading.bottom_e1_not_range`；后继还需从本包 pointwise prescribed ray 和真实 chain rule 建立 OLD Gamma 第一列的 native 导数识别，再供应修改后的 section。这个包提供局部参数/物理 room/RAY，尚未做该修改或新 section。

## 不可扩大的边界

本包没有改变 cap、没有执行 integer patch、没有供应 framing repair、新 ledger、规定相对 Euler 公式或整数零。旧 lens 改盘没有被重命名为当前 cap。未来任意 integer boundary patch 会改变 inward derivative，因此不能在修改后的 cap 上直接继承 OLD full annulus `cap=c(z,beta)`、OLD M 或 whole two-normal-disk recognition。原题、规定 Whitney framing、嵌入 Whitney/DET、无限 Casson/受控收缩及实际柄消去等仍须真实后继证明。

冻结 raw：`8c075501ae1aacae160552fdb838f027c769b280`，早于 Core。所有源码、失败尝试、有限保护与 provenance 保留。标准门禁和具体历史计数见 `VERIFICATION.json`；作者编译/门禁不等于独立数学语义审查。Root 负责 host commit，本作者没有 Git commit、foreign-source 修改或新模型启动。

## 最终实际门禁与历史

七个最终模块全部官方 Lean4.35 编译成功且零警告：Target002、PolarLinear002、PolarJetCore004、PolarLocalIFT002、PolarRoomCore002、Main001、Audit001。完整 owned 门禁 ALL88/private0/generated21，实际 proof dependency closure35740，17 个真实供应者与两个 exact raw 均验明，只有标准三公理。实际 IFT、整个目标上的 inverse smooth、PartialDiffeomorph.trans 与真实 exp chain-rule 供应者均在实际闭包中。

`VERIFICATION.json` 又核对了每个最终源与成功 snapshot、log、object、effective first object、环境/guarded wrapper 字节，以及冻结 raw 的实际 Git 字节。14 次尝试完整保留，6 次失败都是普通 elaboration/rewriting 修复，没有 timeout/RSS guard hit。Target001 的 CLE→CLM coercion缺失；Jet001 的 real→complex ContDiff 与两处 algebra/linter 整理；Jet002/003 的明确 CLM 推断及 ContDiff.mul API；LocalIFT001 的有限向量零坐标展开；Room001 的 complex norm cast和partial/open coercion rewrite。PolarLinear001成功有一个unused-simp warning，002删除该冗余参数；所有最终模块零警告。240s、8GiB RSS、8M heartbeats 原保护均未改变。

作者 gate 并非独立数学语义审查；后者尚未进行。Root host proof commit 在此作者交接时待记录。
