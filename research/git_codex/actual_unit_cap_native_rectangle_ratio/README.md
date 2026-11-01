# 同一原始帽盘的整个矩形实际新旧法向读数比值

精确任务：CX-UNIT-CAP-NATIVE-RECTANGLE-RATIO-20261101。
Raw 已由 root 冻结于 e745ef2178c7747fd055f22215238a80c2a4372e；原始 Target002 字节未更改。

当前：作者封包完成并释放写入。12 个最终模块（10 数学模块+2 门禁）官方 Lean 4.35 编译零警告；完整门禁 ALL110/private0/generated20、实际依赖闭包54037、35实际supplier、2冻结raw及expanded类型通过。59个selected provider源/对象/回执/Git绑定通过。最终证据见 VERIFICATION.json；这不是独立数学语义审查，也不是原题完成。

快速接续先读：

1. REPORT.md 和 HANDOFF.json，精确状态见 VERIFICATION.json。
2. source/UnitRectangleRatioTarget.lean：两个冻结原始目标及 UnitRectangleRatioData。
3. source/UnitRectangleRatioConsumer.lean：真正 primitive-only consumer；内部调用真实 section/insertion、relative matching、rectangle coordinates。
4. source/UnitRatioOldGeometry.lean / UnitRatioOldReading.lean：整个矩形真实旧商类非零和实际全局坐标连续 denominator。
5. source/UnitRatioOldBottom.lean / UnitRatioSides.lean / UnitRatioFrontier.lean：真实边界射线、同一 epsilon 抵消、三侧实际运输、genuine frontier quotient。
6. PROOF_PLAN.md：具体证明 DAG；CANDIDATE.json 包含当前作者编译绑定。

公共供应者（namespace Poincare4D.ActualUnitCapNativeRectangleRatio）：

- `actual_chosen_unit_rectangle_ratio : unitRectangleRatioChosenTarget` 保留 caller SAME 旧 M/Dold 和 SAME L/Sec/Match/R。
- `actual_unit_rectangle_ratio : unitRectangleRatioPrimitiveTarget` 只输入真实旧原始几何和旧 M/Dold，内部产生 L、Sec、Match、R 与实际 ratio 数据。

实际输出：

- OLD physical baseline 的真 chart derivative CLE，经真实 cap 点等式运输；其 e1 商类在整个 rectangle 非零。
- gOld 真由 SAME Dold globalTrivialization 读取，整个 rectangle 连续且不为零；不是指定模型函数。
- gNew 真由 SAME Match.integer.diskCoordinates 读取。实际 transition 是该坐标与 R.Q.symm 的复合，joint continuous，保持 every native vector 公式。
- 真正 frontier(rectangle) 上字面 rho=gNew/gOld 连续且非零；另外三边 rho=1，底边 rho=实际新旧 global loopQuotient。
- 正 epsilon 只通过真实 ray 导数和已证明 epsilon>0 抵消；三侧使用实际图卡点、tangentTransport 和 unchanged_matching。

本封包不证明整数改变公式、零障碍、Whitney 规定身份或完整 Freedman/4D Poincaré 原题。gNew 仅在真实 frontier 上证明非零，不声称整个 rectangle 上无零。未继承新 cap 的旧完整 annulus/双法向盘标记。Root 后续 current unit-circle 与 rectangle bottom 均 u=0→1；此封包不使用旧 lens 负向绕数约定。

构建仅用 environment/build.py 的官方受保护环境。保留 240 秒、8 GiB、8M heartbeats；全部失败、警告和回执保留。旧 scopes/provider/alias/缓存未经替换。selected provider 的源/对象/回执/Git 精确绑定是依赖边界核对，非全库新鲜重编，也非独立数学语义审查。
