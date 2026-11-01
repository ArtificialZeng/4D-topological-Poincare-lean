# 原始 marked torus 角向切线—规定图卡法向商类比较

任务 CX-ORIGINAL-MARKED-TORUS-LONGITUDE-20261101；独占 scope actual_original_marked_torus_longitude。
Raw 已由 root 实际 Git 冻结 ec2879f989512c6fe6fe0cd6feeb747120023523。

当前：作者封包完成并释放。4 个最终模块官方 Lean 4.35 零警告编译；ALL20/private0/generated7、实际 type-and-proof 闭包83288、19真实suppliers、1冻结raw+整个原始展开telescope通过。11个selected provider源/对象/回执/Git绑定通过。作者门禁不是独立数学语义审查；完整原题与独立Whitney身份尚未证明。最终证据见 VERIFICATION.json，接续读 REPORT.md/HANDOFF.json。

首先阅读 source/OriginalTorusLongitudeTarget.lean 的冻结原始目标，其次 source/OriginalTorusLongitudeCore.lean 的实际证明及 source/OriginalTorusLongitudeMain.lean 的公共供应者：

`Poincare4D.ActualOriginalMarkedTorusLongitude.actual_original_marked_torus_longitude`

其类型为 `originalMarkedTorusLongitudeTarget`。`original_torus_longitude_literal` 保留整个原始 T/hT/w、原 `ieMarkedChart`、`betaPt(T.sign)`、SAME cap/M/u 的展开 telescope。

此模块真实计算：

- 原始 false 符号的 betaPt=-I，true 符号 betaPt=I；来自原 crossingAngles/facePuncture 定义。
- 字面曲线 `r ↦ c(u,beta*Circle.exp r)` 的真实导数为 Dc(u,beta)(0,beta*I)。实际 c.source 在基点由原始 incoming_marked_chart_annulus 和 unit_mem_annulus 内部供给。
- beta*I 对 false 为 +1，对 true 为 -1。保留同一 c 内部的签名；实际 tangentTransport 后角向向量等于 ±markedColumn。
- 进入真实 cap 的 mfderiv 范围商后，实际角向类等于 ±M.sigma.value u。

这只识别原始 marked-torus 的角向切线与规定 chart 列；不声称这是整个独立 Whitney 规定，不证明零障碍，不把旧 annulus/双法向盘复制给新 cap，也不宣布 Freedman/四维拓扑庞加莱原题完成。

SAME cap/M 是来自现有原始 Ready 的合法保留输入，本模块没有重新选择帽盘或标记，也没有另造独立 Whitney 盘。泛型 helper 的 c.source 输入在最终原始目标内部由真实原始 annulus theorem 消除。

所有数学源码/快照/日志/成功失败回执都保留。environment/build.py 继承已验 original_protected_field_euler 官方环境，只加 own objects；240秒、8GiB、8M heartbeats、aliases 和原 provider 次序保持。作者编译与门禁不是独立数学语义审查。
