# PASS_WITH_SCOPE — SAME-G 全局真实推离、原生符号与规定 Γ 的非线性绕数

独立审查任务：CX-REVIEW-SAME-G-PUSH-OFF-GAMMA-20261101。审查者 `/root/review_unit_whole_cut_20261031`，**没有参与以下 31 个 Lean 源文件的作者工作**。审查结果：**PASS_WITH_SCOPE，未发现需阻止本批候选接受的数学缺陷**。

本审查没有改证明、编译旧库、创建作者、提交或改动旧冻结检查点。自己的 `actual_current_marker_integer` / `actual_reflected_loop_integer` 仅作为已知依赖边界，**不由本次独立审查接受**。前 39/28/10/13 等里程碑不重审。完整原定理仍 UNPROVED。

## 固定接受范围

| 新包 | 固定提交 | 最终模块 | owned 标准三公理/安全门禁 | 实际依赖闭包 |
|---|---|---:|---|---:|
| actual_same_g_global_push_off | `d134d62fd2eb09b3fd41e1be10a54239908dbe5a` | 5 | ALL51/private0/generated9 | 37009 |
| actual_same_g_push_off_native_sign | `19cde79b340b8bcdb27c004d13fcca8234bbd7ff` | 14 | raw50 + proof57 = ALL107/private0/generated30 | 38916 |
| actual_same_g_global_signed_push_off | `ec3851c6c1e142719ea3f5bddb65da9bb3353563` | 6 | ALL62/private0/generated13 | 40855 |
| actual_prescribed_gamma_nonlinear_winding | **最终完整 gate** `0275ee2e3f9d6a07b5864a0e47886a33c87fddd0`；五数学源固定 `f4a102b4c45dae706b63d74e8a35e3192150bd44` | 6 | ALL57/private0/generated20 | 33365 |

合计 31 个最终模块、277 个本批 owned declarations、private0、generated72。该加法是本批各 disjoint owned gate 的合计，**不是新增 277 条深层定理，也不是全库独立重验**。所有最终模块真实 exit0、零 warning、无最终 watchdog/timeout。历史失败/guard 记录被保留，未以“最终零警告”抹除历史尝试。

六个精确 raw 由实际审计核对：global1、native2、signed2、Γ1；对应 Target 源字节仍匹配各自冻结 raw `0e8d3af15a055bec64cf44c59841f4e360ea0f5c`、`d44a077401d3ceaafc5d24558938bb2d7c565121`、`cbeb794b521cf952449b4435f12e3dfb65da7f51`、`cac137126`。未发现将成功计数、operator、sign、绕数等式或零障碍悄悄移为输入。

## 1. 全局推离：确实覆盖 ENTIRE S

`SameGGlobalPushOffTarget.lean` 的 `globalSourceHits G δ` 是字面集合 `{(z,u) | z∈S ∧ u∈S ∧ cap z=G.H(u,δ)}`，physical hits 为 cap 投影后的真实像，没有先改成 model labels 再定义计数。

`SameGGlobalPushOffAlgebra.lean` 将两个方向的 **actual originalPlumbingStep** 解为：

- 左源推离：`u=x-A_L δ`，实际未推 cap 源 `z=y+B_L δ`；
- 右源推离：`u=y-A_R δ`，实际未推 cap 源 `z=x+B_R δ`。

这是从 `Lambda_R(…)=swap(Lambda_L(…))` 的真实等式逐坐标推导；未把 expected hit 当输入。Core 的 `global_collision_from_room` 消费既有实际 entire-source collision classification 的同一个 O/r，以及 same-G cells，先将 `G.H(u,δ)=cap z` 改成 `G.H(u,δ)=G.H(z,0)`。其 p=q 分支由 δ≠0 排除，剩下正、逆两步分别由上述代数叶求解；反向使用 actual cell physical equalities。

`global_hits_eq_range` 因而是完整 hit set 的等式。源 membership 由真实 source_interior 和小半径控制供应。`indexed_sources_injective` 经实际 physical index injection，而非仅“标签不同所以点不同”；physical image/finite/count 继承已证同一 cells 的实际有限分离。Main 真正供应 hclass、cells 与共同 `epsilon=min(cells.epsilon/2,r/2)`，不保留 successful room/exclusion 输入。

没有添加非空前提；空 representatives 时 range、source hits 和 physical hits 都为空，计数 `2*Nat.card representatives=0`。结论仅对足够小 **非零固定** δ；δ=0 和任意变量法向场不在该结论中。

## 2. Native：实际 shifted derivative 与正确的对侧 B 逆

读取了完整 14 模块正文，不只检查 Main 的 wrapper。

- `actualFreeJet` 从同一 `G.jets.free.jets` 选择真实分解 E，包含 actual mfderiv 及 horizontal=actual Dcap；`actualNormalRead` 是这两个实际导数的真法向商坐标。
- `NativePushBounds` 仅为 δ非零、实际 normal/source/opposite-source 小量界。交点、matrix equality、sign 或 Euler 成功都不是输入。
- Rooms 由既有同一 P chart/radius、实际 whole `left_matches/right_matches`、真实 source_interior 得到 shifted point 的 chart membership、轴公式和物理相等。
- FreeDifferential 是在 **任意 shifted 原始源** 上对实际 whole matching 的开邻域求导；实际 chart inverse 在其真正 target 内才使用 right_inv。`hfree : G.jets.free.H=G.H` 被真实用于把选出的 free jet 绑定到当前 G map。
- PushDifferential 对 `leftPush/rightPush` 的真实局部仿射 chart 公式求导，分别得到 `(v,0)` 和 `(0,v)`。`native_chart_transport` 由实际物理点相等作 equality elimination，保留真实 tangent-fiber map，没有拿不同点的切向量直接同型相等。
- `native_plane_chart_derivative` 固定原复平面的 IPlane；没有因引入泛型 E 的另一隐式实例而偷换导数。product 模型与 ICoord 的比较在 `native_product_mfderiv` 中明确完成。
- Core 的左实际推离撞到 **RIGHT 原始分支**，用 right-free-chart 和 quotient snd 真正解得 **`B_R.symm`**。右实际推离撞到 LEFT 分支，得 `B_L.symm`。左右没有取错，真实 shifted point、proof-dependent membership/physical equalities 均保留。

`native_inverse_det_product` 实际用 `det(B ∘ B⁻¹)=1` 证明逆的符号与 B 相同。两 source orders 的符号一致性来自已有 `actual_jet_sign_product`：该 supplier 用同一 connected source 的真实自由导数相对正性、oX、actual chart jets 和 plane-swap determinant 计算 `normalDet L * normalDet R>0`。本批构造 unit disk 的 ContractibleSpace 后使用它，未假设两个 sign 相等。

**重要接受边界：** 此处与 signed 包的数值均是实际 **G-native quotient signs**。仅有 ambient orientation oX 不表示选出的全局 G frame 正定向；本批没有抹掉自由 frame 的 ambient 方向因子，未把 native sign 直接冒充绝对 oX intersection sign。以后若要作 ambient 相对交数，须保留实际方向比较。

## 3. Signed：对实际 hit inverse label 的导数符号求和

`GlobalSignedPushOffTarget.lean` 的 `globalHitNativeSum` 使用 **真实 globalSourceHits subtype 的有限实例**，逐 q 求 `nativeSign(hitNativeOperator … q)`。`hitNativeOperator` 经实际 bijection 的 inverse 找到唯一 branch label，再取上一包真实 shifted mfderiv/tangentTransport/quotient/readout operator；没有把 `originalNativeTag` 放进 operator 定义。

Hits 的 map 着陆于真实 source hit 集，来自已证明的 whole range theorem；injectivity/surjectivity 分别来自实际 source pair injection/range，得到 `sourceHitEquiv`。inverse 的真实源点公式也由该 equiv 的 apply_symm 得出。left/right operator 对任意 membership/physical equality proof 的识别只用命题的 proof irrelevance，不改变其数学点或 map。

Bounds 从同一个 global packet 的 cells/epsilon 内部供应 primitive inequalities。Main 实际消费 native sign producer，获得 operators、actual determinant nonzero、左右 actual signs；再由 `e.sum_comp` 对整个有限 hit 集重编号，并对 Bool 求和，得到 `2 * Σ originalNativeTag`。最终 full raw 也内部供应 global packet；没有留下一个成功 sign/count 的外部假设。空代表族/空 hit set 直接由同一有限等式处理。

接受的是 **actual source-pair hit set 上的 native 符号和**。whole physical image 的集合与计数由 global 包另行给出；本批没有额外冻结一个以任意 ambient chart 定义、已消去自由 frame 因子的 physical intersection invariant。没有 Γ/Euler/zero 结论。

## 4. Nonlinear Γ：先控制输出 base，再排除 normal 零

这是本批最关键的几何检查。

`GammaNormalRoom.uniform_normal_nonzero` 没有假设 Ψ fibre-preserving。它先设

`T = time × (base × ball 0 D.radius)`，
`Q = T ∩ (Ψ 的输出 base)⁻¹(base)`。

Q 是开集；固定零轴 Ψ(t,(z,0))=(z,0) 给紧集 `(Icc 0 1 × S) × {0}` 在 assoc⁻¹Q 中。对紧时间×紧 S 使用真正的 generalized_tube_lemma，再取 `e=min(eps,D.radius/2)`，于是**所有时间、源点和小 w 的输出 base 都仍属于同一 D.base**。只有完成该步后，才能把第二个点 `(t,((Ψ(t,(z,w))).1,0))` 放回同一 T。

若 output normal=0，固定零轴给这第二点和原点同像；同一 room 的 `augmented_injective` 才推出 w=0，矛盾。两个输入的 domain membership 都有实际证明；没有从局部注入直接推断不受控输出零轴，也没有声称 normal nonzero 自动由不同中心得到。

Core 的 `actualGammaTrace` 将整个 t∈I、θ∈Circle 真正映射到 Punctured；continuity 来自同一 room joint smooth、实际源/半径 membership。初端用 `J.jet.initial` 与既有真实 `actual_normal_reading Dov D` 得 `r•D.reading θ`；末端用 `J.jet.terminal` 得 **`(Dov.coordinates(θ,r•1)).2`**。actualΓ normal loop 不是一阶导数 loop 的改名。

正实 rescalingHomotopy 全时系数严格正；真实 homotopy invariance 与 `IntegerLoopData.value_eq_integerWinding` 供应

`integerWinding(actual nonlinear Γ inverse-normal loop)=D.integer.value`。

Main 内部生产 J 和实际 e，不接受 successful nonzero/homotopy/winding 输入；extension iff 是同一 M.sigma 已有 extension criterion 的真实代入，没有宣称 winding=0。

physical endpoint 逐 θ 由同一 J 的 actual terminal 和 source/radius 证明得出：

`G.H(Dov.coordinates(θ,r•1)) = markedBoundaryPhysical c β (θ,r•1)`。

整个 homotopy 的实际物理 map 由同一 J.physical_in_U 保证仍在 **SAME U**，而不是只端点在 U。Dov/J 均指向同一 G/cap/c/β/refinement；base drift 没有被消掉。输出只记录 normal trace；它没有证明 whole-disk graph extension，也不证明独立 Whitney trace 与此 Γ 同一。

## 审计证据与限定

`EVIDENCE.json` 保存逐模块固定 source/Git/raw、成功 receipt、source snapshot、log、object、environment snapshot 的 SHA256 绑定与数学锚点。31 个最终模块的当前 source、source-after、成功 snapshot、log、object 与 environment snapshot 全部匹配回执；31 个 source 全部匹配各固定 Git（Γ完整最终提交为 0275ee2e）。51 条 manifest 所选 provider source/object 记录也匹配，其中包含重复 provider 行，不冒充 51 个新独立库模块。

读取了实际 scoped audit 程序和成功日志：owned 标准三公理闭包、无新公理/unsafe/partial/implemented_by 检查、真正 producer closure、安全与 exact raw type 检查均真实执行。global/Γ 两 gate 对恢复的 `CapPairingCompletionCharts` 与当前 `NativeInteriorCharts` 作明确来源检查，拒绝 wholesale chart alias；没有跳过 missing closure constant。native 两个 owned gate 分开覆盖 raw/proof，未只审 wrapper。

Γ strict gate 在本审查开始时还运行，**本报告没有提前将 pending 当 PASS**；直到观察 `AuditGammaNonlinear-001` exit0、ALL57/closure33365/17 suppliers/1 raw、六份最终绑定、最终 host 0275ee2e 后才定稿。Γ 第五数学源 f4a 与最终五源字节不变，后继差异为 actual audit 与记录，不是数学 target 弱化。

没有重新编译 Lean、重复全库 hash 或重审旧里程碑。依赖闭包中的旧 baseline 与外部 supplier 继承先前已绑定环境；本次接受的是所列 31 新模块的数学意义及其现存 scoped gate，不是整库重新独立公理审计。自己先前 authored current/reflected integer packets不计本次独立接受。

## 剩余原始主难点

本批确实闭合了小非零 **固定自由 δ** 的全源实际交点/原生符号和，以及同一规定 Γ 的 **真实非线性 normal loop** 绕数识别。

还没有闭合：Γ 转 whole-disk variable-field 的真实对角零点与全局 Euler 分解、原始 prescribed relative pairing/linking 为零、规定独立 Whitney source trace 识别、规定标架零障碍或真实 cap 修复；也没有闭合嵌入 Whitney/DET、无限 Casson/受控收缩、实际柄消去与同一 W 乘积及完整原题。不能把 `2Σ`、`integer=current value`、`extension iff integer0` 串接成“整数已经0”。

审查 scope 完成并释放，由 root 记录接受/host/source integration；本审查不自行提交。
