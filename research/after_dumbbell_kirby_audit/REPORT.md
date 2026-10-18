# Dumbbell 环境标准化之后：父 Kirby 比较的精确下一合同

只读契约审计，未新增 Lean 证明、未改 canonical。基线由 root 管理为 canonical511 / 8571。下文的 `H : S³ ≃ₜ S³` **仍是假定下一批真正构造成功的数据，不在本报告中声称已有**。geometry 已确认其目标是完整逐点公式

```text
H (CutDumbbell.sphereBall negative d) = lowerHemisphere 2 d   (∀ d : D³).
```

## 结论先行

这个 **wholeBall 参数公式足以保留两只完整足部、完整切开管及其全部复法向参数**，并能给出实际 parent 到一个明确标准“闭四球足部识别商”的同胚。它不是仅有 range equality 的弱结论，不能再说它丢失了 normal 参数。

但是，目标 `lowerHemisphere 2 d` 尚不是 `StandardKirbyReference.tube`。还须构造独立的标准 dotted-slice 四维补空间及其带管比较；若要称为完整 kinky-handle **附着对**，还须跟踪原 `outerMark` 到独立定义的 signed Whitehead 附着环面。这两项不能仅从 H 的 wholeBall 公式自动获得。

**尤其不能把父零标架改写成“平行圈在 actual parent 的生成圈补集内零伦”。父生成圈及其近旁平行在 parent 中代表非平凡 π₁；这种零伦会给出错误结论。** 零标架在独立零柄的背景 S³ 中比较，背景 S³ 包含 dotted 分量，和实际删除 dotted slice 后的 parent 不是同一空间。

## H 已经强制保留的全部数据

记 `δ = ExplicitPeriodicTube.radius negative > 0`，`Dδ = closedBall (0:ℂ) δ`，`N = CocoreStandardAttachment.normalized negative : Cocore ≃ₜ I × Dδ`。同一个 N 用于两只足部，而且已证 `N (tubeCutDisk w)=(1,w)`，并非两端分别选择的不相容坐标。

令 `Lδ = CocoreCylinderCoordinates.longCylinderBall`，并令 `F_b`、`T` 是 `StandardJoiningCylinder.feetMap`、`tubeMap`。其真实公式为

```text
F_false(s,w)=(s,w),     F_true(s,w)=(3-s,w),
T(t,w)=(1+t,w).
```

由已经 canonical 的 `CutDumbbell.sphereBall_feet` / `CutDumbbell.sphereBall_tube` 和 `CutDumbbell.ballHomeomorph_feet` / `CutDumbbell.ballHomeomorph_tube`（源码文件 `DumbbellBall.lean`），wholeBall-H 会立即给出

```text
H (sphereCocore negative b p) = lowerHemisphere 2 (Lδ (F_b (N p))),
H (sphereTube negative (t,w)) = lowerHemisphere 2 (Lδ (1+t,w)).
```

这两个等式包括所有足部参数 p、所有闭区间 t 和整个闭法向盘 w，含盘边缘。再用现有 Alexander 球面延拓，可把同一 H 延到闭四球，得到对应 `ballCocore` / `ballTube` 的完整等式。所需是实际延拓的球面限制公式，不能只用“存在某个球同胚”。

`CutParentBall.ballFold_eq_iff` 已精确说明原 parent 的全部非平凡纤维：仅把两足上**同一个 p** 识别。因此 N 的满射双逆会把这个关系恰好化为 `F_false(q) ~ F_true(q)`（q 遍历整个 `I×Dδ`）。没有额外 regluing 单值映射、端点盘扭转或省略的纤维。

## 最小下一条实际 Lean 结论

建议先做一个有明确输出而不过度命名的结论：

> `oneKink_standardFoldHomeomorph negative`：实际 `GlobalSelfPlumbing.Space negative` 同胚于下述**独立显式足部识别商**，并有完整 generator-tube 参数公式。

标准商的定义只用闭欧氏四球、`lowerHemisphere 2`、Lδ 和上述固定 `F_false/F_true`：在球的边界把这两只标准 D³ 上的同一 q 识别，其余点不识别。它不能把“是 one-handlebody / Kirby complement / preferred framing”作为字段。

证明路线是 H 的真实 Alexander 延拓 + 上述完整足部公式 + `ballFold_eq_iff` 的双向纤维对应，再用 quotient 的真实同胚传递。切管公式沿同一商下降。相位务必明确：原管由 `ballFold_ballTube` 读作 `θ=3/4+t`，所以以切开管的 t 为标准正向圆参数时，标准相位是 **`θ−3/4`**，不是未经校准的 θ 或 −θ。正常盘仍是同一个 w。

这是立即可实现的 bounded consumer，结论应叫标准足部识别商比较，**尚不叫 Kirby 零标架**。

## 真正接到独立 Kirby 参照还需哪一个模型

可选的最窄独立标准目标，在 `StandardKirbyReference.realCoordinates` 的真实欧氏 B⁴ 内定义

```text
Kε = {(z,w) | ‖z‖²+‖w‖²≤1 ∧ ε≤‖z‖},     0<ε<1.
```

它是删去标准 proper slice `{z=0}` 的一个明确产品管邻域后的闭补空间。须实际证明这个说法及其边界面，不能只把 Kε 命名为 dotted complement。沿 `arg z=0` 切开，可用实参数 `(s,ρ,w)`，`s∈I`、`ε≤ρ`、`ρ²+‖w‖²≤1`，折回为 `(ρ·exp(2πis),w)`；两完整足部为 s=0、1。标准管在原背景 S³ 面上为

```text
( sqrt(1-‖w‖²) · exp(2πis), w ).
```

这正是已有 `StandardKirbyReference.tube`。若法向盘半径改为 r，应用明确的正实缩放 `w ↦ (r/δ) • w`，并取 `ε < sqrt(1-r²)`，保证整个闭管仍在原 S³ 面，不能只检查中心圈。

因此下一实质比较需要把上节标准足部商同胚到 Kε，**同时证明 whole tube 映到这个原 S³ 面的 reference tube**。可以独立构造 Kε 的 cut-ball / dumbbell 参数，再用同一已证明的 whole-ball 标准化套路比较两个 cut-ball；但不能直接定义目标 tube 为实际 tube 的像后宣称 framing 为零。只保两足的 range 而不保共同 q，会遗留 regluing；只保中心圈或 tube 的 range，会遗留整数 fiber twist。

对于父生成元零标架，若这个独立比较完成，`StandardKirbyReference.pushOff_nullhomotopic`（任意非零复常法向 w）及 calibrated native winding 就能给出独立参照的零类。它的收缩终点是 `(0,phase w)`，位于 **`dottedCircle` 本身**。这直接证实该收缩允许经过 dotted 分量，不能要求它留在 Kε 或 actual parent 中。零标架不是 parent 内的 nullity。

## wholeBall-H 没有自动保留的附着对数据

- 原 `outerMark` 的整个参数化。它的一部分与足部相交，但整个 torus 不包含在 dumbbell 中；H 在其余位置的像未由 wholeBall 公式指定。
- 把这个像认作独立 signed Whitehead attaching torus 的真实几何比较，以及必要时 distinguished torus 的读数。当前 `StandardKirbyReference` 只有标准 Hopf 两圈、管与补集/绕数，没有 Whitehead attaching-pair 定义或该比较定理。
- 若需要非零整数的有符号校准，还须明确基圆方向、复法向共轭和环境方向；零类本身不受整体反向影响，不能因此自动取得其他有符号公式。

所以“父生成元管的 Kirby 零参照”与“完整 `(k,∂⁻k)` 作为指定附着对的 Kirby 识别”应分别验收。孩子 normal-section 的 `−2Σ ε` 修正解决的是另一条外附着经线条件，不能拿来代替父的背景 S³ 比较。

## 核对依据与历史范围

- Freedman 原文 `research/sources/freedman1982.txt`，印刷375页：framing 整数在独立零柄边界 S³ 中定义，dotted 成分是删除标准 slice 的管邻域；377页：raw unplumbing 平行差 `2Σ ε`；378–379页：Whitehead 图、simple linking circles 和 zero-framed 子柄；381页：zero framings 对正确端结构不可省略。
- canonical `ParentCocore` / `GeneratorCocore`：完整 co-core、整管唯一切割时间3/4、所有复法向参数。
- canonical `CutParent` / `CutParentBall`：实际 fold、完整同 p 双纤维分类及 cut-ball 参数。
- canonical `CocoreStandardAttachment` / `StandardJoiningCylinder` / `DumbbellBall`：同一 N、两个脚的反向长坐标、whole tube/feet 的 intrinsic ball 公式。
- canonical `StandardKirbyReference`：tube、独立 complementCoordinates、pushOff_nullhomotopic、dottedCircle 与整数绕数校准。

这些是源码契约审读，不是本批新增 kernel 定理。旧 `parent_kirby_comparison/REPORT.md` 中“cut-open ball 尚未证明”的阶段性文字已被后续 canonical 实现超越；本报告不重复该旧缺口，也不把当前尚未构造的环境 H 记录为已通过。
