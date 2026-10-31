# 最小原始 raw 与三叶界线

状态：SOURCE-ONLY 可执行契约；代码没有在本轮新建为 `.lean`、没有编译冻结，不是 theorem 已证声明。下列首叶只使用已有真实类型。root 首次写源码时应在独占新 scope 先正式 elaboration、source-bound 编译并 host raw；若 API 名称/definitional alias 有编译修正，须保持数学内容，不能将结论改成输入。

## 首叶：同一原始 G 的真实对角 push-off 导数

真实 map 是 `push_f(u)=G.H(u,f(u))`。当 f(z)=0 时，它与 cap 在同一源 z 真正相交。用该实际物理等式 transport 导数，再投到 cap 法向商，最后用现有实际 G quotient read，结果必须恰为 `Df(z)`，不是假设该等式。该叶不需要 f 在全盘非零，不添加方向正假设，也不需要把 Γ 当作 constant δ。

建议唯一 raw（以下代码是契约正文，尚未编译）：

```lean
import OriginalGlobalPushOffTarget
import SameGPushNativeTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPrescribedGammaDiagonal
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSameGPushOffNativeSign
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}

def fieldPush (G : CompatiblePlumbingData cap unitDisk P) (f : ℂ → ℂ) : ℂ → X :=
  fun u => G.H (u,f u)

def diagonalNativeOperator (G : CompatiblePlumbingData cap unitDisk P)
    (f : ℂ → ℂ) (z : ℂ) (hz : z ∈ unitDisk)
    (he : fieldPush G f z = cap z) : ℂ →ₗ[ℝ] ℂ :=
  (actualNormalRead G z hz).toLinearMap.comp
    ((Submodule.mkQ
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv IPlane JFour cap z).range).comp
      ((show EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from
        tangentTransport he).toLinearMap.comp
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from
          mfderiv IPlane JFour (fieldPush G f) z).toLinearMap))

-- This is an original ieSet instance, not an unrelated model disk.
-- Every P/G/cap is supplied by the caller; no replacement is chosen.
def originalSameGDiagonalNativeTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (cap : ℂ → ieSet T v)
      (_hd : ContMDiff IPlane JFour ∞ cap)
      (P : IsolatedDoublePointPacket cap unitDisk)
      (G : CompatiblePlumbingData cap unitDisk P)
      (_hfree : G.jets.free.H = G.H)
      (f : ℂ → ℂ) (z : ℂ) (hz : z ∈ unitDisk)
      (_hf : DifferentiableAt ℝ f z) (_hz : f z = 0),
        ∃ he : fieldPush G f z = cap z,
          diagonalNativeOperator G f z hz he = (fderiv ℝ f z).toLinearMap ∧
          nativeSign (diagonalNativeOperator G f z hz he) =
            ((SignType.sign (fderiv ℝ f z).toLinearMap.det : SignType) : ℤ) ∧
          (LinearMap.det (diagonalNativeOperator G f z hz he) ≠ 0 ↔
            (fderiv ℝ f z).toLinearMap.det ≠ 0)

end Poincare4D.ActualPrescribedGammaDiagonal
```

**为何这个首叶可执行。** `SameGPushNativeJet.actualFreeJet G z hz` 已给出同一 G.free.H 在 (z,0) 的实际 invertible derivative E 和 horizontal=actual Dcap。`native_G_mdiff` 已给 G.H 在这个真实点可微；`G.zero` 与 fz=0 给 he；hfree 将 E 的 map 换成同一 G.H；普通 graph 导数是 v↦(v,Df(z)v)，在 E.symm 后 quotient 恰取 snd，杀掉 horizontal 项。最后两项由 operator equality 得到。这个 raw 没有隐藏 successful split、operator、零、Euler 或 finite-count 输入。

原始完整 consumer 应在 `OriginalGlobalPushOffReady` **已有同一 existential 中**，对已经选择的 cap/P/G' 调用这个 universal 叶；保留 g/d0/a、旧 H 同伦、same source、全部旧 cut/round/physical callbacks。不能分别建立另一个 `Ready` 后把新选 cap 的结论合取。这里不重复那份数百行 existential，也不把整包包装本身当数学进展。

## 三叶 DAG

### L1 — 真实对角 quotient 导数（建议立即做）

目标就是上面唯一 raw。实际结果：所有 same-source f-zero hits 的 native derivative 是 Df，正则性与符号一并识别。包括 P.representatives 为空；此时仍可能有 Γ 产生的对角零点，不能因无 double points 断 integer=0。

已有 provider：`actualFreeJet`、`actualNormalRead`、`native_G_mdiff`、`G.zero/source_sub`、现有 `gFrameCoordinates` 与 `gFrameCoordinates_boundary_reading`（后者需要全盘 trivialization 时再用）。原始 supplier 为 proof `1e3f3323ffdbdb01966d5a7ddd176e52fe31afe6` 的当前 cap/P/G'。没有待补数学前提。只需实际 API/chain-rule 实现。

### L2 — 当前 Γ 的 variable-field 完整 Euler 分解（L1 后，不能只包装已有模型）

真实物理输入/输出须逐项保留：

- 同一 cap/P/G'/Dov/M/D，Γ loop 的真实 inverse 坐标来自根正在证明的 `GammaNonlinearData`；保留 base drift。先用其实际 annular isotopy 将 Γ 边界运到相同源参数的 graph boundary，不能从 normal loop 相等伪造 physical boundary 相等。
- 构造或明确接受实际 smooth whole-disk field f：足够小；在真实两支 source foot 的受控邻域取同一非零 δ；真实边界 loop 与 Γ 的自由 normal loop 同伦；所有零点在盘内、离开受保护 hole/collar，并有限正则。若任务只接受这样的真实 f，必须明确**还没消除 f 的存在输入**；原始 T/hT/w-only 供应者须随后真实构造它。
- 完整交点 set 是 `{(z,u) | z,u ∈ disk ∧ cap z = G.H(u,f u)}`。从已证 plumbing collision classification 证明它恰由 **f 的对角零点 + 各实际 self-double 的左右两 hit**组成，且无漏项。f 在两支 foot 邻域是 constant δ，所以非对角 hit/shifted derivative 直接消费已证固定 δ packets。f 的零点必须离两支足盘，否则可能给同一物理 double image 增加源多重交，不能把源对和物理点错误等同。
- L1 给对角 native determinant；native-sign 作者给两支非对角 actual signs；有限全局 signed-sum 作者给其完整总和。已真证的 `CircleDegreeWinding.normalIndex_eq_boundaryWinding` 和实际 winding API 识别对角和为 D.integer.value（注意两个 winding 实现的 pointwise phase/base-loop 对照；不是只凭名字相同）。结论 `actualPairing(f) = D.integer.value + 2Σ actualNativeTag`。

现成 scalar/model 供应者：stable435 `ComplexNormalIndex`、`CircleDegreeWinding`、`FiniteBoundaryWinding.signedCount_eq_actual_normalWinding`；actual collision provider 为 `actualPlumbingCollisionTarget_holds`（见现有 `SameGGlobalPushOffMain` 的真实消费），actual shifted signs 为 `SameGPushNativeMain`。尚未找到 **SAME G 任意变量 f** 的完整 Euler producer；不能把已有 model theorem 泛化改名。

叶的难点是实际 graph/Γ边界 transport、变量场受保护构造和整个源 collision 分类，不是重做通用 degree。root 正在做的 nonlinear normal winding 是此叶的边界 provider，本任务不会重复它。

### L3 — 原始 total pairing=0 或真实 cap 修复（关键规格阻塞，不能空派）

即使 L2 完成，仍需一个由 **原始 T/hT/w/cap/Γ** 供应的 `actualPairing(f)=0`，或一个足以推出该式的真实 relative intersection/linking 证书。它应包括实际 prescribed boundary pair、正确 ambient/normal orientation comparison、relative class/补空间同伦，并与同一 cap/Γ逐参数绑定；普通 `coreLoop.Nullhomotopic` 不足。没有找到这一 exact 当前 supplier。

旧供应者 `ProductBoundaryDegree.circle_degree_zero_of_cone_boundary_nullhomotopic` 接受实际完整 cone-boundary nullity；它可能用于证明 linking/degree，但当前原始 consumer 没供应该同伦。`FiniteMarkedPushOff.signedCount_eq_zero_of_marked_boundary` 接受真实 corrected model boundary，当前 K 的 actual source loop 还没有被证明等于那个 correction。不能把 `integerWinding=current integer` 误当该 identification。

若原始具体 IΓ非零或 eΓ非零，必须更换真实 cap/边界几何并重建账本；不能保持 cap不变而重新命名 obstruction。旧 lens `originalZeroPrescribedFramingTarget_holds`、`originalLevelCompatibleSignedNormalizationTarget_holds`、`originalZeroLedgerTarget_holds` 是实际候选技术，**但它们需要当前尚缺的 lens/two-Whitney-arcs/independent section 与当前原始数据的真实识别**。不应把这三个成功 producer 误报未证，也不应隐藏该识别作为“Ready”。

此叶当前不满足“有精确已有输入即可自动开跑”的标准；应先从原始 markFwd/子代 attaching 识别推导具体 peripheral relation，或证明真实修复接口。尚不能断言 SAME cap 无修改就满足 eΓ=-2Σ，也不能断言必需修复。缺的是明确可证明的几何桥，不是人类定理数学开放。

## 标架零的最后逻辑

- L2 本身只给含 IΓ 的完整公式。
- L3 若真证 IΓ=0，才有 eΓ=-2Σ。
- 还须实际Σ=0（有向配对供应者）或真实 repair 才能推出 eΓ=0。
- `D.extension_iff` 最后将 eΓ=0 转为同一规定 sigma 的非零延拓；不能倒过来把成功延拓作为最初假设。
- ambient oX 的存在不等于 G free frame 正定向。全过程若用 G-native signs，保持 native convention；要宣称 ambient oX intersection number 时，另做实际 determinant orientation comparison。
