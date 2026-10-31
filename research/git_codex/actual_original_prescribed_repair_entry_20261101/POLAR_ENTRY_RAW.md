# 首个非重复原始叶：同一 chart 的真实单位圆 native polar adapter

本文件是 SOURCE-ONLY 规格，不是已编译 raw 或新证明。它不要求新造 isolation room；直接消费当前 S/R/Placement/ProtectedCarrier 的真实 product。root 正在证明的 protected-complement 物理同伦不在本叶中。

## 精确坐标与排列

继续使用旧模型的确切 `Four := ActualBoundaryTwistStrip.Four`、`sourceModel := 𝓘(ℝ,Four)` 和 `ICoord=IPlane.prod IPlane`（必要时用已存在 self-prod 模型比较）。

```lean
def polarParam (theta0 : Circle) (beta : ℂ)
    (q : ActualBoundaryTwistStrip.Four) : ℂ × ℂ :=
  ((theta0 : ℂ) * Complex.exp ((q 0 : ℂ) * Complex.I) * (1 - (q 2 : ℂ)),
   beta + ((q 1 : ℂ) + Complex.I * (q 3 : ℂ)))
```

分量 `(q0,q1,q2,q3)=(u,x,v,y)` 与旧 straightBaseline/e1 完全一致：

- baseline `![u,0,v,0]`：原 cap 的源 `z=(1-v)*theta0*exp(uI)`，normal displacement 0；
- bottom `v=0`：沿**同一**单位圆参数 θ(u)=theta0 exp(uI)；
- `0<v<min(d,1)`：‖z‖=1-v<1，真正进入源盘；
- native e1=`![0,1,0,0]`：`D polarParam e1=(0,1)`，正是 OLD c 的 first real-normal Γ column，不是其负号、quarter-turn 或一只自由法向量。

目标是实际 ambient partial diffeo `chart = polarPartial.trans c`，map 为 `c ∘ polarParam` 于它的真正 source。

## 零点真导数和逆：不可遗漏方向

`polarParam theta0 beta 0 = ((theta0:ℂ),beta)`。

零点导数的真实实线性等价 L：

`L ![a,b,d,e] = ((theta0:ℂ)*(I*(a:ℂ)-(d:ℂ)), (b:ℂ)+I*(e:ℂ))`。

逆等价为

`L⁻¹(z,w) = ![(z/theta0).im, w.re, -(z/theta0).re, w.im]`。

theta0非零来自 Circle；双逆用 Complex.re/im 与 I 算式直接证，连续性来自有限维实际线性图。不要只声明“Jacobian非零”却没有同一导数绑定。

相对 Four=(u,x,v,y) 和目标 (Re z,Im z,Re w,Im w) 标准顺序，det L=**−1**。源 polar `(u,v)↦z` 在0的det=+1。该负号由 inward `1-v` 及 Four 排列真实产生，不可把 ambient chart orientation 自动设正；以后 Euler 的 actual orientationSign 保留。IFT不需要正向，只要可逆。

## IFT：已经核对的当前 4.35 API

实际当前源码路径：

`.../stable435/formal/.lake/packages/mathlib/Mathlib/Analysis/Calculus/InverseFunctionTheorem/ContDiff.lean`。

- `ContDiffAt.toOpenPartialHomeomorph`：给 hf、实际 HasFDerivAt Ψ L 0、`∞ ≠ 0` 得 literal map=Ψ、source含0；
- `ContDiffAt.mem_toOpenPartialHomeomorph_source`；
- `ContDiffAt.to_localInverse`：同一实际逆在 Ψ0 smooth；
- `Mathlib/Analysis/Calculus/ContDiff/Operations.lean:888` 的 `OpenPartialHomeomorph.contDiffAt_symm`：在任意真实 target 点，由 actual inverse-point 的实际可逆导数给 smooth inverse。

实际代码模式已有 source-bound 供应：`actual_boundary_piece_inverses/source/BoundaryInverse.lean:15 smoothInverseAt_of_injective`，以及 `actual_original_full_foot_normal_linearization/source/UniformNativeRoomCore.lean:12 smooth_local_homeomorph`。前者只给 pointwise smoothInverseAt；要构造整个 PartialDiffeomorph，必须限制到邻近可逆导数和实际 c.source 的开域，并在**整个 target**逐点用 contDiffAt_symm，不能把“只在中心逆光滑”当作 contMDiffOn_invFun。

`Mathlib/Geometry/Manifold/LocalDiffeomorph.lean:81` 的 `PartialDiffeomorph` 结构可直接用 restriction 后 OpenPartialHomeomorph 的 toPartialEquiv/open_source/open_target 以及真正的前后向 smooth-on 填写；`:140 PartialDiffeomorph.trans` 再与现有 c 组合。没有查到一个可无条件调用的“toPartialDiffeomorph IFT”名称，不要发明 API。

## 旧 clock center=1/2 的真实平移

旧 NativeRoom.center=`![1/2,0,0,0]`；候选 Ψ 的 IFT中心是0。复用原 affine/time/multiPatch 时必须明写

`polarParamHalf(q)=polarParam(theta0,beta)(![q0-1/2,q1,q2,q3])`。

因此 old baseline map 为 `cap((1-v)*theta0*exp((t-1/2)I))`。该 translation 是真实 source diffeomorphism，e1/inward导数不变。不要把 IFT0 自动当作 old center1/2。也可以全程使用中心0并重写 affine/time，但那不是旧 fitting 的直接实例。

## 最小 producer 声明（结构内容精确，root写 Lean 时冻结）

建议名 `originalUnitCirclePolarEntryTarget`。输入不是一个成功的 NativeRoom：

- 原始 T/hT/w，当前同一 cap/g/d0/a 的完整 Ready 在 consumer 内拆出；
- 实际 `c=ieMarkedChart T v hT j`、β；
- 已有 `S : MarkedBoundarySolidTorus cap c β a`、`R` 与 `L : PlacedMarkedBoundary ... U`，可直接用 current `Dov.placed`；
- `M : MarkedBoundaryFrame cap c β` 和 caller选定 θ0:Circle；它们已经由同一原始 consumer 供应。

最小 raw 的主体应返回 `∃ d>0, ∃ polarPartial, ∃ chart`，其中明确包含下列实际字段，**不返回泛化 Ready**：

1. `polarPartial : PartialDiffeomorph (𝓘(ℝ,Four)) ICoord Four (ℂ×ℂ) ∞`，`0∈source`，map于source=字面 polarParam；
2. 小真盒 `box0 d={q|∀i,|q i|<d}` 在 polarPartial source，且其 polar normal-displacement 坐标 `(z,x+Iy)` 落在 **已有 L.placed.child 的 whole product**；`d<1/2`；
3. `chart = polarPartial.trans c`，真盒在 chart.source，逐参数 `chart q = c(polarParam q)`，中心 chart0=cap θ0；
4. 对真盒 baseline q=`![u,0,v,0]`：chart q=cap((1-v)*theta0*exp(uI))，v=0属于原 sphere，v>0属于实际盘内；
5. 对 u小、实际 θ:Circle 满足 θ.val=theta0 exp(uI)，给真实点等式 `he : chart![u,0,0,0]=cap θ`，并证明

   `tangentTransport he (mfderiv (𝓘(ℝ,Four)) JFour chart ![u,0,0,0] e1)
      = markedColumn cap c beta M.boundary_eq theta 0`。

   等式不允许把 actual Γ列或 desired native-column equality作为新输入；必须由 Ψ 的真实 derivative、c 的 chain rule及 same point equality算出。
6. inherited physical range⊆U 与对整个 g/C、远处cap避交，**仅调用已有 Placement/Refinement/Carrier**，不重新派 full obstacle/whole-source recognition。

real consumer：当前同一 original Ready 的 cap/c/β/P/G/Dov 所有旧字段保持；把 `originalUnitCirclePolarEntryTarget` 内部实例化，输出 literal current-boundary coordinate room。该叶自己不改 cap、不算整数、不证明zero，也不假装提供旧 lens/sphere NativeRoom 全部类型。

## 后继最小新 section producer

实际 capNew/paste做出后，建议独立定理 `unitTwistedPrescribedSectionTarget`，以真实 literal multiPatch开邻域 map/jet diagram、支撑外 capNew=cap 的 genuine germs、全边界点值相等为几何输入，**输出**

`∃ sigmaNew : ActualBoundarySection capNew disk (Homeomorph.refl disk),
  ∀ u, sigmaNew.value u =
    Submodule.Quotient.mk (markedColumn capNew c beta hbNew u 0)`。

此 raw 不接受新 quotient nonzero/continuity/整数零作为输入。当前 polar entry 给 old第一列=e1；旧 `FrequencyBottomReading.bottom_e1_not_range` 给 changed bottom model e1不切；实际 native derivative/point transport把它推到capNew法向商，支撑外旧 M.sigma 非零复用。连续性由同一 c 的真实 tangent lift 与 new cap quotient topology给出。这样保留**原 physical第一Γ**，不是“选一个更好的新标架”。

下一步 matched coordinates和整数变化已有真实 old producers，但 raw仍lens绑定，须真实unit-source/圆参数迁移。完整“任意m修复+旧same-c整annulus不变”不能由此推出。若需要保留 old whole2-normal-disk Γ map和old-M.horizontal，则该boundary-twist路线条件冲突，不能伪造输出。

## 可原样迁入新 Target 的最小主体（未 elaboration）

以下 telescope 直接绑定 caller cap/c/M/L；不要求一个成功 PolarEntryData 输入。正式文件须正常 import 前述 current target 模块、IntegerFrequencyFinal 和真实 IFT 文件，并打开它们的既有 namespace。`Four` 必须是同一 `ActualBoundaryTwistStrip.Four`，不得暗换 L2 模型。

```lean
def polarBox (d : ℝ) : Set ActualBoundaryTwistStrip.Four :=
  {q | ∀ i : Fin 4, |q i| < d}

def polarFreeCoordinates (theta0 : Circle)
    (q : ActualBoundaryTwistStrip.Four) : ℂ × ℂ :=
  ((theta0 : ℂ) * Complex.exp ((q 0 : ℂ) * Complex.I) * (1-(q 2 : ℂ)),
   (q 1 : ℂ) + Complex.I * (q 3 : ℂ))

def unitCirclePolarEntryTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c beta a)
    (R : MarkedBoundaryRefinement cap g C c beta a S) (U : Set X)
    (L : PlacedMarkedBoundary cap g C c beta a S R U)
    (M : MarkedBoundaryFrame cap c beta) (theta0 : Circle),
    ∃ (d : ℝ)
      (E : PartialDiffeomorph (𝓘(ℝ,ActualBoundaryTwistStrip.Four))
        ICoord ActualBoundaryTwistStrip.Four (ℂ × ℂ) ∞),
      0 < d ∧ d < 1/2 ∧
      (0 : ActualBoundaryTwistStrip.Four) ∈ E.source ∧
      polarBox d ⊆ (E.trans c).source ∧
      (∀ q ∈ E.source, E q = polarParam theta0 beta q) ∧
      MapsTo (polarFreeCoordinates theta0) (polarBox d)
        (markedBoundaryAnnulus L.placed.child.delta ×ˢ
          ball (0 : ℂ) L.placed.child.radius) ∧
      (∀ q ∈ polarBox d, (E.trans c) q ∈ U) ∧
      (∀ u v : ℝ, |u| < d → |v| < d →
        (E.trans c) ![u,0,v,0] = cap
          ((theta0 : ℂ) * Complex.exp ((u : ℂ)*Complex.I) * (1-(v : ℂ)))) ∧
      (∀ u : ℝ, |u| < d → ∀ theta : Circle,
        (theta : ℂ) = (theta0 : ℂ) * Complex.exp ((u : ℂ)*Complex.I) →
        ∃ he : (E.trans c) ![u,0,0,0] = cap (theta : ℂ),
          tangentTransport he
            (mfderiv (𝓘(ℝ,ActualBoundaryTwistStrip.Four)) JFour
              (E.trans c) ![u,0,0,0] ClosedBoundaryTwistPatch.e1) =
          markedColumn cap c beta M.boundary_eq theta 0)
```

原始-only consumer 在当前 T/hT/w 原 existential 内选择同一 cap/g/d0/a/S/R/Dov，取 `L := Dov.placed`，并调用此 universal raw；不重新选择 cap。cap baseline与 inward-source membership 公式从这个主体和 `Circle.norm_coe/Complex.norm_exp` 立即导出。以后旧 model center1/2 adapter 是这个已绑定 E 的真实 translation 后继，不把中心平移隐藏于 Ψ。
