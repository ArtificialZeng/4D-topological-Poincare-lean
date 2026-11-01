# 作者报告：同一原始有限目标图及真实横截局部指数

任务CX-ORIGINAL-FINITE-SPHERE-CHART-20261101；独占codex-desk/research/git_codex/actual_original_finite_sphere_chart。上一真实候选2f49f20ef/source0f0d780bf给出带两个图卡因子的局部同调指数／局部次数，以及**显式正则条件下**的导数符号。本包现在真实供应同一原始几何所需的兼容图和正则条件，未供应原始规定Whitney零障碍。

## 新增已证明结果

### A：原输入源图保留

对真实源图c和包含p的真实开集U，k=c.restrOpen U。通过实际开包含、穿孔邻域切除和真实relativeHomologyMap_comp，证明**整个chartLocalHomologyIso.hom**在k与c下相同。故同一个真实全局球面生成元的方向读数sphereChartFactor相同；不是仅从两个读数都是单位就宣布相同。实际坐标函数／取值保持原c，因此实际局部指数公式现在保留原INPUT c的因子，不带一个依赖F新选择的源方向约定。

### B：由SAME e构造一个覆盖所有有限点的真实图

给定真实e:OnePoint(NormalBall s)≃Sphere及实际b0，构造finiteSphereInclusionChart与normalBallValueChart，由真实OnePoint开嵌入和实际开球子型值映射组合得到d=actualFiniteSphereChart e b0。实际b0内部给出非空，不加其他非空输入。d固定在所有f和所有有限normal v之前；完整source正是e的所有有限点像，完整target正是原开球值域，且对**每个v**都有d(e(v))=v.val。

同一物理管Q上，H(x)=d(e(normalTubeCollapse Q S x))字面读为ambientNormal Q S x；在真实邻域上相等，故保留真实ContMDiffAt与实际mfderiv。没有把仅拓扑e声明光滑，也不要求坍缩图在无穷点光滑。

对于真实连续原始球面f、真实完整有限源命中集和实际源点p，真实tubeSphereFibreEquiv保留p.val。在源图内将上述真实germ复合到原f，使用真实isolatedZero_congr及euclideanLocalDegree_congr，把独立actualTubeSourceIndex识别为

`beta(original c,p) * beta(d,e(v)) * trueLocalDegree(ambientNormal Q S ∘ f ∘ c.symm - v)`。

这个generic连续结论的导数符号分支仍显式要求实际可微及实际非零行列式；C和D才在真实原始横截输入下内部供应这些条件。

### C：原始两片横截性内部供应真实坐标正则性

对SAME实际管O/T与Q/S、SAME正常参数a/b、SAME真实原生源点u/v及真实meeting/transversality：由完整管导数、真实法向核与片导数像、已证paired_normal_linear_injective和有限维线性代数，推出原ambientNormal复合第一片导数真正可逆。

通过已证equalSet_map_represented_derivative、真实chartTangentEquiv和原源重参数化的全二维导数，传递到同一metric球面源及其真实chartAt坐标。实际链式法则和减常数公式给出真实坐标n的DifferentiableAt、fderiv.IsInvertible以及真实det≠0。没有成功可微／可逆／符号证书输入，没有把浸入冒充嵌入，没有换交点。

### D：完整原始Morse带consumer

精确D raw在supplier之前编译冻结。直接消费已经证明的originalSphereFiniteCountTarget_holds dc235b2d2，保留同一e／选定v以及**全部旧字段**：原始完整f/k映射、全二维原生导数、弧读数、原始横截性、真实有限原生源对、内部完整metric源命中集有限性及真实全局次数=完整局部指数和。

先从SAME e和原始z3固定d，然后对该同一v的**每个完整源命中p**，内部取实际原生u/w并从真实htr得到C的横截输入。original_source_sphere_eq证明两个既有equal-set源标识保持字面向量；全映射hfmetric由原有全源公式证明，不取代原f。B+C输出该实际p的孤立零点、实际可微／可逆／det≠0，以及真实局部次数和真实导数符号两个公式。完整命中集为空也合法，未增加非空假设。

另外originalBandFiniteChart_forget的**完整类型就是整个旧originalSphereFiniteCountTarget**，并由gate的checked_full_old_contract实际消费。旧字段不是只在注释里声称保留。

## 冻结及验证

| 相位 | raw冻结提交 | 实际供应 |
|---|---|---|
| A | 51cc50cf0dcb72d8894210a9fe523b01420a4a94 | actual_original_sphere_chart |
| B | 081fca333d96ea9e57739d12da48c92b6d85833e | actual_original_finite_target_chart |
| C | 5d922ac97998b8cad7eb628d1d64eb7578af0578 | actual_original_transverse_normal_regularity |
| D | 6550d2309625bbf820f5b6dd36bb05e95223604b | actual_original_band_finite_chart |

17最终模块零警告；ALL69/private0/generated20/实际闭包64915/std3/40真实supplier/4冻结raw+4完整展开式。所有最终模块由官方Lean4.35对当前真实源码编译，逐项绑定原始快照／日志／环境／驱动／实际第一对象。全owned含private/generated审计；实际producer+literal+旧完整consumer依赖闭包禁止新未证公理、sorryAx、unsafe／partial／implementedBy替换，仅标准propext/Classical.choice/Quot.sound。定义门禁跟踪真实chart构造和生成辅助证明，不从目标符号／指数反向赋值。

31次实际编译、11失败和2次保护触发全部保留。源图限制初始001/002触发240秒保护，之后定位真实隐式TopCat对象推断和内联let透明度膨胀；以明确对象、实际相容方块及raw同型let表述修复。诊断005临时更严格200k通过，最终006恢复原8M上限后同样成功；没有增加／删除保护或清除计数。普通坐标表达转换、ContinuousMap函数值转换和命名歧义已具体修复。初始gate对真实图构造的直接常量检查未展开Lean生成辅助证明，修复为跟踪该定义自己的实际辅助证明，而非放宽数学门禁。

选定既有项目provider及安装库源码／继承第一对象分别钉定；DG对象核对旧overlay来源，未重复重编库或悄换同名模块。继承NativeInteriorCharts／CapPairingCompletionCharts等明确兼容别名保留；历史记录的绑定限制详见VERIFICATION.json，未声称全库具有新鲜源码编译等价。新重大独立数学语义审查PENDING；作者不以自己的编译冒充独立验收。

## 诚实剩余缺口

两个真实homology chart factor仍在。尚未把canonical球面同调生成元的局部方向识别为原始规定向外／环境方向；既有原生方向比较已有成果，不能重复实现或假装其假设自动满足。随后仍需证明SAME实际原始cellular/handle系数的正确归一化，条目可以是零或单位；保留单位点必须是实际交点，并有精确剩余ledger。

旧给定lens零修正、条件新WholeCollar/ledger及同时含边界整数项和实际双点项的Euler已证明，不得删除其前提或项。实际原始匹配弧／盘／截面／全参数角向标记适用性和规定Whitney零障碍仍未供给。嵌入Whitney/DET、无限Casson标准性／受控收缩、实际带标记柄消去／SAME-W proper乘积、光滑化及完整原题均仍未完成。没有因本包局部公式上调这些深层百分比。下一真实接口见NEXT_NATIVE_HOMOLOGY_CONVENTION.md，属于设计而非已冻结派单。
