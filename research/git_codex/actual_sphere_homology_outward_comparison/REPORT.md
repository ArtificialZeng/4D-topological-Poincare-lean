# 作者报告：同一规范球面同调生成元与真实向外定向的共同单位

任务CX-SPHERE-HOMOLOGY-OUTWARD-COMPARISON-20261102。独占codex-desk/research/git_codex/actual_sphere_homology_outward_comparison。上一轮fa09943db/source4452acb1c已供应完整原始有限图／横截正则性／真实局部同调次数和导数符号，但保留两个真实chart factor。本轮没有重做这些producer，继续接通真实全局方向约定。完整原题仍未证明，重大装配的新独立数学语义审查PENDING。

## A：同一实际链复形的整数系数输送

真正整数同构Z≅ULift Z仅包装同一整数，不施加符号。通过真实singularChainComplexCoefficientIso、真实cokernel.mapIso、实际homology functor，生产实际绝对／相对同调同构。相容性不是前提：在同一原始链复形上以实际系数函子自然性和余核投影消去证明任意映射对相容，再取真实homology map得到所有相对映射和absolute-to-relative投影相容。

局部图的完整同调映射由实际开源包含逆、同一chart homeomorphism、实际开目标包含组成。逐项应用真实自然性，实际逆同构方块消去，证明整个旧chartLocalHomologyIso与外部integralLocalHomologyOpenPartialHomeomorphIso在实际系数同构下相容。没有把不同同调对象／系数／链复形靠同名当成相同，也没有换原始点或图卡。

## B：真实向外基本类，而非成功方向输入

安装库里已经有真正exists_unique_absolute_generator_of_tangent_orientation_locality。该定理被实际复用，未重新证明或声称库缺失。用真实环境标准volume form及球面包含导数得到actualSphereOutwardOrientation；真实定向图卡中的局部常值性在实际开源子型上证明，然后通过真实开嵌入像得到原球面上的实际开邻域。

实际指定的局部整数生成元是旧euclideanLocalGenerator经过A真实系数同构的像。其整数倍映射双射由真实Euclidean point read及实际同构内部证明，不作为成功输入。将真实向外locality和该实际原生成元代入库基本类定理，输出**一个**真实primitive sphere absolute class，使所有源点及所有原始canonical charts的中心化局部读数等于真实向外chart sign乘以指定原生成元，同时保留所有absolute-to-relative双射。

缓存没有原始SphereOutwardOrientation模块对象，所以这里只在唯一新本地模块PinnedSphereOutwardOrientation中显式复用完整主源码。原始主源码SHA与本地源码、唯一机械兼容patch（弃用别名AlternatingMap.neg_apply改当前同义neg_apply）全部固定在environment/primary_reuse.json并由verifier逐字核对。没有覆盖旧缓存、修改参考源码或悄悄shadow同名模块。该模块是已有定理复用，不计为新发现的数学结果；其旧warning001回执也保留，最终002零警告。未重编整个库。

## C：在所有点／图卡之前固定一个真正共同单位

integralCanonicalSphereClass是**同一**euclideanSphereTopGenerator2经真实reduced-to-ordinary同调同构及A真实系数同构的像。其整数倍双射由实际同构内部证明。

A的绝对投影、完整图卡及实际平移方块证明：这个同一canonical global class在每个实际chart的中心化读数，正好是原先真实sphereChartFactor乘以B指定的同一原生成元。B的真实outward class和这个canonical class都primitive，因此前者等于κ乘后者，且κ真正为+1或-1。κ在全部源点、canonical charts之前选定，完全没有逐点补符号。

对任意原始chartAt(E,p)以及它包含的任意实际x，比较这两个实际局部类、利用真实局部生成元的整数倍单射，证明

`beta(chartAt E p,x) = kappa * outwardChartSign(p,x)`。

向外sign由真实切空间定向经真实固定图卡切平凡化输送后与标准Euclidean orientation比较定义；不使用所求homological index、degree或成功比较反向赋值。这个原先未闭合的共同canonical/outward约定现在确实已编译证明，不应在后续报告里又说全未证明。

## D：回到完整同一原始Morse带的真实符号和

在所有原始带输入前固定C的κ。直接消费fa09943db的完整原始带producer，保持SAME g/B/Morse charts/tubes/e/v/source points及**所有旧字段**。同一e的实际有限图d已在旧包构造；令μ=κ*beta(d,e(z3))，由真实target chart factor是单位内部证明μ为±1，且μ不依赖源命中点。

outwardNormalIndex独立定义为：实际向外切定向在原始source chart中的sign，乘上实际`ambientNormal Q S ∘ f ∘ c.symm - z3`的真实导数行列式sign。定义不含actualTubeSourceIndex、global degree或所需零值。旧原始真实横截producer已内部供应可微／可逆／非零行列式；本包没有重新增加成功正则输入。

对**完整**真实源命中集里的每一点，旧真实局部指数公式和C得出

`actualTubeSourceIndex(p) = mu * outwardNormalIndex(p)`。

用实际内部源有限性与旧真实全局次数=完整局部和，得到

`actual homological incidence degree = mu * sum_OVER_COMPLETE_REAL_SOURCE_HITS(outwardNormalIndex)`。

空源集保留，未加非空假设。原始完整映射、导数、弧标记、native横截性、真实有限源对、内部完整源有限性以及全部旧局部次数／导数公式均保留。originalBandOutwardCount_forget的完整结论就是整个旧originalBandFiniteChartTarget；gate通过checked_full_old_contract真实消费，非注释宣称。没有从正负符号和自动构造匹配弧／Whitney盘，也没有把单位条目强行改零。

## 精确冻结与验证

| 相位 | 证明前冻结的raw SHA | 实际结果 |
|---|---|---|
| A | b87fe56e9bb681e0eb77e16b8874e153c7ebbe5b | 全链／相对／完整chart系数自然性 |
| B | 97f8629bbe0ee70ffda08c702fabc8a95604226d | 指定真实原生成元的实际outward基本类 |
| C | 178864465259685691bdf9b266a2ecabbfdb57fb | 全部点／chart共同κ单位 |
| D | 57d9990386cd5a488013e9e4248998ca75fb0802 | 完整同一原始带局部／全局outward-normal计数 |

17最终模块零警告（含1个显式复用的完整已有向外定向源码模块）；ALL102/private5/generated38/真实闭包67107/std3/36真实supplier/4冻结raw+4完整展开式。实际全owned含private/generated审计；真实producer+literal+完整旧consumer闭包检查标准公理和unsafe；新owned禁止新未证公理/sorryAx/unsafe/partial/implementedBy替换，仅标准propext/Classical.choice/Quot.sound。真正系数／球面原生成元／volume outward／实际normal derivative定义门禁PASS。最终源码／实际第一对象／快照／日志／环境／驱动逐项绑定PASS；4个精确raw数学字节保持冻结。

28次正式调用、10普通失败、0保护触发全部保留。首个raw实际发现未明确ModuleCat universe和系数API显式参数导致类型类推断超限，明确Type0对象和原API参数修复，没有提高推断／单轮保护；其后修复余核方块方向、真实finrank等式的dependent类型输送、Int负一作用与函数应用beta表达等普通编译问题。数学前提／原目标没有削弱。没有无限同源码重试、清除计数或重启模型。

实际选定项目provider3个；安装库source/current-first-object分别钉定9个，继承DG overlay对象核对，原别名保留。主源码复用另有上述完整显式绑定。安装库不是全库新鲜重编的源码／对象等价声明。新的独立重大数学语义审查PENDING，作者编译和源码集成是可供后继开发的候选，不冒充独立验收。

## 仍未供应的原始硬终端

这里的actual outward-normal index尚须与**同一原始已标记弧／canonicalNativeNormal**的原生cooriented index作实际二维导数／正向标架字典证明。已有canonicalNativeNormal_inclusion、实际ambient_velocity_chain、原生frame独立性、metric/native/global endpoint comparisons应复用，不重做、不把WholeCollar等原前提自动补齐。

其后仍须识别同一原始cellular/handle边界矩阵条目，利用真正原始代数数据归一化为正确零值或单位值。保留单位点必须是真实交点，其余点须有精确signed ledger；整数和为零本身不生产原始匹配弧或Whitney盘。原始盘／截面／全参数角向标记适用性和规定Whitney零障碍仍未完成。旧给定lens零修正、条件newWholeCollar/ledger与同时含边界整数及实际双点项的Euler已存在，不删其前提和项。嵌入Whitney/DET、无限Casson标准性／受控收缩、实际marked柄消去／同一W proper乘积、光滑化及完整原定理均未完成。深层百分比未上调。下一实际consumer见NEXT_ORIGINAL_NATIVE_COUNT_AND_ZERO.md，属于精确设计，尚未冻结／派单。
