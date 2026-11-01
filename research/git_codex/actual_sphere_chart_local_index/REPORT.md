# 作者报告：真正局部同调指数与实际坐标导数的桥梁

任务：CX-SPHERE-CHART-LOCAL-INDEX-20261101。独占codex-desk/research/git_codex/actual_sphere_chart_local_index。上一目标轮真实进展dc235b2d2/source d37c1d284证明完整有限原像的同调局部计数。本包继续同一真实原始目标；完整原题未完成，重大装配的新独立数学语义审查PENDING。

## 实际新增定理及其条件

对真实连续球面映射F、目标y、完整有限原像Z、实际p∈Z，以及包含p/y的实际源图c和目标图d，**内部构造**实际开集U，包含同一p、位于原c源域、其F像位于原d源域，而且其完整F=y原像只有p。令k为原c在该实际U上的字面限制，源／逆函数保持原c；令f为真实`d ∘ F ∘ k.symm - d(F p)`。证明f在真实k.target内连续，并内部构造其实际孤立零点证据hi。然后证明：

`actualSphereLocalIndex F y hZ p = sphereChartFactor k p * sphereChartFactor d y * euclideanLocalDegree f (k p) hi`。

**在本定理显式要求的正则条件可用时**，即该实际f可微且其真实导数行列式非零，再输出：

`actualSphereLocalIndex F y hZ p = sphereChartFactor k p * sphereChartFactor d y * sign(det(fderiv f (k p)))`。

这不是任意连续映射都具有非零导数的断言。原始横截数据对这些正则条件的供给是下一实际consumer要完成的工作，不能隐藏。两个方向因子均来自真实图卡局部同调同构及同一个全局球面生成元，内部证明为+1或-1，不是人为分配的标签。尚未把它们识别成原始规定Whitney向外／环境方向约定，也未去掉它们。

## 实际证明 DAG

1. EuclideanPointRead通过实际平移、实际径向同调同构和已有真实S1生成元读整数。证明真实生成元读数为1和所有真实局部类的系数特征。
2. sphereChartRead通过真实chartLocalHomologyIso输送同一个球面局部生成元。其原始生成元已证明具有整数系数双射，因此图卡像必为真正本原生成元；由真实双射推出sphereChartFactor是单位。没有成功可逆性或有利方向前提。
3. 在整个球面中排除完整有限原像中除p外的所有点，再与真实c源域、F^-1(d.source)相交，生产实际U。证明真实局部包含在自身穿孔投影上是恒等，在其他所有源点穿孔投影上为零。使用真实有限穿孔同构的唯一性，识别为之前定义的finitePunctureHomologyInclusion；没有只检查一个点或漏掉其他原像。
4. physicalChartMap是同一F在真实开源域／开目标域的映射，coordinateChartMap由实际源／目标图的homeomorphisms构造。真实relativeHomologyMap_comp、真实图卡同调包含相容性以及中间实际同构消去证明完整相容方块。不是输入成功自然性公式。
5. 在实际图卡目标域内取真实小闭球，使用已证真实球局部生成元、actual relative-map方块及欧氏孤立零点相对同调局部次数公式。无需图卡在域外连续，也不假定整个源片上F单射。所有图卡之外的函数值与成功局部次数无关。
6. 将相容方块作用于同一球面生成元，应用独立局部指数的既有系数特征，保留两个实际单位因子，得到真正局部次数公式。实际可微、真实非零行列式时，复用真正局部线性化／导数行列式符号定理得到上述条件结论。

## 冻结、门禁与证据

- 精确raw冻结提交：0a899b6f34714242d92508932f898f8c8dd086b1，证明前编译SphereChartLocalTarget003 ZERO/no warnings/std3，之后数学字节未改。实际supplier与完整展开式逐项检查。
- 9最终模块全部真实源码编译exit0、零警告。ALL57/private0/generated19；真实producer+literal依赖闭包48197；35真实supplier；标准公理仅propext/Classical.choice/Quot.sound。
- 全owned含private/generated及真实闭包审计；无sorry/admit/sorryAx/新未证公理/unsafe/partial/implementedBy替换。真正图卡生成元／相对映射定义门禁PASS；定义没有从所求actualSphereLocalIndex或期望符号反向赋值。
- 源码／对象／快照／日志／环境／驱动绑定PASS，3个选定既有项目provider真实source-object记录完整；9个选定真实安装库source/current-first-object分别钉定，并核对继承DG overlay对象。未声称整个库有新鲜源码编译绑定，未重编整库或替换同名库模块。继承别名／兼容缓存保留。
- 20次实际编译、8次失败全保留；一次240秒TIME_LIMIT，另一次8000000心跳的isDefEq推断超限。实际原因定位到源图相容定理遗漏明确TopCat源／目标参数，补为同一sphereTop/E对象，配合真实一般中间同构消去，最终证明通过。不是数学前提冲突、认证或额度失败。保护／计数没有增加、移除或重置。
- 首次raw尝试只因一个未使用的OpenGenerator缓存不可用而失败；移除未用import，改为使用已存在的真实Translation/小球生成元/relative-map接口。没有重建、覆写或偷偷换同名模块。原证明目标数学前提未改变。
- 新独立重大语义审查PENDING；作者编译与源集成是立即可消费的候选，不能代替独立验收。

## 仍需真实供应的原始关键输入

本包没有供应原始任意e的光滑性，且并不需要这样错误的断言。下一步从SAME e与真实OnePoint有限开嵌入构造兼容目标图d，让同一实际坍缩图在该图中字面取消e，得到真实ambientNormal局部读取；随后从同一原始smooth/transverse球面供应实际坐标映射的可微性、非零行列式，保留全部原g/B/图卡/管/e/v及所有旧字段。源c的字面限制虽有相同函数／逆函数，其实际同调方向因子与原c的限制相容性还须证明，不能直接删因子。

既有原生向外源frame和全局环境方向比较ba52d2b364/0fdeb69a29/45a774d971已证明，不要重做。仍要将本包的真实同调图卡因子与那些原始约定接通，再识别同一实际原始cellular/handle系数及正确零或单位条目／保留单位点的剩余ledger。字面原始Whitney盘／规定截面／角向标记适用性和全盘零障碍仍未完成；旧给定lens零修正、条件新WholeCollar/ledger、实际Euler的边界整数项与double-point项都保留。嵌入Whitney/DET、无限Casson标准性与受控收缩、实际带标记柄消去／同一W的proper乘积、光滑化及原题没有因本包上调。

精确后继设计见NEXT_ORIGINAL_FINITE_CHART.md；尚不是冻结或派发任务。旧终止provider/模型/队列和不可变检查点、所有WIP/历史/归属/累计计数保持。根仅本地实际Lean工作，无账号／支付／全局安全变更或公开push。
