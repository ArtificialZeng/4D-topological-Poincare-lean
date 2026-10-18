"""Package the checked canonical baseline plus explicitly labelled research state."""
from pathlib import Path
from zoneinfo import ZoneInfo
import datetime, hashlib, json, os, re, shutil, subprocess, zipfile
root=Path(__file__).resolve().parents[1]
now=datetime.datetime.now(ZoneInfo('Asia/Shanghai'))
name='poincare4d-checkpoint-'+now.strftime('%Y%m%d-%H%M%S')
stage=root/'exports'/name
stage.mkdir(parents=True,exist_ok=False)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
main=json.loads((root/'research/build435stable/main-verification.json').read_text())
assert main['verification_passed'] and main['module_count']==511 and main['axiom_check_count']==8571
assert all(sha(root/f)==h for f,h in main['sources'].items())

def copy(p):
 rel=p.relative_to(root); target=stage/rel;target.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(p,target)

def walk(base,skip):
 for cur,ds,fs in os.walk(base):
  ds[:]=[d for d in ds if d not in skip]
  for n in fs:
   p=Path(cur)/n
   if p.is_file() and not p.is_symlink():yield p

for p in walk(root/'stable435/formal',{'.lake','.git','__pycache__'}):
 if p.suffix in {'.lean','.toml','.json','.md','.txt','.yml','.yaml'} or p.name in {'lean-toolchain','LICENSE','LICENSE.txt'}:copy(p)
reuse=json.loads((root/'research/reference-reuse/current-reuse.json').read_text())
for mod in reuse['reference_modules']:
 copy(root/'stable435/differential-geometry'/Path(*mod.split('.')).with_suffix('.lean'))
for n in ['lakefile.toml','lake-manifest.json','lean-toolchain','LICENSE','LICENSE.md','README.md']:
 p=root/'stable435/differential-geometry'/n
 if p.exists():copy(p)
# Recreate only the reference aggregate; every included proof body is copied verbatim.
agg=stage/'stable435/differential-geometry/DifferentialGeometry.lean'
agg.write_text('-- Handoff aggregate of the actual canonical dependency closure.\n'+''.join('import '+m+'\n' for m in sorted(reuse['reference_modules'])))
excluded=[]
current_prefixes=('dumbbell_','connelly_','two_sided_','sphere_tube_side','cut_fold_boundary','exterior_local','periodic_tube_side')
for p in walk(root/'research',{'.git','.lake','__pycache__','checkpoints','objects','objects_fiber','objects_extension','objects_push','PoincareConjecture','node_modules'}):
 rel=p.relative_to(root/'research')
 if p.suffix not in {'.lean','.py','.json','.md','.txt','.log','.patch','.diff','.toml','.yaml','.yml'}:continue
 # Keep full recent hashes; retain compact verdict/freeze/log records of historical gates.
 if p.suffix=='.json' and p.stat().st_size>131072 and not rel.parts[0].startswith(current_prefixes) and rel.parts[0] not in {'build435stable','reference-reuse'}:
  excluded.append(str(p.relative_to(root)));continue
 copy(p)
for p in walk(root/'analysis',{'.git','.lake','__pycache__','node_modules'}):
 if p.suffix in {'.lean','.py','.json','.md','.txt','.log','.patch','.toml','.yaml','.yml'}:copy(p)
for n in ['STATUS.md','checkpoint.md','problem.md','source.md','AGENTS.md']:
 p=root/n
 if p.exists():copy(p)
# Main records are exhaustive for the canonical source/configuration scope.
for f,h in main['sources'].items():
 copy(root/f);assert sha(stage/f)==h
shutil.copy2(root/'research/checkpoint-consultation.md',stage/'CLAUDE_核心问题.md')
(stage/'tools').mkdir(exist_ok=True)
old=root/'exports/poincare4d-handoff-20261016-201540/tools/verify_bundle.py'
v=old.read_text().replace('321','511').replace('5613','8571')
a=v.index("handoff = json.loads");b=v.index('if not args.build:',a)
v=v[:a]+'''handoff = json.loads((root / 'HANDOFF_MANIFEST.json').read_text())
for batch in handoff['unintegrated_author_checked']:
    result = json.loads((root / batch['evidence']).read_text())
    assert result['pass'] and result['all_public_queries'] == batch['public_queries']
    assert result['hashes_unchanged'] and result['freeze_matches']
    assert set(result['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}
    for name, digest in result['sources'].items():
        assert hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
print('Unintegrated source freezes match saved author evidence; independent review is pending.')
'''+v[b:]
(stage/'tools/verify_bundle.py').write_text(v)
manifest={
 'created_local':now.isoformat(),'scope':'Checkpoint of incomplete original 4D topological Poincare formalization',
 'original_theorem_complete':False,'submitted':False,'comparator_run':False,
 'canonical':{'local_modules':511,'vendor_modules':41,'queries':8571,'jobs':5314,'hash_records':591,'record':'research/build435stable/main-verification.json'},
 'toolchain':'leanprover/lean4:v4.35.0','lean_commit':'eb6cafb7290e8bd5f2937522d8d804f58f02bafc',
 'mathlib_commit':'56a005855ea17e0b0958f73ec801ae140b0a1679',
 'qinz_upstream_commit':'fd2f07fba4c6c102ba626c59153ad98da8f0d442',
 'poincarelib_snapshot':'62db01af9388dc1d9b56b66d6674f4c09b2318a2',
 'reference_closure_modules':len(reuse['reference_modules']),
 'unintegrated_author_checked':[
  {'folder':'research/dumbbell_whole_chart','evidence':'research/dumbbell_whole_chart/evidence/verification.json','sources':2,'public_queries':31,'independent_review':False},
  {'folder':'research/dumbbell_seam_strip','evidence':'research/dumbbell_seam_strip/evidence/verification.json','sources':3,'public_queries':53,'independent_review':False}],
 'read_only_next_step':'research/dumbbell_brown_consumer_audit/HANDOFF.md',
 'unintegrated_direct_compile_only':[{'source':'research/dumbbell_ambient_straightening/WholeChartStraightening.lean','public_declarations':6,'author_fresh_gate':False,'independent_review':False,'handoff':'research/dumbbell_ambient_straightening/HANDOFF.md'}],
 'additional_geometric_audit':'research/after_dumbbell_kirby_audit/REPORT.md',
 'core_consultation':'CLAUDE_核心问题.md',
 'omitted':['Git metadata, binaries and build caches','Downloaded Mathlib and complete external repository clones','Historical checkpoint archives','Large historical dependency-hash manifests (recent complete evidence retained)','Primary PDFs (locally extracted citation text retained)'],
 'omitted_large_historical_records':excluded,
 'fresh_rebuild_of_export_performed':False}
(stage/'HANDOFF_MANIFEST.json').write_text(json.dumps(manifest,ensure_ascii=False,indent=2)+'\n')
intro='''# 从这里开始：四维拓扑庞加莱 Lean checkpoint

**完整原题的形式化仍未完成、未提交。四维拓扑庞加莱是已有数学证明的定理；这里交接的是形式化工程。**

先读 `CLAUDE_核心问题.md`，再读 `checkpoint.md`。本说明和最新机器证据优先于保留的历史报告。

## 快照边界

- 已集成主工程：`stable435/formal/`，511 个本地模块 + 41 个 PoincareLib 模块。官方 Lean 4.35.0 中统一构建通过，5314 jobs，8571 项传递公理查询通过；仅标准三公理，无 sorry。591 项核验记录哈希保持一致。实际双侧领圈已完成作者及独立复核，并合入主工程。
- 最新未集成全空间图：`research/dumbbell_whole_chart/`，2 源 / 31 项声明，作者完整源码和公理核验通过，**尚未独立复核**。证明实际全 ℝ³ 开嵌入并保留原完整闭球参数。
- 未集成备选接缝条带：`research/dumbbell_seam_strip/`，3 源 / 53 项声明，作者核验通过，**尚未独立复核**。
- 下一步 Brown/Schoenflies 接口研究：`research/dumbbell_brown_consumer_audit/HANDOFF.md`。另有 `research/dumbbell_ambient_straightening/WholeChartStraightening.lean`，6 项声明，仅直接整源编译通过；**尚无完整作者核验、独立复核或实际原模型消费者**。细节见同目录 `HANDOFF.md`。
- 后续 Kirby 几何审计：`research/after_dumbbell_kirby_audit/REPORT.md`，明确零标架必须在正确背景空间中比较。

主工程近期已包括：整个实际模型边界的局部平坦性、全局内侧领圈、完整紧致 Connelly 领圈定理、全局外侧领圈，以及通用双侧领圈粘合。它们是辅助模型几何，尚未给出任意原四流形的识别。

## 最需要 Claude 指点的一个点

**怎样从原题任意流形 M 的去点空间 P，真正构造 P ≃ₜ ℝ⁴？** 其可缩性、全部正次同伦群消失、无穷远单连通已经证明。最值得聚焦的候选中间命题是：每个紧集 K ⊆ P，都包含在某个实际开嵌入 ℝ⁴ → P 的像里。请给出维数合法的 Freedman 几何证明分解及最小缺失 Lean 接口；不要把该命题、Casson 标准性、光滑性或最终同胚当作新假设。精确输入输出、源码定位、文献位置和为什么不能直接套用高维代码，均在 `CLAUDE_核心问题.md`。

若只指导眼前代码连接，请看 Brown 消费者 HANDOFF：全 ℝ³ 图已通过作者完整核验；需独立复核后接上 Brown m=2 / 带原完整闭球参数的环境拉直，并完成实际原模型消费者。一般消费者草稿已直接编译，验证等级如上。这些局部进展仍未解决原题的最终缺口。

## 可复现内容

包内有全部主工程源码、733 个实际引用的 qinz 参考模块及兼容适配、41 个 PoincareLib 来源/许可、固定 Lake 清单、最新编译/公理日志、研究源码与复核记录、冻结清单。没有账户配置、Git 数据、Lean 二进制、Mathlib 下载目录或编译缓存。部分早期大尺寸依赖哈希清单未复制；最新相关批次的完整清单保留。保留的历史失败草稿与原基准 sorry 模板不属于已通过主工程。

Linux/macOS 等新机器需要联网取得固定工具链和 Mathlib；保持包内目录布局：

```sh
python3 tools/verify_bundle.py
elan toolchain install leanprover/lean4:v4.35.0
cd stable435/formal
lake exe cache get
cd ../..
python3 tools/verify_bundle.py --build
```

默认命令核对包内哈希、主工程保存证据及未集成源的作者证据；`--build` 在接收机器重编译主工程并跑全部8571项查询，不自动集成待复核代码。打包时核对了所有文件及ZIP完整性，**未声称此精简导出已在另一台机器完成重编译**。研究目录原始核验脚本使用原工具链位置；移机需适配路径，使用包内 portable checker 复现主工程即可。不要任意更新固定依赖。

`HANDOFF_MANIFEST.json` 给出精确版本与状态；`SHA256SUMS.json` 覆盖全部载荷文件。原目标以 `problem.md`、`checkpoint.md` 和官方基准为准，不允许因辅助模块增多而缩小范围。
'''
(stage/'START_HERE_交接说明.md').write_text(intro)
hashes={str(p.relative_to(stage)):sha(p) for p in sorted(stage.rglob('*')) if p.is_file()}
(stage/'SHA256SUMS.json').write_text(json.dumps(hashes,ensure_ascii=False,indent=2)+'\n')
subprocess.run(['python3',str(stage/'tools/verify_bundle.py')],check=True)
archive=stage.with_suffix('.zip')
with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for p in sorted(stage.rglob('*')):
  if p.is_file():z.write(p,arcname=str(Path(stage.name)/p.relative_to(stage)))
with zipfile.ZipFile(archive) as z:
 assert z.testzip() is None
 for name,digest in hashes.items():
  assert hashlib.sha256(z.read(stage.name+'/'+name)).hexdigest()==digest
record={'archive':str(archive),'bytes':archive.stat().st_size,'sha256':sha(archive),'payload_files':len(hashes),'integrity_verified':True,'canonical_modules':511,'canonical_queries':8571,'unintegrated_author_checked_sources':5,'unintegrated_direct_compile_only_sources':1,'original_theorem_complete':False}
(root/'exports/latest-checkpoint.json').write_text(json.dumps(record,ensure_ascii=False,indent=2)+'\n')
archive.with_suffix('.zip.sha256').write_text(record['sha256']+'  '+archive.name+'\n')
print(json.dumps(record,ensure_ascii=False,indent=2))
