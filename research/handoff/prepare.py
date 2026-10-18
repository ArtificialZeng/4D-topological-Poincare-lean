"""Create a compact, source-complete handoff without modifying any proof source."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, shutil, subprocess, zipfile

r = Path(__file__).resolve().parents[2]
out = r / 'exports'
out.mkdir(exist_ok=True)
stamp = datetime.datetime.now().strftime('%Y%m%d-%H%M%S')
w = out / ('poincare4d-handoff-' + stamp)
w.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
main = json.loads((r / 'research/build435stable/main-verification.json').read_text())
assert main['verification_passed'] and main['module_count'] == 238
assert all(sha(r / f) == h for f, h in main['sources'].items())
spec = importlib.util.spec_from_file_location('header_parser', r / 'research/build435stable/verify-current.py')
scan = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scan)

extra_names = ['two_kink_fundamental_group', 'finite_kink_atlas',
               'finite_kink_boundary', 'two_kink_tube_generators']
extras = []
for name in extra_names:
    p = r / 'research' / name
    d = json.loads((p / 'evidence/verification.json').read_text())
    assert d.get('pass', d.get('verification_passed'))
    expected = d.get('sources') or {str((p / f).relative_to(r)): h for f, h in d['source_sha256'].items()}
    assert all(sha(r / f) == h for f, h in expected.items())
    extras.append({'folder': str(p.relative_to(r)), 'sources': expected,
                   'public_queries': d['all_public_queries'],
                   'scope': 'Author complete-source kernel/axiom gate passed; not integrated into canonical 238 baseline'})
assert sum(len(e['sources']) for e in extras) == 19
assert sum(e['public_queries'] for e in extras) == 273

selected = set()
def choose(f):
    f = f.resolve()
    assert f.is_file() and f.is_relative_to(r)
    selected.add(f)
formal = r / 'stable435/formal'
for d, dirs, names in os.walk(formal):
    dirs[:] = [n for n in dirs if n not in ['.git', '.lake', '__pycache__']]
    for name in names:
        f = Path(d) / name
        if f.suffix == '.lean' or 'third_party' in f.relative_to(formal).parts or name in ['README.md', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
            choose(f)
for name in ['STATUS.md', 'checkpoint.md', 'problem.md', 'source.md']:
    choose(r / name)
for f in main['sources']:
    choose(r / f)
g = r / 'research/build435stable'
for f in g.iterdir():
    if f.is_file() and (f.name in ['main-build.log', 'main-axioms.log', 'main-verification.json',
                                  'AxiomAudit.lean', 'verify-current.py', 'warnings.json',
                                  'ported-reference.patch'] or f.name.endswith('integration.json')):
        choose(f)
for f in (r / 'research').rglob('*'):
    if not f.is_file():
        continue
    rel = f.relative_to(r / 'research')
    if any(part in ['.git', '.lake', 'objects', '__pycache__'] for part in rel.parts):
        continue
    if f.name in ['README.md', 'REPORT.md', 'verification.json']:
        choose(f)
for rel in ['research/reference-reuse/current-reuse.json',
            'research/reference-reuse/frenzymath-repo.json',
            'research/high-dimensional-poincare-reuse-audit.md',
            'research/final_recognition_audit/REPORT.md']:
    if (r / rel).is_file():
        choose(r / rel)
for e in extras:
    folder = r / e['folder']
    for f in folder.glob('*.lean'):
        choose(f)
    for f in folder.glob('*.py'):
        choose(f)
    for f in folder.glob('*freeze*.json'):
        choose(f)
    for f in (folder / 'evidence').iterdir():
        if f.is_file() and (f.name in ['verification.json', 'AxiomAudit.lean', 'declarations.json',
                                     'public-declarations.json', 'environment.json'] or f.suffix == '.log'):
            choose(f)

reference = r / 'stable435/differential-geometry'
for name in ['LICENSE', 'NOTICE', 'lakefile.toml', 'lake-manifest.json', 'lean-toolchain']:
    if (reference / name).is_file():
        choose(reference / name)
research_dirs = [r / e['folder'] for e in extras]
search = research_dirs + [formal, reference]
seen, external, missing = set(), set(), set()
def visit(f):
    f = f.resolve()
    if f in seen:
        return
    seen.add(f)
    choose(f)
    for line in scan.without_comments(f.read_text()).splitlines():
        line = line.strip()
        if not line or line in ['module', 'prelude']:
            continue
        m = re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)', line)
        if not m:
            break
        for mod in m[1].split():
            rel = Path(*mod.split('.')).with_suffix('.lean')
            dep = next((base / rel for base in search if (base / rel).is_file()), None)
            if dep:
                visit(dep)
            elif mod.startswith(('Poincare4D', 'PoincareLib', 'DifferentialGeometry')):
                missing.add(mod)
            else:
                external.add(mod)
for f in list(selected):
    if f.suffix == '.lean' and (f.is_relative_to(formal) or f.is_relative_to(reference) or any(f.is_relative_to(p) for p in research_dirs)):
        visit(f)
assert not missing, sorted(missing)
before = {str(f.relative_to(r)): sha(f) for f in sorted(selected)}
for f in sorted(selected):
    dest = w / f.relative_to(r)
    dest.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(f, dest)
assert all(sha(r / f) == h and sha(w / f) == h for f, h in before.items())
assert all(sha(w / f) == h for f, h in main['sources'].items())
refs = sorted(f for f in selected if f.is_relative_to(reference) and f.suffix == '.lean')
refmods = ['.'.join(f.relative_to(reference).with_suffix('').parts) for f in refs]
# Package-only root: no proof body from the reference library is changed.
(w / 'stable435/differential-geometry/DifferentialGeometry.lean').write_text(
    '/- Generated handoff root importing only the bundled exact dependency subset. -/\n' +
    ''.join('import ' + mod + '\n' for mod in refmods))
(w / 'stable435/differential-geometry/REFERENCE_SCOPE.md').write_text(
    '# Reference subset\n\n' + str(len(refs)) +
    ' exact proof sources from qinz1yang/differential-geometry@fd2f07fba4c6c102ba626c59153ad98da8f0d442,\n'
    'including the isolated Lean 4.35 compatibility ports, are bundled.\n'
    'This is the complete reference-source import closure of the canonical project and the 19 frozen extra sources.\n'
    'It is not the whole upstream repository and does not certify the whole repository.\n'
    'DifferentialGeometry.lean is a generated package-only import root. All bundled reference proof bodies are byte-identical to the isolated working copy.\n'
    'Mathlib and other external dependencies are pinned in the Lake manifests and fetched separately.\n')
tools = w / 'tools'
tools.mkdir(exist_ok=True)
shutil.copy2(r / 'research/handoff/verify_bundle.py', tools / 'verify_bundle.py')
record = {'canonical_local_modules': 238, 'vendored_reference_modules': 41,
          'canonical_axiom_queries': 4286, 'official_lean': '4.35.0',
          'mathlib_commit': main['required_mathlib_commit'], 'bundled_qinz_proof_sources': len(refs),
          'additional_author_checked_modules': 19, 'additional_author_queries': 273,
          'additional_batches': extras, 'original_theorem_complete': False,
          'submitted': False, 'missing_local_or_reference_imports': sorted(missing),
          'externally_fetched_module_roots': sorted(external),
          'original_source_hashes_preserved': before}
(w / 'HANDOFF_MANIFEST.json').write_text(json.dumps(record, indent=2, ensure_ascii=False) + '\n')
(w / 'START_HERE_交接说明.md').write_text('''# 四维拓扑庞加莱 Lean 形式化交接

**这是已完成辅助成果和当前研究源码的交接包，不是完整四维庞加莱证明。原题端点尚不存在，未向网站提交。**

## 用户要求的最终目标

参考 https://github.com/qinz1yang/differential-geometry 与
https://github.com/frenzymath/PoincareConjecture，完成
https://www.math-challenge.org/en/projects/poincare_4d_topological 的精确 Lean 形式化，
在最新 Lean 或参考仓库的 4.35.0-rc3 中无 sorry 编译并提交。
四维拓扑庞加莱是 Freedman 已证明的数学定理；此项目在形式化该已知证明。

精确目标是（名称、命名空间可按评测要求适配，但假设和结论不得减弱）：

```lean
theorem poincare_4d_topological
 {M : Type*} [TopologicalSpace M] [T2Space M]
 [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
 (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
 Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := ...
```

上面的省略号只用于本说明展示任务，未放入任何已验证 Lean 源码。
不得通过新增公理、sorry、结论型字段、光滑性/CW/可缩性/识别假设或替换原商拓扑宣称完成。

## 包内成果与验证范围

1. `stable435/formal/` 是统一主工程：238 个本地模块和 41 个保留来源的 PoincareLib 参考依赖。
   官方 Lean 4.35.0，Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`；
   实际 4716 jobs 编译通过，4286 项传递公理查询只有 `propext`、`Classical.choice`、`Quot.sound`。
   原记录在 `research/build435stable/main-verification.json` 及同目录完整构建、公理日志。
2. 另附 19 份刚完成的研究源码，各自作者的完整源码编译和全部公开声明公理检查已通过：
   `research/two_kink_fundamental_group/`：7 源 /118 项，实际双扭结空间的自由秩二基本群与显式生成回路；
   `research/finite_kink_atlas/`：4 源 /74 项，任意有限扭结数（含零）的完整 H4 图册；
   `research/finite_kink_boundary/`：4 源 /44 项，任意有限块的实际物理边界和整图法坐标零集识别；
   `research/two_kink_tube_generators/`：4 源 /37 项，实际边界管中心圈与指定核心圈的正向自由同伦。
   **这 19 源尚未纳入 238 模块的统一主工程，也尚未完成独立复核；不要将两种检查范围混为一谈。**
   各目录 `evidence/verification.json`、公理查询文件和 source-freeze 清单保存精确来源和命令。
3. `stable435/differential-geometry/` 是实际所需参考源码闭包，保留原许可证和已完成的版本兼容适配。
   完整上游仓库可从上述 URL 的固定 commit `fd2f07fba4c6c102ba626c59153ad98da8f0d442` 获取。
   该目录的根聚合文件由本包生成，只导入所附子集，不代表认证全库。
4. 41 个 PoincareLib 文件来自 `frenzymath/PoincareConjecture@62db01af9388dc1d9b56b66d6674f4c09b2318a2`；
   许可证、冻结清单、移植差异在 `stable435/formal/third_party/PoincareLib/`。
5. 未打包 `.git`、Lean 二进制、Mathlib 下载目录、编译缓存或账户配置。本包不是离线即用的工具链安装包。

## 新机器复现

安装 Python 3、Git 和 elan/Lean 4.35.0。整个相对目录结构必须保留，因为主工程依赖相邻参考目录。

```sh
python3 tools/verify_bundle.py
elan toolchain install leanprover/lean4:v4.35.0
cd stable435/formal
lake exe cache get
cd ../..
python3 tools/verify_bundle.py --build
```

Lake manifests 已固定全部精确依赖，不要为了“升级”而随意重写它们。下载 Mathlib 需要网络；若缓存公共端点失败，
原环境使用过 `MATHLIB_CACHE_DEBUG_USE_LEGACY=1 lake exe cache get` 的官方回退。
`--build` 只复现 238/41 主工程和 4286 项公理检查，不会声称原题已证明或自动纳入额外 19 源。
原研究验证脚本中的工具链路径是作者机器的绝对路径，保留用于证据；移机执行时应改为本机同版本工具链。

## 最有价值的已完成主工程结果

- `Poincare4D/PunctureContractibility.lean`：仅在原题的精确假设下，任意去点空间可缩。
  此步骤已经完成；不要重新把 CW/ANR 或去点空间可缩性当成尚待解决的缺口。
- 真实单次附着、有限线性塔、无限线性商空间、最终拓扑、紧集共尾性、实际边界和四维图册。
  无限线性模型本身的单连通性不能替代一般 Casson 柄相对标准性。
- 同一盘内两个 kink 的实际商、核心盘完整双纤维判据、整体强变形回缩、明确两对点识别区间商同伦型、
  两个不交实际核心圆、完整 H4 图册、整图物理边界，以及两条真正不交的边界乘积管和其开放内部。
- 任意有限 kink 数的实际端口与局部块商，含全部商代表、外标记保护、零 kink 的真实盘束同胚。

## 仍然缺少的全局识别

`research/final_recognition_audit/REPORT.md` 给出 Freedman 原文准确依赖。主要仍需：
任意分支塔的实际构造和附着生成元对应、preferred zero framing 与两倍 signed kink 数的比较、
在原题去点流形内的受控环境插入、design/压缩/相对 Casson 标准性或等效的完整识别论证，
最终证明去点空间同胚于 R4，再使用已有紧化步骤得到原题同胚。
可缩性、自由基本群、局部图册和抽象塔内部零伦本身不足以推出所需 R4 同胚。
高维证明中的双余维条件同时要求 n≥5，不能把维数常量改成 4 后沿用。

## 建议 Claude 接手顺序

先核验本包哈希和原题精确声明，再独立审阅上述 19 份新源并运行其完整源码、公理检查；
保持每一份冻结源码与其证据对应，只迁移必要导入后合入主工程。
随后围绕真实生成元附着、一般分支塔、零标架和最终 Freedman 识别推进。
模块数、编译绿色和本文均不能替代原题最终声明；完成前必须检查最终定理类型和全部传递公理依赖。

`STATUS.md` 是较详细的进展记录，`checkpoint.md` 含历史与正在交接的上下文。
这两份旧说明中提到原机器路径或未打包文件时，以本交接说明和实际文件为准。
''')
payload = {str(f.relative_to(w)): sha(f) for f in sorted(w.rglob('*')) if f.is_file()}
(w / 'SHA256SUMS.json').write_text(json.dumps(payload, indent=2, ensure_ascii=False) + '\n')
q = subprocess.run(['python3', str(w / 'tools/verify_bundle.py')], capture_output=True, text=True)
assert q.returncode == 0, q.stdout + q.stderr
(out / (w.name + '-integrity.txt')).write_text(q.stdout + q.stderr)
archive = out / (w.name + '.zip')
with zipfile.ZipFile(archive, 'w', compression=zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for f in sorted(w.rglob('*')):
        if f.is_file():
            z.write(f, arcname=str(Path(w.name) / f.relative_to(w)))
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None
    assert all(not Path(n).is_absolute() and '..' not in Path(n).parts for n in z.namelist())
    assert not any('__pycache__' in n or n.endswith('.pyc') for n in z.namelist())
    assert len(z.namelist()) == len(payload) + 1
    for name, digest in payload.items():
        assert hashlib.sha256(z.read(str(Path(w.name) / name))).hexdigest() == digest
result = {'archive': str(archive), 'size_bytes': archive.stat().st_size, 'sha256': sha(archive),
          'payload_files': len(payload), 'bundled_reference_proof_sources': len(refs),
          'canonical_modules': 238, 'vendor_modules': 41, 'extra_author_checked_modules': 19,
          'crc_pass': True, 'file_hash_pass': True, 'full_original_theorem_complete': False}
(out / (w.name + '-receipt.json')).write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
