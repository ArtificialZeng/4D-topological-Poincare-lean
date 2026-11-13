#!/usr/bin/env python3
"""LEAD-CL-UNIFY-ENV-R3: regenerate a per-module symlink union inside this scope.
Base = R2 module selections (frozen); delta 1 = PlacementGeometry -> committed placement object (item 1);
delta 2 = new modules of the AcceptH2ExportR5 family (needed for H2R5Target). Writes only inside this scope."""
import json,hashlib
from pathlib import Path
from tools_family import modules, sha
ROOT=Path(__file__).resolve().parent
R2=Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2')
H2ENV=Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptH2ExportR5/environment/environment.json')
PG_B='/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract/objects/PlacementGeometry.olean'
PG_B_SHA='2bf5912fb48af8cc7c03ef5faafba2fe8cd5ec4fce501505708fec11611a3a9d'
PG_A_SHA='1c3d3b6975c2a47da8ade7cb7f637e12f4348258e3b8f3057f9fe0e84e5339a2'
PG_REASON=('R3 item 1: committed placement-contract object (source 6c3536e3, build PlacementGeometry-003, commit 07ffa4285). '
 'R2 choice 1c3d3b69 is the placement draft build -001 (source 0ec8d812, never committed); it lacks EdgeFilled/EdgeFillSource/edgeFillRel/'
 'BlockSpine.{projection_edge,negative_eq}/ZeroFramingCalibration.{edgeFill,edge_outer_eq} and its BlockSpine/ZeroFramingCalibration '
 'constructors have fewer fields. Kernel re-check: 0 failures under this choice (probe RecheckB), 27 under the R2 choice (RecheckA).')
def main():
    base=json.loads((R2/'environment/unified_r2.json').read_text())
    sel=json.loads((R2/'environment/module_selections.json').read_text())
    assert sha(sel['PlacementGeometry']['path'])==PG_A_SHA and sha(PG_B)==PG_B_SHA
    chosen={m:dict(r,origin='R2') for m,r in sel.items()}
    chosen['PlacementGeometry']={'path':PG_B,'families':['AcceptBlockSpine','AcceptPrefixComparison','AcceptRow3Output','AcceptRow8LocalCollar','AcceptRows34Leaves','AcceptRows34Review','AcceptSmoothStageReduction','AcceptSpinesR3','AcceptThm51Rows34','lead_thm51_rows34_r2'],'reason':PG_REASON,'origin':'R3-override'}
    h2=json.loads(H2ENV.read_text()); assert h2['lean']==base['lean']
    hm=modules(h2['LEAN_PATH']); added=[]; h2conf=[]
    for m,p in sorted(hm.items()):
        if m not in chosen:
            chosen[m]={'path':p,'families':['AcceptH2ExportR5'],'reason':'R3: new module of the AcceptH2ExportR5 family','origin':'R3-added'}; added.append(m)
        elif m!='PlacementGeometry' and sha(p)!=sha(chosen[m]['path']): h2conf.append(m)
    union=ROOT/'union_r3'; union.mkdir(exist_ok=True); links=0
    for mod,row in chosen.items():
        original=Path(row['path']); dest=union/Path(*mod.split('.')).with_suffix('.olean'); dest.parent.mkdir(parents=True,exist_ok=True)
        for suffix in ['','.server','.private',':ir',':ir.sig',':ilean']:
            if suffix.startswith(':'): src=original.with_suffix('.'+suffix[1:]); dst=dest.with_suffix('.'+suffix[1:])
            else: src=Path(str(original)+suffix); dst=Path(str(dest)+suffix)
            if dst.is_symlink():
                if src.is_file() and dst.resolve()==src.resolve(): links+=1; continue
                dst.unlink()
            elif dst.exists(): raise RuntimeError('Refusing overwrite '+str(dst))
            if src.is_file(): dst.symlink_to(src.resolve()); links+=1
    over=dict(base['selection_overrides']); over['PlacementGeometry']={'path':PG_B,'sha256':PG_B_SHA,'reason':PG_REASON}
    fam=dict(base['family_environments']); fam['AcceptH2ExportR5']={'environment':str(H2ENV),'sha256':sha(H2ENV),'module_count':len(hm)}
    env=dict(base,scope=str(ROOT),objects=str(ROOT/'objects'),source_dir=str(ROOT/'source'),LEAN_PATH=str(ROOT/'objects')+':'+str(union),
             purpose='LEAD-CL-UNIFY-ENV-R3: R2 with the PlacementGeometry collision fixed (committed placement object) plus the AcceptH2ExportR5 family',
             max_seconds=240,max_rss_gb=8,no_dependency_rebuild=True,predecessor=str(R2/'environment/unified_r2.json'),
             predecessor_sha256=sha(R2/'environment/unified_r2.json'),rebuilt_modules=[],selection_overrides=over,family_environments=fam,
             added_modules=added)
    for n,obj in [('unified_r3.json',env),('environment.json',env),('module_selections_r3.json',chosen)]:
        (ROOT/'environment'/n).write_text(json.dumps(obj,indent=2)+'\n')
    print('UNION_R3 modules',len(chosen),'symlinks',links,'added',len(added),'h2 byte conflicts',len(h2conf),h2conf[:10])
if __name__=='__main__': main()
