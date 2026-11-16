"""Throwing continuation-4 binding checks; no dependent A2 rebuild is claimed."""
from pathlib import Path
import hashlib,json,re
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
for r in json.loads((root/'INPUT_BINDINGS4.json').read_text()):
    assert sha(r['path'])==r['sha256'],'changed bound input '+r['path']
mods=['PCTSOffTubesComponent','PCTSOffTubesChosen','PCTSOffTubesReduction','PCTSSmooth','PCTSMain',
'PCTSSmoothCharts','PCTSSmoothOutside','PCTSSmoothAngles','PCTSSmoothOutAngles','PCTSSmoothDischarge',
'PCTSSmoothRadial','PCTSSmoothLocalAnalytic','PCTSSmoothLocal','PCTSSmoothGlue','PCTSEndpoint',
'PCTSEdgePreflight','PCTSEdgeSmooth','PCTSEdgeDeriv','PCTSEdgeCoords','PCTSEdgeMembership','PCTSEdgeFormula',
'PCTSPortInverse','PCTSEdgeInvertible','PCTSEdgeCompat','PCTSInteger','PCTSOutsideEdge','PCTSConeBoth',
'PCTSPiecePackages','PCTSSmoothAll','PCTSMain4']
for m in mods:
    receipts=sorted((root/'build').glob(m+'-*.json'));assert len(receipts)==1,(m,len(receipts))
    r=json.loads(receipts[0].read_text());src=root/'source'/(m+'.lean')
    assert r['exit_code']==0 and r['watchdog_kill'] is None,m
    assert sha(src)==r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256'],m
    assert sha(r['source_snapshot'])==r['source_snapshot_sha256'],m
    assert sha(r['olean_path'])==r['olean_sha256'],m
    assert sha(r['log_path'])==r['log_sha256'],m
    assert sha(r['environment'])==r['environment_sha256'],m
    assert r['peak_rss_kb']<=8*1048576,m
    assert len(src.read_text().splitlines())<=300,m
    assert not re.search(r'\b(?:sorry|admit|sorryAx|native_decide|implemented_by)\b|^\s*(?:axiom|unsafe\s+def|partial\s+def)\b',src.read_text(),re.M),m
print('PCTS4_BINDING_PASS: 30 proof modules; every official 001 exit 0; accepted prior inputs unchanged')
