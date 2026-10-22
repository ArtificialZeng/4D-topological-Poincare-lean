import datetime,hashlib,json,pathlib,re,sys
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
name,gate=sys.argv[1:]
out=root/(name+'.json');assert not out.exists()
p=sorted((root/'build').glob(gate+'-*.json'))[-1];g=json.loads(p.read_text());assert g['exit_code']==0
log=pathlib.Path(g['log_path']).read_text(); count=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1]);assert len(re.findall(r'^AUDIT\t',log,re.M))==count
mods=re.findall(r'^MODULE\t([^\t]+)\t\d+$',log,re.M)+re.findall(r'^GATE_IMPORTED\t([^\t]+)\t0$',log,re.M)+[gate]
records={}
for m in mods:
 candidates=[q for q in (root/'build').glob('*.json') if json.loads(q.read_text())['module']==m]
 matches=[q for q in candidates if json.loads(q.read_text())['exit_code']==0]
 p=max(matches,key=lambda q:json.loads(q.read_text())['finished_at']);r=json.loads(p.read_text())
 source=pathlib.Path(r['command'][-3]) if False else pathlib.Path(r['source_snapshot'])
 actual=(root/'dependency_sources'/(m.replace('.','/')+'.lean')) if '.' in m else root/'source'/(m+'.lean')
 assert sha(actual)==r['source_sha256'];assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256']
 records[m]=dict(receipt=str(p),receipt_sha256=sha(p),source=str(actual),source_sha256=sha(actual),olean_sha256=r['olean_sha256'])
out.write_text(json.dumps(dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='ACTUAL_COMPILED_STD3_SAFETY_PASS',gate=gate,audited_declarations=count,records=records),indent=2)+'\n')
print(name+' ALL'+str(count))
