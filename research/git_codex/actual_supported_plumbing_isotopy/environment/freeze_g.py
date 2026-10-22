import pathlib,datetime,hashlib,json
r=pathlib.Path(__file__).resolve().parent.parent;p=r/'source/ActualGSupportedTarget.lean';q=sorted((r/'build').glob('ActualGSupportedTarget-*.json'))[-1];j=json.loads(q.read_text());assert j['exit_code']==0
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
o=r/'environment/frozen-g-target.json';assert not o.exists();o.write_text(json.dumps(dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),source=str(p),sha256=sha(p),compiled_receipt=str(q),receipt_sha256=sha(q),status='COMPILED_BEFORE_ACTUAL_G_CORE_BUILD'),indent=2)+'\n')
