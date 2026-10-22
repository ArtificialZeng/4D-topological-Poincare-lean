from pathlib import Path
import json
p=Path(__file__).resolve().parent.parent
for e in json.load(open(p/'environment/overlay-links.json')):
 q=p/'reference_overlay'/e['relative']
 if not q.exists():
  q.parent.mkdir(parents=True,exist_ok=True)
  q.symlink_to(e['source'])
