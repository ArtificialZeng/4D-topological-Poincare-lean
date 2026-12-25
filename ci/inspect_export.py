"""Which declarations of an export use sorryAx directly? Also: the axioms, and the number of records of each kind."""
import sys, json, collections, re
L = collections.Counter(); names = {}; S = None; hot = set(); ref = re.compile(r'"(?:fn|arg|type|body|value|expr|struct)":(\d+)'); ie = re.compile(r'"ie":(\d+)')
def nm(i):
    out = []
    while i: p, s = names[i]; out.append(s); i = p
    return ".".join(reversed(out))
for l in sys.stdin:
    if l.startswith('{"in":'):
        d = json.loads(l); q = d.get("str") or d.get("num"); s = str(q.get("str", q.get("i"))); names[d["in"]] = (q["pre"], s); L["name"] += 1
        if s == "sorryAx": S = d["in"]; print("name", l.strip(), nm(d["in"]))
        continue
    if l.startswith(('{"axiom"', '{"thm"', '{"def"', '{"opaque"', '{"inductive"', '{"quot"')):
        k = l[2:l.index('"', 2)]; L[k] += 1; d = json.loads(l)[k]
        if k == "axiom": print("axiom", nm(d["name"]) if isinstance(d, dict) else l[:200])
        if hot and k in ("thm", "def", "opaque"):
            for y in d if isinstance(d, list) else [d]:
                if y["value"] in hot or y["type"] in hot: print("USES sorryAx:", k, nm(y["name"]))
        continue
    L["expr"] += 1
    if S is not None:
        if l.startswith('{"const":{"name":%d,' % S): hot.add(int(ie.search(l)[1])); print("const", l.strip())
        elif hot and any(int(v) in hot for v in ref.findall(l)):
            m = ie.search(l)
            if m: hot.add(int(m[1]))
print(dict(L))
