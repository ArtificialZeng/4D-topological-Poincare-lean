import sys
from pathlib import Path
p=Path(sys.argv[1]); a=int(sys.argv[2]) if len(sys.argv)>2 else 1; n=min(60,int(sys.argv[3])) if len(sys.argv)>3 else 60
s=p.read_text().splitlines(); print(f"{p} ({len(s)} lines)")
x="\n".join(f"{i+1}: {s[i]}" for i in range(a-1,min(len(s),a-1+n)))
print(x[:6100]); print("[character cap; request narrower excerpt]" if len(x)>6100 else "")
